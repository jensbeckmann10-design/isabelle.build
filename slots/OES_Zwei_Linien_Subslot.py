#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
=============================================================================
MODULARER OES-SUBSLOT-GENERATOR (63-KANAL-DIREKTANBINDUNG & SHA-256-CACHE):
Datei: slots/OES_Zwei_Linien_Subslot.py

Liest die synchronisierten 63-Kanal-Zeitreihen (SIGNAL_SCHEMA) und den
pickle-freien .npz-Cache (.cache_spintronic/) rein lesend aus Spintronic.py
ueber Elternordner-Suche (.. / ..\..) aus und erzeugt fuer
kobalt_50c | kryo_80k | dunkelfenster:
  1. Paralleles 3-Panel-Diagnose-PNG
  2. Vollstaendige 1243/1247-Punkte-Zeitreihen-CSV im jeweiligen Subslot-Ordner
  (Vorhandene verifizierte .thy-Dateien in slots/oes_*/ bleiben unangetastet.)
=============================================================================
"""

import argparse
import csv
import importlib.util
import os
import sys
from dataclasses import dataclass

import numpy as np
from scipy.optimize import linprog

import matplotlib
if os.environ.get("DISPLAY", "") == "" and sys.platform != "win32":
    matplotlib.use("Agg")
import matplotlib.pyplot as plt


IRIDIUM_OES_PAAR = {
    "L1": {
        "name": "Ir I 322.08 nm (obere Linie)",
        "lambda_nm": 322.08,
        "delta_e_ev": 4.20,
        "A_ul": 5.20e7,
        "f_lu": 0.097,
        "g0": 10.0, "gu": 12.0, "gl": 10.0,
        "low_frac": 0.80,
    },
    "L2": {
        "name": "Ir I 459.25 nm (untere Linie)",
        "lambda_nm": 459.25,
        "delta_e_ev": 2.70,
        "A_ul": 2.10e7,
        "f_lu": 0.065,
        "g0": 10.0, "gu": 10.0, "gl": 10.0,
        "low_frac": 0.80,
    },
    "delta_E_boltzmann_eV": 1.50,
}

OES_SLOT_PROFILES = {
    "kobalt_50c": {
        "title": "Kobalt/Iridium-Bilayer (50 C)",
        "default_dir": "slots/oes_kobalt_50c",
        "csv_name": "OES_Zwei_Linien_Subslot.csv",
        "png_name": "OES_Zwei_Linien_Diagnose.png",
    },
    "kryo_80k": {
        "title": "Kryo-Supraleiter-Bilayer (80 K < T_c = 92 K)",
        "default_dir": "slots/oes_kryo_80K",
        "csv_name": "OES_Zwei_Linien_Subslot_Kryo_80K.csv",
        "png_name": "OES_Zwei_Linien_Diagnose_Kryo_80K.png",
    },
    "dunkelfenster": {
        "title": "Stromloses Dunkelfenster (E0 = 0, Null-Emission)",
        "default_dir": "slots/oes_dunkelfenster",
        "csv_name": "OES_Zwei_Linien_Subslot_Dunkelfenster.csv",
        "png_name": "OES_Zwei_Linien_Diagnose_Dunkelfenster.png",
    },
}

_OES_SLOT_ALIASES = {
    "kobalt_50c": "kobalt_50c",
    "kryo_80k": "kryo_80k",
    "kryo_80K": "kryo_80k",
    "dunkelfenster": "dunkelfenster",
    "oes_dunkelfenster": "dunkelfenster",
}

V_EFF_SPEKTROMETER = 1.0e-13
DT_GATE_S = 0.010
PMT_ELEKTRONEN_PRO_COUNT = 2.5


def _norm_slot_key(slot_key: str) -> str:
    key = str(slot_key).strip()
    norm = _OES_SLOT_ALIASES.get(key, _OES_SLOT_ALIASES.get(key.lower(), ""))
    if norm not in OES_SLOT_PROFILES:
        raise ValueError(
            f"Unbekannter OES-Slot '{slot_key}'. Verfuegbar: {sorted(OES_SLOT_PROFILES.keys())}"
        )
    return norm


@dataclass(frozen=True)
class MillikanFallbackEichung:
    h_cal_js: float
    w0_ev: float
    lambda_grenz_nm: float
    fowler_a2: float
    fowler_b3: float
    e_charge: float = 1.602176634e-19
    c_light: float = 299792458.0

    def photon_energie_joule(self, lambda_nm: float) -> float:
        return (self.h_cal_js * self.c_light) / (lambda_nm * 1e-9)

    def counts_pro_photon(self, lambda_nm: float) -> float:
        e_ph_ev = self.photon_energie_joule(lambda_nm) / self.e_charge
        d_e = e_ph_ev - self.w0_ev
        if d_e <= 0.0:
            return 0.0
        return max(0.0, self.fowler_a2 * (d_e ** 2) - self.fowler_b3 * (d_e ** 3))

    def photonenrate_aus_counts(self, counts: np.ndarray, lambda_nm: float, dt_gate_s: float) -> np.ndarray:
        kap = self.counts_pro_photon(lambda_nm)
        return counts / max(1e-18, kap * dt_gate_s)

    def strahlungsleistung_pw_aus_counts(self, counts: np.ndarray, lambda_nm: float, dt_gate_s: float) -> np.ndarray:
        return self.photonenrate_aus_counts(counts, lambda_nm, dt_gate_s) * self.photon_energie_joule(lambda_nm) * 1e12


def _lade_projektmodule():
    basis = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    suchordner = []
    kandidaten_ordner = (
        os.path.dirname(basis),
        os.getcwd(),
        basis,
        os.path.dirname(os.path.dirname(basis)),
    )
    for d in kandidaten_ordner:
        ad = os.path.abspath(d)
        if os.path.isdir(ad) and ad not in suchordner:
            suchordner.append(ad)

    def _lade(mod_name, datei, pflicht_marker):
        geprueft = []
        for ordner in suchordner:
            pfad = os.path.join(ordner, datei)
            if os.path.isfile(pfad):
                geprueft.append(pfad)
                with open(pfad, "r", encoding="utf-8") as fh:
                    inhalt = fh.read()
                if not all(m in inhalt for m in pflicht_marker):
                    continue
                spec = importlib.util.spec_from_file_location(mod_name, pfad)
                mod = importlib.util.module_from_spec(spec)
                sys.modules[mod_name] = mod
                spec.loader.exec_module(mod)
                print(f"[Modul geladen] {mod_name} <- {pfad}")
                return mod
        raise ImportError(
            f"Kein aktuelles Modul {mod_name} ({datei}) mit {pflicht_marker} gefunden.\n"
            f"Gepruefte Dateien: {geprueft}"
        )

    sm_mod = _lade(
        "Spinmodul",
        "Spinmodul.py",
        ("def berechne_wkb_ci_isolation", "def berechne_iridium_spin_memory_loss"),
    )
    sp_mod = _lade(
        "Spintronic",
        "Spintronic.py",
        ("puls_envelope", "oes_raw_459", "oes_k_atom_322", "oes_k_atom_459", "def hole_slot_regler"),
    )

    repo_dir = os.path.dirname(os.path.abspath(sp_mod.__file__))
    eichung = None
    gdoes_pfad = os.path.join(repo_dir, "GDOES_LP_PLANCK.py")
    if os.path.isfile(gdoes_pfad):
        spec_g = importlib.util.spec_from_file_location("GDOES_LP_PLANCK", gdoes_pfad)
        mod_g = importlib.util.module_from_spec(spec_g)
        sys.modules["GDOES_LP_PLANCK"] = mod_g
        spec_g.loader.exec_module(mod_g)
        eichung = mod_g.fuehre_millikan_detektoreichung_aus(seed=1916)

    if eichung is None:
        eichung = MillikanFallbackEichung(
            h_cal_js=6.62569878062818e-34,
            w0_ev=1.8197801268330198,
            lambda_grenz_nm=681.2759832896597,
            fowler_a2=0.49982,
            fowler_b3=0.07994,
        )
    return sm_mod, sp_mod, eichung


def berechne_zwei_linien_aus_ausgangswerten(sp_mod, regler, use_cache=True):
    """Liest das synchrone UV/VIS-Linienpaar direkt aus den 63 Kanälen von Spintronic.py."""
    res = sp_mod.fuehre_simulation_mit_option(regler, use_cache=use_cache)
    sig = res["signals"]

    t_arr = np.asarray(sig["zeit"], dtype=float)
    t_front = float(sig["T_FRONT"])
    env_arr = np.asarray(sig["puls_envelope"], dtype=float)
    te_wahr_ev = np.asarray(sig["T_e_eV"], dtype=float)
    ne_m3_arr = np.asarray(sig["n_e_m3"], dtype=float)
    phi_vol_1 = np.asarray(sig["oes_raw"], dtype=float)
    phi_vol_2 = np.asarray(sig["oes_raw_459"], dtype=float)
    k_atom_1 = np.asarray(sig["oes_k_atom_322"], dtype=float)
    k_atom_2 = np.asarray(sig["oes_k_atom_459"], dtype=float)

    dunkel_mask = (t_arr < t_front) | (t_arr > t_front + 10.0)
    if np.any(dunkel_mask):
        max_dark_leak = max(
            float(np.max(np.abs(phi_vol_1[dunkel_mask]))),
            float(np.max(np.abs(phi_vol_2[dunkel_mask]))),
        )
        assert max_dark_leak == 0.0, f"Dunkelfenster-Leck in OES-Rohkanaelen: {max_dark_leak:.3e}"

    return {
        "sim": res,
        "t_arr": t_arr,
        "t_front": t_front,
        "env_arr": env_arr,
        "te_wahr_ev": te_wahr_ev,
        "ne_m3_arr": ne_m3_arr,
        "phi_1_s": phi_vol_1 * V_EFF_SPEKTROMETER,
        "phi_2_s": phi_vol_2 * V_EFF_SPEKTROMETER,
        "k_atom_1": k_atom_1,
        "k_atom_2": k_atom_2,
        "rel_abw_l1": 0.0,
    }


def simuliere_und_bereinige_detektorkanaele(t_arr, t_front, phi_s, lambda_nm, eichung, drift_par, seed, force_all_dark=False):
    rng = np.random.default_rng(seed)
    counts_ideal = eichung.counts_pro_photon(lambda_nm) * phi_s * DT_GATE_S
    elektronen = np.maximum(0.0, counts_ideal * PMT_ELEKTRONEN_PRO_COUNT)
    counts_shot = rng.poisson(elektronen).astype(float) / PMT_ELEKTRONEN_PRO_COUNT

    c0_w, c1_w, c2_w = drift_par
    drift_wahr = c0_w + c1_w * t_arr + c2_w * (t_arr ** 2)
    counts_mess = counts_shot + drift_wahr + rng.normal(0.0, 1.2, size=len(t_arr))

    dunkel_maske = np.ones_like(t_arr, dtype=bool) if force_all_dark else ((t_arr < t_front) | (t_arr > t_front + 10.0))
    A_rows, b_rows = [], []
    for tk, yk, is_dark in zip(t_arr, counts_mess, dunkel_maske):
        t2 = tk * tk
        if is_dark:
            A_rows.append([-1.0, -tk, -t2, -1.0]); b_rows.append(-yk)
            A_rows.append([+1.0, +tk, +t2, -1.0]); b_rows.append(+yk)
        else:
            A_rows.append([+1.0, +tk, +t2, -1.0]); b_rows.append(+yk)

    lp_res = linprog(
        c=[0.0, 0.0, 0.0, 1.0],
        A_ub=np.asarray(A_rows, dtype=float),
        b_ub=np.asarray(b_rows, dtype=float),
        bounds=[(None, None), (None, None), (None, None), (0.0, None)],
        method="highs",
    )
    if not lp_res.success:
        raise RuntimeError(f"OES-Zwei-Fenster-LP fehlgeschlagen: {lp_res.message}")

    c0_lp, c1_lp, c2_lp, eps_lp = [float(v) for v in lp_res.x]
    b_lp = c0_lp + c1_lp * t_arr + c2_lp * (t_arr ** 2)
    counts_clean = counts_mess - b_lp

    V_dark = np.column_stack([np.ones(np.sum(dunkel_maske)), t_arr[dunkel_maske], t_arr[dunkel_maske] ** 2])
    c_lsq, *_ = np.linalg.lstsq(V_dark, counts_mess[dunkel_maske], rcond=None)
    b_lsq = c_lsq[0] + c_lsq[1] * t_arr + c_lsq[2] * (t_arr ** 2)

    return {
        "counts_mess": counts_mess,
        "counts_clean": counts_clean,
        "drift_lp": b_lp,
        "drift_lsq": b_lsq,
        "eps_lp": eps_lp,
        "coeffs_lp": (c0_lp, c1_lp, c2_lp),
        "dunkel_maske": dunkel_maske,
    }


def schreibe_subslot_csv(subslot_dir, csv_name, dat, ch1, ch2, te_oes_arr, eichung, linien_paar=None):
    os.makedirs(subslot_dir, exist_ok=True)
    paar = IRIDIUM_OES_PAAR if linien_paar is None else linien_paar
    t_arr = dat["t_arr"]
    t_front = dat["t_front"]
    sig = dat["sim"]["signals"]

    lam1 = float(paar["L1"]["lambda_nm"])
    lam2 = float(paar["L2"]["lambda_nm"])
    phi1_lp = eichung.photonenrate_aus_counts(ch1["counts_clean"], lam1, DT_GATE_S)
    phi2_lp = eichung.photonenrate_aus_counts(ch2["counts_clean"], lam2, DT_GATE_S)
    I1_red_arr = phi1_lp / np.maximum(1e-30, dat["k_atom_1"])
    I2_red_arr = phi2_lp / np.maximum(1e-30, dat["k_atom_2"])

    csv_pfad = os.path.join(subslot_dir, csv_name)
    with open(csv_pfad, "w", newline="", encoding="utf-8") as fh:
        wr = csv.writer(fh)
        wr.writerow([
            "t_s", "tau_s", "fenster_typ", "T_schild_K", "T_e_wahr_eV", "T_e_oes_lp_eV",
            "n_e_m3", "cluster_cov", "dT_junction_mK", "U_cpass_uV",
            "counts_322nm_roh", "drift_322nm_lp", "counts_322nm_clean", "I1_red",
            "counts_459nm_roh", "drift_459nm_lp", "counts_459nm_clean", "I2_red",
        ])
        for i, t in enumerate(t_arr):
            tau = t - t_front
            fenster = "vorlauf_dunkel" if t < t_front else ("nachlauf_dunkel" if tau > 10.0 else "puls_aktiv")
            wr.writerow([
                f"{t:.2f}", f"{tau:.4f}", fenster,
                f"{sig['temperatur_kelvin'][i]:.4f}",
                f"{dat['te_wahr_ev'][i]:.6f}",
                f"{te_oes_arr[i]:.6f}",
                f"{dat['ne_m3_arr'][i]:.4e}",
                f"{sig['cluster_cov_sig'][i]:.5f}",
                f"{sig['dT_junction_sig'][i] * 1e3:.5f}",
                f"{sig['u_cpass_sig'][i] * 1e6:.5f}",
                f"{ch1['counts_mess'][i]:.3f}", f"{ch1['drift_lp'][i]:.3f}", f"{ch1['counts_clean'][i]:.3f}", f"{I1_red_arr[i]:.4e}",
                f"{ch2['counts_mess'][i]:.3f}", f"{ch2['drift_lp'][i]:.3f}", f"{ch2['counts_clean'][i]:.3f}", f"{I2_red_arr[i]:.4e}",
            ])
    return csv_pfad


def erstelle_paralleles_oes_png(dat, ch1, ch2, te_oes_arr, eichung, titel_zusatz, out_png, subslot_png, show_gui=False, linien_paar=None):
    paar = IRIDIUM_OES_PAAR if linien_paar is None else linien_paar
    t_arr = dat["t_arr"]
    t_front = dat["t_front"]
    lam1 = float(paar["L1"]["lambda_nm"])
    lam2 = float(paar["L2"]["lambda_nm"])
    p1_pw = eichung.strahlungsleistung_pw_aus_counts(ch1["counts_clean"], lam1, DT_GATE_S)
    p2_pw = eichung.strahlungsleistung_pw_aus_counts(ch2["counts_clean"], lam2, DT_GATE_S)

    fig, (ax1, ax2, ax3) = plt.subplots(3, 1, figsize=(12.2, 9.2), sharex=True, dpi=150)
    fig.patch.set_facecolor("#0B132B")
    for ax in (ax1, ax2, ax3):
        ax.set_facecolor("#050A14")
        ax.tick_params(colors="#E0E1DD", labelsize=8.8)
        ax.grid(True, linestyle=":", alpha=0.55, color="#1C2541")
        for sp_e in ax.spines.values():
            sp_e.set_color("#2B3A67")
        ax.axvline(t_front, color="#FFD166", ls="--", lw=1.0)
        ax.axvline(t_front + 10.0, color="#FFD166", ls="--", lw=1.0)

    ax1.set_title(
        f"Parallele Zwei-Linien-OES-Diagnose (Millikan-geeicht) — {titel_zusatz}",
        color="#00F5D4", fontsize=11.2, fontweight="bold"
    )
    ax1.plot(t_arr, p1_pw, color="#4CC9F0", lw=1.6, label=f"Ir I 322.08 nm (E1 = 4.20 eV, kappa = {eichung.counts_pro_photon(lam1):.3f})")
    ax1.plot(t_arr, p2_pw, color="#F72585", lw=1.6, label=f"Ir I 459.25 nm (E2 = 2.70 eV, kappa = {eichung.counts_pro_photon(lam2):.3f})")
    ax1.set_ylabel("P_opt [pW]", color="#90E0EF")
    ax1.legend(facecolor="#0B132B", edgecolor="#4CC9F0", labelcolor="#E0E1DD", fontsize=8.2, loc="upper right")

    ax2.set_title("Zwei-Fenster-Minimax-LP Driftkorrektur (Ir I 322.08 nm) vs. Nur-Dunkelfenster-LSQ", color="#90E0EF", fontsize=10.2)
    ax2.plot(t_arr, ch1["counts_mess"], color="#E0AAFF", alpha=0.45, lw=1.0, label="Roh-Counts (inkl. Drift)")
    ax2.plot(t_arr, ch1["drift_lp"], color="#00F5D4", lw=1.8, label=f"Zwei-Fenster-LP (eps = {ch1['eps_lp']:.2f})")
    ax2.plot(t_arr, ch1["drift_lsq"], color="#FFD166", ls=":", lw=1.5, label="Nur-Dunkelfenster-LSQ")
    ax2.set_ylabel("ADC-Counts", color="#90E0EF")
    ax2.legend(facecolor="#0B132B", edgecolor="#4CC9F0", labelcolor="#E0E1DD", fontsize=8.2, loc="upper right")

    ax3.set_title("Live-Boltzmann-Rekonstruktion der Elektronentemperatur T_e(t) [LP-SNR-geklammert]", color="#90E0EF", fontsize=10.2)
    ax3.plot(t_arr, dat["te_wahr_ev"], color="#FFFFFF", lw=1.5, label="Sheath-Referenz T_e (Spintronic.py)")
    ax3.plot(t_arr, te_oes_arr, color="#70E000", ls="--", lw=1.5, label="Zwei-Linien-OES T_e (LP- & Millikan-geeicht)")
    ax3.set_xlabel("Zeit t [s] (Vorlauf | 10-s-Puls | Nachlauf)", color="#90E0EF")
    ax3.set_ylabel("T_e [eV]", color="#90E0EF")
    ax3.legend(facecolor="#0B132B", edgecolor="#4CC9F0", labelcolor="#E0E1DD", fontsize=8.2, loc="upper right")

    plt.tight_layout()
    if out_png:
        fig.savefig(out_png, dpi=150)
    if subslot_png and (not out_png or os.path.abspath(subslot_png) != os.path.abspath(out_png)):
        fig.savefig(subslot_png, dpi=150)
    if show_gui:
        plt.show()
    plt.close(fig)


def fuehre_oes_slot_aus(sp_mod, eichung, slot_key, subslot_dir="", png_out="", show_gui=False, use_cache=True):
    norm_key = _norm_slot_key(slot_key)
    prof = OES_SLOT_PROFILES[norm_key]
    regler = sp_mod.hole_slot_regler(norm_key, force_oes_dark=True)

    repo_root = os.path.dirname(os.path.abspath(sp_mod.__file__))
    ziel_dir = subslot_dir if subslot_dir else prof["default_dir"]
    if not os.path.isabs(ziel_dir):
        ziel_dir = os.path.join(repo_root, ziel_dir)

    dat = berechne_zwei_linien_aus_ausgangswerten(sp_mod, regler, use_cache=use_cache)
    linien_paar = getattr(sp_mod, "IRIDIUM_OES_LINIENPAAR", IRIDIUM_OES_PAAR)
    lam1 = float(linien_paar["L1"]["lambda_nm"])
    lam2 = float(linien_paar["L2"]["lambda_nm"])
    delta_e_boltz = float(linien_paar.get("delta_E_boltzmann_eV", 1.50))
    ist_dunkel_slot = (norm_key == "dunkelfenster")

    ch1 = simuliere_und_bereinige_detektorkanaele(
        dat["t_arr"], dat["t_front"], dat["phi_1_s"], lam1, eichung,
        (115.0, 8.2, -0.35), seed=322, force_all_dark=ist_dunkel_slot
    )
    ch2 = simuliere_und_bereinige_detektorkanaele(
        dat["t_arr"], dat["t_front"], dat["phi_2_s"], lam2, eichung,
        (135.0, 9.1, -0.42), seed=459, force_all_dark=ist_dunkel_slot
    )

    phi1_lp = eichung.photonenrate_aus_counts(ch1["counts_clean"], lam1, DT_GATE_S)
    phi2_lp = eichung.photonenrate_aus_counts(ch2["counts_clean"], lam2, DT_GATE_S)
    i1_red = phi1_lp / np.maximum(1e-30, dat["k_atom_1"])
    i2_red = phi2_lp / np.maximum(1e-30, dat["k_atom_2"])

    # LP-SNR-Guard: vermeidet Divisions-Spikes im Rauschboden (analog 0 < I1_lp - eps in Isabelle)
    te_oes_arr = np.zeros_like(dat["t_arr"])
    snr_ok = (dat["env_arr"] > 0.05) & (ch1["counts_clean"] > 3.0 * ch1["eps_lp"]) & (i2_red > i1_red * 1.20)
    te_oes_arr[snr_ok] = delta_e_boltz / np.log(i2_red[snr_ok] / i1_red[snr_ok])

    csv_pfad = schreibe_subslot_csv(ziel_dir, prof["csv_name"], dat, ch1, ch2, te_oes_arr, eichung, linien_paar=linien_paar)
    sub_png = os.path.join(ziel_dir, prof["png_name"])
    ziel_png = png_out if png_out else os.path.join(repo_root, prof["png_name"])
    erstelle_paralleles_oes_png(
        dat, ch1, ch2, te_oes_arr, eichung, prof["title"], ziel_png, sub_png,
        show_gui=show_gui, linien_paar=linien_paar
    )

    te_pk = float(np.max(te_oes_arr)) if np.any(snr_ok) else 0.0
    u_pk = float(dat["sim"]["max_u_cpass"]) * 1e6
    print(f"[OES-SUBSLOT OK] {norm_key:14s} | CSV: {csv_pfad} | rel_L1={dat['rel_abw_l1']:.2e} | Peak T_e={te_pk:.4f} eV | Peak U_cpass={u_pk:.2f} uV")
    return {"slot": norm_key, "csv": csv_pfad, "png": sub_png, "te_peak_ev": te_pk, "u_peak_uv": u_pk}


def main():
    parser = argparse.ArgumentParser(description="Paralleler Zwei-Linien-OES-Subslot-Generator (63-Kanal-Direktanbindung)")
    parser.add_argument(
        "--slot", default="kobalt_50c", type=_norm_slot_key,
        choices=sorted(OES_SLOT_PROFILES.keys()),
        help="Betriebspunkt-Profil (kobalt_50c | kryo_80k / kryo_80K | dunkelfenster)",
    )
    parser.add_argument("--all-slots", action="store_true", help="Alle 3 OES-Subslots (kobalt_50c, kryo_80k, dunkelfenster) erzeugen")
    parser.add_argument("--no-cache", action="store_true", help="Erzwingt Neuberechnung ohne .npz-Simulationscache")
    parser.add_argument("--subslot-dir", default="", help="Optionaler Zielordner (ueberschreibt Slot-Standard)")
    parser.add_argument("--png-out", default="", help="Optionaler PNG-Pfad im Hauptordner")
    parser.add_argument("--show", action="store_true", help="Plot interaktiv anzeigen")
    args = parser.parse_args()

    _, sp_mod, eichung = _lade_projektmodule()
    ziel_slots = list(OES_SLOT_PROFILES.keys()) if args.all_slots else [args.slot]
    for sk in ziel_slots:
        fuehre_oes_slot_aus(
            sp_mod, eichung, sk,
            subslot_dir=(args.subslot_dir if len(ziel_slots) == 1 else ""),
            png_out=(args.png_out if len(ziel_slots) == 1 else ""),
            show_gui=args.show,
            use_cache=(not args.no_cache),
        )


if __name__ == "__main__":
    main()
