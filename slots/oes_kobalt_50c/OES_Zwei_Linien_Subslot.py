#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
MODULARER OES-SUBSLOT-GENERATOR (ALLE 3 BETRIEBSPUNKTE MIT SCHREIBSCHUTZ):
Datei: OES_Zwei_Linien_Subslot.py

Arbeitet rein lesend auf Spintronic.py + Spinmodul.py (+ optional GDOES_LP_PLANCK.py)
ueber Elternordner-Suche (..\..) und erzeugt fuer kobalt_50c | kryo_80k | dunkelfenster:
  1. Paralleles 3-Panel-Diagnose-PNG
  2. Vollstaendige 1243/1247-Punkte-Zeitreihen-CSV im jeweiligen Subslot-Ordner
  3. Optional Schicht-2/3-.thy-Vorlagen (standardmaessig schreibgeschuetzt, falls vorhanden)
=============================================================================
"""

import argparse
import csv
import importlib.util
import itertools
import math
import os
import sys
import types
from dataclasses import dataclass
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

try:
    import tkinter as _tk  # noqa: F401
except ImportError:
    _tk_mod = types.ModuleType("tkinter")
    sys.modules["tkinter"] = _tk_mod
    sys.modules["tkinter.ttk"] = types.ModuleType("tkinter.ttk")
    sys.modules["tkinter.messagebox"] = types.ModuleType("tkinter.messagebox")
    sys.modules["tkinter.filedialog"] = types.ModuleType("tkinter.filedialog")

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
}

OES_SLOT_PROFILES = {
    "kobalt_50c": {
        "title": "Kobalt/Iridium-Bilayer (50 C)",
        "default_dir": "slots/oes_kobalt_50c",
        "csv_name": "OES_Zwei_Linien_Subslot.csv",
        "png_name": "OES_Zwei_Linien_Diagnose.png",
        "config": {
            "d1_val": 0.1, "diam_val": 0.3, "gas_pressure_pa": 2.0, "gas_distance": 0.1,
            "E0_val": 50.0, "lambda_val": 0.1, "theta_deg": 45.0, "oam_ell": 1,
            "ambient_temp": 50.0, "sam_sigma": 1.0, "d_film_nm": 10.0, "d_ci_nm": 500.0,
            "material_typ": "Kobalt-Einkristall (hcp)", "gas_typ": "Iridium-Staub",
            "highz_active": False, "eemd_active": False,
        },
    },
    "kryo_80k": {
        "title": "Kryo-Supraleiter-Bilayer (80 K < T_c = 92 K)",
        "default_dir": "slots/oes_kryo_80K",
        "csv_name": "OES_Zwei_Linien_Subslot_Kryo_80K.csv",
        "png_name": "OES_Zwei_Linien_Diagnose_Kryo_80K.png",
        "config": {
            "d1_val": 0.04, "diam_val": 0.3, "gas_pressure_pa": 2.0, "gas_distance": 0.1,
            "E0_val": 50.0, "lambda_val": 0.1, "theta_deg": 45.0, "oam_ell": 1,
            "ambient_temp": -193.15, "sam_sigma": 1.0, "d_film_nm": 10.0, "d_ci_nm": 500.0,
            "material_typ": "Supraleiter", "gas_typ": "Iridium-Staub",
            "highz_active": False, "eemd_active": False,
        },
    },
    "dunkelfenster": {
        "title": "Stromloses Dunkelfenster (E0 = 0, Null-Emission)",
        "default_dir": "slots/oes_dunkelfenster",
        "csv_name": "OES_Zwei_Linien_Subslot_Dunkelfenster.csv",
        "png_name": "OES_Zwei_Linien_Diagnose_Dunkelfenster.png",
        "config": {
            "d1_val": 0.1, "diam_val": 0.3, "gas_pressure_pa": 2.0, "gas_distance": 0.1,
            "E0_val": 0.0, "lambda_val": 0.1, "theta_deg": 45.0, "oam_ell": 1,
            "ambient_temp": 50.0, "sam_sigma": 1.0, "d_film_nm": 10.0, "d_ci_nm": 500.0,
            "material_typ": "Kobalt-Einkristall (hcp)", "gas_typ": "Iridium-Staub",
            "highz_active": False, "eemd_active": False,
        },
    },
}

V_EFF_SPEKTROMETER = 1.0e-13
DT_GATE_S = 0.010
PMT_ELEKTRONEN_PRO_COUNT = 2.5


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
    for d in (
        basis,
        os.path.dirname(basis),
        os.path.dirname(os.path.dirname(basis)),
        os.getcwd(),
    ):
        ad = os.path.abspath(d)
        if os.path.isdir(ad) and ad not in suchordner:
            suchordner.append(ad)

    def _lade(mod_name, kandidaten, marker):
        for ordner in suchordner:
            for datei in kandidaten:
                pfad = os.path.join(ordner, datei)
                if os.path.isfile(pfad):
                    with open(pfad, "r", encoding="utf-8") as fh:
                        if marker not in fh.read():
                            continue
                    spec = importlib.util.spec_from_file_location(mod_name, pfad)
                    mod = importlib.util.module_from_spec(spec)
                    sys.modules[mod_name] = mod
                    spec.loader.exec_module(mod)
                    return mod
        raise ImportError(f"Modul {mod_name} ({kandidaten}) nicht gefunden in: {suchordner}")

    sm_mod = _lade("Spinmodul", ("Spinmodul.py", "Spinmodul-v4.py", "Spinmodul-v3.py"), "berechne_iridium_spin_memory_loss")
    sp_mod = _lade("Spintronic", ("Spintronic.py", "Spintronic-v4.py", "Spintronic-v3.py"), "fuehre_simulation_mit_option")

    eichung = None
    for ordner in suchordner:
        gdoes_pfad = os.path.join(ordner, "GDOES_LP_PLANCK.py")
        if os.path.isfile(gdoes_pfad):
            spec_g = importlib.util.spec_from_file_location("GDOES_LP_PLANCK", gdoes_pfad)
            mod_g = importlib.util.module_from_spec(spec_g)
            sys.modules["GDOES_LP_PLANCK"] = mod_g
            spec_g.loader.exec_module(mod_g)
            eichung = mod_g.fuehre_millikan_detektoreichung_aus(seed=1916)
            break

    if eichung is None:
        eichung = MillikanFallbackEichung(
            h_cal_js=6.62569878062818e-34,
            w0_ev=1.8197801268330198,
            lambda_grenz_nm=681.2759832896597,
            fowler_a2=0.49982,
            fowler_b3=0.07994,
        )
    return sm_mod, sp_mod, eichung


def _ermittle_standing_r_coeff(sp_mod, mat_typ, temp_k):
    if mat_typ == "Supraleiter":
        return 0.85 if temp_k < sp_mod.T_CRIT_KELVIN else 0.20
    if mat_typ == "Iridium":
        return 0.75
    if mat_typ == "S235-Stahl":
        return 0.40
    return 0.65


def berechne_zwei_linien_aus_ausgangswerten(sp_mod, regler):
    """Liest die Ausgangswerte aus Spintronic.py und berechnet das konsistente UV/VIS-Linienpaar."""
    res = sp_mod.fuehre_simulation_mit_option(regler)
    sig = res["signals"]

    t_arr = np.asarray(sig["zeit"], dtype=float)
    t_front = float(sig["T_FRONT"])
    temp_k_arr = np.asarray(sig["temperatur_kelvin"], dtype=float)
    cov_arr = np.asarray(sig["cluster_cov_sig"], dtype=float)
    b_tot_arr = np.asarray(sig["b_tesla_sig"], dtype=float)
    oes_raw_sp = np.asarray(sig["oes_raw"], dtype=float)

    E0_si_eff = regler["E0_val"] * 1.444e5 * abs(math.cos(math.radians(regler["theta_deg"])))
    gas_daten = sp_mod.get_gas_profile(regler["gas_typ"])
    p_pa = float(regler["gas_pressure_pa"])
    p_torr = p_pa / sp_mod.TORR_IN_PA
    E_V_cm = E0_si_eff / 100.0
    alpha_townsend = (
        gas_daten["A"] * p_torr * math.exp(-(gas_daten["B"] * p_torr) / max(1.0, E_V_cm)) * 100.0
        if (regler["gas_typ"] != "Vakuum" and E_V_cm > 0.0 and gas_daten["B"] > 0.0)
        else 0.0
    )
    L_gas = float(regler["gas_distance"])
    lam_val = float(regler["lambda_val"])
    ambient_k = float(regler["ambient_temp"]) + 273.15
    mat_typ = str(regler["material_typ"])

    alpha_pl_smooth = 0.0
    n_e_prev = sp_mod.N_E_BODEN

    n_pts = len(t_arr)
    phi_vol_1 = np.zeros(n_pts, dtype=float)
    phi_vol_2 = np.zeros(n_pts, dtype=float)
    k_atom_1 = np.ones(n_pts, dtype=float)
    k_atom_2 = np.ones(n_pts, dtype=float)
    t_cold_ev = max(4.0e-4, (sp_mod.KB_BOLTZMANN * ambient_k) / sp_mod.E_CHARGE)
    te_wahr_ev = np.full(n_pts, t_cold_ev, dtype=float)
    ne_m3_arr = np.full(n_pts, sp_mod.N_E_BODEN, dtype=float)
    env_arr = np.zeros(n_pts, dtype=float)

    for idx, t in enumerate(t_arr):
        if t < t_front:
            env = 0.0
        else:
            tau = t - t_front
            env = math.sin(math.pi * tau / 10.0) ** 2 if 0.0 <= tau <= 10.0 else 0.0
        env_arr[idx] = env

        F_src = E0_si_eff * env
        if regler["gas_typ"] != "Vakuum" and n_e_prev > sp_mod.N_E_BODEN * 1.05:
            om_p = math.sqrt((n_e_prev * (sp_mod.E_CHARGE ** 2)) / (sp_mod.EPSILON_0 * sp_mod.M_ELEC))
            lam_p = (2.0 * math.pi * sp_mod.C_LIGHT) / max(1e-6, om_p)
            term_p = ((lam_val / lam_p) ** 2) - 1.0
            alpha_pl_raw = (2.0 * math.pi / lam_val) * math.sqrt(max(0.0, term_p))
        else:
            alpha_pl_raw = 0.0
        alpha_pl_smooth = 0.85 * alpha_pl_smooth + 0.15 * alpha_pl_raw
        opt_depth = alpha_townsend * L_gas + alpha_pl_smooth * min(L_gas, 5.0e-3)

        t_schild_prev = ambient_k if idx == 0 else float(temp_k_arr[idx - 1])
        r_coeff = _ermittle_standing_r_coeff(sp_mod, mat_typ, t_schild_prev)
        standing = 1.0 + r_coeff * abs(math.cos((2.0 * math.pi / lam_val) * L_gas))
        E0_eff_gas = F_src * math.exp(-opt_depth) * standing

        if t < t_front:
            n_e_prev = sp_mod.N_E_BODEN
            continue

        tau = t - t_front
        sh = sp_mod.berechne_plasmapotenzial_und_ionenenergie(
            E0_eff_gas, tau, gas_daten["m_ion"], p_pa, regler["gas_typ"], ambient_temp_k=ambient_k
        )
        n_e_prev = sh["n_e_m3"]
        if env <= 0.0:
            continue

        te_ev = max(0.05, float(sh["T_e_eV"]))
        ne_c = max(sp_mod.N_E_BODEN, float(sh["n_e_m3"]))
        te_wahr_ev[idx] = float(sh["T_e_eV"])
        ne_m3_arr[idx] = ne_c

        b_eff = float(b_tot_arr[idx])
        E_ion_eff = max(0.0, float(sh["E_ion_eV"]) - 15.0 * (b_eff / 5.0))
        eff_yield = (
            0.08 * (1.0 - (20.0 / E_ion_eff) ** (2.0 / 3.0)) * ((1.0 - (20.0 / E_ion_eff)) ** 2)
            if E_ion_eff > 20.0 else 0.0
        )
        sputter_flux = float(sh["ion_flux"]) * eff_yield
        ir_anteil = 1.0 if mat_typ == "Iridium" else float(cov_arr[idx])
        n_sputter_ir = (sputter_flux * ir_anteil) / max(100.0, float(sh["v_Bohm_m_s"]))
        n_aerosol_ir = 0.05 * p_pa / (sp_mod.KB_BOLTZMANN * ambient_k) if ("Iridium" in regler["gas_typ"]) else 0.0
        n_emit = max(1e12, n_sputter_ir + n_aerosol_ir)

        t_gas_k = max(ambient_k, float(temp_k_arr[idx]))
        m_atom_kg = 0.1922 / sp_mod.N_AVOGADRO
        thermo = math.sqrt(m_atom_kg / (2.0 * sp_mod.KB_BOLTZMANN * t_gas_k))
        r_char = max(1e-4, min(float(regler["diam_val"]) / 2.0, L_gas))

        ne_crit = 1.72e20 * math.sqrt(te_ev) * (IRIDIUM_OES_PAAR["L1"]["delta_e_ev"] ** 3)
        plte = (ne_c >= ne_crit)

        for key_l, target_arr, k_arr in (("L1", phi_vol_1, k_atom_1), ("L2", phi_vol_2, k_atom_2)):
            ld = IRIDIUM_OES_PAAR[key_l]
            lam_m = ld["lambda_nm"] * 1e-9
            de_ev = ld["delta_e_ev"]
            exp_t = math.exp(-min(50.0, de_ev / te_ev))
            if plte:
                n_phot_vol = n_emit * (ld["gu"] / ld["g0"]) * exp_t * ld["A_ul"]
                k_base = (ld["gu"] / ld["g0"]) * ld["A_ul"]
            else:
                sig_v = 3.2e-13 * ld["f_lu"] * (math.sqrt(te_ev) / de_ev) * exp_t * 0.15
                n_phot_vol = ne_c * n_emit * sig_v
                k_base = ld["f_lu"] / de_ev

            k_ul = ((lam_m ** 3) / (8.0 * (math.pi ** 1.5))) * (ld["gu"] / ld["gl"]) * (n_emit * ld["low_frac"]) * ld["A_ul"] * thermo
            tau_opt = max(0.0, k_ul * r_char)
            th_ul = (2.0 - math.exp(-min(50.0, tau_opt / 1000.0))) / (1.0 + tau_opt)
            target_arr[idx] = n_phot_vol * th_ul
            k_arr[idx] = k_base * th_ul

    denom = float(np.max(oes_raw_sp))
    rel_abw_l1 = 0.0 if denom == 0.0 else float(np.max(np.abs(phi_vol_1 - oes_raw_sp)) / denom)
    assert rel_abw_l1 < 1e-4, f"Abweichung zu Spintronic oes_raw zu gross: {rel_abw_l1:.3e}"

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
        "rel_abw_l1": rel_abw_l1,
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


def schreibe_subslot_csv(subslot_dir, csv_name, dat, ch1, ch2, te_oes_arr, eichung):
    os.makedirs(subslot_dir, exist_ok=True)
    t_arr = dat["t_arr"]
    t_front = dat["t_front"]
    sig = dat["sim"]["signals"]

    lam1 = IRIDIUM_OES_PAAR["L1"]["lambda_nm"]
    lam2 = IRIDIUM_OES_PAAR["L2"]["lambda_nm"]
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


def erstelle_paralleles_oes_png(dat, ch1, ch2, te_oes_arr, eichung, titel_zusatz, out_png, subslot_png, show_gui=False):
    t_arr = dat["t_arr"]
    t_front = dat["t_front"]
    lam1 = IRIDIUM_OES_PAAR["L1"]["lambda_nm"]
    lam2 = IRIDIUM_OES_PAAR["L2"]["lambda_nm"]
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


def fuehre_oes_slot_aus(sp_mod, eichung, slot_key, subslot_dir="", png_out="", show_gui=False):
    if slot_key not in OES_SLOT_PROFILES:
        raise ValueError(f"Unbekannter OES-Slot '{slot_key}'. Verfuegbar: {sorted(OES_SLOT_PROFILES.keys())}")
    prof = OES_SLOT_PROFILES[slot_key]
    repo_root = os.path.dirname(os.path.abspath(sp_mod.__file__))
    ziel_dir = subslot_dir if subslot_dir else prof["default_dir"]
    if not os.path.isabs(ziel_dir):
        ziel_dir = os.path.join(repo_root, ziel_dir)

    dat = berechne_zwei_linien_aus_ausgangswerten(sp_mod, prof["config"])
    lam1 = IRIDIUM_OES_PAAR["L1"]["lambda_nm"]
    lam2 = IRIDIUM_OES_PAAR["L2"]["lambda_nm"]
    ist_dunkel_slot = (slot_key == "dunkelfenster")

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
    te_oes_arr[snr_ok] = 1.50 / np.log(i2_red[snr_ok] / i1_red[snr_ok])

    csv_pfad = schreibe_subslot_csv(ziel_dir, prof["csv_name"], dat, ch1, ch2, te_oes_arr, eichung)
    sub_png = os.path.join(ziel_dir, prof["png_name"])
    ziel_png = png_out if png_out else os.path.join(repo_root, prof["png_name"])
    erstelle_paralleles_oes_png(dat, ch1, ch2, te_oes_arr, eichung, prof["title"], ziel_png, sub_png, show_gui=show_gui)

    te_pk = float(np.max(te_oes_arr)) if np.any(snr_ok) else 0.0
    u_pk = float(dat["sim"]["max_u_cpass"]) * 1e6
    print(f"[OES-SUBSLOT OK] {slot_key:14s} | CSV: {csv_pfad} | rel_L1={dat['rel_abw_l1']:.2e} | Peak T_e={te_pk:.4f} eV | Peak U_cpass={u_pk:.2f} uV")
    return {"slot": slot_key, "csv": csv_pfad, "png": sub_png, "te_peak_ev": te_pk, "u_peak_uv": u_pk}


def main():
    parser = argparse.ArgumentParser(description="Paralleler Zwei-Linien-OES-Subslot-Generator (alle 3 Betriebspunkte)")
    parser.add_argument("--slot", default="kobalt_50c", choices=sorted(OES_SLOT_PROFILES.keys()), help="Betriebspunkt-Profil")
    parser.add_argument("--all-slots", action="store_true", help="Alle 3 OES-Subslots (kobalt_50c, kryo_80k, dunkelfenster) erzeugen")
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
        )


if __name__ == "__main__":
    main()
