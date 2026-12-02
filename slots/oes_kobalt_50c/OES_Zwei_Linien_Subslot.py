#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
MODULARER OES-SUBSLOT-GENERATOR (ETAPPE 1-3 IN EINEM SCHLANKEN SKRIPT):
Datei: OES_Zwei_Linien_Subslot.py

Arbeitet rein lesend auf den Ausgangswerten von Spintronic.py + GDOES_LP_PLANCK.py
(ohne bestehende Dateien zu vergroessern) und erzeugt:
  1. Paralleles 3-Panel-PNG: OES_Zwei_Linien_Diagnose.png
  2. Vollstaendige Subslot-CSV: slots/oes_subslot/OES_Zwei_Linien_Subslot.csv
  3. Schicht 2 (.thy, ASCII): slots/oes_subslot/Werte_Uebergabe_OES_Kobalt_50C.thy
  4. Schicht 3 (.thy, ASCII): slots/oes_subslot/Vertex_OES_Slot_Kobalt_50C.thy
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

# Headless-Absicherung fuer Server/CI ohne X11/Tk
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


# Spektrales UV/VIS-Iridium-Linienpaar innerhalb des Hg-Millikan-Fensters (253.5..546.1 nm)
# Delta_E = E_1 - E_2 = 4.20 - 2.70 = 1.50 eV = 3 / 2 eV (synchron zu Chiral_Magneto_CPASS.thy)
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

V_EFF_SPEKTROMETER = 1.0e-13   # Effektives optisches Sammelvolumen * Transmission [m^3]
DT_GATE_S = 0.010              # Synchron zum Zeitschritt dt = 0.01 s aus Spintronic.py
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
    alpha_townsend = gas_daten["A"] * p_torr * math.exp(-(gas_daten["B"] * p_torr) / max(1.0, E_V_cm)) * 100.0
    L_gas = float(regler["gas_distance"])
    lam_val = float(regler["lambda_val"])
    r_coeff = 0.65 if regler["material_typ"] == "Kobalt-Einkristall (hcp)" else 0.75
    standing = 1.0 + r_coeff * abs(math.cos((2.0 * math.pi / lam_val) * L_gas))
    ambient_k = float(regler["ambient_temp"]) + 273.15

    alpha_pl_smooth = 0.0
    n_e_prev = sp_mod.N_E_BODEN

    n_pts = len(t_arr)
    phi_vol_1 = np.zeros(n_pts, dtype=float)
    phi_vol_2 = np.zeros(n_pts, dtype=float)
    k_atom_1 = np.ones(n_pts, dtype=float)
    k_atom_2 = np.ones(n_pts, dtype=float)
    te_wahr_ev = np.zeros(n_pts, dtype=float)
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
        if n_e_prev > sp_mod.N_E_BODEN * 1.05:
            om_p = math.sqrt((n_e_prev * (sp_mod.E_CHARGE ** 2)) / (sp_mod.EPSILON_0 * sp_mod.M_ELEC))
            lam_p = (2.0 * math.pi * sp_mod.C_LIGHT) / max(1e-6, om_p)
            term_p = ((lam_val / lam_p) ** 2) - 1.0
            alpha_pl_raw = (2.0 * math.pi / lam_val) * math.sqrt(max(0.0, term_p))
        else:
            alpha_pl_raw = 0.0
        alpha_pl_smooth = 0.85 * alpha_pl_smooth + 0.15 * alpha_pl_raw
        opt_depth = alpha_townsend * L_gas + alpha_pl_smooth * min(L_gas, 5.0e-3)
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
        te_wahr_ev[idx] = te_ev
        ne_m3_arr[idx] = ne_c

        b_eff = float(b_tot_arr[idx])
        E_ion_eff = max(0.0, float(sh["E_ion_eV"]) - 15.0 * (b_eff / 5.0))
        eff_yield = (
            0.08 * (1.0 - (20.0 / E_ion_eff) ** (2.0 / 3.0)) * ((1.0 - (20.0 / E_ion_eff)) ** 2)
            if E_ion_eff > 20.0 else 0.0
        )
        sputter_flux = float(sh["ion_flux"]) * eff_yield
        n_sputter_ir = (sputter_flux * float(cov_arr[idx])) / max(100.0, float(sh["v_Bohm_m_s"]))
        n_aerosol_ir = 0.05 * p_pa / (sp_mod.KB_BOLTZMANN * ambient_k)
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

    # Konsistenz-Check gegen den direkten Ausgangswert oes_raw aus Spintronic.py
    rel_abw_l1 = float(np.max(np.abs(phi_vol_1 - oes_raw_sp)) / max(1e-30, float(np.max(oes_raw_sp))))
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


def simuliere_und_bereinige_detektorkanaele(t_arr, t_front, phi_s, lambda_nm, eichung, drift_par, seed):
    """Erzeugt Detektor-Counts inkl. quadratischer Drift und loest das Zwei-Fenster-Minimax-LP."""
    rng = np.random.default_rng(seed)
    counts_ideal = eichung.counts_pro_photon(lambda_nm) * phi_s * DT_GATE_S
    elektronen = np.maximum(0.0, counts_ideal * PMT_ELEKTRONEN_PRO_COUNT)
    counts_shot = rng.poisson(elektronen).astype(float) / PMT_ELEKTRONEN_PRO_COUNT

    c0_w, c1_w, c2_w = drift_par
    drift_wahr = c0_w + c1_w * t_arr + c2_w * (t_arr ** 2)
    counts_mess = counts_shot + drift_wahr + rng.normal(0.0, 1.2, size=len(t_arr))

    dunkel_maske = (t_arr < t_front) | (t_arr > t_front + 10.0)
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

    # Nur-Dunkelfenster-LSQ zum direkten Hebelarm-Vergleich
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


def _fmt_isa_frac(f: Fraction, atom: bool = False) -> str:
    if f.denominator == 1:
        if f.numerator < 0:
            return f"(- {abs(f.numerator)})" if atom else f"- {abs(f.numerator)}"
        return f"{f.numerator}"
    if f.numerator < 0:
        s = f"- ({abs(f.numerator)} / {f.denominator})"
        return f"({s})" if atom else s
    s = f"{f.numerator} / {f.denominator}"
    return f"({s})" if atom else s


def loese_exaktes_4pt_farkas_drift_lp(t_fracs, y_fracs, is_dark_list):
    """Loest das 32-Punkt-Zwei-Fenster-LP samt 4-Punkt-Farkas-Dualzeugen exakt in fractions.Fraction."""
    A_float, b_float, exact_rows = [], [], []
    # lp_row_slack a0 a1 a2 rhs c0 c1 c2 eps = a0*c0 + a1*c1 + a2*c2 + eps - rhs >= 0
    for k, (tf, yf, dark) in enumerate(zip(t_fracs, y_fracs, is_dark_list)):
        t2 = tf * tf
        if dark:
            # 1) Ik - P(t) <= eps  <=>  1*c0 + t*c1 + t^2*c2 + eps - Ik >= 0
            exact_rows.append(("dark_hi", k, Fraction(1), tf, t2, yf))
            # 2) -eps <= Ik - P(t) <=> -1*c0 - t*c1 - t^2*c2 + eps - (-Ik) >= 0
            exact_rows.append(("dark_lo", k, Fraction(-1), -tf, -t2, -yf))
        else:
            # Puls-Positivitaet: 0 <= Ik - P(t) + eps <=> -1*c0 - t*c1 - t^2*c2 + eps - (-Ik) >= 0
            exact_rows.append(("puls_pos", k, Fraction(-1), -tf, -t2, -yf))

    for _, _, a0, a1, a2, rhs in exact_rows:
        A_float.append([-float(a0), -float(a1), -float(a2), -1.0])
        b_float.append(-float(rhs))

    res = linprog(
        c=[0.0, 0.0, 0.0, 1.0],
        A_ub=np.asarray(A_float, dtype=float),
        b_ub=np.asarray(b_float, dtype=float),
        bounds=[(None, None), (None, None), (None, None), (0.0, None)],
        method="highs",
    )
    if not res.success:
        raise RuntimeError("Exaktes Vorab-LP fehlgeschlagen!")

    slacks = np.asarray(b_float) - (np.asarray(A_float) @ res.x)
    cand_idx = [int(i) for i in np.argsort(slacks)[:16]]

    def _gauss_frac(M, rhs_v):
        m = len(M)
        aug = [list(M[r]) + [rhs_v[r]] for r in range(m)]
        for col in range(m):
            piv = next((r for r in range(col, m) if aug[r][col] != 0), None)
            if piv is None:
                return None
            aug[col], aug[piv] = aug[piv], aug[col]
            pv = aug[col][col]
            aug[col] = [val / pv for val in aug[col]]
            for r in range(m):
                if r != col and aug[r][col] != 0:
                    fac = aug[r][col]
                    aug[r] = [aug[r][j] - fac * aug[col][j] for j in range(m + 1)]
        return [aug[r][m] for r in range(m)]

    for comb in itertools.combinations(cand_idx, 4):
        M_p = [[exact_rows[i][2], exact_rows[i][3], exact_rows[i][4], Fraction(1)] for i in comb]
        sol_p = _gauss_frac(M_p, [exact_rows[i][5] for i in comb])
        if sol_p is None or sol_p[3] < 0:
            continue
        c0, c1, c2, eps = sol_p
        if not all((r[2] * c0 + r[3] * c1 + r[4] * c2 + eps - r[5]) >= 0 for r in exact_rows):
            continue
        M_d = [
            [exact_rows[i][2] for i in comb],
            [exact_rows[i][3] for i in comb],
            [exact_rows[i][4] for i in comb],
            [Fraction(1) for _ in comb],
        ]
        sol_y = _gauss_frac(M_d, [Fraction(0), Fraction(0), Fraction(0), Fraction(1)])
        if sol_y is None or any(y < 0 for y in sol_y):
            continue
        if sum(sol_y[j] * exact_rows[comb[j]][5] for j in range(4)) == eps:
            wits = [(sol_y[j], exact_rows[comb[j]]) for j in range(4)]
            return (c0, c1, c2, eps), wits, exact_rows
    raise RuntimeError("Keine exakte 4-Punkt-Farkas-Basis gefunden!")


def schreibe_subslot_dateien(subslot_dir, dat, ch1, ch2, te_oes_arr, eichung):
    """Schreibt CSV + Schicht-2-.thy + Schicht-3-.thy vollstaendig nach slots/oes_subslot/."""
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

    # 1. CSV ausschreiben
    csv_pfad = os.path.join(subslot_dir, "OES_Zwei_Linien_Subslot.csv")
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

    # 2. 32 Stuetzstellen (dt = 0.40 s: Index 0, 40, ..., 1240) fuer exaktes rationales LP
    grid_indices = [40 * k for k in range(32) if 40 * k < len(t_arr)]
    t_fracs = [Fraction(2 * k, 5) for k in range(len(grid_indices))]
    y_fracs = [Fraction(int(round(ch1["counts_mess"][idx] * 100)), 100) for idx in grid_indices]
    dark_flags = [bool(ch1["dunkel_maske"][idx]) for idx in grid_indices]

    (c0_f, c1_f, c2_f, eps_f), wits, exact_rows = loese_exaktes_4pt_farkas_lp_wrapper(t_fracs, y_fracs, dark_flags)

    # 3. Rationale OES-Intensitaetsschranken im Pulsscheitel (tau = 5.0 s)
    idx_pk = int(round((t_front + 5.0) / 0.01))
    scale_ref = float(I1_red_arr[idx_pk]) / 2.40  # Normiert I1_lp nahe 2.4 fuer kompakte Brueche
    i1_val = float(I1_red_arr[idx_pk]) / max(1e-30, scale_ref)
    i2_val = float(I2_red_arr[idx_pk]) / max(1e-30, scale_ref)

    I1_lp_f = Fraction(int(round(i1_val * 1000)), 1000)
    I2_lp_f = Fraction(int(round(i2_val * 1000)), 1000)
    I1_min_f = Fraction(int(math.floor(i1_val * 0.92 * 1000)), 1000)
    I2_max_f = Fraction(int(math.ceil(i2_val * 1.08 * 1000)), 1000)

    R_rat = I2_max_f / I1_min_f
    Te_lb_rat = Fraction(3, 2) / (R_rat - 1)
    assert 0 < I1_min_f <= I1_lp_f < I2_lp_f <= I2_max_f
    assert R_rat > 1 and Fraction(350, 1) < Fraction(11604, 1) * Te_lb_rat

    # --- Schicht 2: Werte_Uebergabe_OES_Kobalt_50C.thy (100 % ASCII) ---
    primal_lines = []
    for r_idx, (_, _, a0, a1, a2, rhs) in enumerate(exact_rows):
        kw = "shows" if r_idx == 0 else "    and"
        primal_lines.append(
            f'  {kw} "0 \\<le> lp_row_slack {_fmt_isa_frac(a0, True)} {_fmt_isa_frac(a1, True)} '
            f'{_fmt_isa_frac(a2, True)} {_fmt_isa_frac(rhs, True)} c0_oes c1_oes c2_oes eps_oes"'
        )

    assm_farkas, y_args, dual_terms, interp_w_lines = [], [], [], []
    for j, (yw, (_, _, a0, a1, a2, rhs)) in enumerate(wits):
        kw = "assumes" if j == 0 else "    and"
        assm_farkas.append(
            f'  {kw} hf{j}: "0 \\<le> lp_row_slack {_fmt_isa_frac(a0, True)} {_fmt_isa_frac(a1, True)} '
            f'{_fmt_isa_frac(a2, True)} {_fmt_isa_frac(rhs, True)} c0 c1 c2 eps"'
        )
        y_args.append(f'"{_fmt_isa_frac(yw, False)}"')
        dual_terms.append(f"{_fmt_isa_frac(yw, True)} * {_fmt_isa_frac(rhs, True)}")
        interp_w_lines.append(
            f'    and a0_{j} = "{_fmt_isa_frac(a0, False)}" and a1_{j} = "{_fmt_isa_frac(a1, False)}" '
            f'and a2_{j} = "{_fmt_isa_frac(a2, False)}" and rhs{j} = "{_fmt_isa_frac(rhs, False)}"'
        )

    dual_sum = "\n     + ".join(dual_terms)
    r_str = _fmt_isa_frac(R_rat, False)
    te_lb_str = _fmt_isa_frac(Te_lb_rat, False)

    thy_ueb = f"""theory Werte_Uebergabe_OES_Kobalt_50C
  imports Chiral_Magneto_Suite.Spintronic_Sammeltheorie
begin

(* =========================================================================
   SCHICHT 2 (OES-SUBSLOT): LIVE-ZWEI-LINIEN-OES & 4-PUNKT-FARKAS-DRIFTZERTIFIKAT
   Automatisch erzeugt durch OES_Zwei_Linien_Subslot.py (reines ASCII)
   ========================================================================= *)

definition c0_oes :: real where "c0_oes = {_fmt_isa_frac(c0_f, False)}"
definition c1_oes :: real where "c1_oes = {_fmt_isa_frac(c1_f, False)}"
definition c2_oes :: real where "c2_oes = {_fmt_isa_frac(c2_f, False)}"
definition eps_oes :: real where "eps_oes = {_fmt_isa_frac(eps_f, False)}"

definition delta_E_oes :: real where "delta_E_oes = 3 / 2"
definition I1_lp_oes :: real where "I1_lp_oes = {_fmt_isa_frac(I1_lp_f, False)}"
definition I2_lp_oes :: real where "I2_lp_oes = {_fmt_isa_frac(I2_lp_f, False)}"
definition I1_min_oes :: real where "I1_min_oes = {_fmt_isa_frac(I1_min_f, False)}"
definition I2_max_oes :: real where "I2_max_oes = {_fmt_isa_frac(I2_max_f, False)}"

definition millikan_h_cal_mJs :: real where
  "millikan_h_cal_mJs = {int(round(eichung.h_cal_js * 1e40))} / 10000000"

lemma oes_subslot_primal_feasible:
{chr(10).join(primal_lines)}
  unfolding lp_row_slack_def c0_oes_def c1_oes_def c2_oes_def eps_oes_def
  by simp_all

lemma oes_subslot_farkas_minimax_optimal:
  fixes c0 c1 c2 eps :: real
{chr(10).join(assm_farkas)}
  shows "eps_oes \\<le> eps"
proof -
  have h_dual:
    "{dual_sum} \\<le> eps"
    by (rule farkas_4pt_weak_duality[
          of {' '.join(y_args)},
          OF _ _ _ _ _ _ _ _ hf0 hf1 hf2 hf3],
        simp_all)
  have h_eq:
    "{dual_sum} = eps_oes"
    unfolding eps_oes_def by simp
  show ?thesis
    using h_dual unfolding h_eq .
qed

lemma oes_subslot_sheath_hot:
  "(350 :: real) < 11604 * (delta_E_oes / ln (I2_max_oes / I1_min_oes))"
proof -
  have h_eq_r: "I2_max_oes / I1_min_oes = ({r_str})"
    unfolding I2_max_oes_def I1_min_oes_def by simp
  have h_pos: "(0 :: real) < {r_str}" by simp
  have h_gt1: "(1 :: real) < {r_str}" by simp
  have h_ln_pos: "0 < ln ({r_str} :: real)"
    using h_pos h_gt1 by simp
  have h_ln_ub: "ln ({r_str} :: real) \\<le> ({r_str}) - 1"
    by (rule ln_le_minus_one[OF h_pos])
  have h_te_lb: "({te_lb_str} :: real) \\<le> (3 / 2) / ln ({r_str} :: real)"
    using h_ln_pos h_ln_ub by (simp add: field_simps, (linarith+)?)
  have h_scale: "(11604 :: real) * ({te_lb_str}) \\<le> 11604 * ((3 / 2) / ln ({r_str} :: real))"
    by (rule mult_left_mono[OF h_te_lb], simp)
  have h_350: "(350 :: real) < 11604 * ({te_lb_str})" by simp
  have h_main: "(350 :: real) < 11604 * ((3 / 2) / ln ({r_str} :: real))"
    by (rule less_le_trans[OF h_350 h_scale])
  show ?thesis
    using h_main unfolding delta_E_oes_def h_eq_r by simp
qed

end
"""

    # --- Schicht 3: Vertex_OES_Slot_Kobalt_50C.thy (annahmenfrei, 100 % ASCII) ---
    y_where = " and ".join(f'y{j} = "{_fmt_isa_frac(wits[j][0], False)}"' for j in range(4))
    thy_vtx = f"""theory Vertex_OES_Slot_Kobalt_50C
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Werte_Uebergabe_OES_Kobalt_50C
begin

(* =========================================================================
   SCHICHT 3 (OES-SUBSLOT): ANNAHMENFREIER VERTEX-OES-CPASS-STECKPLATZ
   ========================================================================= *)

definition TOOL_ID :: string where
  "TOOL_ID = ''vertex_oes_zwei_linien_kobalt_50c''"

definition INPUT_VARS :: lp_kalib_register where
  "INPUT_VARS = \\<lparr>
     reg_c0  = c0_oes,
     reg_c1  = c1_oes,
     reg_c2  = c2_oes,
     reg_eps = eps_oes \\<rparr>"

interpretation oes_kobalt_50c_exp: chiral_magneto_cpass_experiment
  where {y_where}
{chr(10).join(interp_w_lines)}
    and c0 = "c0_oes" and c1 = "c1_oes" and c2 = "c2_oes" and eps = "eps_oes"
    and delta_E = "delta_E_oes" and I1_lp = "I1_lp_oes" and I2_lp = "I2_lp_oes"
    and I1_min = "I1_min_oes" and I2_max = "I2_max_oes"
    and T_amb = "6463 / 20" and T_center = "350" and T_melt = "35363 / 20"
    and h_sheath = "120" and k_eV_K = "11604" and k_solid = "80" and diff_fac = "1 / 2"
    and d1 = "1 / 10" and ell_k0 = "50 / 1000000000" and lambda_sd = "38 / 1000000000"
    and Z_ir = "22560 * 4650" and Z_sub = "8900 * 4720" and cov = "1 / 2"
    and t_hop = "23023 / 25" and ed_shift = "- 135" and zeeman = "7 / 80"
    and W_base = "5" and theta = "pi / 4" and p_gas = "2"
    and re_part = "0" and re_lt = "0" and re_gt = "0"
    and kB = "86173 / 1000000" and omega = "36" and E = "20" and mu = "15"
  by (unfold_locales,
      simp_all add: lp_row_slack_def
                    c0_oes_def c1_oes_def c2_oes_def eps_oes_def
                    delta_E_oes_def I1_lp_oes_def I2_lp_oes_def
                    I1_min_oes_def I2_max_oes_def
                    oes_subslot_sheath_hot[simplified]
                    tilt_45deg_bounds)

definition OUTPUT_E_CPASS :: real where
  "OUTPUT_E_CPASS = cpass_port_E_field
     oes_kobalt_50c_exp.J_s_forward
     ((2034 / 10000000000000) ^ 2)
     (1519267 * 1000000)
     (1 / 2) (1 / 50) (3 / 25)
     16000000
     ((1 / 100000000) / (2 * (38 / 1000000000)))
     0"

definition OUTPUT_U_CPASS :: real where
  "OUTPUT_U_CPASS = cpass_port_U_rim OUTPUT_E_CPASS (3 / 10) 0"

theorem execute_task:
  shows "reg_eps INPUT_VARS = oes_kobalt_50c_exp.eps_star"
    and "delta_E_oes / ln (I2_max_oes / I1_min_oes) \\<le> oes_kobalt_50c_exp.Te_lp"
    and "oes_kobalt_50c_exp.T_back_ax < oes_kobalt_50c_exp.T_R_eff"
    and "oes_kobalt_50c_exp.T_R_eff < 35363 / 20"
    and "oes_kobalt_50c_exp.J_ph_forward = oes_kobalt_50c_exp.J_s_forward"
    and "0 < oes_kobalt_50c_exp.J_s_forward"
    and "0 < OUTPUT_E_CPASS"
    and "0 < OUTPUT_U_CPASS"
proof -
  show "reg_eps INPUT_VARS = oes_kobalt_50c_exp.eps_star"
    unfolding INPUT_VARS_def eps_oes_def oes_kobalt_50c_exp.eps_star_def by simp
  show "delta_E_oes / ln (I2_max_oes / I1_min_oes) \\<le> oes_kobalt_50c_exp.Te_lp"
    by (rule oes_kobalt_50c_exp.certified_oes_Te_bound)
  show "oes_kobalt_50c_exp.T_back_ax < oes_kobalt_50c_exp.T_R_eff"
    by (rule oes_kobalt_50c_exp.certified_kapitza_gradient)
  show "oes_kobalt_50c_exp.T_R_eff < 35363 / 20"
    by (rule oes_kobalt_50c_exp.certified_lattice_melt_safety)
  show "oes_kobalt_50c_exp.J_ph_forward = oes_kobalt_50c_exp.J_s_forward"
    by (rule oes_kobalt_50c_exp.certified_spin_phonon_conservation)
  show hJs_pos: "0 < oes_kobalt_50c_exp.J_s_forward"
    by (rule oes_kobalt_50c_exp.certified_positive_cpass_current)

  have hA: "(0 :: real) < (2034 / 10000000000000) ^ 2" by simp
  have hsc: "(0 :: real) < 1519267 * 1000000" by simp
  have hc0: "(0 :: real) \\<le> 1 / 2" by simp
  have hc1: "(1 / 2 :: real) \\<le> 1" by simp
  have hts: "(0 :: real) < 1 / 50" by simp
  have htl: "(1 / 50 :: real) \\<le> 3 / 25" by simp
  have hxs: "(0 :: real) \\<le> (1 / 100000000) / (2 * (38 / 1000000000))" by simp
  have hdm: "(0 :: real) < 3 / 10" by simp
  have hb1: "(- 1 :: real) < 0" by simp
  have hb2: "(0 :: real) < 1" by simp

  show "0 < OUTPUT_E_CPASS"
    unfolding OUTPUT_E_CPASS_def
    by (rule cpass_port_U_rim_positive(1)[OF hJs_pos hA hsc hc0 hc1 hts htl hxs hdm hb1 hb2])
  show "0 < OUTPUT_U_CPASS"
    unfolding OUTPUT_U_CPASS_def OUTPUT_E_CPASS_def
    by (rule cpass_port_U_rim_positive(2)[OF hJs_pos hA hsc hc0 hc1 hts htl hxs hdm hb1 hb2])
qed

end
"""

    assert all(ord(c) < 128 for c in thy_ueb) and all(ord(c) < 128 for c in thy_vtx)
    pfad_ueb = os.path.join(subslot_dir, "Werte_Uebergabe_OES_Kobalt_50C.thy")
    pfad_vtx = os.path.join(subslot_dir, "Vertex_OES_Slot_Kobalt_50C.thy")
    if not os.path.exists(pfad_ueb):
        with open(pfad_ueb, "w", encoding="utf-8") as fh:
            fh.write(thy_ueb)
    if not os.path.exists(pfad_vtx):
        with open(pfad_vtx, "w", encoding="utf-8") as fh:
            fh.write(thy_vtx)

    return {
        "csv": csv_pfad,
        "thy_ueb": pfad_ueb,
        "thy_vtx": pfad_vtx,
        "eps_oes": eps_f,
        "I1_lp": I1_lp_f,
        "I2_lp": I2_lp_f,
        "Te_lb_eV": float(Te_lb_rat),
    }


def loese_exaktes_4pt_farkas_lp_wrapper(t_fracs, y_fracs, dark_flags):
    return loese_exaktes_4pt_farkas_drift_lp(t_fracs, y_fracs, dark_flags)


def erstelle_paralleles_oes_png(dat, ch1, ch2, te_oes_arr, eichung, out_png, subslot_png, show_gui=False):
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

    ax1.set_title("Parallele Zwei-Linien-OES-Diagnose (Millikan-geeicht) — Kobalt/Iridium-Bilayer", color="#00F5D4", fontsize=11.5, fontweight="bold")
    ax1.plot(t_arr, p1_pw, color="#4CC9F0", lw=1.6, label=f"Ir I 322.08 nm (E1 = 4.20 eV, kappa = {eichung.counts_pro_photon(lam1):.3f})")
    ax1.plot(
        t_arr, p2_pw, color="#F72585", lw=1.6,
        label=f"Ir I 459.25 nm (E2 = 2.70 eV, kappa = {eichung.counts_pro_photon(lam2):.3f})"
    )
    ax1.set_ylabel("P_opt [pW]", color="#90E0EF")
    ax1.legend(facecolor="#0B132B", edgecolor="#4CC9F0", labelcolor="#E0E1DD", fontsize=8.2, loc="upper right")

    ax2.set_title("Zwei-Fenster-Minimax-LP Driftkorrektur (Ir I 322.08 nm) vs. Nur-Dunkelfenster-LSQ", color="#90E0EF", fontsize=10.2)
    ax2.plot(t_arr, ch1["counts_mess"], color="#E0AAFF", alpha=0.45, lw=1.0, label="Roh-Counts (inkl. Drift)")
    ax2.plot(t_arr, ch1["drift_lp"], color="#00F5D4", lw=1.8, label=f"Zwei-Fenster-LP (eps = {ch1['eps_lp']:.2f})")
    ax2.plot(t_arr, ch1["drift_lsq"], color="#FFD166", ls=":", lw=1.5, label="Nur-Dunkelfenster-LSQ")
    ax2.set_ylabel("ADC-Counts", color="#90E0EF")
    ax2.legend(facecolor="#0B132B", edgecolor="#4CC9F0", labelcolor="#E0E1DD", fontsize=8.2, loc="upper right")

    ax3.set_title("Live-Boltzmann-Rekonstruktion der Elektronentemperatur T_e(t)", color="#90E0EF", fontsize=10.2)
    ax3.plot(t_arr, dat["te_wahr_ev"], color="#FFFFFF", lw=1.5, label="Sheath-Referenz T_e (Spintronic.py)")
    ax3.plot(t_arr, te_oes_arr, color="#70E000", ls="--", lw=1.5, label="Zwei-Linien-OES T_e (LP- & Millikan-geeicht)")
    ax3.set_xlabel("Zeit t [s] (Vorlauf | 10-s-Puls | Nachlauf)", color="#90E0EF")
    ax3.set_ylabel("T_e [eV]", color="#90E0EF")
    ax3.legend(facecolor="#0B132B", edgecolor="#4CC9F0", labelcolor="#E0E1DD", fontsize=8.2, loc="upper right")

    plt.tight_layout()
    fig.savefig(out_png, dpi=150)
    if subslot_png and os.path.abspath(subslot_png) != os.path.abspath(out_png):
        fig.savefig(subslot_png, dpi=150)
    if show_gui:
        plt.show()
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description="Paralleler Zwei-Linien-OES-Subslot-Generator")
    parser.add_argument("--subslot-dir", default="slots/oes_kobalt_50c", help="Zielordner fuer CSV + .thy-Paar")
    parser.add_argument("--png-out", default="OES_Zwei_Linien_Diagnose.png", help="Pfad fuer das Diagnose-PNG")
    parser.add_argument("--show", action="store_true", help="Plot interaktiv anzeigen")
    args = parser.parse_args()

    _, sp_mod, eichung = _lade_projektmodule()
    if not os.path.isabs(args.subslot_dir):
        args.subslot_dir = os.path.join(os.path.dirname(os.path.abspath(sp_mod.__file__)), args.subslot_dir)
    basis_kobalt = {
        "d1_val": 0.1, "diam_val": 0.3, "gas_pressure_pa": 2.0, "gas_distance": 0.1,
        "E0_val": 50.0, "lambda_val": 0.1, "theta_deg": 45.0, "oam_ell": 1,
        "ambient_temp": 50.0, "sam_sigma": 1.0, "d_film_nm": 10.0, "d_ci_nm": 500.0,
        "material_typ": "Kobalt-Einkristall (hcp)", "gas_typ": "Iridium-Staub",
        "highz_active": False, "eemd_active": False,
    }

    dat = berechne_zwei_linien_aus_ausgangswerten(sp_mod, basis_kobalt)
    lam1 = IRIDIUM_OES_PAAR["L1"]["lambda_nm"]
    lam2 = IRIDIUM_OES_PAAR["L2"]["lambda_nm"]

    ch1 = simuliere_und_bereinige_detektorkanaele(
        dat["t_arr"], dat["t_front"], dat["phi_1_s"], lam1, eichung, (115.0, 8.2, -0.35), seed=322
    )
    ch2 = simuliere_und_bereinige_detektorkanaele(
        dat["t_arr"], dat["t_front"], dat["phi_2_s"], lam2, eichung, (135.0, 9.1, -0.42), seed=459
    )

    phi1_lp = eichung.photonenrate_aus_counts(ch1["counts_clean"], lam1, DT_GATE_S)
    phi2_lp = eichung.photonenrate_aus_counts(ch2["counts_clean"], lam2, DT_GATE_S)
    i1_red = phi1_lp / np.maximum(1e-30, dat["k_atom_1"])
    i2_red = phi2_lp / np.maximum(1e-30, dat["k_atom_2"])

    te_oes_arr = np.zeros_like(dat["t_arr"])
    puls_m = (dat["env_arr"] > 0.05) & (i1_red > 0.0) & (i2_red > i1_red * 1.05)
    te_oes_arr[puls_m] = 1.50 / np.log(i2_red[puls_m] / i1_red[puls_m])

    info = schreibe_subslot_dateien(args.subslot_dir, dat, ch1, ch2, te_oes_arr, eichung)
    sub_png = os.path.join(args.subslot_dir, "OES_Zwei_Linien_Diagnose.png")
    erstelle_paralleles_oes_png(dat, ch1, ch2, te_oes_arr, eichung, args.png_out, sub_png, show_gui=args.show)

    print(f"[OES-SUBSLOT OK] CSV: {info['csv']} | PNG: {args.png_out} | T_e,min = {info['Te_lb_eV']:.4f} eV")


if __name__ == "__main__":
    main()
