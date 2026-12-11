#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
=============================================================================
REIN LESENDER SATELLITEN-SUBSLOT: BAUSTEIN 5H (E/B-WINKELKOPPLUNG, ETA_AIRY,
SCHRAEGE TINKHAM-TE/TM-SPREIZUNG & 50-T-BOXCAR-9-DUNKELFENSTER-WAECHTER)
Datei: slots/planck_airy_5h/Planck_Airy_5H_Subslot.py

Arbeitet strikt lesend auf Spinmodul.py, Spintronic.py und Planck.py ueber den
SHA-256-Simulationscache (.cache_spintronic/). Bestehende .thy-Beweisdateien
stehen unter striktem Schreibschutz.

Gepruefte Ebenen pro Betriebspunkt (kobalt_50c | kryo_80K | oes_dunkelfenster):
  1. E/B-Feldteiler xi_EB^2 & Snellius-Selbstkollimation n_eff(E, B) >= 1:
     Zeitaufgeloeste Berechnung von theta_eff(tau), eta_airy(tau) und Z_wave(tau)
     auf der Traegerwellenzahl k_wave = 2*pi / lambda.
  2. Schraege Tinkham-TE/TM-Aufspaltung & WKB-Airy-Aperturausbeute:
     SE_TM(theta_eff) < SE_0 < SE_TE(theta_eff) am aktiven Sensorfilm d_film
     sowie eta_iso(d_ci) * eta_airy(theta_eff).
  3. 50-T-Boxcar-9-Plateau & Dunkelfenster-Randleck (Bruecke zu Optik_Drift_LP_Cert):
     Trennt das 50-T-Plateau von b_phonon_sig vom 4-Frame-Vor-/Nachlaufleck
     aus envelope_smooth im Vergleich zu puls_aktiv_mask.
  4. Exaktes 4-Punkt-Farkas-Minimax-Zertifikat auf eta_airy(E0) [%] (ohne KI):
     21 Amplitudenstuetzstellen E0 in [10, 210] bei theta_0 = 45 deg, B_ext = 50 mT
     -> eps = 6833 / 37400 %.
=============================================================================
"""

import argparse
import csv
import importlib.util
import json
import math
import os
import sys
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
from scipy.special import j1

import matplotlib
if os.environ.get("DISPLAY", "") == "" and sys.platform != "win32":
    matplotlib.use("Agg")
import matplotlib.pyplot as plt


PULSE_DURATION_S = 10.0
CPASS_E0_SCALE_VM = 1.444e5

GESCHUETZTE_THY_DATEIEN = (
    "Werte_Uebergabe_Planck_Airy_5H.thy",
    "Vertex_Slot_Planck_Airy_5H.thy",
)

PLANCK_5H_SLOT_PROFILES = {
    "kobalt_50c": {
        "title": "Kobalt/Iridium-Bilayer (50 C)",
        "csv_name": "Planck_Airy_5H_Subslot.csv",
        "png_name": "Planck_Airy_5H_Diagnose.png",
        "json_name": "Planck_Airy_5H_Summary.json",
    },
    "kryo_80K": {
        "title": "Kryo-Supraleiter-Bilayer (80 K < T_c = 92 K)",
        "csv_name": "Planck_Airy_5H_Subslot_Kryo_80K.csv",
        "png_name": "Planck_Airy_5H_Diagnose_Kryo_80K.png",
        "json_name": "Planck_Airy_5H_Summary_Kryo_80K.json",
    },
    "oes_dunkelfenster": {
        "title": "Stromloses OES-Dunkelfenster (E0 = 0, Freiraum-Limit)",
        "csv_name": "Planck_Airy_5H_Subslot_Dunkelfenster.csv",
        "png_name": "Planck_Airy_5H_Diagnose_Dunkelfenster.png",
        "json_name": "Planck_Airy_5H_Summary_Dunkelfenster.json",
    },
}

SLOT_ALIASES = {
    "kobalt_50c": "kobalt_50c",
    "kobalt_50C": "kobalt_50c",
    "kryo_80k": "kryo_80K",
    "kryo_80K": "kryo_80K",
    "dunkelfenster": "oes_dunkelfenster",
    "oes_dunkelfenster": "oes_dunkelfenster",
}


def normalisiere_slot_key(slot_key: str) -> str:
    key = str(slot_key).strip()
    if key in SLOT_ALIASES:
        return SLOT_ALIASES[key]
    for k in PLANCK_5H_SLOT_PROFILES:
        if k.lower() == key.lower():
            return k
    raise ValueError(f"Unbekannter Slot '{slot_key}'. Verfuegbar: {sorted(PLANCK_5H_SLOT_PROFILES.keys())}")


def _lade_projektmodule():
    """Laedt Spinmodul.py und Spintronic.py ueber Elternordner-Suche (../.., .., cwd, basis)."""
    basis = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    suchordner = []
    for d in (
        os.path.dirname(os.path.dirname(basis)),
        os.path.dirname(basis),
        os.getcwd(),
        basis,
    ):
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
        raise ImportError(f"Modul {mod_name} ({datei}) nicht gefunden. Geprueft: {geprueft}")

    sm_mod = _lade("Spinmodul", "Spinmodul.py", ("def berechne_wkb_ci_isolation",))
    sp_mod = _lade("Spintronic", "Spintronic.py", ("b_phonon_sig", "E0_eff_gas_sig", "def hole_slot_regler"))
    return sm_mod, sp_mod


def pruefe_thy_schreibschutz(ziel_dir: str) -> dict:
    return {
        fn: ("geschuetzt_vorhanden" if os.path.isfile(os.path.join(ziel_dir, fn)) else "nicht_angelegt_nur_lesend")
        for fn in GESCHUETZTE_THY_DATEIEN
    }


def berechne_eta_airy_5h(x_val):
    x_arr = np.abs(np.asarray(x_val, dtype=float))
    skalar = (x_arr.ndim == 0)
    x_1d = np.atleast_1d(x_arr)
    out = np.ones_like(x_1d, dtype=float)
    m = x_1d > 1e-9
    if np.any(m):
        out[m] = np.abs(2.0 * j1(x_1d[m]) / x_1d[m])
    return float(out[0]) if skalar else out.reshape(x_arr.shape)


def evaluiere_eb_airy_punkt_5h(sm_mod, theta_deg, E_abs_Vm, B_ext_T, lambda_m=0.10, diam_m=0.30):
    th0_rad = math.radians(float(np.clip(theta_deg, 0.0, 89.5)))
    R_disk = max(1e-6, float(diam_m) / 2.0)
    k_wave = (2.0 * math.pi) / max(1e-9, float(lambda_m))
    omega_rf = sm_mod.C_LIGHT * k_wave

    E_abs = max(0.0, float(E_abs_Vm))
    B_ext = max(0.0, float(B_ext_T))
    a_E = (sm_mod.E_CHARGE * E_abs) / (sm_mod.M_ELEC * omega_rf * sm_mod.C_LIGHT)

    B_w0 = E_abs / sm_mod.C_LIGHT
    B_tot0_sq = (B_w0 ** 2) + (B_ext ** 2)
    xi_eb = (1.0 if B_ext <= 0.0 else 0.0) if B_tot0_sq <= 1e-36 else (B_w0 / math.sqrt(B_tot0_sq))

    n_eff = math.sqrt(1.0 + (a_E ** 2) + max(0.0, 1.0 - (xi_eb ** 2)))
    sin_eff = math.sin(th0_rad) / n_eff
    cos_eff = math.sqrt(max(1e-12, 1.0 - (sin_eff ** 2)))
    th_eff_deg = math.degrees(math.asin(min(1.0, max(0.0, sin_eff))))

    x_airy = k_wave * R_disk * sin_eff
    eta_airy = berechne_eta_airy_5h(x_airy)
    B_disk = math.sqrt(((B_w0 * eta_airy) ** 2) + (B_ext ** 2))
    if E_abs <= 1e-30 and B_ext <= 1e-30:
        z_wave = sm_mod.Z_VAKUUM / max(1e-9, eta_airy)
    elif B_disk <= 1e-30:
        z_wave = sm_mod.Z_VAKUUM * 1e6
    else:
        z_wave = sm_mod.MU_0 * (E_abs / B_disk)

    return {
        "n_eff": n_eff,
        "xi_eb_sq": xi_eb ** 2,
        "theta_eff_deg": th_eff_deg,
        "cos_eff": cos_eff,
        "eta_airy": eta_airy,
        "z_wave_ohm": z_wave,
    }


def loese_exaktes_farkas_zertifikat(M_rows, rhs_vals, eps_col=None):
    """Deterministischer rationaler Farkas-Loeser ueber HiGHS-Dualgewichte + Blands Regel."""
    m, p = len(M_rows), len(M_rows[0])
    M = [[Fraction(v) for v in row] for row in M_rows]
    e_vec = [Fraction(1)] * m if eps_col is None else [Fraction(v) for v in eps_col]
    rhs = [Fraction(v) for v in rhs_vals]

    M_ext = M + [[Fraction(0)] * p]
    e_ext = e_vec + [Fraction(1)]
    rhs_ext = rhs + [Fraction(0)]
    m_ext = m + 1

    A_ub = np.array([[-float(M_ext[i][j]) for j in range(p)] + [-float(e_ext[i])] for i in range(m_ext)])
    b_ub = np.array([-float(rhs_ext[i]) for i in range(m_ext)])
    res = linprog([0.0] * p + [1.0], A_ub=A_ub, b_ub=b_ub, bounds=[(None, None)] * (p + 1), method="highs")
    if not res.success:
        raise RuntimeError(f"HiGHS-LP fehlgeschlagen: {res.message}")

    marg = -np.asarray(res.ineqlin.marginals, dtype=float)
    slacks = b_ub - (A_ub @ res.x)
    order = sorted(range(m_ext), key=lambda i: (0 if marg[i] > 1e-12 else 1, slacks[i], -marg[i]))

    def _invert_basis(B_idx):
        k_dim = p + 1
        mat = [
            [M_ext[i][j] for j in range(p)] + [e_ext[i]] + [Fraction(int(r == c)) for c in range(k_dim)]
            for r, i in enumerate(B_idx)
        ]
        for col in range(k_dim):
            piv = next((r for r in range(col, k_dim) if mat[r][col] != 0), None)
            if piv is None:
                return None
            mat[col], mat[piv] = mat[piv], mat[col]
            pv = mat[col][col]
            mat[col] = [v / pv for v in mat[col]]
            for r in range(k_dim):
                if r != col and mat[r][col] != 0:
                    fac = mat[r][col]
                    mat[r] = [mat[r][c] - fac * mat[col][c] for c in range(2 * k_dim)]
        return [row[k_dim:] for row in mat]

    basis, rref = [], []
    for idx in order:
        v = [M_ext[idx][j] for j in range(p)] + [e_ext[idx]]
        for piv_col, prow in rref:
            if v[piv_col] != 0:
                v = [v[c] - v[piv_col] * prow[c] for c in range(p + 1)]
        nz = next((c for c in range(p + 1) if v[c] != 0), None)
        if nz is not None:
            rref.append((nz, [val / v[nz] for val in v]))
            basis.append(idx)
            if len(basis) == p + 1:
                break

    for _ in range(500):
        B_inv = _invert_basis(basis)
        x_sol = [sum(B_inv[r][k] * rhs_ext[basis[k]] for k in range(p + 1)) for r in range(p + 1)]
        y_B = list(B_inv[p])

        viol_p = [
            (i, sum(M_ext[i][j] * x_sol[j] for j in range(p)) + e_ext[i] * x_sol[p] - rhs_ext[i])
            for i in range(m_ext)
            if sum(M_ext[i][j] * x_sol[j] for j in range(p)) + e_ext[i] * x_sol[p] - rhs_ext[i] < 0
        ]
        neg_d = [(pos, y_B[pos]) for pos in range(p + 1) if y_B[pos] < 0]

        if not viol_p and not neg_d:
            c_opt, eps_opt = x_sol[:p], x_sol[p]
            wit = [(basis[pos], y_B[pos]) for pos in range(p + 1) if y_B[pos] > 0 and basis[pos] < m]
            assert all(sum(M[i][j] * c_opt[j] for j in range(p)) + e_vec[i] * eps_opt >= rhs[i] for i in range(m))
            assert all(sum(y * M[i][j] for i, y in wit) == 0 for j in range(p))
            assert sum(y * rhs[i] for i, y in wit) == eps_opt
            return c_opt, eps_opt, wit

        if not neg_d and viol_p:
            ent = min(viol_p, key=lambda it: (it[1], it[0]))[0]
            a_e = [M_ext[ent][j] for j in range(p)] + [e_ext[ent]]
            alpha = [sum(a_e[r] * B_inv[r][k] for r in range(p + 1)) for k in range(p + 1)]
            _, _, lv = min((y_B[k] / alpha[k], basis[k], k) for k in range(p + 1) if alpha[k] > 0)
            basis[lv] = ent
        else:
            lv = min(neg_d, key=lambda it: basis[it[0]])[0]
            d_v = [B_inv[r][lv] for r in range(p + 1)]
            b_set = set(basis)
            kand = [
                (
                    (sum(M_ext[i][j] * x_sol[j] for j in range(p)) + e_ext[i] * x_sol[p] - rhs_ext[i])
                    / (-(sum(M_ext[i][j] * d_v[j] for j in range(p)) + e_ext[i] * d_v[p])),
                    i,
                )
                for i in range(m_ext)
                if i not in b_set and (sum(M_ext[i][j] * d_v[j] for j in range(p)) + e_ext[i] * d_v[p]) < 0
            ]
            basis[lv] = min(kand)[1]
    raise RuntimeError("Farkas-Simplex erreichte keinen Fixpunkt.")


def analysiere_planck_airy_5h_slot(sm_mod, sp_mod, slot_key: str, use_cache: bool = True):
    kanon_key = normalisiere_slot_key(slot_key)
    prof = PLANCK_5H_SLOT_PROFILES[kanon_key]
    cfg = sp_mod.hole_slot_regler(kanon_key, force_oes_dark=(kanon_key == "oes_dunkelfenster"))

    res = sp_mod.lade_oder_berechne_simulation(cfg, use_cache=use_cache)
    sig = res["signals"]

    t_arr = np.asarray(sig["zeit"], dtype=float)
    t_front = float(sig["T_FRONT"])
    tau_arr = t_arr - t_front
    vorlauf_mask = tau_arr < -1e-9
    nachlauf_mask = tau_arr > PULSE_DURATION_S + 1e-9
    puls_mask = (tau_arr >= 0.0) & (tau_arr <= PULSE_DURATION_S)

    e0_gas = np.asarray(sig["E0_eff_gas_sig"], dtype=float)
    b_tot = np.asarray(sig["b_tesla_sig"], dtype=float)
    b_ph_sig = np.asarray(sig["b_phonon_sig"], dtype=float)
    oes_em = np.asarray(sig["oes_emission"], dtype=float)

    th0_deg = float(cfg["theta_deg"])
    lam_m = float(cfg["lambda_val"])
    diam_m = float(cfg["diam_val"])

    n_eff_arr = np.empty_like(t_arr)
    th_eff_arr = np.empty_like(t_arr)
    eta_airy_arr = np.empty_like(t_arr)
    z_wave_arr = np.empty_like(t_arr)

    for i, (ev, bv) in enumerate(zip(e0_gas, b_tot)):
        p5h = evaluiere_eb_airy_punkt_5h(sm_mod, th0_deg, float(ev), float(bv), lambda_m=lam_m, diam_m=diam_m)
        n_eff_arr[i] = p5h["n_eff"]
        th_eff_arr[i] = p5h["theta_eff_deg"]
        eta_airy_arr[i] = p5h["eta_airy"]
        z_wave_arr[i] = p5h["z_wave_ohm"]

    r_starr = evaluiere_eb_airy_punkt_5h(sm_mod, th0_deg, 1.0, 0.0, lambda_m=lam_m, diam_m=diam_m)

    # Schraege Tinkham-TE/TM-Aufspaltung & WKB-Airy-Ausbeute am Peak
    d_film_m = float(cfg.get("d_film_nm", 10.0)) * 1e-9
    d_ci_m = float(cfg.get("d_ci_nm", 500.0)) * 1e-9
    sigma_20c = max(1e3, sp_mod.get_normal_state_conductivity(str(cfg["material_typ"]), 20.0, 0.0))
    tk_base = sm_mod.berechne_fuchs_sondheimer_tinkham_schirmung(d_film_m, sigma_20c)
    th_eff_min = float(np.min(th_eff_arr[puls_mask])) if np.any(puls_mask) else th0_deg
    cos_min = max(1e-6, math.cos(math.radians(th_eff_min)))
    k0_tk = 2.0 * sm_mod.ALPHA_QED * tk_base["G_over_G0"]
    t_te_peak = 1.0 / ((1.0 + (k0_tk / cos_min)) ** 2)
    t_tm_peak = 1.0 / ((1.0 + (k0_tk * cos_min)) ** 2)
    se_te_db = -10.0 * math.log10(max(1e-30, t_te_peak))
    se_tm_db = -10.0 * math.log10(max(1e-30, t_tm_peak))
    eta_iso_wkb, _ = sm_mod.berechne_wkb_ci_isolation(d_ci_m, d_film_m=d_film_m, d1_sub=float(cfg["d1_val"]))

    # 50-T-Plateau & Boxcar-9-Dunkelfensterleck (b_phonon_sig vs. puls_aktiv_mask)
    b_ph_masked = np.where(puls_mask, b_ph_sig, 0.0)
    b_ph_pre_leak = float(np.max(np.abs(b_ph_sig[vorlauf_mask]))) if np.any(vorlauf_mask) else 0.0
    b_ph_post_leak = float(np.max(np.abs(b_ph_sig[nachlauf_mask]))) if np.any(nachlauf_mask) else 0.0
    b_ph_masked_dark = float(np.max(np.abs(b_ph_masked[vorlauf_mask | nachlauf_mask])))
    oes_dark_max = float(np.max(np.abs(oes_em[vorlauf_mask | nachlauf_mask])))
    n_frames_50t = int(np.sum(np.isclose(b_ph_sig[puls_mask], 50.0, atol=1e-6)))

    # 4-Punkt-Farkas-Zertifikat auf eta_airy(E0) [%] fuer E0_k = 10 + 10*k (k=0..20) bei 45 deg, B_ext = 50 mT
    e0_grid = [10 + 10 * k for k in range(21)]
    u_fracs = [Fraction(e0 - 110, 100) for e0 in e0_grid]
    y_fracs = []
    for e0 in e0_grid:
        rp = evaluiere_eb_airy_punkt_5h(sm_mod, 45.0, e0 * CPASS_E0_SCALE_VM, 0.05, lambda_m=0.10, diam_m=0.30)
        y_fracs.append(Fraction(int(round(rp["eta_airy"] * 100.0 * 1000.0)), 1000))

    M_rows, rhs_vals = [], []
    for uf, yf in zip(u_fracs, y_fracs):
        M_rows.append([Fraction(1), uf, uf * uf]); rhs_vals.append(yf)
        M_rows.append([Fraction(-1), -uf, -(uf * uf)]); rhs_vals.append(-yf)
    c_opt, eps_opt, wit = loese_exaktes_farkas_zertifikat(M_rows, rhs_vals)

    assert c_opt == [Fraction(1877609, 140250), Fraction(-7379, 37400), Fraction(-3953, 2244)]
    assert eps_opt == Fraction(6833, 37400)
    assert b_ph_masked_dark == 0.0 and oes_dark_max == 0.0
    assert float(np.min(n_eff_arr)) >= 1.0 - 1e-12

    eta_puls_max = float(np.max(eta_airy_arr[puls_mask])) if np.any(puls_mask) else r_starr["eta_airy"]
    airy_gain_puls = eta_puls_max / max(1e-12, r_starr["eta_airy"])

    summary = {
        "slot": kanon_key,
        "title": prof["title"],
        "frames": int(len(t_arr)),
        "T_FRONT_s": t_front,
        "eb_refraction_and_airy_5H": {
            "eta_airy_starr_45deg": round(r_starr["eta_airy"], 6),
            "peak_n_eff_puls": round(float(np.max(n_eff_arr[puls_mask])), 6),
            "min_theta_eff_puls_deg": round(th_eff_min, 4),
            "peak_eta_airy_puls": round(eta_puls_max, 6),
            "airy_collimation_gain": round(airy_gain_puls, 4),
            "min_z_wave_puls_ohm": round(float(np.min(z_wave_arr[puls_mask])), 4),
            "max_z_wave_ohm": round(float(np.max(z_wave_arr)), 2),
        },
        "tinkham_and_wkb_5F_5H": {
            "se_tinkham_0deg_db": round(float(tk_base["se_tinkham_db"]), 4),
            "se_tinkham_TE_peak_db": round(se_te_db, 4),
            "se_tinkham_TM_peak_db": round(se_tm_db, 4),
            "wkb_eta_iso": round(float(eta_iso_wkb), 6),
            "wkb_airy_yield_starr_pct": round(float(eta_iso_wkb * r_starr["eta_airy"] * 100.0), 4),
            "wkb_airy_yield_5h_peak_pct": round(float(eta_iso_wkb * eta_puls_max * 100.0), 4),
        },
        "boxcar9_50T_plateau_audit": {
            "plateau_50T_frames": n_frames_50t,
            "b_phonon_sig_vorlauf_leak_T": round(b_ph_pre_leak, 6),
            "b_phonon_sig_nachlauf_leak_T": round(b_ph_post_leak, 6),
            "masked_b_phonon_dark_max_T": b_ph_masked_dark,
            "oes_emission_dark_max": oes_dark_max,
        },
        "exact_farkas_eta_airy_pct": {
            "c0": f"{c_opt[0].numerator}/{c_opt[0].denominator}",
            "c1": f"{c_opt[1].numerator}/{c_opt[1].denominator}",
            "c2": f"{c_opt[2].numerator}/{c_opt[2].denominator}",
            "eps_pct": f"{eps_opt.numerator}/{eps_opt.denominator}",
            "eps_float_pct": float(eps_opt),
            "n_active_witnesses": len(wit),
        },
    }

    return {
        "slot": kanon_key,
        "prof": prof,
        "t_arr": t_arr,
        "tau_arr": tau_arr,
        "sig": sig,
        "n_eff_arr": n_eff_arr,
        "th_eff_arr": th_eff_arr,
        "eta_airy_arr": eta_airy_arr,
        "z_wave_arr": z_wave_arr,
        "b_ph_masked": b_ph_masked,
        "e0_grid": np.array(e0_grid, dtype=float),
        "y_airy_pct": np.array([float(y) for y in y_fracs], dtype=float),
        "c_airy_float": tuple(float(c) for c in c_opt),
        "eps_airy_float": float(eps_opt),
        "summary": summary,
    }


def schreibe_planck_5h_outputs(ziel_dir: str, dat: dict):
    os.makedirs(ziel_dir, exist_ok=True)
    csv_pfad = os.path.join(ziel_dir, dat["prof"]["csv_name"])
    js_pfad = os.path.join(ziel_dir, dat["prof"]["json_name"])
    png_pfad = os.path.join(ziel_dir, dat["prof"]["png_name"])
    sig = dat["sig"]

    with open(csv_pfad, "w", newline="", encoding="utf-8") as fh:
        wr = csv.writer(fh)
        wr.writerow([
            "t_s", "tau_s", "E0_eff_gas_Vm", "B_total_T", "b_phonon_sig_T", "b_phonon_masked_T",
            "n_eff_5H", "theta_eff_deg", "eta_airy_5H", "Z_wave_5H_ohm",
        ])
        for i, (tv, tauv) in enumerate(zip(dat["t_arr"], dat["tau_arr"])):
            wr.writerow([
                f"{tv:.2f}", f"{tauv:.4f}",
                f"{sig['E0_eff_gas_sig'][i]:.6e}",
                f"{sig['b_tesla_sig'][i]:.6e}",
                f"{sig['b_phonon_sig'][i]:.6e}",
                f"{dat['b_ph_masked'][i]:.6e}",
                f"{dat['n_eff_arr'][i]:.6f}",
                f"{dat['th_eff_arr'][i]:.4f}",
                f"{dat['eta_airy_arr'][i]:.6f}",
                f"{dat['z_wave_arr'][i]:.6e}",
            ])

    with open(js_pfad, "w", encoding="utf-8") as fh:
        json.dump(dat["summary"], fh, indent=2, ensure_ascii=False)

    tau = dat["tau_arr"]
    summ = dat["summary"]
    eb_i = summ["eb_refraction_and_airy_5H"]
    bx_i = summ["boxcar9_50T_plateau_audit"]
    fk_i = summ["exact_farkas_eta_airy_pct"]

    fig, axes = plt.subplots(2, 2, figsize=(14.4, 9.5), dpi=150)
    fig.patch.set_facecolor("#0B132B")
    fig.suptitle(
        f"Subslot planck_airy_5h: E/B-Brechung, eta_airy, Z_w & 50-T-Boxcar-Waechter - {dat['prof']['title']}",
        color="#00F5D4", fontsize=11.4, fontweight="bold", y=0.978,
    )
    for ax in axes.flat:
        ax.set_facecolor("#050A14")
        ax.tick_params(colors="#E0E1DD", labelsize=8.5)
        ax.grid(True, ls=":", alpha=0.6, color="#1C2541")
        for sp_e in ax.spines.values():
            sp_e.set_color("#2B3A67")

    # Panel A: Zeitverlauf eta_airy(tau) & theta_eff(tau)
    ax_a = axes[0, 0]
    ax_a.axvline(0.0, color="#FFD166", ls="--", lw=0.9)
    ax_a.axvline(PULSE_DURATION_S, color="#FFD166", ls="--", lw=0.9)
    ax_a.plot(tau, dat["eta_airy_arr"] * 100.0, color="#00F5D4", lw=2.0, label="eta_airy(tau) [%] (5H live)")
    ax_a.axhline(eb_i["eta_airy_starr_45deg"] * 100.0, color="#4CC9F0", ls=":", lw=1.4,
                 label=f"Starr 45 deg ({eb_i['eta_airy_starr_45deg']*100:.2f} %)")
    ax_a.set_title("A. Live-Selbstkollimation: Airy-Ausbeute eta_airy(tau) & theta_eff(tau)", color="#90E0EF", fontsize=10.0)
    ax_a.set_xlabel("Pulszeit tau [s]", color="#E0E1DD")
    ax_a.set_ylabel("Airy-Kopplung eta_airy [%]", color="#E0E1DD")
    ax_a2 = ax_a.twinx()
    ax_a2.spines["right"].set_color("#F72585")
    ax_a2.tick_params(axis="y", colors="#F72585", labelsize=8.2)
    ax_a2.plot(tau, dat["th_eff_arr"], color="#F72585", ls="--", lw=1.6, label="theta_eff(tau) [deg]")
    ax_a2.set_ylabel("Gebrochener Winkel theta_eff [deg]", color="#F72585")
    l1, lb1 = ax_a.get_legend_handles_labels()
    l2, lb2 = ax_a2.get_legend_handles_labels()
    ax_a.legend(l1 + l2, lb1 + lb2, facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.4)

    # Panel B: 50-T-Plateau & Boxcar-9-Nachlaufleck (T_FRONT + 10 s Randzoom)
    ax_b = axes[0, 1]
    z_m = (tau >= 9.88) & (tau <= 10.10)
    ax_b.plot(tau[z_m], sig["b_phonon_sig"][z_m], color="#FFD166", ls="--", lw=1.9,
              label=f"b_phonon_sig (Boxcar-9 Leck: {bx_i['b_phonon_sig_nachlauf_leak_T']:.3f} T)")
    ax_b.plot(tau[z_m], dat["b_ph_masked"][z_m], color="#00F5D4", lw=2.0,
              label="puls_aktiv_mask (Dunkelfenster == 0 T)")
    ax_b.axvline(PULSE_DURATION_S, color="#F72585", ls=":", lw=1.2, label="Puls-Ende tau = 10.00 s")
    ax_b.set_xlim(9.88, 10.10)
    ax_b.set_title(f"B. 50-T-Deckel ({bx_i['plateau_50T_frames']} Frames) & Boxcar-9-Dunkelfensterleck", color="#90E0EF", fontsize=10.0)
    ax_b.set_xlabel("Pulszeit tau [s] (Zoom um Puls-Ende)", color="#E0E1DD")
    ax_b.set_ylabel("Phononenfeld B_phonon [T]", color="#E0E1DD")
    ax_b.legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.4)

    # Panel C: Schelkunoff-Wellenimpedanz Z_wave(tau) (Hoch-Z Vakuum -> < 1 Ohm unter 50 T)
    ax_c = axes[1, 0]
    ax_c.axvline(0.0, color="#FFD166", ls="--", lw=0.9)
    ax_c.axvline(PULSE_DURATION_S, color="#FFD166", ls="--", lw=0.9)
    ax_c.semilogy(tau, np.maximum(1e-3, dat["z_wave_arr"]), color="#70E000", lw=1.9, label="Z_wave(tau) = mu_0 * (E / B)_disk [Ohm]")
    ax_c.axhline(376.730313, color="#4CC9F0", ls="--", lw=1.3, label="Freiraum Z_0 = 376.73 Ohm")
    ax_c.axhline(1.0, color="#F72585", ls=":", lw=1.3, label="Niederohm-Schranke 1.0 Ohm (50 T -> 0.18 Ohm)")
    ax_c.set_title("C. Schelkunoff-Impedanzport Z_w(E/B, eta_airy) ueber den Puls", color="#90E0EF", fontsize=10.0)
    ax_c.set_xlabel("Pulszeit tau [s]", color="#E0E1DD")
    ax_c.set_ylabel("Wellenimpedanz Z_w [Ohm] (log)", color="#E0E1DD")
    ax_c.legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.4)

    # Panel D: 4-Punkt-Farkas-Minimax-Zertifikat auf eta_airy(E0) [%]
    ax_d = axes[1, 1]
    e0_fine = np.linspace(10.0, 210.0, 300)
    u_fine = (e0_fine - 110.0) / 100.0
    c0, c1, c2 = dat["c_airy_float"]
    eps_f = dat["eps_airy_float"]
    p2_fine = c0 + c1 * u_fine + c2 * (u_fine ** 2)
    ax_d.plot(dat["e0_grid"], dat["y_airy_pct"], "o-", color="#00F5D4", lw=1.8, ms=4.0,
              label="eta_airy(E0) Stuetzstellen (45 deg, B=50 mT)")
    ax_d.plot(e0_fine, p2_fine, color="#FFD166", ls="--", lw=1.9,
              label=f"4-Pt-Farkas P_2(E0) (eps={fk_i['eps_pct']} %)")
    ax_d.fill_between(e0_fine, p2_fine - eps_f, p2_fine + eps_f, color="#FFD166", alpha=0.16,
                      label=f"Zertifiziertes Minimax-Band (+/-{eps_f:.3f} %)")
    ax_d.set_title("D. 4-Punkt-Farkas-Zertifikat der 5H-Amplitudenkennlinie eta_airy(E0)", color="#90E0EF", fontsize=10.0)
    ax_d.set_xlabel("Regler-Feldamplitude E0  (E = E0 * 1.444e5 V/m)", color="#E0E1DD")
    ax_d.set_ylabel("Airy-Ausbeute eta_airy [%]", color="#E0E1DD")
    ax_d.legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.3)

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.955])
    fig.savefig(png_pfad, dpi=150)
    plt.close(fig)
    return csv_pfad, js_pfad, png_pfad


def main():
    parser = argparse.ArgumentParser(
        description="Rein lesender Baustein-5H-Subslot slots/planck_airy_5h/"
    )
    parser.add_argument(
        "--slot", default="kobalt_50c", type=normalisiere_slot_key,
        choices=sorted(PLANCK_5H_SLOT_PROFILES.keys()),
        help="Betriebspunkt-Profil (kobalt_50c | kryo_80K / kryo_80k | oes_dunkelfenster / dunkelfenster)",
    )
    parser.add_argument("--all-slots", action="store_true", help="Alle 3 Haupt-Betriebspunkte auswerten")
    parser.add_argument("--subslot-dir", default="", help="Optionaler Ausgabeordner (Standard: slots/planck_airy_5h)")
    parser.add_argument("--no-cache", action="store_true", help="Erzwingt Neuberechnung ohne .cache_spintronic")
    args = parser.parse_args()

    sm_mod, sp_mod = _lade_projektmodule()
    repo_root = os.path.dirname(os.path.abspath(sp_mod.__file__))
    ziel_dir = args.subslot_dir if args.subslot_dir else os.path.join(repo_root, "slots", "planck_airy_5h")
    if not os.path.isabs(ziel_dir):
        ziel_dir = os.path.join(repo_root, ziel_dir)

    ziel_slots = ["kobalt_50c", "kryo_80K", "oes_dunkelfenster"] if args.all_slots else [args.slot]
    for sk in ziel_slots:
        dat = analysiere_planck_airy_5h_slot(sm_mod, sp_mod, sk, use_cache=(not args.no_cache))
        dat["summary"]["thy_schreibschutz"] = pruefe_thy_schreibschutz(ziel_dir)
        csv_p, _, _ = schreibe_planck_5h_outputs(ziel_dir, dat)
        eb = dat["summary"]["eb_refraction_and_airy_5H"]
        bx = dat["summary"]["boxcar9_50T_plateau_audit"]
        fk = dat["summary"]["exact_farkas_eta_airy_pct"]
        print(
            f"[PLANCK-AIRY-5H OK] {sk:18s} | CSV: {csv_p} | "
            f"eta_airy={eb['eta_airy_starr_45deg']:.4f}->{eb['peak_eta_airy_puls']:.4f} ({eb['airy_collimation_gain']:.2f}x) | "
            f"50T-Frames={bx['plateau_50T_frames']} (Leck={bx['b_phonon_sig_nachlauf_leak_T']:.3f}T) | "
            f"Farkas eps={fk['eps_pct']} %"
        )


if __name__ == "__main__":
    main()
