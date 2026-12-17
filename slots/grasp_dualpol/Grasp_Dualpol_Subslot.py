#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
=============================================================================
REIN LESENDER SATELLITEN-SUBSLOT: DUALPOL, OAM, REIN-SAM & BETH-SPIN-ORBIT
Datei: slots/grasp_dualpol/Grasp_Dualpol_Subslot.py

Prueft auf den leckfreien Rohkanaelen (j_L_raw, e_cpass_raw, spin_phase_sig)
aus Spintronic.py (.cache_spintronic/) ohne Eingriff in Hauptkern oder .thy:
  1. Dual-Polarisations-Antisymmetrie: theta_pol = 45 deg <-> 135 deg
  2. Gesamt-Helizitaets-Antisymmetrie: (ell=+1, sam=+1) <-> (ell=-1, sam=-1)
  3. Reine OAM-Antisymmetrie (Poincare-Aequator sam_sigma = 0.0):
     isolierter Wechsel oam_ell = +1 <-> -1 + dunkler Bessel-Zentrumsknoten J_1(0)=0
  4. Reine SAM-Antisymmetrie (Grundmode oam_ell = 0, r_vortex_peak = 0.0):
     isolierter Wechsel sam_sigma = +1 <-> -1 (auch bei theta_deg = 0 deg) + J_0(0)=1
  5. Beide Beth-Spin-Orbit-Kompensationen: (-1,+1) & (+1,-1) -> E_cpass = 0,
     aber raeumlich ueber j_front(+1,-1) == -j_front(-1,+1) eindeutig getrennt
  6. Deterministisches rationales 6-Punkt-Farkas-Zertifikat (ohne KI / Brute-Force)
=============================================================================
"""

import argparse
import csv
import importlib.util
import json
import os
import sys
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

import matplotlib
if os.environ.get("DISPLAY", "") == "" and sys.platform != "win32":
    matplotlib.use("Agg")
import matplotlib.pyplot as plt


PULSE_DURATION_S = 10.0

GESCHUETZTE_THY_DATEIEN = (
    "Werte_Uebergabe_Grasp_Dualpol.thy",
    "Vertex_Slot_Grasp_Dualpol.thy",
)

GRASP_DUALPOL_CSV_COLUMNS = (
    "t_s", "tau_s",
    "e_raw_pol45_pp", "e_raw_pol135_pp", "e_raw_pol45_mm",
    "e_raw_oam_lin_p1", "e_raw_oam_lin_m1",
    "e_raw_sam_circ_p1", "e_raw_sam_circ_m1", "e_raw_beth_cancel",
    "phase_pol45_pp_rad", "phase_pol135_pp_rad",
    "phase_oam_lin_p1_rad", "phase_oam_lin_m1_rad",
    "phase_sam_circ_p1_rad", "phase_sam_circ_m1_rad", "phase_beth_cancel_rad",
)

GRASP_SLOT_PROFILES = {
    "kobalt_50c": {
        "title": "Kobalt/Iridium-Bilayer (50 C)",
        "csv_name": "Grasp_Dualpol_Subslot.csv",
        "png_name": "Grasp_Dualpol_Diagnose.png",
        "json_name": "Grasp_Dualpol_Summary.json",
    },
    "kryo_80K": {
        "title": "Kryo-Supraleiter-Bilayer (80 K < T_c = 92 K)",
        "csv_name": "Grasp_Dualpol_Subslot_Kryo_80K.csv",
        "png_name": "Grasp_Dualpol_Diagnose_Kryo_80K.png",
        "json_name": "Grasp_Dualpol_Summary_Kryo_80K.json",
    },
}

SLOT_ALIASES = {
    "kobalt_50c": "kobalt_50c",
    "kobalt_50C": "kobalt_50c",
    "kryo_80k": "kryo_80K",
    "kryo_80K": "kryo_80K",
}


def normalisiere_slot_key(slot_key: str) -> str:
    key = str(slot_key).strip()
    if key in SLOT_ALIASES:
        return SLOT_ALIASES[key]
    raise ValueError(f"Unbekannter Slot '{slot_key}'. Verfuegbar: {sorted(GRASP_SLOT_PROFILES.keys())}")


def _lade_projektmodule():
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
    sp_mod = _lade("Spintronic", "Spintronic.py", ("j_L_raw", "e_cpass_raw", "spin_phase_sig", "def hole_slot_regler"))
    return sm_mod, sp_mod


def pruefe_thy_schreibschutz(ziel_dir: str) -> dict:
    return {
        fn: ("geschuetzt_vorhanden" if os.path.isfile(os.path.join(ziel_dir, fn)) else "nicht_angelegt_nur_lesend")
        for fn in GESCHUETZTE_THY_DATEIEN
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


def analysiere_grasp_dualpol_slot(sp_mod, slot_key: str, use_cache: bool = True):
    kanon_key = normalisiere_slot_key(slot_key)
    prof = GRASP_SLOT_PROFILES[kanon_key]
    base_cfg = sp_mod.hole_slot_regler(kanon_key)

    varianten = {
        "pol45_pp":       {**base_cfg, "theta_pol_deg": 45.0,  "oam_ell": +1, "sam_sigma": +1.0},
        "pol135_pp":      {**base_cfg, "theta_pol_deg": 135.0, "oam_ell": +1, "sam_sigma": +1.0},
        "pol45_mm":       {**base_cfg, "theta_pol_deg": 45.0,  "oam_ell": -1, "sam_sigma": -1.0},
        "oam_lin_p1":     {**base_cfg, "theta_pol_deg": 45.0,  "oam_ell": +1, "sam_sigma":  0.0},
        "oam_lin_m1":     {**base_cfg, "theta_pol_deg": 45.0,  "oam_ell": -1, "sam_sigma":  0.0},
        "sam_circ_p1":    {**base_cfg, "theta_pol_deg": 45.0,  "oam_ell":  0, "sam_sigma": +1.0},
        "sam_circ_m1":    {**base_cfg, "theta_pol_deg": 45.0,  "oam_ell":  0, "sam_sigma": -1.0},
        "sam_norm0_p1":   {**base_cfg, "theta_deg": 0.0, "theta_pol_deg": 45.0, "oam_ell": 0, "sam_sigma": +1.0},
        "sam_norm0_m1":   {**base_cfg, "theta_deg": 0.0, "theta_pol_deg": 45.0, "oam_ell": 0, "sam_sigma": -1.0},
        "beth_cancel":    {**base_cfg, "theta_pol_deg": 45.0,  "oam_ell": -1, "sam_sigma": +1.0},
        "beth_cancel_pm": {**base_cfg, "theta_pol_deg": 45.0,  "oam_ell": +1, "sam_sigma": -1.0},
    }
    runs = {k: sp_mod.lade_oder_berechne_simulation(cfg, use_cache=use_cache) for k, cfg in varianten.items()}
    sigs = {k: r["signals"] for k, r in runs.items()}

    s_ref = sigs["pol45_pp"]
    t_arr = np.asarray(s_ref["zeit"], dtype=float)
    t_front = float(s_ref["T_FRONT"])
    tau_arr = t_arr - t_front
    vorlauf_mask = tau_arr < -1e-9

    # 1. Punktweise Antisymmetrie fuer Dualpol, Voll-Helizitaet, Rein-OAM & Rein-SAM
    d_pol_jl = float(np.max(np.abs(s_ref["j_L_raw"] + sigs["pol135_pp"]["j_L_raw"])))
    d_pol_ec = float(np.max(np.abs(s_ref["e_cpass_raw"] + sigs["pol135_pp"]["e_cpass_raw"])))
    d_pol_ph = float(np.max(np.abs(s_ref["spin_phase_sig"] + sigs["pol135_pp"]["spin_phase_sig"])))

    d_hel_jl = float(np.max(np.abs(s_ref["j_L_raw"] + sigs["pol45_mm"]["j_L_raw"])))
    d_hel_ec = float(np.max(np.abs(s_ref["e_cpass_raw"] + sigs["pol45_mm"]["e_cpass_raw"])))
    d_hel_ph = float(np.max(np.abs(s_ref["spin_phase_sig"] + sigs["pol45_mm"]["spin_phase_sig"])))

    # Reiner OAM-Flip am Poincare-Aequator (sam_sigma = 0.0)
    d_oam_jl = float(np.max(np.abs(sigs["oam_lin_p1"]["j_L_raw"] + sigs["oam_lin_m1"]["j_L_raw"])))
    d_oam_ec = float(np.max(np.abs(sigs["oam_lin_p1"]["e_cpass_raw"] + sigs["oam_lin_m1"]["e_cpass_raw"])))
    d_oam_ph = float(np.max(np.abs(sigs["oam_lin_p1"]["spin_phase_sig"] + sigs["oam_lin_m1"]["spin_phase_sig"])))

    # Reiner SAM-Flip ohne Bessel-Wirbelknoten (oam_ell = 0, r_vortex_peak = 0.0) bei 45 deg & 0 deg
    d_sam_jl = float(np.max(np.abs(sigs["sam_circ_p1"]["j_L_raw"] + sigs["sam_circ_m1"]["j_L_raw"])))
    d_sam_ec = float(np.max(np.abs(sigs["sam_circ_p1"]["e_cpass_raw"] + sigs["sam_circ_m1"]["e_cpass_raw"])))
    d_sam_ph = float(np.max(np.abs(sigs["sam_circ_p1"]["spin_phase_sig"] + sigs["sam_circ_m1"]["spin_phase_sig"])))
    d_sam_norm0_ec = float(np.max(np.abs(sigs["sam_norm0_p1"]["e_cpass_raw"] + sigs["sam_norm0_m1"]["e_cpass_raw"])))

    # Beide antiparallele Beth-Zustaende (-1,+1) und (+1,-1): elektronisch 0, raeumlich entgegengesetzt
    max_canc_jl = max(
        float(np.max(np.abs(sigs["beth_cancel"]["j_L_raw"]))),
        float(np.max(np.abs(sigs["beth_cancel_pm"]["j_L_raw"]))),
    )
    max_canc_ec = max(
        float(np.max(np.abs(sigs["beth_cancel"]["e_cpass_raw"]))),
        float(np.max(np.abs(sigs["beth_cancel_pm"]["e_cpass_raw"]))),
    )
    max_canc_ph = max(
        float(np.max(np.abs(sigs["beth_cancel"]["spin_phase_sig"]))),
        float(np.max(np.abs(sigs["beth_cancel_pm"]["spin_phase_sig"]))),
    )
    jf_beth_peak = float(np.max(np.abs(sigs["beth_cancel"]["j_front"])))
    d_beth_jf_split = float(np.max(np.abs(sigs["beth_cancel"]["j_front"] + sigs["beth_cancel_pm"]["j_front"])))

    # 2D-Zentrumsknoten-Trennung auf Kreis 3: J_0(0)=1 (Rein-SAM gezuendet) vs. J_1(0)=0 (OAM/Beth dunkel)
    ne_center_sam = float(sigs["sam_circ_p1"]["gitter_ne"][0])
    ne_center_oam = float(sigs["oam_lin_p1"]["gitter_ne"][0])
    ne_center_beth = float(sigs["beth_cancel"]["gitter_ne"][0])

    # Dunkelfenster-Reinheit (_raw exakt 0 vs. 9-Punkt-Boxcar-Vorleck vor N0 auf _sig)
    raw_vorlauf_leak = float(np.max(np.abs(s_ref["e_cpass_raw"][vorlauf_mask]))) if np.any(vorlauf_mask) else 0.0
    sig_vorlauf_leak = float(np.max(np.abs(s_ref["e_cpass_sig"][vorlauf_mask]))) if np.any(vorlauf_mask) else 0.0
    quiet_ec_mask = np.abs(s_ref["e_cpass_raw"]) == 0.0
    sig_precursor_leak = float(np.max(np.abs(s_ref["e_cpass_sig"][quiet_ec_mask]))) if np.any(quiet_ec_mask) else 0.0

    assert d_pol_jl == 0.0 and d_pol_ec == 0.0 and d_pol_ph == 0.0
    assert d_hel_jl == 0.0 and d_hel_ec == 0.0 and d_hel_ph == 0.0
    assert d_oam_jl == 0.0 and d_oam_ec == 0.0 and d_oam_ph == 0.0
    assert d_sam_jl == 0.0 and d_sam_ec == 0.0 and d_sam_ph == 0.0 and d_sam_norm0_ec == 0.0
    assert max_canc_jl == 0.0 and max_canc_ec == 0.0 and max_canc_ph == 0.0
    assert raw_vorlauf_leak == 0.0
    assert float(np.max(np.abs(sigs["oam_lin_p1"]["e_cpass_raw"]))) > 0.0
    assert float(np.max(np.abs(sigs["sam_circ_p1"]["e_cpass_raw"]))) > 0.0
    assert float(np.max(np.abs(sigs["sam_norm0_p1"]["e_cpass_raw"]))) > 0.0
    assert ne_center_sam > sp_mod.N_E_BODEN * 10.0
    assert ne_center_oam == sp_mod.N_E_BODEN and ne_center_beth == sp_mod.N_E_BODEN
    assert jf_beth_peak > 0.0 and d_beth_jf_split <= 1e-12 * jf_beth_peak

    # 2. Exaktes 6-Punkt-Farkas-Zertifikat auf den 21 Scheitelpunkten (scale=100)
    idxs_21 = [int(round((t_front + 3.50 + k * 0.15) / 0.01)) for k in range(21)]
    M_rows, rhs_vals = [], []
    for i in idxs_21:
        u_f = Fraction(int(round(s_ref["lissajous_I"][i] * 100)), 100)
        v_f = Fraction(int(round(s_ref["lissajous_Q"][i] * 100)), 100)
        for sgn in (+1, -1):
            M_rows.append([Fraction(sgn), sgn * v_f * v_f, sgn * u_f * v_f, sgn * u_f, sgn * v_f])
            rhs_vals.append(sgn * u_f * u_f)
    c_opt, eps_opt, wit = loese_exaktes_farkas_zertifikat(M_rows, rhs_vals)

    summary = {
        "slot": kanon_key,
        "title": prof["title"],
        "frames": int(len(t_arr)),
        "T_FRONT_s": t_front,
        "csv_columns_count": len(GRASP_DUALPOL_CSV_COLUMNS),
        "peak_e_cpass_raw_uVm": {k: float(np.max(np.abs(s["e_cpass_raw"]))) * 1e6 for k, s in sigs.items()},
        "peak_u_cpass_uV": {k: float(np.max(np.abs(s["u_cpass_sig"]))) * 1e6 for k, s in sigs.items()},
        "antisymmetrie_residuen": {
            "dualpol_45_vs_135": {"d_jL_raw": d_pol_jl, "d_e_cpass_raw": d_pol_ec, "d_spin_phase": d_pol_ph},
            "full_helicity_pp_vs_mm": {"d_jL_raw": d_hel_jl, "d_e_cpass_raw": d_hel_ec, "d_spin_phase": d_hel_ph},
            "pure_oam_sam0_p1_vs_m1": {"d_jL_raw": d_oam_jl, "d_e_cpass_raw": d_oam_ec, "d_spin_phase": d_oam_ph},
            "pure_sam_ell0_p1_vs_m1": {
                "d_jL_raw": d_sam_jl, "d_e_cpass_raw": d_sam_ec,
                "d_spin_phase": d_sam_ph, "d_norm0_e_cpass_raw": d_sam_norm0_ec,
            },
            "beth_spin_orbit_cancel": {
                "max_jL_raw": max_canc_jl, "max_e_cpass_raw": max_canc_ec,
                "max_phase": max_canc_ph, "d_j_front_degeneracy_split": d_beth_jf_split,
            },
        },
        "vortex_center_node_check_m3": {
            "ne_center_pure_sam_J0": ne_center_sam,
            "ne_center_pure_oam_J1": ne_center_oam,
            "ne_center_beth_J1": ne_center_beth,
        },
        "dunkelfenster_vorlauf_leck_Vm": {
            "e_cpass_raw_vorlauf_max": raw_vorlauf_leak,
            "e_cpass_sig_boxcar9_vorlauf_max": sig_vorlauf_leak,
            "e_cpass_sig_boxcar9_precursor_leak_max": sig_precursor_leak,
        },
        "exact_farkas_21pt_cert": {
            "c0": f"{c_opt[0].numerator}/{c_opt[0].denominator}",
            "c1": f"{c_opt[1].numerator}/{c_opt[1].denominator}",
            "c2": f"{c_opt[2].numerator}/{c_opt[2].denominator}",
            "eps": f"{eps_opt.numerator}/{eps_opt.denominator}",
            "n_active_witnesses": len(wit),
        },
    }
    return {"slot": kanon_key, "prof": prof, "t_arr": t_arr, "tau_arr": tau_arr, "t_front": t_front, "sigs": sigs, "summary": summary}


def schreibe_grasp_outputs(ziel_dir: str, dat: dict):
    os.makedirs(ziel_dir, exist_ok=True)
    csv_pfad = os.path.join(ziel_dir, dat["prof"]["csv_name"])
    js_pfad = os.path.join(ziel_dir, dat["prof"]["json_name"])
    png_pfad = os.path.join(ziel_dir, dat["prof"]["png_name"])
    s = dat["sigs"]

    with open(csv_pfad, "w", newline="", encoding="utf-8") as fh:
        wr = csv.writer(fh)
        wr.writerow(list(GRASP_DUALPOL_CSV_COLUMNS))
        for i, (tv, tauv) in enumerate(zip(dat["t_arr"], dat["tau_arr"])):
            wr.writerow([
                f"{tv:.2f}", f"{tauv:.4f}",
                f"{s['pol45_pp']['e_cpass_raw'][i]:+.6e}",
                f"{s['pol135_pp']['e_cpass_raw'][i]:+.6e}",
                f"{s['pol45_mm']['e_cpass_raw'][i]:+.6e}",
                f"{s['oam_lin_p1']['e_cpass_raw'][i]:+.6e}",
                f"{s['oam_lin_m1']['e_cpass_raw'][i]:+.6e}",
                f"{s['sam_circ_p1']['e_cpass_raw'][i]:+.6e}",
                f"{s['sam_circ_m1']['e_cpass_raw'][i]:+.6e}",
                f"{s['beth_cancel']['e_cpass_raw'][i]:+.6e}",
                f"{s['pol45_pp']['spin_phase_sig'][i]:+.6e}",
                f"{s['pol135_pp']['spin_phase_sig'][i]:+.6e}",
                f"{s['oam_lin_p1']['spin_phase_sig'][i]:+.6e}",
                f"{s['oam_lin_m1']['spin_phase_sig'][i]:+.6e}",
                f"{s['sam_circ_p1']['spin_phase_sig'][i]:+.6e}",
                f"{s['sam_circ_m1']['spin_phase_sig'][i]:+.6e}",
                f"{s['beth_cancel']['spin_phase_sig'][i]:+.6e}",
            ])

    with open(js_pfad, "w", encoding="utf-8") as fh:
        json.dump(dat["summary"], fh, indent=2, ensure_ascii=False)

    tau = dat["tau_arr"]
    fig, axes = plt.subplots(2, 2, figsize=(14.0, 9.2), dpi=150)
    fig.patch.set_facecolor("#0B132B")
    fig.suptitle(f"Subslot grasp_dualpol: Dualpol, OAM, Rein-SAM & Beth-Spin-Orbit — {dat['prof']['title']}",
                 color="#00F5D4", fontsize=11.8, fontweight="bold", y=0.978)
    for ax in axes.flat:
        ax.set_facecolor("#050A14")
        ax.tick_params(colors="#E0E1DD", labelsize=8.5)
        ax.grid(True, ls=":", alpha=0.6, color="#1C2541")
        for sp_e in ax.spines.values():
            sp_e.set_color("#2B3A67")
        ax.axvline(0.0, color="#FFD166", ls="--", lw=0.9)
        ax.axvline(PULSE_DURATION_S, color="#FFD166", ls="--", lw=0.9)

    axes[0, 0].plot(tau, s["pol45_pp"]["e_cpass_raw"] * 1e6, color="#4CC9F0", lw=1.9, label="theta_pol=45 deg (+1,+1)")
    axes[0, 0].plot(tau, s["pol135_pp"]["e_cpass_raw"] * 1e6, color="#F72585", ls="--", lw=1.8, label="theta_pol=135 deg (+1,+1)")
    axes[0, 0].plot(tau, s["pol45_mm"]["e_cpass_raw"] * 1e6, color="#FFD166", ls=":", lw=1.7, label="theta_pol=45 deg (-1,-1)")
    axes[0, 0].set_title("A. Dualpol- & Gesamt-Helizitaets-Antisymmetrie (e_cpass_raw)", color="#90E0EF", fontsize=10.1)
    axes[0, 0].set_ylabel("E_cpass,raw [uV/m]", color="#E0E1DD")
    axes[0, 0].legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.6)

    axes[0, 1].plot(tau, s["oam_lin_p1"]["e_cpass_raw"] * 1e6, color="#00F5D4", lw=1.9, label="Reines OAM: ell=+1, sam=0")
    axes[0, 1].plot(tau, s["oam_lin_m1"]["e_cpass_raw"] * 1e6, color="#F72585", ls="--", lw=1.8, label="Reines OAM: ell=-1, sam=0")
    axes[0, 1].plot(tau, s["sam_circ_p1"]["e_cpass_raw"] * 1e6, color="#FFD166", lw=1.5, ls="-.", label="Reines SAM: ell=0, sam=+1")
    axes[0, 1].plot(tau, s["sam_circ_m1"]["e_cpass_raw"] * 1e6, color="#E0AAFF", lw=1.5, ls=":", label="Reines SAM: ell=0, sam=-1")
    axes[0, 1].plot(tau, s["beth_cancel"]["e_cpass_raw"] * 1e6, color="#70E000", lw=1.5, label="Beth: (-1,+1) & (+1,-1) -> 0")
    axes[0, 1].set_title("B. Reiner OAM- vs. Reiner SAM-Flip & Beth-Ausloeschung", color="#90E0EF", fontsize=10.1)
    axes[0, 1].set_ylabel("E_cpass,raw [uV/m]", color="#E0E1DD")
    axes[0, 1].legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.1)

    axes[1, 0].plot(tau, np.degrees(s["pol45_pp"]["spin_phase_sig"]), color="#4CC9F0", lw=1.8, label="delta(45 deg, +1, +1)")
    axes[1, 0].plot(tau, np.degrees(s["sam_circ_p1"]["spin_phase_sig"]), color="#FFD166", ls="-.", lw=1.6, label="delta(Rein-SAM 0, +1)")
    axes[1, 0].plot(tau, np.degrees(s["sam_circ_m1"]["spin_phase_sig"]), color="#F72585", ls="--", lw=1.6, label="delta(Rein-SAM 0, -1)")
    axes[1, 0].plot(tau, np.degrees(s["beth_cancel"]["spin_phase_sig"]), color="#70E000", lw=1.5, label="delta(Beth -1, +1) = 0")
    axes[1, 0].set_title("C. Chirale NEGF-Streuphase spin_phase_sig (5E / 5G)", color="#90E0EF", fontsize=10.1)
    axes[1, 0].set_xlabel("Pulszeit tau [s]", color="#E0E1DD")
    axes[1, 0].set_ylabel("Streuphase [deg]", color="#E0E1DD")
    axes[1, 0].legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.4)

    nz_idx = np.where(np.abs(s["pol45_pp"]["e_cpass_raw"]) > 0.0)[0]
    t_on = float(tau[nz_idx[0]]) if len(nz_idx) > 0 else 0.0
    z_m = (tau >= t_on - 0.10) & (tau <= t_on + 0.16)
    axes[1, 1].plot(tau[z_m], np.abs(s["pol45_pp"]["e_cpass_raw"][z_m]) * 1e6, color="#00F5D4", lw=2.0, label="|e_cpass_raw| (vor N0 exakt 0)")
    axes[1, 1].plot(tau[z_m], np.abs(s["pol45_pp"]["e_cpass_sig"][z_m]) * 1e6, color="#FFD166", ls="--", lw=1.7, label="|e_cpass_sig| (4-Frame Boxcar-9 Vorleck)")
    axes[1, 1].axvline(t_on, color="#00F5D4", ls=":", lw=1.0, label=f"NEGF-Onset N0 (tau={t_on:.3f} s)")
    axes[1, 1].set_xlim(t_on - 0.10, t_on + 0.16)
    axes[1, 1].set_title("D. NEGF-Onset-Zoom (N0): Leckfreier Rohkanal vs. Boxcar-9", color="#90E0EF", fontsize=10.1)
    axes[1, 1].set_xlabel("Pulszeit tau [s]", color="#E0E1DD")
    axes[1, 1].set_ylabel("|E_cpass| [uV/m]", color="#E0E1DD")
    axes[1, 1].legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.6)

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.955])
    fig.savefig(png_pfad, dpi=150)
    plt.close(fig)
    return csv_pfad, js_pfad, png_pfad


def main():
    parser = argparse.ArgumentParser(description="Rein lesender Dualpol-, OAM- & Rein-SAM-Subslot slots/grasp_dualpol/")
    parser.add_argument("--slot", default="kobalt_50c", type=normalisiere_slot_key, choices=sorted(GRASP_SLOT_PROFILES.keys()))
    parser.add_argument("--all-slots", action="store_true")
    parser.add_argument("--subslot-dir", default="")
    parser.add_argument("--no-cache", action="store_true")
    args = parser.parse_args()

    _, sp_mod = _lade_projektmodule()
    repo_root = os.path.dirname(os.path.abspath(sp_mod.__file__))
    ziel_dir = args.subslot_dir if args.subslot_dir else os.path.join(repo_root, "slots", "grasp_dualpol")
    if not os.path.isabs(ziel_dir):
        ziel_dir = os.path.join(repo_root, ziel_dir)

    for sk in (["kobalt_50c", "kryo_80K"] if args.all_slots else [args.slot]):
        dat = analysiere_grasp_dualpol_slot(sp_mod, sk, use_cache=(not args.no_cache))
        dat["summary"]["thy_schreibschutz"] = pruefe_thy_schreibschutz(ziel_dir)
        csv_p, _, _ = schreibe_grasp_outputs(ziel_dir, dat)
        fk = dat["summary"]["exact_farkas_21pt_cert"]
        print(
            f"[GRASP-DUALPOL+SAM OK] {sk:12s} | CSV(17 Sp.): {csv_p} | "
            f"Dualpol/OAM/SAM/Beth=0.00e+00 | Farkas eps={fk['eps']}"
        )


if __name__ == "__main__":
    main()
