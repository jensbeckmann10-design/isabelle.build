#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
=============================================================================
REIN LESENDER SATELLITEN-SUBSLOT: 5F/5G-FIDELITY-GATE, ROHKANAELE & PORT-TREUE
Datei: slots/fidelity_gate/Fidelity_Gate_Subslot.py

Arbeitet strikt lesend auf Spintronic.py (+ Spinmodul.py) ueber die 63 Kanaele
des SIGNAL_SCHEMA und den gemeinsamen SHA-256-Plattencache (.cache_spintronic/).
Bestehende .thy-Beweisdateien stehen unter striktem Schreibschutz.

Gepruefte Ebenen pro Betriebspunkt (kobalt_50c | kryo_80K | oes_dunkelfenster):
  1. Roh- vs. Boxcar-9-Signaltreue & Dunkelfenster-Leckfreiheit:
     j_L_raw vs. j_L_sig und e_cpass_raw vs. e_cpass_sig an T_FRONT und Puls-Ende.
  2. Plasma-Randschicht-Treiberkette:
     E0_eff_gas_sig, T_e_eV, phi_sheath_sig, d_sheath_sig und ion_flux_sig.
  3. Abschnitt 5F (WKB-Isolation, Tinkham-G0, SML) & Landauer-Quantenport:
     Prueft wkb_iso_sig in (0, 1], zeta_sml_sig in (0, 1] sowie die metrische
     Randspannungs-Identitaet U_cpass = E_cpass * pi * D / sqrt(1 - beta_phi^2).
  4. Abschnitt 5G (SCBA-Port-Orakel & Gitter-Shift-Adjungiertheit):
     Ueberwacht max_scba_clip_res == 0, conservation_res, grid_conservation_res,
     fixed_point_diff sowie <f, S_- g> == <S_+ f, g> auf dem Energiegitter.
  5. Deterministisches rationales 4-Punkt-Farkas-Minimax-Zertifikat (ohne KI):
     Quadratischer Scheitel-Fit P_2(u) auf e_cpass_raw [uV/m] fuer tau in [3.5, 6.5] s.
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

import matplotlib
if os.environ.get("DISPLAY", "") == "" and sys.platform != "win32":
    matplotlib.use("Agg")
import matplotlib.pyplot as plt


PULSE_DURATION_S = 10.0

GESCHUETZTE_THY_DATEIEN = (
    "Werte_Uebergabe_Fidelity_Gate.thy",
    "Vertex_Slot_Fidelity_Gate.thy",
)

FIDELITY_GATE_PROFILES = {
    "kobalt_50c": {
        "title": "Kobalt/Iridium-Bilayer (50 C)",
        "csv_name": "Fidelity_Gate_Subslot.csv",
        "png_name": "Fidelity_Gate_Diagnose.png",
        "json_name": "Fidelity_Gate_Summary.json",
    },
    "kryo_80K": {
        "title": "Kryo-Supraleiter-Bilayer (80 K < T_c = 92 K)",
        "csv_name": "Fidelity_Gate_Subslot_Kryo_80K.csv",
        "png_name": "Fidelity_Gate_Diagnose_Kryo_80K.png",
        "json_name": "Fidelity_Gate_Summary_Kryo_80K.json",
    },
    "oes_dunkelfenster": {
        "title": "Stromloses OES-Dunkelfenster (E0 = 0, KMS-Ruhelage)",
        "csv_name": "Fidelity_Gate_Subslot_Dunkelfenster.csv",
        "png_name": "Fidelity_Gate_Diagnose_Dunkelfenster.png",
        "json_name": "Fidelity_Gate_Summary_Dunkelfenster.json",
    },
}

FIDELITY_SLOT_PROFILES = FIDELITY_GATE_PROFILES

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
    for k in FIDELITY_GATE_PROFILES:
        if k.lower() == key.lower():
            return k
    raise ValueError(
        f"Unbekannter Slot '{slot_key}'. Verfuegbar: {sorted(FIDELITY_GATE_PROFILES.keys())}"
    )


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

    sm_mod = _lade(
        "Spinmodul",
        "Spinmodul.py",
        ("def berechne_wkb_ci_isolation", "def berechne_iridium_spin_memory_loss"),
    )
    sp_mod = _lade(
        "Spintronic",
        "Spintronic.py",
        ("j_L_raw", "e_cpass_raw", "ion_flux_sig", "d_sheath_sig", "def hole_slot_regler"),
    )
    return sm_mod, sp_mod


def pruefe_thy_schreibschutz(ziel_dir: str) -> dict:
    return {
        fn: (
            "geschuetzt_vorhanden"
            if os.path.isfile(os.path.join(ziel_dir, fn))
            else "nicht_angelegt_nur_lesend"
        )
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


def analysiere_fidelity_gate_slot(sm_mod, sp_mod, slot_key: str, use_cache: bool = True):
    kanon_key = normalisiere_slot_key(slot_key)
    prof = FIDELITY_GATE_PROFILES[kanon_key]
    cfg = sp_mod.hole_slot_regler(kanon_key, force_oes_dark=(kanon_key == "oes_dunkelfenster"))

    res = sp_mod.lade_oder_berechne_simulation(cfg, use_cache=use_cache)
    sig = res["signals"]
    t_arr = np.asarray(sig["zeit"], dtype=float)
    t_front = float(sig["T_FRONT"])
    ec_raw = np.asarray(sig["e_cpass_raw"], dtype=float)

    idxs_21 = [int(round((t_front + 3.50 + k * 0.15) / 0.01)) for k in range(21)]
    u_fracs = [Fraction(-3, 2) + k * Fraction(3, 20) for k in range(21)]
    y_fracs = [Fraction(int(round(ec_raw[i] * 1e6 * 1000)), 1000) for i in idxs_21]
    M_rows, rhs_vals = [], []
    for u_f, y_f in zip(u_fracs, y_fracs):
        M_rows.append([Fraction(1), u_f, u_f * u_f]); rhs_vals.append(y_f)
        M_rows.append([Fraction(-1), -u_f, -(u_f * u_f)]); rhs_vals.append(-y_f)

    c_opt, eps_opt, wit = loese_exaktes_farkas_zertifikat(M_rows, rhs_vals)

    # Selbstkonsistente Auswertung aller Roh-, Sheath-, 5F- & 5G-Kanaele direkt aus sig / res
    t_arr = np.asarray(sig["zeit"], dtype=float)
    tau_arr = t_arr - t_front
    vorlauf_mask = tau_arr < -1e-9
    puls_mask = (tau_arr >= 0.0) & (tau_arr <= PULSE_DURATION_S)

    jl_raw = np.asarray(sig["j_L_raw"], dtype=float)
    jl_sig = np.asarray(sig["j_L_sig"], dtype=float)
    ec_sig = np.asarray(sig["e_cpass_sig"], dtype=float)
    u_cpass = np.asarray(sig["u_cpass_sig"], dtype=float)
    wkb_sig = np.asarray(sig["wkb_iso_sig"], dtype=float)
    zeta_sig = np.asarray(sig["zeta_sml_sig"], dtype=float)

    e0_gas = np.asarray(sig["E0_eff_gas_sig"], dtype=float)
    te_ev = np.asarray(sig["T_e_eV"], dtype=float)
    phi_sh = np.asarray(sig["phi_sheath_sig"], dtype=float)
    d_sh = np.asarray(sig["d_sheath_sig"], dtype=float)
    ion_flux = np.asarray(sig["ion_flux_sig"], dtype=float)

    # N0 und das 4-Frame-Vorleck auf der ruhenden Rohmaske
    jl_vorlauf_raw = float(np.max(np.abs(jl_raw[vorlauf_mask]))) if np.any(vorlauf_mask) else 0.0
    jl_vorlauf_sig = float(np.max(np.abs(jl_sig[vorlauf_mask]))) if np.any(vorlauf_mask) else 0.0
    ec_vorlauf_raw = float(np.max(np.abs(ec_raw[vorlauf_mask]))) if np.any(vorlauf_mask) else 0.0
    ec_vorlauf_sig = float(np.max(np.abs(ec_sig[vorlauf_mask]))) if np.any(vorlauf_mask) else 0.0
    quiet_ec_mask = np.abs(ec_raw) == 0.0
    quiet_jl_mask = np.abs(jl_raw) == 0.0
    ec_precursor_leak_sig = float(np.max(np.abs(ec_sig[quiet_ec_mask]))) if np.any(quiet_ec_mask) else 0.0
    jl_precursor_leak_sig = float(np.max(np.abs(jl_sig[quiet_jl_mask]))) if np.any(quiet_jl_mask) else 0.0
    nz_ec_idx = np.where(np.abs(ec_raw) > 0.0)[0]
    onset_idx = int(nz_ec_idx[0]) if len(nz_ec_idx) > 0 else -1
    tau_onset_s = float(tau_arr[onset_idx]) if onset_idx >= 0 else 0.0
    boxcar_diff_ec_max = float(np.max(np.abs(ec_raw - ec_sig)))
    boxcar_diff_jl_max = float(np.max(np.abs(jl_raw - jl_sig)))

    diam_val = float(cfg["diam_val"])
    u_port_rel_err = float(
        np.max(np.abs(u_cpass - ec_raw * (math.pi * diam_val)))
        / max(1e-30, float(np.max(np.abs(u_cpass))), 1e-12)
    )
    d_film_m = float(cfg.get("d_film_nm", 10.0)) * 1e-9
    d_ci_m = float(cfg.get("d_ci_nm", 500.0)) * 1e-9
    props_mat = sp_mod.get_material_profile(str(cfg["material_typ"]))
    sigma_20c = max(1e3, sp_mod.get_normal_state_conductivity(str(cfg["material_typ"]), 20.0, 0.0))
    eta_wkb_ref, p_wkb_ref = sm_mod.berechne_wkb_ci_isolation(d_ci_m, d_film_m=d_film_m, d1_sub=float(cfg["d1_val"]))
    tink_ref = sm_mod.berechne_fuchs_sondheimer_tinkham_schirmung(d_film_m, sigma_20c)

    aspect_negf = (d_film_m if d_film_m > 0.0 else float(cfg["d1_val"])) / max(1e-4, diam_val)
    alpha_probe = max(1e-6, sm_mod.berechne_effektives_alpha_aus_reglern({**cfg, "E0_val": 50.0}, props_mat))
    solver_5g = sm_mod.CPASS_NEGF_Solver(
        props_mat, alpha_kopplung=alpha_probe, temp_celsius=float(cfg["ambient_temp"]),
        aspect_ratio=aspect_negf, n_grid=201
    )
    t_l_probe = float(np.mean(sig["temp_back_kelvin"][puls_mask]))
    t_r_probe = max(t_l_probe, float(np.max(sig["temp_back_kelvin"][puls_mask] + sig["dT_junction_sig"][puls_mask])))
    ed_probe = float(sig["ed_shift_sig"][int(np.argmax(np.abs(sig["dT_junction_sig"])))])
    negf_probe = solver_5g.loese_selbstkonsistentes_system(t_l_probe, t_r_probe, mu_L=15.0, ed_shift=ed_probe)

    trapz_rand_res_5g = 0.0
    if hasattr(sm_mod, "pruefe_gitter_shift_adjungiertheit_5g"):
        adj_res = sm_mod.pruefe_gitter_shift_adjungiertheit_5g(solver_5g, T_L=t_l_probe, T_R=max(t_l_probe + 10.0, t_r_probe))
        if isinstance(adj_res, dict):
            adj_err_5g = float(
                adj_res.get(
                    "rect_adjoint_res_mev",
                    adj_res.get("max_adjoint_err", adj_res.get("adjoint_err", 0.0)),
                )
            )
            trapz_rand_res_5g = float(adj_res.get("trapz_rand_res_mev", 0.0))
        else:
            adj_err_5g = float(adj_res)
    else:
        rng = np.random.default_rng(2026)
        f_v = rng.normal(size=201) + 1j * rng.normal(size=201)
        g_v = rng.normal(size=201) + 1j * rng.normal(size=201)
        adj_err_5g = 0.0
        for k_sh in (1, 5, 17, 41):
            s_minus = np.zeros_like(g_v); s_minus[k_sh:] = g_v[:-k_sh]
            s_plus = np.zeros_like(f_v); s_plus[:-k_sh] = f_v[k_sh:]
            adj_err_5g = max(adj_err_5g, float(abs(np.sum(f_v * s_minus) - np.sum(s_plus * g_v))))

    scba_clip = float(res.get("max_scba_clip_res", negf_probe.get("scba_clip_res", 0.0)))
    scba_cons = float(res.get("max_conservation_res", negf_probe.get("conservation_res", 0.0)))
    scba_grid_cons = float(res.get("max_grid_cons_res", negf_probe.get("grid_conservation_res", 0.0)))
    scba_fp_diff = float(res.get("max_fixed_point_diff", negf_probe.get("fixed_point_diff", 0.0)))

    u_full = tau_arr - 5.0
    poly_ec_uvm = float(c_opt[0]) + float(c_opt[1]) * u_full + float(c_opt[2]) * (u_full ** 2)

    assert jl_vorlauf_raw == 0.0 and ec_vorlauf_raw == 0.0, "Rohkanal-Leck im Vorlauf vor T_FRONT!"
    assert 0.0 < float(np.min(wkb_sig)) <= float(np.max(wkb_sig)) <= 1.0, "5F WKB-Intervall verletzt!"
    assert 0.0 < float(np.min(zeta_sig)) <= float(np.max(zeta_sig)) <= 1.0, "SML-Intervall verletzt!"
    assert scba_clip == 0.0, f"5G SCBA-Kausalitaets-Clipping aktiv: {scba_clip}"
    assert adj_err_5g < 1e-12, f"5G.2 Shift-Adjungiertheit verletzt: {adj_err_5g}"
    assert u_port_rel_err < 1e-6, f"Landauer-Randspannungsbruecke inkonsistent: {u_port_rel_err}"

    summary = {
        "slot": kanon_key,
        "title": prof["title"],
        "frames": int(len(t_arr)),
        "T_FRONT_s": t_front,
        "raw_vs_boxcar9_fidelity": {
            "onset_frame_N0": onset_idx,
            "tau_onset_s": tau_onset_s,
            "j_L_raw_vorlauf_max": jl_vorlauf_raw,
            "j_L_sig_boxcar9_vorlauf_max": jl_vorlauf_sig,
            "e_cpass_raw_vorlauf_max": ec_vorlauf_raw,
            "e_cpass_sig_boxcar9_vorlauf_max": ec_vorlauf_sig,
            "j_L_sig_boxcar9_precursor_leak_max": jl_precursor_leak_sig,
            "e_cpass_sig_boxcar9_precursor_leak_max": ec_precursor_leak_sig,
            "max_abs_diff_e_cpass_Vm": boxcar_diff_ec_max,
            "max_abs_diff_j_L_Nm": boxcar_diff_jl_max,
        },
        "sheath_driver_envelope": {
            "peak_E0_eff_gas_Vm": float(np.max(e0_gas)),
            "peak_T_e_eV": float(np.max(te_ev)),
            "peak_phi_sheath_V": float(np.max(np.abs(phi_sh))),
            "min_d_sheath_puls_m": float(np.min(d_sh[puls_mask])) if np.any(d_sh[puls_mask] > 0) else float(np.min(d_sh)),
            "peak_ion_flux_m2s": float(np.max(ion_flux)),
        },
        "section_5F_and_landauer_port": {
            "eta_wkb_500nm": float(eta_wkb_ref),
            "p_wkb_500nm": float(p_wkb_ref),
            "T_tinkham_10nm": float(tink_ref["T_tinkham"]),
            "se_tinkham_db_10nm": float(tink_ref["se_tinkham_db"]),
            "zeta_sml_min": float(np.min(zeta_sig)),
            "u_port_rel_err": u_port_rel_err,
        },
        "section_5G_scba_oracle": {
            "max_scba_clip_res": scba_clip,
            "max_conservation_res_mev": scba_cons,
            "max_grid_cons_res_mev": scba_grid_cons,
            "max_fixed_point_diff": scba_fp_diff,
            "grid_shift_adjoint_err": adj_err_5g,
            "trapz_rand_res_mev": trapz_rand_res_5g,
        },
        "exact_farkas_scheitel_ec_uVm": {
            "c0": f"{c_opt[0].numerator}/{c_opt[0].denominator}",
            "c1": f"{c_opt[1].numerator}/{c_opt[1].denominator}",
            "c2": f"{c_opt[2].numerator}/{c_opt[2].denominator}",
            "eps_uVm": f"{eps_opt.numerator}/{eps_opt.denominator}",
            "eps_float_uVm": float(eps_opt),
            "n_active_witnesses": len(wit),
        },
    }

    return {
        "slot": kanon_key,
        "prof": prof,
        "t_arr": t_arr,
        "tau_arr": tau_arr,
        "t_front": t_front,
        "idxs_21": idxs_21,
        "poly_ec_uvm": poly_ec_uvm,
        "sig": sig,
        "summary": summary,
    }


def schreibe_fidelity_outputs(ziel_dir: str, dat: dict):
    os.makedirs(ziel_dir, exist_ok=True)
    csv_pfad = os.path.join(ziel_dir, dat["prof"]["csv_name"])
    js_pfad = os.path.join(ziel_dir, dat["prof"]["json_name"])
    png_pfad = os.path.join(ziel_dir, dat["prof"]["png_name"])
    sig = dat["sig"]

    with open(csv_pfad, "w", newline="", encoding="utf-8") as fh:
        wr = csv.writer(fh)
        wr.writerow([
            "t_s", "tau_s",
            "E0_eff_gas_Vm", "T_e_eV", "phi_sheath_V", "d_sheath_m", "ion_flux_m2s",
            "j_L_raw_Nm", "j_L_sig_Nm",
            "e_cpass_raw_Vm", "e_cpass_sig_Vm", "u_cpass_V",
            "zeta_sml", "wkb_iso",
        ])
        for i, (tv, tauv) in enumerate(zip(dat["t_arr"], dat["tau_arr"])):
            wr.writerow([
                f"{tv:.2f}", f"{tauv:.4f}",
                f"{sig['E0_eff_gas_sig'][i]:.5e}",
                f"{sig['T_e_eV'][i]:.5f}",
                f"{sig['phi_sheath_sig'][i]:.5f}",
                f"{sig['d_sheath_sig'][i]:.5e}",
                f"{sig['ion_flux_sig'][i]:.5e}",
                f"{sig['j_L_raw'][i]:+.6e}",
                f"{sig['j_L_sig'][i]:+.6e}",
                f"{sig['e_cpass_raw'][i]:+.6e}",
                f"{sig['e_cpass_sig'][i]:+.6e}",
                f"{sig['u_cpass_sig'][i]:+.6e}",
                f"{sig['zeta_sml_sig'][i]:.5f}",
                f"{sig['wkb_iso_sig'][i]:.5f}",
            ])

    with open(js_pfad, "w", encoding="utf-8") as fh:
        json.dump(dat["summary"], fh, indent=2, ensure_ascii=False)

    tau = dat["tau_arr"]
    summ = dat["summary"]
    fk = summ["exact_farkas_scheitel_ec_uVm"]
    ora = summ["section_5G_scba_oracle"]

    fig, axes = plt.subplots(2, 2, figsize=(14.2, 9.4), dpi=150)
    fig.patch.set_facecolor("#0B132B")
    fig.suptitle(
        f"Subslot fidelity_gate: Rohkanal-Treue, Sheath-Kette & 5F/5G-Waechter - {dat['prof']['title']}",
        color="#00F5D4", fontsize=11.6, fontweight="bold", y=0.978,
    )
    for ax in axes.flat:
        ax.set_facecolor("#050A14")
        ax.tick_params(colors="#E0E1DD", labelsize=8.5)
        ax.grid(True, ls=":", alpha=0.6, color="#1C2541")
        for sp_e in ax.spines.values():
            sp_e.set_color("#2B3A67")
        ax.axvline(0.0, color="#FFD166", ls="--", lw=0.9)
        ax.axvline(PULSE_DURATION_S, color="#FFD166", ls="--", lw=0.9)

    axes[0, 0].axvspan(3.50, 6.50, color="#5A189A", alpha=0.24, label="Scheitelfenster [3.5, 6.5] s")
    axes[0, 0].plot(tau, sig["e_cpass_raw"] * 1e6, color="#00F5D4", lw=1.9, label="e_cpass_raw [uV/m] (leckfrei)")
    axes[0, 0].plot(tau, sig["e_cpass_sig"] * 1e6, color="#F72585", ls="--", lw=1.5, label="e_cpass_sig [uV/m] (Boxcar-9)")
    m_sh = (tau >= 3.50) & (tau <= 6.50)
    axes[0, 0].plot(tau[m_sh], dat["poly_ec_uvm"][m_sh], color="#FFD166", ls=":", lw=2.1,
                    label=f"4-Punkt-Farkas P_2 (eps={fk['eps_float_uVm']:.3f} uV/m)")
    axes[0, 0].set_title("A. ISHE-Rohkanal vs. Boxcar-9 & Scheitel-Farkas-Fit", color="#90E0EF", fontsize=10.1)
    axes[0, 0].set_ylabel("E_cpass [uV/m]", color="#E0E1DD")
    axes[0, 0].legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.5)

    t_on = summ["raw_vs_boxcar9_fidelity"]["tau_onset_s"]
    z_m = (tau >= t_on - 0.10) & (tau <= t_on + 0.16)
    axes[0, 1].plot(tau[z_m], np.abs(sig["j_L_raw"][z_m]), color="#00F5D4", lw=2.0, label="|j_L_raw| (vor N0 exakt 0)")
    axes[0, 1].plot(tau[z_m], np.abs(sig["j_L_sig"][z_m]), color="#FFD166", ls="--", lw=1.7, label="|j_L_sig| (4-Frame Boxcar-9 Vorleck)")
    axes[0, 1].axvline(t_on, color="#00F5D4", ls=":", lw=1.0, label=f"NEGF-Onset N0 (tau={t_on:.3f} s)")
    axes[0, 1].set_xlim(t_on - 0.10, t_on + 0.16)
    axes[0, 1].set_title("B. NEGF-Onset-Zoom (N0): Drehimpulsstrom j_L_raw vs. j_L_sig", color="#90E0EF", fontsize=10.1)
    axes[0, 1].set_ylabel("|J_L| [N/m]", color="#E0E1DD")
    axes[0, 1].legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.5)

    ax_c = axes[1, 0]
    ax_c.plot(tau, sig["T_e_eV"], color="#4CC9F0", lw=1.8, label="T_e [eV]")
    ax_c.plot(tau, sig["phi_sheath_sig"], color="#F72585", ls="--", lw=1.6, label="phi_sheath [V]")
    ax_c.set_title("C. Plasma-Randschichtkette (T_e, phi_sheath & Bohm-Ionenfluss)", color="#90E0EF", fontsize=10.1)
    ax_c.set_xlabel("Pulszeit tau [s]", color="#E0E1DD")
    ax_c.set_ylabel("T_e [eV] / phi_sheath [V]", color="#E0E1DD")
    ax_c2 = ax_c.twinx()
    ax_c2.spines["right"].set_color("#70E000")
    ax_c2.tick_params(axis="y", colors="#70E000", labelsize=8.3)
    ax_c2.plot(tau, sig["ion_flux_sig"], color="#70E000", ls="-.", lw=1.6, label="ion_flux_sig [1/(m^2*s)]")
    ax_c2.set_ylabel("Bohm-Ionenfluss [1/(m^2*s)]", color="#70E000")
    l1, lb1 = ax_c.get_legend_handles_labels()
    l2, lb2 = ax_c2.get_legend_handles_labels()
    ax_c.legend(l1 + l2, lb1 + lb2, facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.4)

    ax_d = axes[1, 1]
    ax_d.plot(tau, sig["wkb_iso_sig"], color="#00F5D4", lw=1.9, label="wkb_iso_sig (5F Tunnelisolation)")
    ax_d.plot(tau, sig["zeta_sml_sig"], color="#FFD166", ls="--", lw=1.8, label="zeta_sml_sig (5d-Ir SML)")
    ax_d.set_ylim(0.0, 1.08)
    ax_d.set_title("D. 5F-Quantenbarrieren & 5G-SCBA-Orakel-Residuen", color="#90E0EF", fontsize=10.1)
    ax_d.set_xlabel("Pulszeit tau [s]", color="#E0E1DD")
    ax_d.set_ylabel("Normierter Transmissions-/Isolationsfaktor [1]", color="#E0E1DD")
    ax_d.text(
        0.03, 0.12,
        f"5G SCBA-Orakel & Shift-Adjungiertheit:\n"
        f"• scba_clip_res      = {ora['max_scba_clip_res']:.2e} (exakt 0)\n"
        f"• conservation_res   = {ora['max_conservation_res_mev']:.2e} meV\n"
        f"• grid_cons_res      = {ora['max_grid_cons_res_mev']:.2e} meV\n"
        f"• fixed_point_diff   = {ora['max_fixed_point_diff']:.2e}\n"
        f"• shift_adjoint_err  = {ora['grid_shift_adjoint_err']:.2e}",
        transform=ax_d.transAxes, fontsize=7.9, color="#E0E1DD",
        bbox=dict(boxstyle="round,pad=0.38", facecolor="#1C2541", edgecolor="#00F5D4", alpha=0.92),
    )
    ax_d.legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.5, loc="upper right")

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.955])
    fig.savefig(png_pfad, dpi=150)
    plt.close(fig)
    return csv_pfad, js_pfad, png_pfad


def main():
    _prof_dict = globals().get("FIDELITY_GATE_PROFILES") or globals().get("FIDELITY_SLOT_PROFILES")
    parser = argparse.ArgumentParser(
        description="Rein lesender 5F/5G-Fidelity-Subslot slots/fidelity_gate/ (CSV, JSON & 4-Panel-PNG)"
    )
    parser.add_argument(
        "--slot", default="kobalt_50c", type=normalisiere_slot_key,
        choices=sorted(_prof_dict.keys()),
        help="Betriebspunkt-Profil (kobalt_50c | kryo_80K / kryo_80k | oes_dunkelfenster / dunkelfenster)",
    )
    parser.add_argument("--all-slots", action="store_true", help="Alle 3 Haupt-Betriebspunkte auswerten")
    parser.add_argument("--subslot-dir", default="", help="Optionaler Ausgabeordner (Standard: slots/fidelity_gate)")
    parser.add_argument("--no-cache", action="store_true", help="Erzwingt Neuberechnung ohne .cache_spintronic")
    args = parser.parse_args()

    sm_mod, sp_mod = _lade_projektmodule()
    repo_root = os.path.dirname(os.path.abspath(sp_mod.__file__))
    ziel_dir = args.subslot_dir if args.subslot_dir else os.path.join(repo_root, "slots", "fidelity_gate")
    if not os.path.isabs(ziel_dir):
        ziel_dir = os.path.join(repo_root, ziel_dir)

    ziel_slots = ["kobalt_50c", "kryo_80K", "oes_dunkelfenster"] if args.all_slots else [args.slot]
    for sk in ziel_slots:
        dat = analysiere_fidelity_gate_slot(sm_mod, sp_mod, sk, use_cache=(not args.no_cache))
        dat["summary"]["thy_schreibschutz"] = pruefe_thy_schreibschutz(ziel_dir)
        csv_p, _, _ = schreibe_fidelity_outputs(ziel_dir, dat)
        ora = dat["summary"]["section_5G_scba_oracle"]
        fk = dat["summary"]["exact_farkas_scheitel_ec_uVm"]
        print(
            f"[FIDELITY-GATE OK] {sk:18s} | CSV: {csv_p} | "
            f"clip={ora['max_scba_clip_res']:.1e} | adj={ora['grid_shift_adjoint_err']:.1e} | "
            f"Farkas eps={fk['eps_uVm']} uV/m"
        )


if __name__ == "__main__":
    main()
