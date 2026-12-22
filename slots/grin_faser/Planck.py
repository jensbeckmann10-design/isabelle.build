#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
MODELL-BRÜCKE & MIKROSKOPISCHES VERTEX-GATE (v5 — 5F + 5G + 5H + BAND 1 + TALBOT):
Datei: Planck.py

Lädt strikt nur Spinmodul.py (niemals Spintronic.py) bei überwachter SHA-256-
Hash-Invarianz und vereint:
  A. Deterministischen rationalen Zertifikats-Löser (Farkas über Q mit eps_col
     für Minimax-Bänder e_i=1 und harte Fidelity-Schranken e_i=0)
  B. CPython-Zusatz zu Spinmodul.py aus Chiral_Magneto_CPASS.thy (Band 1 / 2B):
     Ungeklemmte Pauli-Bose-Kausalität, polfreie 1D-Dyson-Resolvente auf ganz R
     inkl. (800/628701)^2-Schranke, T_L=0-Guard, 950-K-Gitterguard & Landauer-Port
  C. Annahmenfreien Python-Vertex für Baustein 5H (Vertex_Slot_Planck_Airy_5H.thy:
     alle 25 OUTPUT_CERT-Felder + 4-Pt-Farkas eps = 6833/37400 %) & spalten-
     synchronen 10-Kanal-Auswerter (PLANCK_5H_CSV_COLUMNS)
  D. Annahmenfreien Python-Vertex für Talbot-Sheath (Vertex_Slot_Talbot_Sheath.thy:
     alle 13 OUTPUT_CERT-Felder + 112-T-Dyson-Polschutz + 5H-Airy-Kopplung)
  E. Vollständiges 8-Panel-Diagnose-Dashboard (Planck_Quanten_Bruecke.png)
=============================================================================
"""

import argparse
import hashlib
import importlib.util
import json
import math
import os
import sys
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
from scipy.special import j1, jn_zeros

try:
    import sympy as _sympy
    HAS_SYMPY = True
except ImportError:
    _sympy = None
    HAS_SYMPY = False

import matplotlib
if os.environ.get("DISPLAY", "") == "" and sys.platform != "win32":
    matplotlib.use("Agg")
import matplotlib.pyplot as plt


def _datei_sha256(pfad: str) -> str:
    if not pfad or not os.path.isfile(pfad):
        return "missing"
    h = hashlib.sha256()
    with open(pfad, "rb") as fb:
        while True:
            chunk = fb.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _lade_spinmodul():
    """Lädt Spinmodul.py rein lesend aus Skriptordner, cwd oder Elternpfaden."""
    basis = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    suchordner = []
    for d in (basis, os.getcwd(), os.path.dirname(basis), os.path.dirname(os.path.dirname(basis))):
        ad = os.path.abspath(d)
        if os.path.isdir(ad) and ad not in suchordner:
            suchordner.append(ad)

    pflicht = (
        "berechne_wkb_ci_isolation",
        "berechne_quantenport_landauer_bruecke",
        "pruefe_gitter_shift_adjungiertheit_5g",
    )
    for ordner in suchordner:
        for datei in ("Spinmodul.py", "Spinmodul-v4.py"):
            pfad = os.path.join(ordner, datei)
            if os.path.isfile(pfad):
                spec = importlib.util.spec_from_file_location("Spinmodul", pfad)
                mod = importlib.util.module_from_spec(spec)
                sys.modules["Spinmodul"] = mod
                spec.loader.exec_module(mod)
                if all(hasattr(mod, attr) for attr in pflicht):
                    return mod, os.path.abspath(pfad)
    raise FileNotFoundError(
        f"Aktuelles Spinmodul.py (mit 5F & 5G) in keinem Suchpfad gefunden: {suchordner}"
    )


sm, SPINMODUL_PFAD = _lade_spinmodul()
SPINMODUL_BOOT_SHA256 = _datei_sha256(SPINMODUL_PFAD)

KOBALT_BILAYER_REFERENZ = {
    "density": 8900.0,
    "cp": 420.0,
    "alpha_v": 3.6e-5,
    "t_melt": 1495.0,
    "gamma_mech": 0.15,
    "d_atomic": 2.034e-10,
    "v_sound": 4720.0,
    "tau_ph": 2.0e-12,
    "omega_ph": 5.5e13,
    "theta_sh": 0.02,
    "Ku": 4.5e5,
    "Ms": 1.4e6,
    "t_curie": 1115.0,
    "lambda_sd": 38.0e-9,
}

CPASS_E0_SCALE_VM = 1.444e5   # 1 Regler-Einheit E0 in [V/m] (E0=50 -> 7.22 MV/m)
CPASS_LAMBDA_M = 0.10         # Trägerwellenlänge lambda [m] (k_wave = 2*pi/lambda = 62.832 1/m)
CPASS_DIAM_M = 0.30           # Scheibendurchmesser D [m] (R = 0.15 m -> k_wave * R = 3*pi)
PULSE_DURATION_S = 10.0

# Kanonische Spalten-Verträge für die Subslot-Brücke zu Lissajous_Hysterese_Pruefung.py
PLANCK_5H_CSV_COLUMNS = (
    "t_s", "tau_s", "E0_eff_gas_Vm", "B_total_T", "b_phonon_sig_T", "b_phonon_masked_T",
    "n_eff_5H", "theta_eff_deg", "eta_airy_5H", "Z_wave_5H_ohm",
)

TALBOT_SHEATH_CSV_COLUMNS = (
    "t_s", "tau_s", "fenster_typ",
    "vf_eddy_ms", "v_akust_tot_ms", "v_akust_hydro_ms",
    "B_ph_unclamped_T", "B_ph_clamped_50T", "B_ph_akust_tot_T", "B_ph_akust_hydro_T",
    "B_total_sig_T", "d_sheath0_m", "d_sheath_pinched_m", "pinch_faktor",
    "talbot_sheath_ratio", "E_ion0_eV", "E_ion_mirror_eV",
    "ed_shift_meV", "zeeman_meV", "dyson_gap_meV",
)

FRONT_BACK_CSV_COLUMNS = (
    "t_s", "tau_s", "d1_eff_m", "j_front", "j_back", "db_sig_dB",
    "T_amp_helmholtz", "S_amp_helmholtz", "T_front_K", "T_back_K",
    "dT_slab_mK", "dT_junction_uK", "wkb_iso", "u_cpass_V",
)


# =============================================================================
# A. DETERMINISTISCHER ZERTIFIKATS-LÖSER (FARKAS ÜBER Q MIT EPS_COL)
# =============================================================================
def loese_exaktes_farkas_zertifikat(M_rows, rhs_vals, eps_col=None):
    """
    Deterministischer Zertifikats-Löser ohne Kombinatorik-Suche:
        min eps   u.d.N.   M_i . c + e_i * eps >= rhs_i  (i = 0..m-1),  eps >= 0
    - e_i = 1 (Standard): beidseitige oder einseitige Minimax-Fehlerzeile
    - e_i = 0           : harte physikalische Fidelity-Nebenbedingung ohne Schlupf
    Liefert exakt als Fraction: (c_opt, eps_opt, witnesses=[(row_idx, y_i), ...]).
    """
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
        raise RuntimeError(f"HiGHS fand keine Lösung: {res.message}")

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
            assert sum(y * e_vec[i] for i, y in wit) <= 1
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
    raise RuntimeError("Kein Fixpunkt im rationalen Farkas-Löser erreicht.")


# =============================================================================
# B. BAND-1-ZUSATZ FÜR SPINMODUL.PY (CHIRAL_MAGNETO_CPASS.THY / BAUSTEIN 1 & 2B)
# =============================================================================
def im_sigma_ph_born(E_mev, mu_mev, hw0_mev, T_L, T_R, W_mev, t_hop_mev=920.92):
    """Strikte Kausalität (< 0) im offenen Band mit W > 0; exakt 0.0 am Rand/außen."""
    E_arr, W_arr = np.broadcast_arrays(
        np.asarray(E_mev, dtype=float),
        np.asarray(W_mev, dtype=float),
    )
    in_band = (E_arr > 0.0) & (E_arr < 4.0 * t_hop_mev) & (W_arr > 0.0)
    if T_L < 0.0 or T_R <= 0.0 or hw0_mev <= 0.0 or not np.any(in_band):
        out = np.zeros_like(E_arr, dtype=float)
        return float(out) if out.ndim == 0 else out

    dE_f = E_arr - hw0_mev - mu_mev
    kT_L = sm.KB_MEV_K * T_L
    if kT_L == 0.0:
        one_minus_f = np.where(dE_f > 0.0, 1.0, np.where(dE_f < 0.0, 0.0, 0.5))
    else:
        limit_L = 500.0 * kT_L
        x = (
            np.clip(dE_f / kT_L, -500.0, 500.0)
            if not np.isfinite(limit_L)
            else np.clip(dE_f, -limit_L, limit_L) / kT_L
        )
        one_minus_f = 1.0 / (1.0 + np.exp(-x))

    kT_R = sm.KB_MEV_K * T_R
    exp_arg_R = 500.0 if kT_R <= hw0_mev / 500.0 else min(hw0_mev / kT_R, 500.0)
    n_w = 1.0 / math.expm1(exp_arg_R)

    im_sig = np.where(in_band, -0.5 * W_arr * (one_minus_f + n_w), 0.0)
    return float(im_sig) if im_sig.ndim == 0 else im_sig


def tight_binding_1d_lead_and_dyson(E_mev, t_hop_mev, ed_mev, delta_z_mev, im_sig_ph_mev, spin=+1):
    """Liefert (Re_Sigma_L, Gamma_L, abs_G_sq) polfrei ohne 1e-6-Außenbandklemmung."""
    E_arr = np.asarray(E_mev, dtype=float)
    x = (E_arr - 2.0 * t_hop_mev) / (2.0 * t_hop_mev)
    in_band = (E_arr > 0.0) & (E_arr < 4.0 * t_hop_mev)

    rad_out = np.sqrt(np.maximum(0.0, x ** 2 - 1.0))
    re_sig_L = np.where(
        in_band,
        0.5 * (E_arr - 2.0 * t_hop_mev),
        0.5 * (E_arr - 2.0 * t_hop_mev) - np.where(x >= 1.0, 1.0, -1.0) * t_hop_mev * rad_out,
    )
    gamma_L = np.where(in_band, 2.0 * t_hop_mev * np.sqrt(np.maximum(0.0, 1.0 - x ** 2)), 0.0)

    h_dot = 2.0 * t_hop_mev + ed_mev - 0.5 * spin * delta_z_mev
    dE = E_arr - h_dot - re_sig_L
    gam = 0.5 * gamma_L - np.asarray(im_sig_ph_mev, dtype=float)
    abs_g_sq = 1.0 / (dE ** 2 + gam ** 2)

    if np.ndim(E_mev) == 0:
        return float(re_sig_L), float(gamma_L), float(abs_g_sq)
    return re_sig_L, gamma_L, abs_g_sq


def pruefe_band1_spinmodul_zusatz() -> dict:
    """Prüft alle Band-1-/2B-Invarianten aus Chiral_Magneto_CPASS.thy ohne Spinmodul-Mutation."""
    if HAS_SYMPY:
        W_s, f_s, n_s, E_s, t_s, ed_s, dZ_s = _sympy.symbols("W f_Emw n_w E t_hop ed Delta_Z", real=True)
        im_raw = (-W_s * (1 - f_s) * (1 + n_s) - W_s * f_s * n_s) / 2
        im_short = -W_s / 2 * (1 - f_s + n_s)
        assert _sympy.simplify(im_raw - im_short) == 0

        h_dot_up = 2 * t_s + ed_s - _sympy.Rational(1, 2) * dZ_s
        re_sig_l = (E_s - 2 * t_s) / 2
        assert _sympy.simplify((E_s - h_dot_up - re_sig_l) - ((E_s - 2 * t_s) / 2 - ed_s + dZ_s / 2)) == 0

    t_hop_q = Fraction(23023, 25)
    ed_q = Fraction(-135, 1)
    dZ_q = Fraction(7, 80)
    dyson_ceiling_q = Fraction(800, 628701) ** 2
    assert Fraction(1, 1) / ((t_hop_q - abs(ed_q - Fraction(1, 2) * dZ_q)) ** 2) == dyson_ceiling_q

    t_hop, hw0, mu_L, ed_shift, dZ = float(t_hop_q), 36.20, 15.0, -135.0, float(dZ_q)

    im_kms = im_sigma_ph_born(20.0, mu_L, hw0, 323.15, 323.15, W_mev=1.0, t_hop_mev=t_hop)
    re_kms, gam_kms, g2_kms = tight_binding_1d_lead_and_dyson(20.0, t_hop, ed_shift, dZ, im_kms, spin=+1)
    assert np.isclose(im_kms, -0.3102918635984535, rtol=0.0, atol=1e-15)
    assert np.isclose(re_kms, -910.92) and np.isclose(gam_kms, 270.6909677104132)
    assert np.isclose(g2_kms, 1.611898532571078e-6, rtol=1e-14, atol=0.0)

    im_pump = im_sigma_ph_born(51.2, mu_L, hw0, 323.15, 443.15, W_mev=1.0, t_hop_mev=t_hop)
    re_pump, gam_pump, g2_pump = tight_binding_1d_lead_and_dyson(51.2, t_hop, ed_shift, dZ, im_pump, spin=+1)
    assert np.isclose(im_pump, -0.5663732887317157, rtol=0.0, atol=1e-15)
    assert np.isclose(re_pump, -895.32) and np.isclose(gam_pump, 431.25743587792196)
    assert np.isclose(g2_pump, 1.600613883353015e-6, rtol=1e-14, atol=0.0)

    for E_out in (0.0, -20.0, -144.80):
        im_out = im_sigma_ph_born(E_out, mu_L, hw0, 323.15, 443.15, W_mev=0.0, t_hop_mev=t_hop)
        _, gam_out, g2_out = tight_binding_1d_lead_and_dyson(E_out, t_hop, ed_shift, dZ, im_out, spin=+1)
        assert im_out == 0.0 and gam_out == 0.0 and np.isfinite(g2_out)
        assert 0.0 < g2_out <= float(dyson_ceiling_q) * (1.0 + 1e-15)

    with np.errstate(all="raise"):
        im_tl0_thresh = im_sigma_ph_born(51.2, mu_L, hw0, 0.0, 443.15, W_mev=1.0, t_hop_mev=t_hop)
        im_tl0_sub = im_sigma_ph_born(20.0, mu_L, hw0, 0.0, 443.15, W_mev=1.0, t_hop_mev=t_hop)
        im_tl0_sup = im_sigma_ph_born(80.0, mu_L, hw0, 0.0, 443.15, W_mev=1.0, t_hop_mev=t_hop)
        im_tl_neg = im_sigma_ph_born(51.2, mu_L, hw0, -5.0, 443.15, W_mev=1.0, t_hop_mev=t_hop)
        assert np.isclose(im_tl0_thresh, im_pump, rtol=0.0, atol=1e-15)
        assert im_tl0_sup < im_tl0_thresh < im_tl0_sub < 0.0
        assert im_tl_neg == 0.0

    # Live-Querprüfung gegen Spinmodul.py (KMS, 2B-Gitterguard 950 K, 5G.2 & Landauer-Port)
    sol_201 = sm.CPASS_NEGF_Solver(KOBALT_BILAYER_REFERENZ, alpha_kopplung=5.0, aspect_ratio=10e-9 / 0.3, n_grid=201)
    dE_0 = sol_201.dE
    kms_live = sol_201.loese_selbstkonsistentes_system(323.15, 323.15, mu_L=15.0, ed_shift=-135.0)
    pump_live = sol_201.loese_selbstkonsistentes_system(323.15, 443.15, mu_L=15.0, ed_shift=-135.0)
    assert abs(kms_live["I_s_mev"]) < 1e-13 and kms_live["scba_clip_res"] == 0.0
    assert -pump_live["I_s_mev"] > 0.0 and pump_live["scba_clip_res"] == 0.0

    port_live = sm.berechne_quantenport_landauer_bruecke(pump_live["I_s_mev"], sol_201.d_atomic, ist_hexagonal=True)
    assert port_live["rel_port_abw"] < 1e-15 and port_live["doppel_hbar_faktor"] > 1e33

    adj_5g = sm.pruefe_gitter_shift_adjungiertheit_5g(sol_201, T_L=323.15, T_R=443.15)
    assert adj_5g["rect_adjoint_res_mev"] < 1e-15

    ht_live = sol_201.loese_selbstkonsistentes_system(950.0, 980.0, mu_L=15.0, ed_shift=-135.0)
    assert ht_live["grid_expanded"] is True and ht_live["grid_n_pts"] == 259
    assert abs(sol_201.dE - dE_0) < 1e-13

    return {
        "sympy_checked": HAS_SYMPY,
        "dyson_ceiling_exact": "640000/395264947401",
        "kms_abs_I_s_mev": abs(kms_live["I_s_mev"]),
        "rect_adjoint_res_mev": adj_5g["rect_adjoint_res_mev"],
        "landauer_rel_port_abw": port_live["rel_port_abw"],
        "high_temp_950K_n_pts": ht_live["grid_n_pts"],
    }


# =============================================================================
# C. BAUSTEIN 5H: AIRY-BEUGUNG, SPALTEN-AUSWERTER & VERTEX_SLOT_PLANCK_AIRY_5H
# =============================================================================
def berechne_eta_airy(x_bessel):
    """
    Exakter Fraunhofer-Airy-Flächenmittelfaktor über die Kreisscheibe:
        eta_airy(x) = |2 * J_1(x) / x| in [0, 1],   lim_{x -> 0} eta_airy(x) = 1.
    """
    x_arr = np.abs(np.asarray(x_bessel, dtype=float))
    skalar = (x_arr.ndim == 0)
    x_1d = np.atleast_1d(x_arr)
    out = np.ones_like(x_1d, dtype=float)
    mask = x_1d > 1e-9
    if np.any(mask):
        out[mask] = np.abs(2.0 * j1(x_1d[mask]) / x_1d[mask])
    return float(out[0]) if skalar else out.reshape(x_arr.shape)


def berechne_eb_winkelkopplung_5h(
    theta_deg,
    E_feld_Vm,
    B_ext_T=0.0,
    lambda_m=CPASS_LAMBDA_M,
    diam_m=CPASS_DIAM_M,
    pol_mode="chiral45",
):
    """Parameterfreie amplitudenabhängige E/B-Winkelkopplung (Baustein 5H)."""
    th0_clamped = float(np.clip(theta_deg, 0.0, 89.5))
    th0_rad = math.radians(th0_clamped)
    R_disk = max(1e-6, float(diam_m) / 2.0)
    k_wave = (2.0 * math.pi) / max(1e-9, float(lambda_m))
    omega_rf = sm.C_LIGHT * k_wave

    E_abs = max(0.0, float(E_feld_Vm))
    B_ext = max(0.0, float(B_ext_T))
    a_E = (sm.E_CHARGE * E_abs) / (sm.M_ELEC * omega_rf * sm.C_LIGHT)

    B_wave0 = E_abs / sm.C_LIGHT
    B_tot0_sq = (B_wave0 ** 2) + (B_ext ** 2)
    if B_tot0_sq <= 1e-36:
        xi_eb = 1.0 if B_ext <= 0.0 else 0.0
    else:
        xi_eb = B_wave0 / math.sqrt(B_tot0_sq)

    n_eff = math.sqrt(1.0 + (a_E ** 2) + max(0.0, 1.0 - (xi_eb ** 2)))
    sin_th_eff = math.sin(th0_rad) / n_eff
    cos_th_eff = math.sqrt(max(1e-12, 1.0 - (sin_th_eff ** 2)))
    th_eff_rad = math.asin(min(1.0, max(0.0, sin_th_eff)))

    x_airy = k_wave * R_disk * sin_th_eff
    eta_airy = berechne_eta_airy(x_airy)

    B_wave_disk = B_wave0 * eta_airy
    B_disk_tot = math.sqrt((B_wave_disk ** 2) + (B_ext ** 2))
    if E_abs <= 1e-30 and B_ext <= 1e-30:
        eb_ratio = sm.C_LIGHT / max(1e-9, eta_airy)
    elif B_disk_tot <= 1e-30:
        eb_ratio = sm.C_LIGHT * 1e6
    else:
        eb_ratio = E_abs / B_disk_tot

    z_eb_base = sm.MU_0 * eb_ratio
    pol_key = str(pol_mode).upper()
    if pol_key == "TE":
        z_wave = z_eb_base / cos_th_eff
    elif pol_key == "TM":
        z_wave = z_eb_base * cos_th_eff
    else:
        z_wave = z_eb_base

    return {
        "theta_0_deg": float(theta_deg),
        "theta_eff_deg": math.degrees(th_eff_rad),
        "n_eff": float(n_eff),
        "a_E": float(a_E),
        "xi_EB": float(xi_eb),
        "x_airy": float(x_airy),
        "eta_airy": float(eta_airy),
        "sin_theta_eff": float(sin_th_eff),
        "cos_theta_eff": float(cos_th_eff),
        "B_wave_disk_T": float(B_wave_disk),
        "B_disk_total_T": float(B_disk_tot),
        "E_over_B_disk_ms": float(eb_ratio),
        "Z_wave_ohm": float(z_wave),
    }


def berechne_tinkham_winkel_schirmung_5h(d_film_m, sigma_bulk, theta_eff_deg=0.0, l_mfp_m=22.0e-9):
    """TE/TM-Winkelaufspaltung der Tinkham-G_0-Dünnschichtschirmung unter theta_eff(E, B)."""
    basis = sm.berechne_fuchs_sondheimer_tinkham_schirmung(d_film_m, sigma_bulk, l_mfp_m=l_mfp_m)
    th_rad = math.radians(float(np.clip(theta_eff_deg, 0.0, 89.5)))
    cos_th = max(1e-6, math.cos(th_rad))
    kopplung_0 = 2.0 * sm.ALPHA_QED * basis["G_over_G0"]

    t_te = 1.0 / ((1.0 + (kopplung_0 / cos_th)) ** 2)
    t_tm = 1.0 / ((1.0 + (kopplung_0 * cos_th)) ** 2)
    t_chiral = 0.5 * (t_te + t_tm)

    return {
        **basis,
        "theta_eff_deg": float(theta_eff_deg),
        "T_tinkham_TE": float(t_te),
        "T_tinkham_TM": float(t_tm),
        "T_tinkham_chiral45": float(t_chiral),
        "se_tinkham_TE_db": float(-10.0 * math.log10(max(1e-30, t_te))),
        "se_tinkham_TM_db": float(-10.0 * math.log10(max(1e-30, t_tm))),
        "se_tinkham_chiral45_db": float(-10.0 * math.log10(max(1e-30, t_chiral))),
    }


def evaluiere_planck_5h_spalten(
    t_arr,
    t_front: float,
    e0_eff_gas_arr,
    b_total_arr,
    b_phonon_sig_arr,
    theta_deg: float = 45.0,
    lambda_m: float = CPASS_LAMBDA_M,
    diam_m: float = CPASS_DIAM_M,
    pulse_duration_s: float = PULSE_DURATION_S,
) -> dict:
    """
    Zustandsfreier 10-Spalten-Auswerter exakt nach PLANCK_5H_CSV_COLUMNS
    (Planck_Airy_5H_Subslot.py) für die Übergabe an Lissajous_Hysterese_Pruefung.py,
    ohne dass Planck.py Spintronic.py importieren muss.
    """
    t_np = np.asarray(t_arr, dtype=float)
    tau_np = t_np - float(t_front)
    e0_np = np.asarray(e0_eff_gas_arr, dtype=float)
    bt_np = np.asarray(b_total_arr, dtype=float)
    bp_np = np.asarray(b_phonon_sig_arr, dtype=float)

    puls_mask = (tau_np >= 0.0) & (tau_np <= float(pulse_duration_s))
    vorlauf_mask = tau_np < -1e-9
    nachlauf_mask = tau_np > float(pulse_duration_s) + 1e-9
    bp_masked = np.where(puls_mask, bp_np, 0.0)

    n_eff_arr = np.empty_like(t_np)
    th_eff_arr = np.empty_like(t_np)
    eta_airy_arr = np.empty_like(t_np)
    z_wave_arr = np.empty_like(t_np)

    for i, (ev, bv) in enumerate(zip(e0_np, bt_np)):
        p5h = berechne_eb_winkelkopplung_5h(
            theta_deg, float(ev), B_ext_T=float(bv), lambda_m=lambda_m, diam_m=diam_m
        )
        n_eff_arr[i] = p5h["n_eff"]
        th_eff_arr[i] = p5h["theta_eff_deg"]
        eta_airy_arr[i] = p5h["eta_airy"]
        z_wave_arr[i] = p5h["Z_wave_ohm"]

    assert float(np.min(n_eff_arr)) >= 1.0 - 1e-12
    assert float(np.max(np.abs(bp_masked[vorlauf_mask | nachlauf_mask]))) == 0.0

    spalten = {
        "t_s": t_np,
        "tau_s": tau_np,
        "E0_eff_gas_Vm": e0_np,
        "B_total_T": bt_np,
        "b_phonon_sig_T": bp_np,
        "b_phonon_masked_T": bp_masked,
        "n_eff_5H": n_eff_arr,
        "theta_eff_deg": th_eff_arr,
        "eta_airy_5H": eta_airy_arr,
        "Z_wave_5H_ohm": z_wave_arr,
    }
    assert tuple(spalten.keys()) == PLANCK_5H_CSV_COLUMNS

    r_starr = berechne_eb_winkelkopplung_5h(theta_deg, 1.0, B_ext_T=0.0, lambda_m=lambda_m, diam_m=diam_m)
    eta_peak = float(np.max(eta_airy_arr[puls_mask])) if np.any(puls_mask) else r_starr["eta_airy"]
    return {
        "columns": spalten,
        "column_names": PLANCK_5H_CSV_COLUMNS,
        "eta_airy_starr": r_starr["eta_airy"],
        "peak_eta_airy_puls": eta_peak,
        "airy_collimation_gain": eta_peak / max(1e-12, r_starr["eta_airy"]),
        "plateau_50T_frames": int(np.sum(np.isclose(bp_np[puls_mask], 50.0, atol=1e-6))),
        "boxcar9_vorlauf_leak_T": float(np.max(np.abs(bp_np[vorlauf_mask]))) if np.any(vorlauf_mask) else 0.0,
        "boxcar9_nachlauf_leak_T": float(np.max(np.abs(bp_np[nachlauf_mask]))) if np.any(nachlauf_mask) else 0.0,
        "masked_dark_max_T": float(np.max(np.abs(bp_masked[vorlauf_mask | nachlauf_mask]))),
    }


# Exakte Schicht-2-Übergabewerte aus Werte_Uebergabe_Planck_Airy_5H.thy
AIRY_5H_Y_21_PCT = tuple(Fraction(s) for s in (
    "6003/500", "243/20", "2471/200", "629/50", "3197/250",
    "3239/250", "3269/250", "263/20", "13189/1000", "13207/1000",
    "13213/1000", "13209/1000", "2639/200", "13161/1000", "13097/1000",
    "12987/1000", "1602/125", "12569/1000", "1529/125", "5897/500", "5623/500",
))

INPUT_VARS_PLANCK_5H = {
    "TOOL_ID": "vertex_planck_airy_5h_kobalt",
    "p5h_lp_airy": {
        "reg_c0": Fraction(1877609, 140250),
        "reg_c1": Fraction(-7379, 37400),
        "reg_c2": Fraction(-3953, 2244),
        "reg_eps": Fraction(6833, 37400),
    },
    "p5h_a_E_ref": Fraction(9, 40),
    "p5h_B_w0_T": Fraction(3, 125),
    "p5h_B_ext_mT_T": Fraction(1, 20),
    "p5h_B_ext_cap_T": Fraction(50, 1),
    "p5h_sin_th45_rat": Fraction(707, 1000),
    "p5h_cos_eff_rat": Fraction(17, 20),
    "p5h_mu_0_rat": Fraction(6283, 5000000000),
    "p5h_c_light_rat": Fraction(299792458, 1),
    "p5h_E_ref_Vm": Fraction(7220000, 1),
    "p5h_eta_starr": Fraction(159, 5000),
    "p5h_eta_50mT": Fraction(1279, 10000),
    "p5h_N1_front": 47,
    "p5h_N2_end": 1047,
    "p5h_i_mid": 547,
}


def _kapitza_divider_q(d1: Fraction, active_zone: Fraction) -> Fraction:
    return active_zone / (d1 + active_zone)


def _eb_xi_sq_q(b_w0: Fraction, b_ext: Fraction) -> Fraction:
    return _kapitza_divider_q(b_ext * b_ext, b_w0 * b_w0)


def _fuchs_sondheimer_G_sq_q(sigma0: Fraction, l_mfp: Fraction, d_film: Fraction) -> Fraction:
    return (sigma0 * d_film) * _kapitza_divider_q(Fraction(3, 8) * l_mfp, d_film)


def _tinkham_G0_trans_q(alpha_qed: Fraction, g_0: Fraction, g_sq: Fraction) -> Fraction:
    return Fraction(1, 1) / ((Fraction(1, 1) + Fraction(2, 1) * alpha_qed * (g_sq / g_0)) ** 2)


def eval_vertex_planck_airy_5h(reg: dict) -> dict:
    """1:1-Abbildung von eval_vertex_planck_airy_5h aus Vertex_Slot_Planck_Airy_5H.thy."""
    bw0 = reg["p5h_B_w0_T"]
    bmT = reg["p5h_B_ext_mT_T"]
    b50 = reg["p5h_B_ext_cap_T"]
    ae = reg["p5h_a_E_ref"]
    sth0 = reg["p5h_sin_th45_rat"]
    ceff = reg["p5h_cos_eff_rat"]
    mu0 = reg["p5h_mu_0_rat"]
    cl = reg["p5h_c_light_rat"]
    eref = reg["p5h_E_ref_Vm"]
    est = reg["p5h_eta_starr"]
    e5h = reg["p5h_eta_50mT"]
    n1, n2, imid = int(reg["p5h_N1_front"]), int(reg["p5h_N2_end"]), int(reg["p5h_i_mid"])

    neff_sq_q = Fraction(1, 1) + (ae * ae) + _kapitza_divider_q(bw0 * bw0, bmT * bmT)
    sin_eff_sq_q = (sth0 * sth0) / neff_sq_q
    cos_eff_sq_q = Fraction(1, 1) - sin_eff_sq_q
    neff_f = math.sqrt(float(neff_sq_q))
    sin_eff_f = float(sth0) / neff_f
    cos_eff_f = math.sqrt(float(cos_eff_sq_q))

    alpha_q = Fraction(1, 137)
    g0_q = Fraction(1937, 25000000)
    gsq_q = _fuchs_sondheimer_G_sq_q(Fraction(16000000), Fraction(22), Fraction(10))
    tink_0 = _tinkham_G0_trans_q(alpha_q, g0_q, gsq_q)
    tink_te = _tinkham_G0_trans_q(alpha_q, g0_q, gsq_q / ceff)
    tink_tm = _tinkham_G0_trans_q(alpha_q, g0_q, gsq_q * ceff)
    tink_ch45 = Fraction(1, 2) * tink_te + Fraction(1, 2) * tink_tm

    def _hp(idx: int) -> Fraction:
        return b50 if (n1 <= idx <= n2) else Fraction(0)

    def _boxcar9(idx: int) -> Fraction:
        return sum((_hp(max(0, idx + d)) for d in range(-4, 5)), Fraction(0)) / Fraction(9)

    def _masked_boxcar9(idx: int) -> Fraction:
        return _boxcar9(idx) if (n1 <= idx <= n2) else Fraction(0)

    def _wkb_yield(kappa_nm: float, d_ci_nm: float, eta_q: Fraction) -> float:
        p_wkb = 0.0 if (2.0 * kappa_nm * d_ci_nm) >= 700.0 else math.exp(-2.0 * kappa_nm * d_ci_nm)
        return (1.0 - p_wkb) * float(eta_q)

    return {
        "out_5h_lp_c0": reg["p5h_lp_airy"]["reg_c0"],
        "out_5h_lp_c2": reg["p5h_lp_airy"]["reg_c2"],
        "out_5h_lp_eps": reg["p5h_lp_airy"]["reg_eps"],
        "out_xi_sq_vac": _eb_xi_sq_q(bw0, Fraction(0)),
        "out_xi_sq_50mT": _eb_xi_sq_q(bw0, bmT),
        "out_xi_sq_50T": _eb_xi_sq_q(bw0, b50),
        "out_n_eff_sq_50mT_q": neff_sq_q,
        "out_sin_eff_sq_50mT_q": sin_eff_sq_q,
        "out_cos_eff_sq_50mT_q": cos_eff_sq_q,
        "out_n_eff_50mT": neff_f,
        "out_sin_eff_50mT": sin_eff_f,
        "out_cos_eff_50mT": cos_eff_f,
        "out_tink_0deg": tink_0,
        "out_tink_TE": tink_te,
        "out_tink_TM": tink_tm,
        "out_tink_chiral45": tink_ch45,
        "out_Z0_ref": mu0 * cl,
        "out_Z_eb_airy_vac": mu0 * (eref / ((eref / cl) * est)),
        "out_Z_eb_50T": mu0 * (eref / b50),
        "out_yield_2nm_starr": _wkb_yield(3.5, 2.0, est),
        "out_yield_2nm_5h": _wkb_yield(3.5, 2.0, e5h),
        "out_yield_500nm_5h": _wkb_yield(3.5, 500.0, e5h),
        "out_hat_pre": _hp(n1 - 4),
        "out_boxcar_pre_leak": _boxcar9(n1 - 4),
        "out_masked_pre": _masked_boxcar9(n1 - 4),
        "out_boxcar_plateau": _boxcar9(imid),
        "out_boxcar_post_leak": _boxcar9(n2 + 4),
        "out_masked_post": _masked_boxcar9(n2 + 4),
    }


def execute_task_planck_airy_5h() -> dict:
    """Annahmenfreier Python-Hauptsatz analog zu theorem execute_task in Vertex_Slot_Planck_Airy_5H.thy."""
    out = eval_vertex_planck_airy_5h(INPUT_VARS_PLANCK_5H)

    # Alle 22 Beweisziele aus Vertex_Slot_Planck_Airy_5H.thy
    assert out["out_5h_lp_c0"] > Fraction(13, 1)
    assert out["out_5h_lp_c2"] < Fraction(0, 1)
    assert out["out_5h_lp_eps"] == Fraction(6833, 37400)
    assert Fraction(0, 1) < out["out_5h_lp_eps"] < Fraction(1, 5)
    assert out["out_xi_sq_vac"] == Fraction(1, 1)
    assert Fraction(0, 1) < out["out_xi_sq_50mT"] < Fraction(1, 1)
    assert (Fraction(1, 1) - out["out_xi_sq_50mT"]) < (Fraction(1, 1) - out["out_xi_sq_50T"])
    assert out["out_n_eff_sq_50mT_q"] > Fraction(1, 1) and out["out_n_eff_50mT"] > 1.0
    assert 0.0 < out["out_sin_eff_50mT"] < 0.707
    assert 0.0 < out["out_cos_eff_50mT"] < 1.0
    assert out["out_sin_eff_sq_50mT_q"] + out["out_cos_eff_sq_50mT_q"] == Fraction(1, 1)
    assert np.isclose(out["out_sin_eff_50mT"] ** 2 + out["out_cos_eff_50mT"] ** 2, 1.0, rtol=0.0, atol=1e-15)
    assert Fraction(0, 1) < out["out_tink_TE"] < out["out_tink_0deg"] < out["out_tink_TM"] < Fraction(1, 1)
    assert out["out_tink_TE"] <= out["out_tink_chiral45"] <= out["out_tink_TM"]
    assert out["out_Z0_ref"] < out["out_Z_eb_airy_vac"]
    assert Fraction(0, 1) < out["out_Z_eb_50T"] < Fraction(1, 1)
    assert 0.0 < out["out_yield_2nm_starr"] < out["out_yield_2nm_5h"] < out["out_yield_500nm_5h"] < 1.0
    assert out["out_hat_pre"] == Fraction(0) and out["out_masked_pre"] == Fraction(0)
    assert out["out_boxcar_pre_leak"] == Fraction(50, 9) and out["out_boxcar_pre_leak"] > 0
    assert out["out_boxcar_plateau"] == Fraction(50, 1)
    assert out["out_boxcar_post_leak"] == Fraction(50, 9) and out["out_masked_post"] == Fraction(0)

    # Live-Rekonstruktion der 21 eta_airy(E0)-Stützstellen & des 4-Punkt-Farkas-Zertifikats
    e0_grid = [10 + 10 * k for k in range(21)]
    u_fracs = [Fraction(e0 - 110, 100) for e0 in e0_grid]
    y_live = tuple(
        Fraction(
            int(round(berechne_eb_winkelkopplung_5h(45.0, e0 * CPASS_E0_SCALE_VM, B_ext_T=0.05)["eta_airy"] * 100000.0)),
            1000,
        )
        for e0 in e0_grid
    )
    assert y_live == AIRY_5H_Y_21_PCT, "21 Airy-5H-Stützstellen weichen von Werte_Uebergabe_Planck_Airy_5H.thy ab!"

    M_rows, rhs_vals = [], []
    for uf, yf in zip(u_fracs, y_live):
        M_rows.append([Fraction(1), uf, uf * uf]); rhs_vals.append(yf)
        M_rows.append([Fraction(-1), -uf, -(uf * uf)]); rhs_vals.append(-yf)
    c_opt, eps_opt, wit = loese_exaktes_farkas_zertifikat(M_rows, rhs_vals)
    lp_reg = INPUT_VARS_PLANCK_5H["p5h_lp_airy"]
    assert tuple(c_opt) == (lp_reg["reg_c0"], lp_reg["reg_c1"], lp_reg["reg_c2"])
    assert eps_opt == lp_reg["reg_eps"] and len(wit) == 4

    return {
        "tool_id": INPUT_VARS_PLANCK_5H["TOOL_ID"],
        "eps_airy_pct": f"{eps_opt.numerator}/{eps_opt.denominator}",
        "z_eb_50T_ohm": round(float(out["out_Z_eb_50T"]), 6),
        "boxcar_pre_post_leak_T": "50/9",
    }


# =============================================================================
# D. VERTEX_SLOT_TALBOT_SHEATH & 5H-SELBSTKOLLIMATIONS-KOPPLUNG
# =============================================================================
INPUT_VARS_TALBOT_SHEATH = {
    "TOOL_ID": "vertex_talbot_sheath_kobalt_50c",
    "ts_pitch_m": Fraction(3, 10),
    "ts_lambda_m": Fraction(1, 10),
    "ts_d_sheath0": Fraction(1, 2000),
    "ts_b_probe": Fraction(1, 2),
    "ts_b_ph_ceil": Fraction(50, 1),
    "ts_b_pl_ceil": Fraction(100, 1),
    "ts_b_phi_ceil": Fraction(1, 1),
    "ts_b_tot_ceil": Fraction(112, 1),
    "ts_ed_max_mev": Fraction(350, 1),
    "ts_mu_B_mev": Fraction(289419, 5000000),
    "ts_b_int_t": Fraction(7, 1000),
    "ts_t_hop_mev": Fraction(23023, 25),
    "ts_p_drive_pa": Fraction(1000, 1),
    "ts_Z_sub": Fraction(42008000, 1),
    "ts_pref_ph": Fraction(20188, 88077),
    "ts_gamma_m": Fraction(3, 20),
    "ts_rho_s": Fraction(8900, 1),
    "ts_vf_eddy": Fraction(8517, 20),
}


def _b_phonon_clamped_q(b_raw: Fraction) -> Fraction:
    return min(Fraction(50, 1), max(Fraction(0, 1), b_raw))


def eval_vertex_talbot_sheath(reg: dict) -> dict:
    """1:1-Abbildung von eval_vertex_talbot_sheath aus Vertex_Slot_Talbot_Sheath.thy."""
    talbot_len = (Fraction(2, 1) * (reg["ts_pitch_m"] ** 2)) / reg["ts_lambda_m"]
    v_akust = reg["ts_p_drive_pa"] / reg["ts_Z_sub"]
    # Bei theta = pi/4 gilt |sin(2*theta)| = 1 exakt
    b_raw_eddy = reg["ts_pref_ph"] * (reg["ts_gamma_m"] * reg["ts_rho_s"] * abs(reg["ts_vf_eddy"]) * reg["ts_lambda_m"])
    b_ceil = _b_phonon_clamped_q(b_raw_eddy)
    b_raw_akust = reg["ts_pref_ph"] * (reg["ts_gamma_m"] * reg["ts_rho_s"] * abs(v_akust) * reg["ts_lambda_m"])

    b_ph_cap = _b_phonon_clamped_q(reg["ts_b_ph_ceil"])
    b_tot_sq_q = (reg["ts_b_pl_ceil"] ** 2) + (reg["ts_b_phi_ceil"] ** 2) + (b_ph_cap ** 2)
    b_tot_env = math.sqrt(float(b_tot_sq_q))

    pinch_05_sq_q = Fraction(1, 1) + ((Fraction(8, 1) * reg["ts_b_probe"]) ** 2)
    pinch_50_sq_q = Fraction(1, 1) + ((Fraction(8, 1) * reg["ts_b_ph_ceil"]) ** 2)
    pinch_05 = math.sqrt(float(pinch_05_sq_q))
    pinch_50 = math.sqrt(float(pinch_50_sq_q))
    d0_f = float(reg["ts_d_sheath0"])
    L_f = float(talbot_len)

    return {
        "out_talbot_len": talbot_len,
        "out_b_ph_raw_eddy": b_raw_eddy,
        "out_b_ph_ceil": b_ceil,
        "out_b_ph_raw_akust": b_raw_akust,
        "out_b_tot_sq_q": b_tot_sq_q,
        "out_b_tot_env": b_tot_env,
        "out_pinch_0p5T_sq_q": pinch_05_sq_q,
        "out_pinch_50T_sq_q": pinch_50_sq_q,
        "out_pinch_0p5T": pinch_05,
        "out_pinch_50T": pinch_50,
        "out_sheath_0p5T": d0_f / pinch_05,
        "out_sheath_50T": d0_f / pinch_50,
        "out_ratio_0p5T": (L_f / d0_f) * pinch_05,
        "out_ratio_50T": (L_f / d0_f) * pinch_50,
        "out_ion_eV_50T": max(Fraction(0, 1), Fraction(170, 1) - Fraction(3, 1) * reg["ts_b_ph_ceil"]),
        "out_v_akust_co": v_akust,
    }


def execute_task_talbot_sheath() -> dict:
    """
    Annahmenfreier Python-Hauptsatz analog zu theorem execute_task in
    Vertex_Slot_Talbot_Sheath.thy inklusive expliziter 5H-Selbstkollimations-Brücke.
    """
    reg = INPUT_VARS_TALBOT_SHEATH
    out = eval_vertex_talbot_sheath(reg)

    assert out["out_talbot_len"] == Fraction(9, 5)
    assert out["out_b_ph_raw_eddy"] > Fraction(13000, 1)
    assert out["out_b_ph_ceil"] == Fraction(50, 1)
    assert Fraction(0, 1) < out["out_b_ph_raw_akust"] < Fraction(1, 1000)
    assert _b_phonon_clamped_q(out["out_b_ph_raw_akust"]) == out["out_b_ph_raw_akust"]
    assert out["out_b_tot_sq_q"] <= Fraction(112, 1) ** 2 and out["out_b_tot_env"] <= 112.0
    assert out["out_pinch_0p5T_sq_q"] >= Fraction(16, 1) and out["out_pinch_0p5T"] >= 4.0
    assert out["out_pinch_50T_sq_q"] >= Fraction(160000, 1) and out["out_pinch_50T"] >= 400.0
    assert 0.0 < out["out_sheath_50T"] <= out["out_sheath_0p5T"]
    assert out["out_ratio_0p5T"] >= 14400.0
    assert out["out_ratio_50T"] >= 1440000.0
    assert out["out_ion_eV_50T"] <= Fraction(20, 1)
    assert out["out_v_akust_co"] == Fraction(1, 42008)

    # Vollachsen-Dyson-Polschutz unter der 112-T-Gesamtfeldhülle & 5H-Selbstkollimation
    max_zeeman_q = reg["ts_mu_B_mev"] * (reg["ts_b_tot_ceil"] + reg["ts_b_int_t"])
    dyson_reserve_q = reg["ts_t_hop_mev"] - (reg["ts_ed_max_mev"] + Fraction(1, 2) * max_zeeman_q)
    assert dyson_reserve_q > Fraction(0, 1)

    # Verschränkung mit Baustein 5H: identische Apertur (3/10 m, 1/10 m), 50-T-Deckel & 112-T-Reserve
    b_wave_5h_q = INPUT_VARS_PLANCK_5H["p5h_B_w0_T"] * INPUT_VARS_PLANCK_5H["p5h_eta_50mT"]
    assert INPUT_VARS_PLANCK_5H["p5h_B_ext_cap_T"] == out["out_b_ph_ceil"]
    assert INPUT_VARS_PLANCK_5H["p5h_eta_starr"] < INPUT_VARS_PLANCK_5H["p5h_eta_50mT"]
    assert b_wave_5h_q < reg["ts_b_pl_ceil"]

    for e_probe in (-144.80, 0.0, 20.0, 51.2, 4000.0):
        im_p = im_sigma_ph_born(e_probe, 15.0, 36.20, 323.15, 443.15, W_mev=5.0, t_hop_mev=float(reg["ts_t_hop_mev"]))
        _, _, g2_p = tight_binding_1d_lead_and_dyson(
            e_probe, float(reg["ts_t_hop_mev"]), -350.0, float(max_zeeman_q), im_p, spin=+1
        )
        assert g2_p > 0.0 and math.isfinite(g2_p)

    return {
        "tool_id": reg["TOOL_ID"],
        "talbot_length_m": "9/5",
        "b_ph_ceil_T": 50,
        "b_tot_ceil_T": 112,
        "min_dyson_reserve_112T_mev": round(float(dyson_reserve_q), 4),
    }


def pruefe_planck_5f_5h_invarianten():
    """Selbsttest aller formalen 5F- und 5H-Grenzwerte und Monotonie-Invarianten."""
    r_norm = berechne_eb_winkelkopplung_5h(0.0, E_feld_Vm=1.0e3, B_ext_T=0.0)
    assert abs(r_norm["theta_eff_deg"]) < 1e-12
    assert abs(r_norm["eta_airy"] - 1.0) < 1e-12
    assert abs(r_norm["Z_wave_ohm"] - sm.Z_VAKUUM) < 1e-9

    r_lin45 = berechne_eb_winkelkopplung_5h(45.0, E_feld_Vm=1.0, B_ext_T=0.0)
    assert abs(r_lin45["eta_airy"] - 0.031807) < 5e-6

    r_e50_b0 = berechne_eb_winkelkopplung_5h(45.0, E_feld_Vm=50.0 * CPASS_E0_SCALE_VM, B_ext_T=0.0)
    r_e50_b005 = berechne_eb_winkelkopplung_5h(45.0, E_feld_Vm=50.0 * CPASS_E0_SCALE_VM, B_ext_T=0.05)
    r_e50_b50 = berechne_eb_winkelkopplung_5h(45.0, E_feld_Vm=50.0 * CPASS_E0_SCALE_VM, B_ext_T=50.0)
    assert r_e50_b0["theta_eff_deg"] < 45.0 and r_e50_b0["eta_airy"] > r_lin45["eta_airy"]
    assert r_e50_b005["eta_airy"] > 3.5 * r_lin45["eta_airy"]
    assert r_e50_b50["eta_airy"] > 3.5 * r_lin45["eta_airy"]

    tk0 = berechne_tinkham_winkel_schirmung_5h(10.0e-9, 1.6e7, theta_eff_deg=0.0)
    tk_obl = berechne_tinkham_winkel_schirmung_5h(10.0e-9, 1.6e7, theta_eff_deg=r_e50_b005["theta_eff_deg"])
    assert abs(tk0["se_tinkham_TE_db"] - tk0["se_tinkham_db"]) < 1e-12
    assert tk_obl["se_tinkham_TM_db"] < tk0["se_tinkham_db"] < tk_obl["se_tinkham_TE_db"]

    eta_2nm, p_2nm = sm.berechne_wkb_ci_isolation(2.0e-9, d_film_m=10.0e-9)
    eta_500nm, p_500nm = sm.berechne_wkb_ci_isolation(500.0e-9, d_film_m=10.0e-9)
    assert 0.0 < eta_2nm < eta_500nm <= 1.0 and abs((eta_2nm + p_2nm) - 1.0) < 1e-12 and p_500nm == 0.0

    return {
        "normal_0deg": r_norm,
        "linear_45deg": r_lin45,
        "cpass_E50_B0": r_e50_b0,
        "cpass_E50_B005T": r_e50_b005,
        "cpass_E50_B50T": r_e50_b50,
        "tinkham_10nm_obl": tk_obl,
    }


def execute_vertex_gate_planck() -> dict:
    """
    Zentraler Einstiegspunkt des mikroskopischen & 5F/5G/5H/Talbot-Vertex-Gates
    (wird sowohl von Planck.py selbst als auch von Lissajous_Hysterese_Pruefung.py gerufen).
    """
    sha_vor = _datei_sha256(SPINMODUL_PFAD)
    assert sha_vor == SPINMODUL_BOOT_SHA256, "Spinmodul.py wurde vor dem Planck-Gate verändert!"

    band1_rep = pruefe_band1_spinmodul_zusatz()
    p5h_rep = execute_task_planck_airy_5h()
    talbot_rep = execute_task_talbot_sheath()
    pruefe_planck_5f_5h_invarianten()

    # Synthetischer 10-Spalten-Selbsttest des 5H-Spaltenvertrags (ohne Spintronic-Import)
    t_test = np.linspace(0.0, 12.0, 1201)
    puls_m = (t_test >= 0.47) & (t_test <= 10.47)
    e0_test = np.where(puls_m, 50.0 * CPASS_E0_SCALE_VM, 0.0)
    bp_raw = np.where(puls_m, 50.0, 0.0)
    bp_smooth = np.convolve(bp_raw, np.ones(9) / 9.0, mode="same")
    col_audit = evaluiere_planck_5h_spalten(t_test, 0.47, e0_test, bp_smooth, bp_smooth)
    assert col_audit["masked_dark_max_T"] == 0.0 and col_audit["plateau_50T_frames"] > 900

    sha_nach = _datei_sha256(SPINMODUL_PFAD)
    assert sha_nach == SPINMODUL_BOOT_SHA256, "Spinmodul.py SHA-256 wurde verletzt!"

    return {
        "status": "PLANCK_VERTEX_GATE_OK",
        "spinmodul_sha256": sha_nach,
        "band1_spinmodul": band1_rep,
        "vertex_planck_airy_5h": p5h_rep,
        "vertex_talbot_sheath": talbot_rep,
        "columns_5h_verified": list(PLANCK_5H_CSV_COLUMNS),
    }


# =============================================================================
# E. 8-PANEL-GESAMTSUITE & CLI (100 % ABWÄRTSKOMPATIBEL ZU PLANCK.PY V4)
# =============================================================================
def erzeuge_planck_quanten_vergleich(
    output_png="Planck_Quanten_Bruecke.png",
    show_gui=False,
    json_out="",
):
    gate_report = execute_vertex_gate_planck()
    checks = pruefe_planck_5f_5h_invarianten()
    r_lin45 = checks["linear_45deg"]
    r_e50_b0 = checks["cpass_E50_B0"]
    r_e50_b005 = checks["cpass_E50_B005T"]
    r_e50_b50 = checks["cpass_E50_B50T"]
    gain_airy = r_e50_b005["eta_airy"] / max(1e-12, r_lin45["eta_airy"])

    # 1. SKALA A (5F + 5H): Makro-Folie d1 = 0.5 mm (100 Hz .. 10 MHz)
    frequencies = np.logspace(2, 7, 500)
    d1_foil = 0.0005
    sigma_cu = 5.8e7
    omega = 2.0 * np.pi * frequencies
    delta = np.sqrt(2.0 / (omega * sm.MU_0 * sigma_cu))
    chi = d1_foil / delta

    beer_lambert_db = 8.685889638 * chi
    heuristik_prob = 1.0 / (1.0 + np.exp(1.5 * (chi - 1.0)))
    heuristik_eff_db = beer_lambert_db * (1.0 - 0.35 * heuristik_prob)

    b_schelk_0_db = np.array([
        sm.berechne_schelkunoff_mehrfachreflexion_db(d1_foil, float(dl), sigma_cu, z_wave=sm.Z_VAKUUM)[0]
        for dl in delta
    ])
    schelk_0_intern_db = np.maximum(0.0, beer_lambert_db + b_schelk_0_db)

    d1_obl_wave = d1_foil / r_e50_b0["cos_theta_eff"]
    b_obl_wave_db = np.array([
        sm.berechne_schelkunoff_mehrfachreflexion_db(
            d1_obl_wave, float(dl), sigma_cu, z_wave=r_e50_b0["Z_wave_ohm"]
        )[0]
        for dl in delta
    ])
    schelk_5h_wave_db = np.maximum(0.0, 8.685889638 * (d1_obl_wave / delta) + b_obl_wave_db)

    d1_obl_b50 = d1_foil / r_e50_b50["cos_theta_eff"]
    b_obl_b50_db = np.array([
        sm.berechne_schelkunoff_mehrfachreflexion_db(
            d1_obl_b50, float(dl), sigma_cu, z_wave=r_e50_b50["Z_wave_ohm"]
        )[0]
        for dl in delta
    ])
    schelk_5h_b50_db = np.maximum(0.0, 8.685889638 * (d1_obl_b50 / delta) + b_obl_b50_db)

    # 2. SKALA B (5F + 5H): Aktiver Kobalt-Sensorfilm d_film = 0.5 .. 50 nm
    d_film_nm_arr = np.linspace(0.5, 50.0, 300)
    sigma_co = 1.6e7
    l_mfp_co = 22.0e-9
    th_eff_cpass = r_e50_b005["theta_eff_deg"]
    g_over_g0_arr, se_tink_0_arr, se_tink_te_arr, se_tink_tm_arr = [], [], [], []
    for df_nm in d_film_nm_arr:
        rt = berechne_tinkham_winkel_schirmung_5h(
            df_nm * 1e-9, sigma_co, theta_eff_deg=th_eff_cpass, l_mfp_m=l_mfp_co
        )
        g_over_g0_arr.append(rt["G_over_G0"])
        se_tink_0_arr.append(rt["se_tinkham_db"])
        se_tink_te_arr.append(rt["se_tinkham_TE_db"])
        se_tink_tm_arr.append(rt["se_tinkham_TM_db"])

    # 3. SKALA C (5F + 5H): Chiral-Isolator d_ci = 0.2 .. 5.0 nm (WKB & Airy)
    d_ci_nm_arr = np.linspace(0.2, 5.0, 300)
    eta_iso_arr, p_wkb_arr = [], []
    for dci_nm in d_ci_nm_arr:
        eta_i, p_w = sm.berechne_wkb_ci_isolation(
            dci_nm * 1e-9, d_film_m=10.0e-9, d1_sub=0.1, phi_b_ev=1.2, m_eff_rel=0.40
        )
        eta_iso_arr.append(eta_i)
        p_wkb_arr.append(p_w)
    eta_iso_np = np.asarray(eta_iso_arr, dtype=float)
    kopplung_lin45_pct = eta_iso_np * r_lin45["eta_airy"] * 100.0
    kopplung_5h_b005_pct = eta_iso_np * r_e50_b005["eta_airy"] * 100.0

    # 4. BAUSTEIN 5H: Winkelkarte (0..85°) & Feldamplituden-Sweep (E0 = 1..250)
    theta_sweep_deg = np.linspace(0.0, 85.0, 341)
    eta_lin_sweep = np.array([
        berechne_eb_winkelkopplung_5h(th, E_feld_Vm=1.0, B_ext_T=0.0)["eta_airy"]
        for th in theta_sweep_deg
    ])
    eta_e200_sweep = np.array([
        berechne_eb_winkelkopplung_5h(th, E_feld_Vm=200.0 * CPASS_E0_SCALE_VM, B_ext_T=0.0)["eta_airy"]
        for th in theta_sweep_deg
    ])
    res_b005_sweep = [
        berechne_eb_winkelkopplung_5h(th, E_feld_Vm=50.0 * CPASS_E0_SCALE_VM, B_ext_T=0.05)
        for th in theta_sweep_deg
    ]
    eta_b005_sweep = np.array([r["eta_airy"] for r in res_b005_sweep])
    theff_b005_sweep = np.array([r["theta_eff_deg"] for r in res_b005_sweep])

    kR_prod = ((2.0 * math.pi) / CPASS_LAMBDA_M) * (CPASS_DIAM_M / 2.0)
    j1_z = jn_zeros(1, 2)
    j2_z = jn_zeros(2, 1)
    th_null_1 = math.degrees(math.asin(float(j1_z[0]) / kR_prod))
    th_null_2 = math.degrees(math.asin(float(j1_z[1]) / kR_prod))
    th_lobe_2 = math.degrees(math.asin(float(j2_z[0]) / kR_prod))

    e0_amp_grid = np.linspace(1.0, 250.0, 200)
    amp_b0 = [berechne_eb_winkelkopplung_5h(45.0, e0 * CPASS_E0_SCALE_VM, B_ext_T=0.0) for e0 in e0_amp_grid]
    amp_b005 = [berechne_eb_winkelkopplung_5h(45.0, e0 * CPASS_E0_SCALE_VM, B_ext_T=0.05) for e0 in e0_amp_grid]

    # 5. ABSCHNITT 5G.1 & QUANTENPORT-BRÜCKE: cpass_port_oracle & Landauer-G_0
    solver_ora = sm.CPASS_NEGF_Solver(
        KOBALT_BILAYER_REFERENZ, alpha_kopplung=5.0, aspect_ratio=10.0e-9 / 0.3, n_grid=201
    )
    t0_k = 323.15
    dt_junc_grid = np.linspace(-140.0, 140.0, 21)
    j_spin_hbar_ka, j_spin_g0_ka, phase_deg_arr = [], [], []
    max_rel_port_err = 0.0

    for dt_j in dt_junc_grid:
        t_l_akt = max(10.0, t0_k - 0.5 * float(dt_j))
        t_r_akt = max(10.0, t0_k + 0.5 * float(dt_j))
        out_j = solver_ora.loese_selbstkonsistentes_system(
            T_L=t_l_akt, T_R=t_r_akt, mu_L=15.0, ed_shift=-135.0
        )
        port_j = sm.berechne_quantenport_landauer_bruecke(
            out_j["I_s_mev"], solver_ora.d_atomic, ist_hexagonal=True
        )
        j_spin_hbar_ka.append(port_j["j_spin_py"] * 1e-3)
        j_spin_g0_ka.append(port_j["j_spin_landauer_G0"] * 1e-3)
        phase_deg_arr.append(math.degrees(out_j["spin_scatter_phase_rad"]))
        if abs(dt_j) > 1e-9:
            max_rel_port_err = max(max_rel_port_err, port_j["rel_port_abw"])

    kms_idx = int(np.argmin(np.abs(dt_junc_grid)))
    kms_res_mev = abs(
        solver_ora.loese_selbstkonsistentes_system(t0_k, t0_k, mu_L=15.0, ed_shift=-135.0)["I_s_mev"]
    )

    # 6. ABSCHNITT 5G.2: Gitter-Shift-Adjungiertheit (Rechtecksumme vs. Trapez)
    n_grid_liste = [81, 121, 161, 201, 301, 401, 601]
    trapz_res_arr, rect_std_arr, rect_exact_arr = [], [], []
    ref_401_audit = None
    ref_port_audit = None

    for n_g in n_grid_liste:
        sol_g = sm.CPASS_NEGF_Solver(
            KOBALT_BILAYER_REFERENZ, alpha_kopplung=5.0, aspect_ratio=10.0e-9 / 0.3, n_grid=n_g
        )
        aud_std = sm.pruefe_gitter_shift_adjungiertheit_5g(
            sol_g, T_L=323.15, T_R=443.15, mu_L=15.0, ed_shift=-135.0, max_iter=40, tol=1e-7
        )
        aud_ex = sm.pruefe_gitter_shift_adjungiertheit_5g(
            sol_g, T_L=323.15, T_R=443.15, mu_L=15.0, ed_shift=-135.0, max_iter=80, tol=1e-16
        )
        trapz_res_arr.append(max(1e-22, aud_ex["trapz_rand_res_mev"]))
        rect_std_arr.append(max(1e-22, aud_std["rect_adjoint_res_mev"]))
        rect_exact_arr.append(max(1e-22, aud_ex["rect_adjoint_res_mev"]))
        if n_g == 401:
            ref_401_audit = aud_ex
            ref_port_audit = sm.berechne_quantenport_landauer_bruecke(
                aud_ex["I_s_up_mev"], sol_g.d_atomic, ist_hexagonal=True
            )

    print("=" * 80)
    print("PLANCK VERTEX-GATE & AIRY-DIAGNOSE (BAND 1 • 5F • 5G • 5H • TALBOT_SHEATH)")
    print("=" * 80)
    print(f"  [Gate] {gate_report['status']} | Spinmodul-SHA256: {gate_report['spinmodul_sha256'][:12]} (unverändert)")
    print(f"  [5H/LP] Vertex Farkas eps_airy         : {gate_report['vertex_planck_airy_5h']['eps_airy_pct']} % "
          f"| Z_EB(50 T) = {gate_report['vertex_planck_airy_5h']['z_eb_50T_ohm']:.4f} Ohm (< 1 Ohm)")
    print(f"  [Talbot] L_T = {gate_report['vertex_talbot_sheath']['talbot_length_m']} m | 112-T Dyson-Reserve: "
          f"{gate_report['vertex_talbot_sheath']['min_dyson_reserve_112T_mev']:.2f} meV")
    print(f"  [5F] Tinkham-Schirmung (10 nm Co, 0°)  : {sm.berechne_fuchs_sondheimer_tinkham_schirmung(10e-9, sigma_co)['se_tinkham_db']:.2f} dB "
          f"(5H TE/TM @ {th_eff_cpass:.1f}°: {checks['tinkham_10nm_obl']['se_tinkham_TE_db']:.2f} / {checks['tinkham_10nm_obl']['se_tinkham_TM_db']:.2f} dB)")
    print(f"  [5H] Airy-Kopplung eta_airy (45° Basis): starr {r_lin45['eta_airy']:.4f} -> E0=50/B=50mT {r_e50_b005['eta_airy']:.4f} ({gain_airy:.2f}x) -> 50T {r_e50_b50['eta_airy']:.4f}")
    print(f"  [5G.1] KMS-Ruhepunkt |I_s(T_L = T_R)|  : {kms_res_mev:.3e} meV")
    print(f"  [Port] Rel. Abw. (e/hbar vs. G_0/2)    : {max_rel_port_err:.3e}  (1/hbar^2-Faktor: {ref_port_audit['doppel_hbar_faktor']:.2e}x)")
    print(f"  [5G.2] Trapez-Randresiduum (N=401)     : {ref_401_audit['trapz_rand_res_mev']:.3e} meV")
    print(f"  [5G.2] Rechteck-Adjungiertheit (N=401) : {ref_401_audit['rect_adjoint_res_mev']:.3e} meV (SCBA-Clip: {ref_401_audit['scba_clip_res_mev']:.1e})")
    print("=" * 80)

    # PLOT-AUFBAU (4x2 Dunkles Gesamt-Dashboard: 5F + 5G + 5H)
    plt.rcParams.update({
        "figure.facecolor": "#0B132B",
        "axes.facecolor": "#050A14",
        "axes.edgecolor": "#2B3A67",
        "axes.labelcolor": "#E0E1DD",
        "xtick.color": "#A5A5A5",
        "ytick.color": "#A5A5A5",
        "text.color": "#E0E1DD",
        "grid.color": "#1C2541",
        "font.family": "DejaVu Sans",
    })

    fig, axes = plt.subplots(4, 2, figsize=(15.6, 17.2), dpi=160)
    fig.suptitle(
        "Parameterfreie Quanten-, Port- & E/B-Airy-Brücke (5F • 5G • 5H) — Schelkunoff, Tinkham-G₀(h), WKB(ħ), SCBA-Orakel & η_airy",
        fontsize=12.6, fontweight="bold", color="#90E0EF", y=0.988
    )

    # Panel 1 (0, 0): [5F + 5H] Makro-Folie Schelkunoff + 5H-Wellenimpedanz Z_w
    ax1 = axes[0, 0]
    ax1.semilogx(frequencies, beer_lambert_db, ls="--", color="#4CC9F0", lw=1.6, label="Skin-Gerade A = 8.686·(d₁/δ)")
    ax1.semilogx(frequencies, heuristik_eff_db, ls=":", color="#A5A5A5", lw=1.4, label="Logistische Referenzkurve")
    ax1.semilogx(frequencies, schelk_0_intern_db, color="#F72585", lw=2.2, label="Schelkunoff 0° (Z₀ = 376.7 Ω, η_airy = 1)")
    ax1.semilogx(frequencies, schelk_5h_wave_db, color="#00F5D4", ls="-.", lw=1.8,
                 label=f"5H (45°, E₀=50, B_ext=0): Z_w={r_e50_b0['Z_wave_ohm']:.0f} Ω")
    ax1.semilogx(frequencies, schelk_5h_b50_db, color="#70E000", ls="--", lw=1.6,
                 label=f"5H (45°, E₀=50, B=50 T): Z_w={r_e50_b50['Z_wave_ohm']:.2f} Ω")
    ax1_r = ax1.twinx()
    ax1_r.semilogx(frequencies, b_schelk_0_db, color="#FFD166", lw=1.4, alpha=0.85, label="Mehrfachreflexion B_dB(χ, 0°)")
    ax1_r.set_ylabel("Interferenz-Term B_dB [dB]", color="#FFD166")
    ax1_r.tick_params(axis="y", colors="#FFD166")
    ax1.axvline(frequencies[int(np.argmin(np.abs(chi - 1.0)))], color="#70E000", ls=":", lw=1.0)
    ax1.set_title("1. [5F + 5H] Makro-Folie (0.5 mm Cu): Schelkunoff & Z_w(E/B, η_airy)", fontsize=10.2, fontweight="bold", color="#00F5D4")
    ax1.set_xlabel("Frequenz f [Hz]")
    ax1.set_ylabel("Interne Schilddämpfung [dB]")
    ax1.set_ylim(-2.0, 95.0)
    ax1.grid(True, which="both", ls=":", alpha=0.7)
    l1, lb1 = ax1.get_legend_handles_labels()
    l2, lb2 = ax1_r.get_legend_handles_labels()
    ax1.legend(l1 + l2, lb1 + lb2, loc="upper left", fontsize=7.3, facecolor="#1C2541", edgecolor="#2B3A67")

    # Panel 2 (0, 1): [5F + 5H] Tinkham-G_0 & TE/TM-Spreizung
    ax2 = axes[0, 1]
    ax2.plot(d_film_nm_arr, se_tink_0_arr, color="#00F5D4", lw=2.2, label="Tinkham 0° (G₀ = 2e²/h, 10 nm -> 24.9 dB)")
    ax2.plot(d_film_nm_arr, se_tink_te_arr, color="#70E000", ls="--", lw=1.7, label=f"5H TE-Zweig (θ_eff = {th_eff_cpass:.1f}°)")
    ax2.plot(d_film_nm_arr, se_tink_tm_arr, color="#FFD166", ls=":", lw=1.8, label=f"5H TM-Zweig (θ_eff = {th_eff_cpass:.1f}°)")
    ax2.axvline(10.0, color="#FFD166", ls="--", lw=1.1)
    ax2_r = ax2.twinx()
    ax2_r.plot(d_film_nm_arr, g_over_g0_arr, color="#F72585", ls="-.", lw=1.6, label="Flächenleitwert G_□ / G₀")
    ax2_r.set_ylabel("Quantenleitwert-Vielfaches G_□ / G₀", color="#F72585")
    ax2_r.tick_params(axis="y", colors="#F72585")
    ax2.set_title("2. [5F + 5H] Sensorfilm d_film (0.5..50 nm Co): Fuchs-Sondheimer, G₀ & TE/TM", fontsize=10.2, fontweight="bold", color="#00F5D4")
    ax2.set_xlabel("Aktive Sensorfilmdicke d_film [nm]")
    ax2.set_ylabel("Dünnschicht-Schirmung [dB]")
    ax2.grid(True, ls=":", alpha=0.7)
    l1, lb1 = ax2.get_legend_handles_labels()
    l2, lb2 = ax2_r.get_legend_handles_labels()
    ax2.legend(l1 + l2, lb1 + lb2, loc="lower right", fontsize=7.3, facecolor="#1C2541", edgecolor="#2B3A67")

    # Panel 3 (1, 0): [5F + 5H] WKB-Tunnelisolation & Airy-Aperturausbeute
    ax3 = axes[1, 0]
    ax3.semilogy(d_ci_nm_arr, p_wkb_arr, color="#F72585", lw=2.1, label="Tunnelrate P_WKB = exp(-2κ·d_ci) (ħ)")
    ax3_r = ax3.twinx()
    ax3_r.plot(d_ci_nm_arr, eta_iso_np * 100.0, color="#70E000", lw=2.1, label="Bilayer-Isolation η_iso = 1 - P_WKB [%]")
    ax3_r.plot(d_ci_nm_arr, kopplung_5h_b005_pct, color="#00F5D4", ls="--", lw=1.8,
               label=f"η_iso · η_airy (5H E₀=50, B=50 mT: {r_e50_b005['eta_airy']*100:.2f} %)")
    ax3_r.plot(d_ci_nm_arr, kopplung_lin45_pct, color="#FFD166", ls=":", lw=1.6,
               label=f"η_iso · η_airy (starr 45°: {r_lin45['eta_airy']*100:.2f} %)")
    ax3_r.set_ylabel("Substrat-Isolation / Aperturausbeute [%]", color="#70E000")
    ax3_r.tick_params(axis="y", colors="#70E000")
    ax3_r.set_ylim(0.0, 106.0)
    ax3.set_title("3. [5F + 5H] Chiral-Isolator d_ci (0.2..5 nm): WKB-Barriere & Airy-Gewinn", fontsize=10.2, fontweight="bold", color="#FFD166")
    ax3.set_xlabel("Isolator-Pufferdicke d_ci [nm]  (Bilayer-Standard: 500 nm)")
    ax3.set_ylabel("Tunnel-Leckrate P_WKB")
    ax3.grid(True, which="both", ls=":", alpha=0.7)
    l1, lb1 = ax3.get_legend_handles_labels()
    l2, lb2 = ax3_r.get_legend_handles_labels()
    ax3.legend(l1 + l2, lb1 + lb2, loc="center right", fontsize=7.3, facecolor="#1C2541", edgecolor="#2B3A67")

    # Panel 4 (1, 1): [5H] Airy-Scheibenbeugung eta_airy & E/B-Winkelkarte
    ax4 = axes[1, 1]
    ax4.plot(theta_sweep_deg, eta_lin_sweep, color="#4CC9F0", ls="--", lw=1.7, label="η_airy linear (E -> 0, B_ext = 0)")
    ax4.plot(theta_sweep_deg, eta_e200_sweep, color="#FFD166", ls="-.", lw=1.8, label="η_airy ponderomotorisch (E₀ = 200, B_ext = 0)")
    ax4.plot(theta_sweep_deg, eta_b005_sweep, color="#00F5D4", lw=2.3, label="η_airy E/B-gekoppelt (E₀ = 50, B_ext = 50 mT)")
    ax4.axvline(45.0, color="#F72585", ls="--", lw=1.2, label="CPASS-Basiswinkel θ₀ = 45°")
    ax4.axvline(th_null_2, color="#A5A5A5", ls=":", lw=1.1, label=f"2. Airy-Dunkelring j₁,₂ ({th_null_2:.1f}°)")
    ax4.scatter([45.0, 45.0], [r_lin45["eta_airy"], r_e50_b005["eta_airy"]], color=["#4CC9F0", "#00F5D4"], s=42, zorder=6)
    ax4.set_ylim(-0.02, 1.08)
    ax4_r = ax4.twinx()
    ax4_r.plot(theta_sweep_deg, theff_b005_sweep, color="#F72585", ls=":", lw=1.7, label="θ_eff(E₀=50, B=50 mT) [deg]")
    ax4_r.set_ylabel("Gebrochener Winkel θ_eff [deg]", color="#F72585")
    ax4_r.tick_params(axis="y", colors="#F72585")
    ax4_r.set_ylim(0.0, 115.0)
    ax4.text(
        0.33, 0.43,
        f"5H-Selbstkollimation bei θ₀ = 45°:\n"
        f"• Starr (45.0°): η_airy = {r_lin45['eta_airy']:.4f} (nahe j₁,₂={th_null_2:.1f}°)\n"
        f"• E₀=50, B=50 mT -> θ_eff={r_e50_b005['theta_eff_deg']:.2f}° (Nebenkeule {th_lobe_2:.1f}°):\n"
        f"  η_airy = {r_e50_b005['eta_airy']:.4f} ({gain_airy:.2f}× Gewinn)\n"
        f"• E₀=50, B=50 T  -> θ_eff={r_e50_b50['theta_eff_deg']:.2f}°, η_airy={r_e50_b50['eta_airy']:.4f}",
        transform=ax4.transAxes, fontsize=7.5, color="#E0E1DD",
        bbox=dict(boxstyle="round,pad=0.36", facecolor="#1C2541", edgecolor="#00F5D4", alpha=0.92),
    )
    ax4.set_title("4. [5H] Airy-Faktor η_airy(k_wave·R·sin θ_eff) & E/B-Brechung", fontsize=10.2, fontweight="bold", color="#FFD166")
    ax4.set_xlabel("Geometrischer Einfallswinkel θ₀ [deg]  (k_wave·R = 3π)")
    ax4.set_ylabel("Airy-Flächenkopplung η_airy = |2·J₁(x)/x|")
    ax4.grid(True, ls=":", alpha=0.7)
    l1, lb1 = ax4.get_legend_handles_labels()
    l2, lb2 = ax4_r.get_legend_handles_labels()
    ax4.legend(l1 + l2, lb1 + lb2, loc="upper right", fontsize=7.2, facecolor="#1C2541", edgecolor="#2B3A67")

    # Panel 5 (2, 0): [5G.1 & Port] cpass_port_oracle & Landauer-Quantenport
    ax5 = axes[2, 0]
    ax5.plot(dt_junc_grid, j_spin_hbar_ka, color="#4CC9F0", lw=2.3, label="Pfad 1/2: j_spin = (e/ħ)·J_L [kA/m²]")
    ax5.plot(dt_junc_grid, j_spin_g0_ka, "o", color="#FFD166", ms=4.6, alpha=0.9, label="Pfad 3: j_spin = (G₀/2)·(I_V / A_chan)")
    ax5.scatter([dt_junc_grid[kms_idx]], [0.0], color="#70E000", s=55, zorder=6, label="KMS-Ruhepunkt (T_L = T_R ⇒ J_s = 0)")
    ax5.axhline(0.0, color="#2B3A67", lw=0.9)
    ax5.axvline(0.0, color="#2B3A67", lw=0.9)
    ax5_r = ax5.twinx()
    ax5_r.plot(dt_junc_grid, phase_deg_arr, color="#F72585", ls="--", lw=1.7, label="Streuphase δ(ΔT) im Kausalkegel (|δ| < 90°)")
    ax5_r.set_ylabel("Chirale NEGF-Streuphase δ [°]", color="#F72585")
    ax5_r.tick_params(axis="y", colors="#F72585")
    ax5.set_title("5. [5G.1 & Port] cpass_port_oracle & Landauer-Quantenport-Isomorphie", fontsize=10.2, fontweight="bold", color="#00F5D4")
    ax5.set_xlabel("Grenzflächen-Gradient ΔT_junc = T_R - T_L [K]  (T₀ = 323.15 K)")
    ax5.set_ylabel("Äquivalenter ISHE-Strom j_spin [kA/m²]")
    ax5.grid(True, ls=":", alpha=0.7)
    l1, lb1 = ax5.get_legend_handles_labels()
    l2, lb2 = ax5_r.get_legend_handles_labels()
    ax5.legend(l1 + l2, lb1 + lb2, loc="upper left", fontsize=7.3, facecolor="#1C2541", edgecolor="#2B3A67")

    # Panel 6 (2, 1): [5G.2] Diskrete Shift-Adjungiertheit & Gitterkonvergenz
    ax6 = axes[2, 1]
    n_arr = np.array(n_grid_liste, dtype=float)
    ref_o1n = trapz_res_arr[0] * (n_arr[0] / n_arr)
    ax6.loglog(n_arr, trapz_res_arr, "s-", color="#FFD166", lw=2.0, ms=5.0, label="Trapez-Quadratur |I_s,↑ + I_s,↓| (Randgewicht O(1/N))")
    ax6.loglog(n_arr, ref_o1n, ":", color="#A5A5A5", lw=1.4, label="Analytische O(1/N)-Skalierung")
    ax6.loglog(n_arr, rect_std_arr, "^--", color="#4CC9F0", lw=1.6, ms=4.8, label="Rechtecksumme bei Standard-SCBA (tol = 10⁻⁷)")
    ax6.loglog(n_arr, rect_exact_arr, "o-", color="#70E000", lw=2.2, ms=5.2, label="Rechtecksumme Fixpunkt (tol = 10⁻¹⁶, Satz 5G.2)")
    ax6.set_title("6. [5G.2] Exakte Index-Adjungiertheit der Gitter-Shifts (E ∓ k·dE)", fontsize=10.2, fontweight="bold", color="#00F5D4")
    ax6.set_xlabel("Anzahl Energiegitterpunkte N_grid")
    ax6.set_ylabel("Spinerhaltungs-Residuum [meV]")
    ax6.set_ylim(1e-22, 1e-5)
    ax6.grid(True, which="both", ls=":", alpha=0.7)
    ax6.legend(loc="center right", fontsize=7.3, facecolor="#1C2541", edgecolor="#2B3A67")

    # Panel 7 (3, 0): [5G.2 & Port] Spektrale Zweikanal-Kompensation (N = 401)
    ax7 = axes[3, 0]
    e_grid = ref_401_audit["energy_grid"]
    mask_e = (e_grid >= -15.0) & (e_grid <= 210.0)
    j_up_spec = (-ref_401_audit["J_s_spectrum"][mask_e] / (2.0 * math.pi)) * 1e6
    j_dn_spec = (ref_401_audit["J_s_dn_spectrum"][mask_e] / (2.0 * math.pi)) * 1e6
    ax7.plot(e_grid[mask_e], j_up_spec, color="#4CC9F0", lw=2.1, label="Vorwärts-Kanal -J_s,↑(E) / 2π")
    ax7.plot(e_grid[mask_e], j_dn_spec, color="#F72585", ls="--", lw=2.0, label="Gegenkanal +J_s,↓(E) / 2π (um ħω verschoben)")
    ax7.fill_between(e_grid[mask_e], j_up_spec, j_dn_spec, color="#70E000", alpha=0.18, label="Phonon-Shift-Differenz (Rechteckintegral = 0)")
    ax7.axvline(15.0, color="#FFD166", ls=":", lw=1.2, label="Chemisches Potenzial μ_L = 15 meV")
    ax7.text(
        0.34, 0.54,
        f"Zertifikats-Audit (Kobalt/Ir, N = 401):\n"
        f"• Rel. Port-Abw. (ħ vs. G₀) : {max_rel_port_err:.2e}\n"
        f"• Schutz 1/ħ²-Skalenfehler : {ref_port_audit['doppel_hbar_faktor']:.2e}×\n"
        f"• KMS |I_s(T_L = T_R)|     : {kms_res_mev:.2e} meV\n"
        f"• Rechteck-Adjungiertheit  : {ref_401_audit['rect_adjoint_res_mev']:.2e} meV\n"
        f"• Trapez-Randgewicht       : {ref_401_audit['trapz_rand_res_mev']:.2e} meV",
        transform=ax7.transAxes, fontsize=7.6, color="#E0E1DD",
        bbox=dict(boxstyle="round,pad=0.36", facecolor="#1C2541", edgecolor="#00F5D4", alpha=0.92),
    )
    ax7.set_title("7. [5G.2 & Port] Spektrale Spin-Flip-Bilanz & Landauer-Audit (N = 401)", fontsize=10.2, fontweight="bold", color="#FFD166")
    ax7.set_xlabel("Elektronenenergie E [meV]  (Bandunterkante E = 0)")
    ax7.set_ylabel("Spektrale Stromdichte [10⁻⁶ meV / meV]")
    ax7.grid(True, ls=":", alpha=0.7)
    ax7.legend(loc="upper right", fontsize=7.3, facecolor="#1C2541", edgecolor="#2B3A67")

    # Panel 8 (3, 1): [5H] Amplituden-Kennlinie über Feldstärke E_0 = 1..250 bei 45°
    ax8 = axes[3, 1]
    ax8.plot(e0_amp_grid, [r["eta_airy"] for r in amp_b0], color="#4CC9F0", ls="--", lw=1.9,
             label="η_airy(E₀) ohne Zusatzfeld (B_ext = 0)")
    ax8.plot(e0_amp_grid, [r["eta_airy"] for r in amp_b005], color="#00F5D4", lw=2.3,
             label="η_airy(E₀) mit Magnetfeld (B_ext = 50 mT)")
    ax8.axvline(50.0, color="#FFD166", ls="--", lw=1.2, label="CPASS-Referenzamplitude E₀ = 50 (7.22 MV/m)")
    ax8_r = ax8.twinx()
    ax8_r.semilogy(e0_amp_grid, [r["Z_wave_ohm"] for r in amp_b0], color="#F72585", ls=":", lw=1.7,
                   label="Z_w(E₀, B_ext = 0) [Ω]")
    ax8_r.semilogy(e0_amp_grid, [r["Z_wave_ohm"] for r in amp_b005], color="#70E000", ls="-.", lw=1.8,
                   label="Z_w(E₀, B_ext = 50 mT) [Ω]")
    ax8_r.set_ylabel("Scheiben-Wellenimpedanz Z_w = μ₀·(E/B)_disk [Ω]", color="#70E000")
    ax8_r.tick_params(axis="y", colors="#70E000")
    ax8.set_title("8. [5H] Amplitudenabhängiges E/B-Verhältnis: η_airy(E₀) & Z_w(E₀) bei θ₀ = 45°", fontsize=10.2, fontweight="bold", color="#FFD166")
    ax8.set_xlabel("Regler-Feldamplitude E₀  (E = E₀ · 1.444·10⁵ V/m)")
    ax8.set_ylabel("Airy-Flächenkopplung η_airy")
    ax8.set_ylim(0.0, 0.18)
    ax8.grid(True, ls=":", alpha=0.7)
    l1, lb1 = ax8.get_legend_handles_labels()
    l2, lb2 = ax8_r.get_legend_handles_labels()
    ax8.legend(l1 + l2, lb1 + lb2, loc="lower right", fontsize=7.3, facecolor="#1C2541", edgecolor="#2B3A67")

    plt.tight_layout(rect=[0.0, 0.0, 1.0, 0.972])
    fig.savefig(output_png, dpi=160)

    summary = {
        "module": "Planck.py (v5 — Vereinte Gesamtsuite 5F + 5G + 5H & Vertex-Gate)",
        "output_png": output_png,
        "vertex_gate": gate_report,
        "section_5F": {
            "se_tinkham_10nm_0deg_db": round(float(checks["tinkham_10nm_obl"]["se_tinkham_db"]), 4),
            "se_tinkham_10nm_TE_db": round(float(checks["tinkham_10nm_obl"]["se_tinkham_TE_db"]), 4),
            "se_tinkham_10nm_TM_db": round(float(checks["tinkham_10nm_obl"]["se_tinkham_TM_db"]), 4),
        },
        "section_5G": {
            "kms_res_mev": float(kms_res_mev),
            "max_rel_port_err": float(max_rel_port_err),
            "doppel_hbar_faktor": float(ref_port_audit["doppel_hbar_faktor"]),
            "trapz_rand_res_N401_mev": float(ref_401_audit["trapz_rand_res_mev"]),
            "rect_adjoint_res_N401_mev": float(ref_401_audit["rect_adjoint_res_mev"]),
            "scba_clip_res_N401_mev": float(ref_401_audit["scba_clip_res_mev"]),
        },
        "section_5H": {
            "kR_product": round(kR_prod, 6),
            "airy_dark_ring_1_deg": round(th_null_1, 4),
            "airy_dark_ring_2_deg": round(th_null_2, 4),
            "airy_side_lobe_1_deg": round(th_lobe_2, 4),
            "eta_airy_45deg_linear": round(r_lin45["eta_airy"], 6),
            "eta_airy_45deg_E50_B005T": round(r_e50_b005["eta_airy"], 6),
            "eta_airy_45deg_E50_B50T": round(r_e50_b50["eta_airy"], 6),
            "airy_gain_45deg_B005T": round(gain_airy, 4),
        },
    }
    if json_out:
        os.makedirs(os.path.dirname(os.path.abspath(json_out)) or ".", exist_ok=True)
        with open(json_out, "w", encoding="utf-8") as fh:
            json.dump(summary, fh, indent=2, ensure_ascii=False)

    print(f"[Planck 5F+5G+5H Gesamtplot & Vertex-Gate gespeichert] {output_png}")
    if show_gui:
        plt.show()
    plt.close(fig)
    return summary


def main():
    parser = argparse.ArgumentParser(
        description="Parameterfreie 8-Panel-Modellbrücke & Vertex-Gate (Band 1, 5F, 5G, 5H & Talbot-Sheath)"
    )
    parser.add_argument("--out", default="Planck_Quanten_Bruecke.png", help="Ausgabepfad für PNG")
    parser.add_argument("--json-out", default="", help="Optionaler Ausgabepfad für JSON-Summary")
    parser.add_argument("--no-gui", action="store_true", help="Kein interaktives Fenster öffnen")
    parser.add_argument("--gate-only", action="store_true", help="Führt nur das schnelle Vertex-Gate ohne Matplotlib-Plot aus")
    args = parser.parse_args()

    if args.gate_only:
        rep = execute_vertex_gate_planck()
        if args.json_out:
            os.makedirs(os.path.dirname(os.path.abspath(args.json_out)) or ".", exist_ok=True)
            with open(args.json_out, "w", encoding="utf-8") as fh:
                json.dump(rep, fh, indent=2, ensure_ascii=False)
        print(
            f"[{rep['status']}] Spinmodul-SHA256={rep['spinmodul_sha256'][:12]} | "
            f"5H-Farkas={rep['vertex_planck_airy_5h']['eps_airy_pct']} % | "
            f"Talbot-112T-Reserve={rep['vertex_talbot_sheath']['min_dyson_reserve_112T_mev']:.2f} meV"
        )
        return

    interaktiv = (not args.no_gui) and (os.environ.get("DISPLAY", "") != "" or sys.platform == "win32")
    erzeuge_planck_quanten_vergleich(output_png=args.out, show_gui=interaktiv, json_out=args.json_out)


if __name__ == "__main__":
    main()