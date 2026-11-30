#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
CI-ÜBERGANGS-GATE: CULCER-TENSOR-RAHMEN & PYTHON -> ISABELLE ZERTIFIKATS-CHECK
Datei: Tensor_Rahmen_Check.py

Prüft parameterfrei vor dem Start des Isabelle2026-Containers:
  1. Koeffizientenfreier Culcer-Tensor-Rahmen (alle 12 Terme beta_1..6, P_1..6):
     - Homogenitäts-Nullgesetz (grad m = 0 => <s> = 0)
     - Sättigungsnorm-Invarianz (|m| = 1 => d_z(m . m) = 0 in beta_4, P_4)
     - Versteckte Tensorstufen (skalarer Vorfaktor m x m = 0 vs. Rang-2-Anisotropie)
     - Strikte m- und E-Inversionsparitäten (Damping-like vs. Field-like)
  2. Zwei-Kanal-Projektion auf CPASS-Bilayer & Heydemann-Ellipse:
     - Exakte Polarisations- (45° <-> 135°) & Helizitäts-Antisymmetrie (+ <-> -)
     - Orthogonale Heydemann-Kanaltrennung: Damping-like (-c1 gerade) vs. Field-like (c2 ungerade)
     - In-Plane-Aktivität dünner Kobalt-Filme (d_film = 10 nm, K_eff < 0) & SML in (0, 1]
  3. Formale Übergangs-Synchronisation Python <-> Isabelle (.thy):
     - Live-Abgleich aller 21 Stützstellen aus Spintronic.py gegen Encoder_Helix_LP_Cert.thy
     - Exakte Bruch-Prüfung (fractions.Fraction) der 42 Primal-Zeilen, 6-Punkt-Farkas-Dualität
       und Korollar-Schranken aus Spintronic_Sammeltheorie.thy (+ direkter .thy-Dateiabgleich)
=============================================================================
"""

import argparse
import datetime
import importlib.util
import json
import math
import os
import re
import sys
import types
from fractions import Fraction
import numpy as np

# Headless-Absicherung fuer CI-Runner ohne X11/Tk-Display
try:
    import tkinter as _tk  # noqa: F401
except ImportError:
    _tk_mod = types.ModuleType("tkinter")
    sys.modules["tkinter"] = _tk_mod
    sys.modules["tkinter.ttk"] = types.ModuleType("tkinter.ttk")
    sys.modules["tkinter.messagebox"] = types.ModuleType("tkinter.messagebox")
    sys.modules["tkinter.filedialog"] = types.ModuleType("tkinter.filedialog")


# Exakte rationale Referenzkonstanten aus Encoder_Helix_LP_Cert.thy & Optik_Drift_LP_Cert.thy
EXPECTED_ENC_RATIONALS = {
    "c0_enc": Fraction(642660376641, 1408233460000),
    "c1_enc": Fraction(-128016969, 70411673),
    "c2_enc": Fraction(-305958, 70411673),
    "c3_enc": Fraction(-81082198, 1760291825),
    "c4_enc": Fraction(7211988, 1760291825),
    "eps_enc": Fraction(21175422081, 1408233460000),
}

EXPECTED_OPT_RATIONALS = {
    "c0_opt": Fraction(153387, 12800),
    "c1_opt": Fraction(16497, 20000),
    "c2_opt": Fraction(-1671, 40000),
    "eps_opt": Fraction(1579, 12800),
}

CERTIFIED_ENCODER_UV_100 = (
    (61, 16), (54, 28), (42, 39), (26, 46), (8, 50),
    (-11, 49), (-30, 45), (-47, 37), (-60, 27), (-68, 14),
    (-71, 0), (-68, -14), (-59, -27), (-46, -38), (-29, -45),
    (-10, -49), (9, -50), (27, -46), (42, -38), (54, -28),
    (61, -15),
)

FARKAS_6PT_WITNESSES = (
    (Fraction(113760201, 704116730),  +1, 2),
    (Fraction(152755425, 1126586768), -1, 5),
    (Fraction(15825119, 140823346),   +1, 10),
    (Fraction(61910531, 352058365),   -1, 14),
    (Fraction(159172569, 704116730),  +1, 17),
    (Fraction(1062121299, 5632933840), -1, 20),
)


def _suchpfade():
    basis = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    kandidaten = [
        basis,
        os.getcwd(),
        os.path.join(basis, "Full"),
        os.path.join(basis, "NEU"),
        os.path.dirname(basis),
    ]
    eindeutig = []
    for p in kandidaten:
        ap = os.path.abspath(p)
        if os.path.isdir(ap) and ap not in eindeutig:
            eindeutig.append(ap)
    return eindeutig


def _lade_aktuelles_modul(basis_name, dateinamen, pflicht_marker):
    geprueft = []
    for ordner in _suchpfade():
        for name in dateinamen:
            pfad = os.path.join(ordner, name)
            if os.path.isfile(pfad):
                geprueft.append(pfad)
                with open(pfad, "r", encoding="utf-8") as fh:
                    inhalt = fh.read()
                if all(m in inhalt for m in pflicht_marker):
                    spec = importlib.util.spec_from_file_location(basis_name, pfad)
                    mod = importlib.util.module_from_spec(spec)
                    sys.modules[basis_name] = mod
                    spec.loader.exec_module(mod)
                    return mod, pfad
    raise ImportError(
        f"Kein Bilayer-kompatibles Modul '{basis_name}' gefunden. Geprüft: {geprueft}"
    )


def _kalibriere_heydemann_fallback(u_arr, v_arr):
    u = np.asarray(u_arr, dtype=float)
    v = np.asarray(v_arr, dtype=float)
    design = np.column_stack([np.ones_like(u), v ** 2, u * v, u, v])
    target = u ** 2
    coeffs, _, _, _ = np.linalg.lstsq(design, target, rcond=None)
    c0, c1, c2, c3, c4 = [float(x) for x in coeffs]
    eps_inf = float(np.max(np.abs(target - (design @ coeffs))))
    return {"coeffs": (c0, c1, c2, c3, c4), "eps_inf": eps_inf}


def _lese_thy_rationals(dateiname):
    """Liest rationale Konstanten der Form definition x :: real where 'x = (- p / q)' aus .thy."""
    for ordner in _suchpfade():
        pfad = os.path.join(ordner, dateiname)
        if os.path.isfile(pfad):
            with open(pfad, "r", encoding="utf-8") as fh:
                txt = fh.read()
            pattern = re.compile(
                r'definition\s+(\w+)\s*::\s*real\s+where\s+"[^"]*=\s*\(?\s*(-?\s*\d+)\s*(?:/\s*(\d+))?\s*\)?"'
            )
            gefunden = {}
            for name, num_s, den_s in pattern.findall(txt):
                num = int(num_s.replace(" ", ""))
                den = int(den_s) if den_s else 1
                gefunden[name] = Fraction(num, den)
            return pfad, gefunden
    return None, {}


def fuehre_gate_pruefung_aus():
    sm_mod, sm_pfad = _lade_aktuelles_modul(
        "Spinmodul",
        ("Spinmodul-v4.py", "Spinmodul-v3.py", "Spinmodul-v2.py", "Spinmodul.py", "Spinmodul_3.py"),
        ("def berechne_wkb_ci_isolation", "def berechne_iridium_spin_memory_loss"),
    )
    sp_mod, sp_pfad = _lade_aktuelles_modul(
        "Spintronic",
        ("Spintronic-v4.py", "Spintronic-v3.py", "Spintronic-v2.py", "Spintronic.py", "Spintronic_2.py"),
        ("wkb_iso_sig", "u_cpass_sig", "zeta_sml_sig"),
    )
    heyd_fn = getattr(sp_mod, "kalibriere_heydemann_ellipse", _kalibriere_heydemann_fallback)

    protokoll = []

    def registriere(name, bedingung, detail=""):
        protokoll.append({"check": name, "passed": bool(bedingung), "detail": detail})
        if not bedingung:
            raise AssertionError(f"Gate-Invariante verletzt: {name} ({detail})")

    # =========================================================================
    # STUFE 1: KOEFFIZIENTENFREIER CULCER-TENSOR-RAHMEN (12 TERME beta_1..6, P_1..6)
    # =========================================================================
    z = np.linspace(0.0, 1.0, 201)
    dz = float(z[1] - z[0])
    phi_z = 0.7 * np.sin(2.0 * np.pi * z)
    theta_z = 0.4 * np.cos(np.pi * z)
    m_unit = np.stack(
        [np.sin(theta_z) * np.cos(phi_z), np.sin(theta_z) * np.sin(phi_z), np.cos(theta_z)],
        axis=-1,
    )
    E_vec = np.broadcast_to(np.array([0.3, -0.5, 0.8]), m_unit.shape)
    A_anis = np.array([[1.0, 0.2, 0.0], [0.2, -0.6, 0.1], [0.0, 0.1, -0.4]])

    def _farbblock_kanaele(m, E):
        dm = np.gradient(m, dz, axis=0)
        Ez, div_m = E[:, 2:3], dm[:, 2:3]
        m_dot_E = np.sum(m * E, axis=-1, keepdims=True)
        d_mE = np.gradient(m_dot_E[:, 0], dz)[:, None]
        d_msq = np.gradient(np.sum(m * m, axis=-1), dz)[:, None]
        m_anis = m @ A_anis.T

        blau_dl = Ez * dm + np.pad(d_mE, ((0, 0), (2, 0))) + div_m * E
        rot_fl = np.cross(m, Ez * dm) + np.cross(m, np.pad(d_mE, ((0, 0), (2, 0)))) + np.cross(m, div_m * E)
        gelb_dl = m_anis * (Ez * d_msq + m[:, 2:3] * d_mE + m_dot_E * div_m)
        gruen_fl = np.cross(m, m_anis) * (Ez * d_msq + m[:, 2:3] * d_mE + m_dot_E * div_m)
        return blau_dl + gelb_dl, rot_fl + gruen_fl, gelb_dl

    # Check 1: Homogenitäts-Nullgesetz (m = const => alle 12 Gradiententerme exakt 0)
    m_const = np.broadcast_to(np.array([0.6, 0.0, 0.8]), m_unit.shape)
    dl_const, fl_const, _ = _farbblock_kanaele(m_const, E_vec)
    hom_max = max(float(np.max(np.abs(dl_const))), float(np.max(np.abs(fl_const))))
    registriere(
        "1. Culcer Homogenitaets-Nullgesetz (grad m = 0 => <s> = 0)",
        hom_max == 0.0,
        f"max|<s>|={hom_max:.2e}",
    )

    # Check 2: Norm-Ableitung d_z(m . m) = 0 im gesättigten Einheitsfeld |m(z)| = 1 (beta_4, P_4)
    grad_m_sq_unit = float(np.max(np.abs(np.gradient(np.sum(m_unit * m_unit, axis=-1), dz))))
    stufe = 0.5 * (1.0 - np.tanh((z - 0.5) / 0.08))[:, None]
    m_step = m_unit * stufe
    grad_m_sq_step = float(np.max(np.abs(np.gradient(np.sum(m_step * m_step, axis=-1), dz))))
    registriere(
        "2. Saettigungsnorm-Invarianz (|m|=1 => beta_4, P_4 inaktiv; Stufe aktiv)",
        (grad_m_sq_unit < 1e-12) and (grad_m_sq_step > 1.0),
        f"bulk={grad_m_sq_unit:.2e}, interface={grad_m_sq_step:.2f}",
    )

    # Check 3: Versteckte Tensorstufen in beta_4..6 (Skalar liefert m x m = 0 vs. Rang-2-Tensor != 0)
    dl_0, fl_0, gelb_anis = _farbblock_kanaele(m_step, E_vec)
    skalar_gelb = m_step * 1.5
    torque_skalar = float(np.max(np.abs(np.cross(m_step, skalar_gelb))))
    torque_tensor = float(np.max(np.abs(np.cross(m_step, gelb_anis))))
    registriere(
        "3. Tensorstufen-Wirksamkeit (m x m_skalar = 0 vs. Rang-2-Anisotropie > 0)",
        (torque_skalar < 1e-15) and (torque_tensor > 1e-2),
        f"T_skalar={torque_skalar:.2e}, T_tensor={torque_tensor:.3e}",
    )

    # Check 4: Strikte Inversionsparitäten unter m -> -m und E -> -E
    dl_m, fl_m, _ = _farbblock_kanaele(-m_step, E_vec)
    dl_e, fl_e, _ = _farbblock_kanaele(m_step, -E_vec)
    paritaet_ok = (
        np.allclose(dl_m, -dl_0, atol=1e-13)
        and np.allclose(fl_m, +fl_0, atol=1e-13)
        and np.allclose(dl_e, -dl_0, atol=1e-13)
        and np.allclose(fl_e, -fl_0, atol=1e-13)
    )
    registriere(
        "4. m- und E-Paritaet (DL ungerade in m, FL gerade in m, beide ungerade in E)",
        paritaet_ok,
        "exakt auf 1e-13",
    )

    # =========================================================================
    # STUFE 2: ZWEI-KANAL-PROJEKTION AUF CPASS-BILAYER & HEYDEMANN-ELLIPSE
    # =========================================================================
    basis_kobalt = {
        "d1_val": 0.1, "diam_val": 0.3, "gas_pressure_pa": 2.0, "gas_distance": 0.1,
        "E0_val": 50.0, "lambda_val": 0.1, "theta_deg": 45.0, "oam_ell": 1,
        "ambient_temp": 50.0, "sam_sigma": 1.0, "d_film_nm": 10.0, "d_ci_nm": 500.0,
        "material_typ": "Kobalt-Einkristall (hcp)", "gas_typ": "Iridium-Staub",
        "highz_active": False, "eemd_active": False,
    }
    res_p45 = sp_mod.fuehre_simulation_mit_option({**basis_kobalt, "theta_pol_deg": 45.0})
    res_135 = sp_mod.fuehre_simulation_mit_option({**basis_kobalt, "theta_pol_deg": 135.0})
    res_mhel = sp_mod.fuehre_simulation_mit_option({**basis_kobalt, "oam_ell": -1, "sam_sigma": -1.0})
    res_mono = sp_mod.fuehre_simulation_mit_option({**basis_kobalt, "d_film_nm": 0.0, "d_ci_nm": 0.0})

    s_p45 = res_p45["signals"]
    s_135 = res_135["signals"]
    s_mhel = res_mhel["signals"]

    # Check 5: Punktweise Chiralitäts- & Helizitäts-Antisymmetrie am Bilayer-Port
    anti_pol = float(np.max(np.abs(s_p45["u_cpass_sig"] + s_135["u_cpass_sig"])))
    anti_hel = float(np.max(np.abs(s_p45["j_L_sig"] + s_mhel["j_L_sig"])))
    registriere(
        "5. Chiralitaets- & Helizitaets-Antisymmetrie (45°<->135°, +hel<->-hel)",
        (anti_pol == 0.0) and (anti_hel == 0.0),
        f"dU={anti_pol:.2e}, dJ_L={anti_hel:.2e}",
    )

    # Check 6: Orthogonale Heydemann-Kanaltrennung (Damping-like -c1 vs. Field-like c2)
    kobalt_props = sp_mod.MATERIAL_PROPERTIES["Kobalt-Einkristall (hcp)"]
    solver = sm_mod.CPASS_NEGF_Solver(kobalt_props, alpha_kopplung=5.0, aspect_ratio=10e-9 / 0.3, n_grid=201)
    negf_out = solver.loese_selbstkonsistentes_system(323.15, 443.15, mu_L=15.0, ed_shift=-135.0)
    delta_rad = float(negf_out["spin_scatter_phase_rad"])

    phi_test = np.linspace(0.0, 2.0 * math.pi, 200, endpoint=False)
    fit_plus = heyd_fn(-0.023 + 0.68 * np.cos(phi_test - 0.5 * delta_rad), 0.50 * np.sin(phi_test + 0.5 * delta_rad))
    fit_minus = heyd_fn(-0.023 + 0.68 * np.cos(phi_test + 0.5 * delta_rad), 0.50 * np.sin(phi_test - 0.5 * delta_rad))
    c1_diff = abs(fit_plus["coeffs"][1] - fit_minus["coeffs"][1])
    c2_sum = abs(fit_plus["coeffs"][2] + fit_minus["coeffs"][2])
    disc_val = 4.0 * (-fit_plus["coeffs"][1]) - (fit_plus["coeffs"][2] ** 2)
    registriere(
        "6. Heydemann-Kanaltrennung (-c1 gerade [DL], c2 ungerade [FL], D > 0)",
        (abs(delta_rad) < 0.5 * math.pi) and (c1_diff < 1e-13) and (c2_sum < 1e-13) and (disc_val > 0.0),
        f"delta={math.degrees(delta_rad):+.3f}°, |c1+-c1-|={c1_diff:.2e}, |c2++c2-|={c2_sum:.2e}",
    )

    # Check 7: In-Plane-Aktivität dünner Kobalt-Filme (d_film=10 nm) & SML-Schranke
    bilayer_gain = float(res_p45["max_e_cpass"] / max(1e-30, res_mono["max_e_cpass"]))
    zeta_min = float(np.min(s_p45["zeta_sml_sig"]))
    zeta_max = float(np.max(s_p45["zeta_sml_sig"]))
    registriere(
        "7. Bilayer In-Plane-Aktivitaet (>1e8x Gain vs. Monolith) & SML in (0, 1]",
        (bilayer_gain > 1e8) and (0.0 < zeta_min <= zeta_max <= 1.0) and (negf_out["scba_clip_res"] == 0.0),
        f"gain={bilayer_gain:.2e}x, zeta=[{zeta_min:.3f}..{zeta_max:.3f}]",
    )

    # =========================================================================
    # STUFE 3: DIREKTE ÜBERGANGS-VERIFIKATION PYTHON <-> ISABELLE (.thy)
    # =========================================================================
    t_front = float(s_p45["T_FRONT"])
    enc_indices = [int(round((t_front + 3.50 + k * 0.15) / 0.01)) for k in range(21)]
    live_uv_100 = tuple(
        (int(round(s_p45["lissajous_I"][i] * 100)), int(round(s_p45["lissajous_Q"][i] * 100)))
        for i in enc_indices
    )
    registriere(
        "8. Live-Simulation reproduziert alle 21 Stuetzstellen aus Encoder_Helix_LP_Cert.thy",
        live_uv_100 == CERTIFIED_ENCODER_UV_100,
        "21/21 Stuetzstellen identisch",
    )

    # Exakte rationale Prüfung (fractions.Fraction) aller 42 Primal-Ungleichungen + 6-Punkt-Farkas + Sammeltheorie-Schranken
    c0 = EXPECTED_ENC_RATIONALS["c0_enc"]
    c1 = EXPECTED_ENC_RATIONALS["c1_enc"]
    c2 = EXPECTED_ENC_RATIONALS["c2_enc"]
    c3 = EXPECTED_ENC_RATIONALS["c3_enc"]
    c4 = EXPECTED_ENC_RATIONALS["c4_enc"]
    eps = EXPECTED_ENC_RATIONALS["eps_enc"]

    primal_42_ok = True
    for u_int, v_int in CERTIFIED_ENCODER_UV_100:
        u_f, v_f = Fraction(u_int, 100), Fraction(v_int, 100)
        res_f = (u_f ** 2) - (c0 + (v_f ** 2) * c1 + (u_f * v_f) * c2 + u_f * c3 + v_f * c4)
        if not (-eps <= res_f <= eps):
            primal_42_ok = False
            break

    sum_y = sum(w[0] for w in FARKAS_6PT_WITNESSES)
    m0 = sum(y * sgn * 1 for y, sgn, _ in FARKAS_6PT_WITNESSES)
    m1 = sum(y * sgn * (Fraction(CERTIFIED_ENCODER_UV_100[k][1], 100) ** 2) for y, sgn, k in FARKAS_6PT_WITNESSES)
    m2 = sum(
        y * sgn * (Fraction(CERTIFIED_ENCODER_UV_100[k][0], 100) * Fraction(CERTIFIED_ENCODER_UV_100[k][1], 100))
        for y, sgn, k in FARKAS_6PT_WITNESSES
    )
    m3 = sum(y * sgn * Fraction(CERTIFIED_ENCODER_UV_100[k][0], 100) for y, sgn, k in FARKAS_6PT_WITNESSES)
    m4 = sum(y * sgn * Fraction(CERTIFIED_ENCODER_UV_100[k][1], 100) for y, sgn, k in FARKAS_6PT_WITNESSES)
    dual_obj = sum(y * sgn * (Fraction(CERTIFIED_ENCODER_UV_100[k][0], 100) ** 2) for y, sgn, k in FARKAS_6PT_WITNESSES)

    D_enc = 4 * (-c1) - (c2 ** 2)
    sin_sq_enc = (c2 ** 2) / (4 * (-c1))
    u0_enc = (-(2 * c1 * c3) + c2 * c4) / D_enc
    v0_enc = (c2 * c3 + 2 * c4) / D_enc
    korollar_ok = (
        (D_enc > 7)
        and (Fraction(2, 1000000) < sin_sq_enc < Fraction(3, 1000000))
        and (Fraction(-24, 1000) < u0_enc < Fraction(-23, 1000))
        and (Fraction(1, 1000) < v0_enc < Fraction(2, 1000))
    )
    farkas_ok = (sum_y == 1) and (m0 == m1 == m2 == m3 == m4 == 0) and (dual_obj == eps)

    # Direkter Datei-Abgleich gegen vorhandene .thy-Dateien im Repository
    thy_sync_ok = True
    gepruefte_thys = []
    enc_pfad, enc_dict = _lese_thy_rationals("Encoder_Helix_LP_Cert.thy")
    if enc_pfad is not None:
        gepruefte_thys.append(os.path.basename(enc_pfad))
        for k_name, exp_frac in EXPECTED_ENC_RATIONALS.items():
            if enc_dict.get(k_name) != exp_frac:
                thy_sync_ok = False
    opt_pfad, opt_dict = _lese_thy_rationals("Optik_Drift_LP_Cert.thy")
    if opt_pfad is not None:
        gepruefte_thys.append(os.path.basename(opt_pfad))
        for k_name, exp_frac in EXPECTED_OPT_RATIONALS.items():
            if opt_dict.get(k_name) != exp_frac:
                thy_sync_ok = False

    registriere(
        "9. Exakte rationale LP-/Farkas-Bruecke & .thy-Dateisynchronisation",
        primal_42_ok and farkas_ok and korollar_ok and thy_sync_ok,
        f"thys={gepruefte_thys if gepruefte_thys else ['intern']}",
    )
    # Check 10: Abschnitt 5F — Strikte WKB- & Tinkham-G0-Monotonie (planck_wkb_tinkham_bilayer_monotonicity)
    eta_iso_05, p_wkb_05 = sm_mod.berechne_wkb_ci_isolation(0.5e-9, d_film_m=10.0e-9, d1_sub=0.1)
    eta_iso_20, p_wkb_20 = sm_mod.berechne_wkb_ci_isolation(2.0e-9, d_film_m=10.0e-9, d1_sub=0.1)
    eta_iso_500, p_wkb_500 = sm_mod.berechne_wkb_ci_isolation(500.0e-9, d_film_m=10.0e-9, d1_sub=0.1)
    tink_2nm = sm_mod.berechne_fuchs_sondheimer_tinkham_schirmung(2.0e-9, 1.6e7)
    tink_10nm = sm_mod.berechne_fuchs_sondheimer_tinkham_schirmung(10.0e-9, 1.6e7)
    b_thin, _ = sm_mod.berechne_schelkunoff_mehrfachreflexion_db(5e-4, 6.6e-3, 5.8e7)
    b_thick, _ = sm_mod.berechne_schelkunoff_mehrfachreflexion_db(0.1, 1e-4, 1.6e7)
    sec5f_ok = (
        (0.0 < p_wkb_20 < p_wkb_05 < 1.0)
        and (0.0 < eta_iso_05 < eta_iso_20 < 1.0)
        and (eta_iso_500 == 1.0 and p_wkb_500 == 0.0)
        and (0.0 < tink_2nm["G_sq"] < tink_10nm["G_sq"])
        and (0.0 < tink_10nm["T_tinkham"] < tink_2nm["T_tinkham"] < 1.0)
        and (b_thin < -5.0 and b_thick == 0.0)
    )
    registriere(
        "10. Abschnitt 5F: WKB-Isolation(hbar), Tinkham-G0(h) & Schelkunoff-Monotonie",
        sec5f_ok,
        f"P_WKB(0.5->2nm)={p_wkb_05:.2e}->{p_wkb_20:.2e}, SE_10nm={tink_10nm['se_tinkham_db']:.1f}dB",
    )

    # Check 11: Baustein 2B (2.3) — Hochtemperatur-Energiegitter-Guard fuer T_L > 750 K bei konstantem dE
    solver_ht = sm_mod.CPASS_NEGF_Solver(kobalt_props, alpha_kopplung=5.0, aspect_ratio=10e-9 / 0.3, n_grid=201)
    dE_std = solver_ht.dE
    out_std = solver_ht.loese_selbstkonsistentes_system(323.15, 443.15, mu_L=15.0, ed_shift=-135.0)
    out_ht = solver_ht.loese_selbstkonsistentes_system(950.0, 1100.0, mu_L=15.0, ed_shift=-135.0)
    dE_ht = solver_ht.dE
    ht_guard_ok = (
        (not out_std["grid_expanded"])
        and (out_std["grid_n_pts"] == 201)
        and out_ht["grid_expanded"]
        and (out_ht["grid_n_pts"] > 201)
        and (abs(dE_ht - dE_std) < 1e-12)
        and (out_ht["scba_clip_res"] == 0.0)
    )
    registriere(
        "11. Hochtemperatur-Energiegitter-Guard (T_L = 950 K > 750 K, dE = const)",
        ht_guard_ok,
        f"n_pts: 201->{out_ht['grid_n_pts']}, E_max={out_ht['grid_e_max_mev']:.1f} meV, |ddE|={abs(dE_ht-dE_std):.1e}",
    )


    handover = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "gate_passed": True,
        "loaded_modules": {
            "Spinmodul": os.path.basename(sm_pfad),
            "Spintronic": os.path.basename(sp_pfad),
        },
        "verified_thy_files": gepruefte_thys,
        "bilayer_metrics": {
            "max_e_cpass_uV_m": round(res_p45["max_e_cpass"] * 1e6, 4),
            "max_u_cpass_uV": round(res_p45["max_u_cpass"] * 1e6, 4),
            "gain_vs_monolith": float(f"{bilayer_gain:.4e}"),
            "zeta_sml_min": round(zeta_min, 5),
            "negf_spin_scatter_phase_deg": round(math.degrees(delta_rad), 5),
        },
        "certified_heydemann_rationals": {
            k: f"{v.numerator}/{v.denominator}" for k, v in EXPECTED_ENC_RATIONALS.items()
        },
        "checks": protokoll,
    }
    return handover


def main():
    parser = argparse.ArgumentParser(description="CI-Gate: Culcer-Tensor-Rahmen & Isabelle-Übergangscheck")
    parser.add_argument("--json-out", default="cpass_gate_handover.json", help="Pfad für das Gate-Handover-JSON")
    args = parser.parse_args()

    handover = fuehre_gate_pruefung_aus()
    print("=" * 80)
    print("PYTHON -> ISABELLE2026 GATE: TENSOR-RAHMEN & ZERTIFIKATS-SYNCHRONISATION")
    print("=" * 80)
    for eintrag in handover["checks"]:
        print(f"  [OK] {eintrag['check']}  ({eintrag['detail']})")
    print("-" * 80)
    bm = handover["bilayer_metrics"]
    print(f"  Module : {handover['loaded_modules']['Spinmodul']} + {handover['loaded_modules']['Spintronic']}")
    print(f"  Bilayer: E_cpass={bm['max_e_cpass_uV_m']:.2f} µV/m | U_cpass={bm['max_u_cpass_uV']:.2f} µV | "
          f"Gain={bm['gain_vs_monolith']:.2e}x | delta_NEGF={bm['negf_spin_scatter_phase_deg']:+.3f}°")
    print("=" * 80)

    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as fh:
            json.dump(handover, fh, indent=2, ensure_ascii=False)
        print(f"[Gate-Handover geschrieben] {args.json_out}")


if __name__ == "__main__":
    main()

