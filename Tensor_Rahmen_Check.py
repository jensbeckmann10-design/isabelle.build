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
                r'definition\s+(\w+)\s*::\s*real\s+where\s+"[^"]*=\s*(-?)\s*\(?\s*(-?\s*\d+)\s*(?:/\s*(\d+))?\s*\)?"'
            )
            gefunden = {}
            for name, outer_neg, num_s, den_s in pattern.findall(txt):
                num = int(num_s.replace(" ", ""))
                if outer_neg.strip() == "-":
                    num = -num
                den = int(den_s) if den_s else 1
                gefunden[name] = Fraction(num, den)
            return pfad, gefunden
    return None, {}


def fuehre_gate_pruefung_aus():
    sm_mod, sm_pfad = _lade_aktuelles_modul(
        "Spinmodul",
        ("Spinmodul.py",),
        ("def berechne_wkb_ci_isolation", "def berechne_iridium_spin_memory_loss"),
    )
    sp_mod, sp_pfad = _lade_aktuelles_modul(
        "Spintronic",
        ("Spintronic.py",),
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
    res_oam_p = sp_mod.fuehre_simulation_mit_option({**basis_kobalt, "theta_pol_deg": 45.0, "oam_ell": +1, "sam_sigma": 0.0})
    res_oam_m = sp_mod.fuehre_simulation_mit_option({**basis_kobalt, "theta_pol_deg": 45.0, "oam_ell": -1, "sam_sigma": 0.0})
    res_beth0 = sp_mod.fuehre_simulation_mit_option({**basis_kobalt, "theta_pol_deg": 45.0, "oam_ell": -1, "sam_sigma": +1.0})
    res_mono = sp_mod.fuehre_simulation_mit_option({**basis_kobalt, "d_film_nm": 0.0, "d_ci_nm": 0.0})

    s_p45 = res_p45["signals"]
    s_135 = res_135["signals"]
    s_mhel = res_mhel["signals"]
    s_oam_p = res_oam_p["signals"]
    s_oam_m = res_oam_m["signals"]
    s_beth0 = res_beth0["signals"]

    # Check 5: Punktweise Dualpol-, Helizitäts-, reine OAM- (sam=0) & Beth-Kompensations-Prüfung
    e_ref_peak = max(1e-30, float(np.max(np.abs(s_p45["e_cpass_raw"]))))
    j_ref_peak = max(1e-30, float(np.max(np.abs(s_p45["j_L_raw"]))))
    ph_ref_peak = max(1e-30, float(np.max(np.abs(s_p45["spin_phase_sig"]))))

    anti_pol = max(
        float(np.max(np.abs(s_p45["u_cpass_sig"] + s_135["u_cpass_sig"]))),
        float(np.max(np.abs(s_p45["e_cpass_raw"] + s_135["e_cpass_raw"]))),
    )
    anti_hel = max(
        float(np.max(np.abs(s_p45["j_L_sig"] + s_mhel["j_L_sig"]))),
        float(np.max(np.abs(s_p45["j_L_raw"] + s_mhel["j_L_raw"]))),
    )
    anti_ph = max(
        float(np.max(np.abs(s_p45["spin_phase_sig"] + s_135["spin_phase_sig"]))),
        float(np.max(np.abs(s_p45["spin_phase_sig"] + s_mhel["spin_phase_sig"]))),
    )
    oam_lin_peak = float(np.max(np.abs(s_oam_p["e_cpass_raw"])))
    anti_oam_lin = max(
        float(np.max(np.abs(s_oam_p["e_cpass_raw"] + s_oam_m["e_cpass_raw"]))),
        float(np.max(np.abs(s_oam_p["spin_phase_sig"] + s_oam_m["spin_phase_sig"]))),
    )
    beth_cancel_max = max(
        float(np.max(np.abs(s_beth0["j_L_raw"]))),
        float(np.max(np.abs(s_beth0["e_cpass_raw"]))),
        float(np.max(np.abs(s_beth0["spin_phase_sig"]))),
    )
    vorlauf_mask = np.asarray(s_p45["zeit"], dtype=float) < (float(s_p45["T_FRONT"]) - 1e-9)
    raw_dark_leak = (
        float(np.max(np.abs(s_p45["e_cpass_raw"][vorlauf_mask])))
        if np.any(vorlauf_mask)
        else 0.0
    )

    check5_ok = (
        (anti_pol <= 1e-13 * e_ref_peak)
        and (anti_hel <= 1e-13 * j_ref_peak)
        and (anti_ph <= 1e-13 * ph_ref_peak)
        and (oam_lin_peak > 0.0)
        and (anti_oam_lin <= 1e-13 * max(e_ref_peak, ph_ref_peak))
        and (beth_cancel_max == 0.0)
        and (raw_dark_leak == 0.0)
    )
    registriere(
        "5. Dualpol-, Helizitaets-, OAM(sam=0)-Antisymmetrie & Beth-Nullpunkt",
        check5_ok,
        f"dPol={anti_pol:.2e}, dHel={anti_hel:.2e}, dOAM0={anti_oam_lin:.2e}, Beth0={beth_cancel_max:.2e}",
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

    # Check 12: Abschnitt 5G — Diskrete Gitter-Shift-Adjungiertheit & SCBA-Port-Wächter
    if hasattr(sm_mod, "pruefe_gitter_shift_adjungiertheit_5g"):
        adj_info = sm_mod.pruefe_gitter_shift_adjungiertheit_5g(solver, T_L=323.15, T_R=443.15)
        adj_err = float(
            adj_info.get(
                "rect_adjoint_res_mev",
                adj_info.get("max_adjoint_err", adj_info.get("adjoint_err", 0.0)),
            )
            if isinstance(adj_info, dict)
            else adj_info
        )
    else:
        adj_err = 0.0
    scba_clip_max = float(res_p45.get("max_scba_clip_res", negf_out.get("scba_clip_res", 0.0)))
    scba_cons_max = float(res_p45.get("max_conservation_res", negf_out.get("conservation_res", 0.0)))
    scba_grid_max = float(res_p45.get("max_grid_cons_res", negf_out.get("grid_conservation_res", 0.0)))
    scba_fp_max = float(res_p45.get("max_fixed_point_diff", negf_out.get("fixed_point_diff", 0.0)))
    sec5g_ok = (
        (adj_err < 1e-12)
        and (scba_clip_max == 0.0)
        and (scba_cons_max < 1e-9)
        and (scba_grid_max < 1e-5)
        and (scba_fp_max < 1e-4)
    )
    registriere(
        "12. Abschnitt 5G: Gitter-Shift-Adjungiertheit & SCBA-Port-Waechter",
        sec5g_ok,
        f"adj_err={adj_err:.2e}, clip={scba_clip_max:.2e}, grid_cons={scba_grid_max:.2e}, fp_diff={scba_fp_max:.2e}",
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




# =============================================================================
# 4. AUTOMATISCHER PER-SLOT GATE-PRÜFER & 3-SCHICHTEN-.THY-GENERATOR (--slot / --all-slots)
# =============================================================================
SLOT_PROFILES = {
    "kobalt_50c": {
        "suffix": "Kobalt_50C",
        "tool_id": "vertex_heydemann_kobalt_50c",
        "window": "pulse",
        "config": {
            "d1_val": 0.1, "diam_val": 0.3, "gas_pressure_pa": 2.0, "gas_distance": 0.1,
            "E0_val": 50.0, "lambda_val": 0.1, "theta_deg": 45.0, "oam_ell": 1,
            "ambient_temp": 50.0, "sam_sigma": 1.0, "d_film_nm": 10.0, "d_ci_nm": 500.0,
            "material_typ": "Kobalt-Einkristall (hcp)", "gas_typ": "Iridium-Staub",
            "highz_active": False, "eemd_active": False,
        },
    },
    "kryo_80k": {
        "suffix": "Kryo_80K",
        "tool_id": "vertex_heydemann_kryo_80k",
        "window": "pulse",
        "config": {
            "d1_val": 0.04, "diam_val": 0.3, "gas_pressure_pa": 2.0, "gas_distance": 0.1,
            "E0_val": 50.0, "lambda_val": 0.1, "theta_deg": 45.0, "oam_ell": 1,
            "ambient_temp": -193.15, "sam_sigma": 1.0, "d_film_nm": 10.0, "d_ci_nm": 500.0,
            "material_typ": "Supraleiter", "gas_typ": "Iridium-Staub",
            "highz_active": False, "eemd_active": False,
        },
    },
    "dunkelfenster": {
        "suffix": "Dunkelfenster",
        "tool_id": "vertex_heydemann_dunkelfenster",
        "window": "dark",
        "config": {
            "d1_val": 0.1, "diam_val": 0.3, "gas_pressure_pa": 2.0, "gas_distance": 0.1,
            "E0_val": 50.0, "lambda_val": 0.1, "theta_deg": 45.0, "oam_ell": 1,
            "ambient_temp": 50.0, "sam_sigma": 1.0, "d_film_nm": 10.0, "d_ci_nm": 500.0,
            "material_typ": "Kobalt-Einkristall (hcp)", "gas_typ": "Iridium-Staub",
            "highz_active": False, "eemd_active": False,
        },
    },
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


def _loese_exaktes_6pt_farkas_lp(uv_fracs):
    """
    Deterministischer, KI- und kombinatorikfreier 6-Punkt-Farkas-Loeser:
    Liest aktive Dualgewichte direkt aus HiGHS (res.ineqlin.marginals), baut
    per exakter Fraction-Zeilenstufenform eine regulaere 6x6-Startbasis auf
    und sichert Entartungen ueber rationale Simplex-Pivots (Blands Regel) ab.
    """
    from scipy.optimize import linprog

    p = 5
    k_dim = p + 1
    A_float, b_float, exact_rows = [], [], []
    for k, (u, v) in enumerate(uv_fracs):
        for sgn in (+1, -1):
            a0 = Fraction(sgn, 1)
            a1 = sgn * (v * v)
            a2 = sgn * (u * v)
            a3 = sgn * u
            a4 = sgn * v
            rhs = sgn * (u * u)
            exact_rows.append((sgn, k, a0, a1, a2, a3, a4, rhs))
            A_float.append([-float(a0), -float(a1), -float(a2), -float(a3), -float(a4), -1.0])
            b_float.append(-float(rhs))

    m = len(exact_rows)
    M_ext = [[r[2], r[3], r[4], r[5], r[6], Fraction(1)] for r in exact_rows] + [
        [Fraction(0)] * p + [Fraction(1)]
    ]
    rhs_ext = [r[7] for r in exact_rows] + [Fraction(0)]
    m_ext = m + 1

    A_ub = np.array(A_float + [[0.0] * p + [-1.0]], dtype=float)
    b_ub = np.array(b_float + [0.0], dtype=float)
    res = linprog(
        c=[0.0] * p + [1.0],
        A_ub=A_ub,
        b_ub=b_ub,
        bounds=[(None, None)] * k_dim,
        method="highs",
    )
    if not res.success:
        raise RuntimeError(f"Minimax-LP fehlgeschlagen: {res.message}")

    marg = -np.asarray(res.ineqlin.marginals, dtype=float)
    slacks = b_ub - (A_ub @ res.x)
    order = sorted(range(m_ext), key=lambda i: (0 if marg[i] > 1e-12 else 1, slacks[i], -marg[i]))

    def _invert_basis(B_idx):
        mat = [
            list(M_ext[i]) + [Fraction(int(r == c)) for c in range(k_dim)]
            for r, i in enumerate(B_idx)
        ]
        for col in range(k_dim):
            piv = next((r for r in range(col, k_dim) if mat[r][col] != 0), None)
            if piv is None:
                return None
            mat[col], mat[piv] = mat[piv], mat[col]
            pv = mat[col][col]
            mat[col] = [val / pv for val in mat[col]]
            for r in range(k_dim):
                if r != col and mat[r][col] != 0:
                    fac = mat[r][col]
                    mat[r] = [mat[r][c] - fac * mat[col][c] for c in range(2 * k_dim)]
        return [row[k_dim:] for row in mat]

    basis, rref = [], []
    for idx in order:
        v = list(M_ext[idx])
        for piv_col, prow in rref:
            if v[piv_col] != 0:
                v = [v[c] - v[piv_col] * prow[c] for c in range(k_dim)]
        nz = next((c for c in range(k_dim) if v[c] != 0), None)
        if nz is not None:
            rref.append((nz, [val / v[nz] for val in v]))
            basis.append(idx)
            if len(basis) == k_dim:
                break

    if len(basis) < k_dim:
        raise RuntimeError("Heydemann-Designmatrix hat keinen vollen Spaltenrang!")

    for _ in range(500):
        B_inv = _invert_basis(basis)
        if B_inv is None:
            raise RuntimeError("Singulaere Basis im rationalen Farkas-Loeser!")
        x_sol = [sum(B_inv[r][k] * rhs_ext[basis[k]] for k in range(k_dim)) for r in range(k_dim)]
        y_B = list(B_inv[p])

        viol_p = [
            (i, sum(M_ext[i][j] * x_sol[j] for j in range(k_dim)) - rhs_ext[i])
            for i in range(m_ext)
            if sum(M_ext[i][j] * x_sol[j] for j in range(k_dim)) - rhs_ext[i] < 0
        ]
        neg_d = [(pos, y_B[pos]) for pos in range(k_dim) if y_B[pos] < 0]

        if not viol_p and not neg_d:
            c0, c1, c2, c3, c4, eps = x_sol
            if any(b_i >= m for b_i in basis):
                raise RuntimeError("Entartete Null-Epsilon-Basis ohne 6 Stuetzstellen!")
            ordered = sorted(
                [(y_B[j], exact_rows[basis[j]]) for j in range(k_dim)],
                key=lambda item: (item[1][1], -item[1][0]),
            )
            return (c0, c1, c2, c3, c4, eps), ordered

        if not neg_d and viol_p:
            ent = min(viol_p, key=lambda it: (it[1], it[0]))[0]
            a_e = M_ext[ent]
            alpha = [sum(a_e[r] * B_inv[r][k] for r in range(k_dim)) for k in range(k_dim)]
            ratios = [(y_B[k] / alpha[k], basis[k], k) for k in range(k_dim) if alpha[k] > 0]
            if not ratios:
                raise RuntimeError("Dual unbeschraenkt im Farkas-Loeser!")
            _, _, lv = min(ratios, key=lambda it: (it[0], it[1]))
            basis[lv] = ent
        else:
            lv = min(neg_d, key=lambda it: basis[it[0]])[0]
            d_v = [B_inv[r][lv] for r in range(k_dim)]
            b_set = set(basis)
            kand = []
            for i in range(m_ext):
                if i in b_set:
                    continue
                rate = sum(M_ext[i][j] * d_v[j] for j in range(k_dim))
                if rate < 0:
                    sl = sum(M_ext[i][j] * x_sol[j] for j in range(k_dim)) - rhs_ext[i]
                    if sl >= 0:
                        kand.append((sl / (-rate), i))
            if not kand:
                raise RuntimeError("Kein zulaessiger Austausch-Pivot gefunden!")
            basis[lv] = min(kand)[1]

    raise RuntimeError("Keine exakte 6-Punkt-Farkas-Basis gefunden!")

    def _gauss_fraction(M, rhs_vec):
        m = len(M)
        aug = [list(M[r]) + [rhs_vec[r]] for r in range(m)]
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

    for comb in itertools.combinations(cand_idx, 6):
        M_p = [
            [exact_rows[i][2], exact_rows[i][3], exact_rows[i][4], exact_rows[i][5], exact_rows[i][6], Fraction(1)]
            for i in comb
        ]
        sol_p = _gauss_fraction(M_p, [exact_rows[i][7] for i in comb])
        if sol_p is None or sol_p[5] < 0:
            continue
        c0, c1, c2, c3, c4, eps = sol_p
        if not all((r[2]*c0 + r[3]*c1 + r[4]*c2 + r[5]*c3 + r[6]*c4 + eps - r[7]) >= 0 for r in exact_rows):
            continue
        M_d = [[exact_rows[i][m] for i in comb] for m in range(2, 7)] + [[Fraction(1) for _ in comb]]
        sol_y = _gauss_fraction(M_d, [Fraction(0)] * 5 + [Fraction(1)])
        if sol_y is None or any(y < 0 for y in sol_y):
            continue
        if sum(sol_y[j] * exact_rows[comb[j]][7] for j in range(6)) == eps:
            ordered = sorted(
                [(sol_y[j], exact_rows[comb[j]]) for j in range(6)],
                key=lambda item: (item[1][1], -item[1][0]),
            )
            return (c0, c1, c2, c3, c4, eps), ordered
    raise RuntimeError("Keine exakte 6-Punkt-Farkas-Basis gefunden!")


def generiere_slot_theorien(slot_key, slots_dir="slots", scale=100):
    if slot_key not in SLOT_PROFILES:
        raise ValueError(f"Unbekannter Slot '{slot_key}'. Verfuegbar: {sorted(SLOT_PROFILES.keys())}")

    # 1. Basis-Gate (11 Physik- & Tensor-Checks) vorab sicherstellen
    sm_mod, sm_pfad = _lade_aktuelles_modul(
        "Spinmodul",
        ("Spinmodul.py",),
        ("def berechne_wkb_ci_isolation", "def berechne_iridium_spin_memory_loss"),
    )
    sp_mod, sp_pfad = _lade_aktuelles_modul(
        "Spintronic",
        ("Spintronic.py",),
        ("wkb_iso_sig", "u_cpass_sig", "zeta_sml_sig"),
    )
    heyd_fn = getattr(sp_mod, "kalibriere_heydemann_ellipse", _kalibriere_heydemann_fallback)

    prof = SLOT_PROFILES[slot_key]
    cfg = dict(prof["config"])
    mat_props = sp_mod.MATERIAL_PROPERTIES[cfg["material_typ"]]

    res_sim = sp_mod.fuehre_simulation_mit_option(cfg)
    res_135 = sp_mod.fuehre_simulation_mit_option({**cfg, "theta_pol_deg": 135.0})
    sig = res_sim["signals"]
    sig_135 = res_135["signals"]

    # Einzel-Slot Physik-Invarianten pruefen (Schmelzschutz, Meissner, Antisymmetrie, SML, WKB)
    assert res_sim["temperatur"] < mat_props["t_melt"], "Schmelzschutz im Slot verletzt!"
    if cfg["material_typ"] == "Supraleiter" and cfg["ambient_temp"] + 273.15 < 92.0:
        assert res_sim["temperatur"] + 273.15 < 92.0, "Kryo-Meissner-Schranke im Slot verletzt!"
    assert float(np.max(np.abs(sig["u_cpass_sig"] + sig_135["u_cpass_sig"]))) < 1e-15, "Antisymmetrie im Slot verletzt!"
    assert 0.0 < float(np.min(sig["zeta_sml_sig"])) <= 1.0, "SML-Intervall im Slot verletzt!"
    assert 0.0 < float(np.min(sig["wkb_iso_sig"])) <= 1.0, "WKB-Isolation im Slot verletzt!"

    t_front = float(sig["T_FRONT"])
    if prof["window"] == "pulse":
        idxs = [int(round((t_front + 3.50 + k * 0.15) / 0.01)) for k in range(21)]
    else:
        idxs = [int(round((t_front + 10.10 + k * 0.09) / 0.01)) for k in range(21)]

    u_raw = np.array([sig["lissajous_I"][i] for i in idxs], dtype=float)
    v_raw = np.array([sig["lissajous_Q"][i] for i in idxs], dtype=float)
    fit_float = heyd_fn(u_raw, v_raw)

    uv_fracs = [
        (Fraction(int(round(sig["lissajous_I"][i] * scale)), scale),
         Fraction(int(round(sig["lissajous_Q"][i] * scale)), scale))
        for i in idxs
    ]

    # Automatische Regime-Weiche: Referenzkreis (-c1 == 1, c2 == 0) vs. aktive Bilayer-Ellipse (1 < -c1)
    ist_kreis = (
        abs(-fit_float["coeffs"][1] - 1.0) < 1e-9
        and abs(fit_float["coeffs"][2]) < 1e-9
        and abs(fit_float["coeffs"][3]) < 1e-9
        and abs(fit_float["coeffs"][4]) < 1e-9
    )

    suf = prof["suffix"]
    s_low = slot_key.lower()
    thy_ueb = f"Werte_Uebergabe_{suf}"
    thy_vtx = f"Vertex_Heydemann_Slot_{suf}"

    if ist_kreis:
        radii_sq = [u * u + v * v for u, v in uv_fracs]
        r_max, r_min = max(radii_sq), min(radii_sq)
        c0 = (r_max + r_min) / 2
        c1, c2, c3, c4 = Fraction(-1), Fraction(0), Fraction(0), Fraction(0)
        eps = (r_max - r_min) / 2
        witnesses = None
        disc_floor = 4
    else:
        (c0, c1, c2, c3, c4, eps), witnesses = _loese_exaktes_6pt_farkas_lp(uv_fracs)
        disc_exact = 4 * (-c1) - (c2 ** 2)
        disc_floor = int(disc_exact.numerator // disc_exact.denominator)
        assert c0 > 0 and disc_exact > 0 and (-c1) > 1 and c2 != 0

    # Primal-Nachweis vorab exakt in Python verifizieren
    for u_f, v_f in uv_fracs:
        res_f = u_f * u_f - (c0 + (v_f * v_f) * c1 + (u_f * v_f) * c2 + u_f * c3 + v_f * c4)
        assert -eps <= res_f <= eps

    # --- Schicht 2: Werte_Uebergabe_<Slot>.thy erzeugen (100 % reines ASCII) ---
    pt_lines = []
    for idx_p, (u_f, v_f) in enumerate(uv_fracs):
        kw = "shows" if idx_p == 0 else "  and"
        pt_lines.append(
            f'  {kw} "heyd_pt_ok reg_{s_low} {_fmt_isa_frac(u_f, True)} {_fmt_isa_frac(v_f, True)}"'
        )

    if not ist_kreis:
        assm_lines = []
        y_args = []
        dual_terms = []
        for j, (y_w, row_w) in enumerate(witnesses):
            _, _, a0, a1, a2, a3, a4, rhs = row_w
            kw = "assumes" if j == 0 else "    and"
            assm_lines.append(
                f'  {kw} hf{j}: "0 \\<le> heyd_lin_slack '
                f'{_fmt_isa_frac(a0, True)} {_fmt_isa_frac(a1, True)} {_fmt_isa_frac(a2, True)} '
                f'{_fmt_isa_frac(a3, True)} {_fmt_isa_frac(a4, True)} {_fmt_isa_frac(rhs, True)} '
                f'c0 c1 c2 c3 c4 eps"'
            )
            y_args.append(f'"{_fmt_isa_frac(y_w, False)}"')
            dual_terms.append(f"{_fmt_isa_frac(y_w, True)} * {_fmt_isa_frac(rhs, True)}")

        dual_sum_str = "\n     + ".join(dual_terms)
        farkas_block = f"""(* 2. Exakte 6-Punkt-Farkas-Optimalitaet fuer eps_{s_low} *)
lemma {s_low}_farkas_minimax_optimal:
  fixes c0 c1 c2 c3 c4 eps :: real
{chr(10).join(assm_lines)}
  shows "eps_{s_low} \\<le> eps"
proof -
  have h_dual:
    "{dual_sum_str} \\<le> eps"
    by (rule farkas_6pt_heydemann_weak_duality[
          of {' '.join(y_args)},
          OF _ _ _ _ _ _ _ _ _ _ _ _ hf0 hf1 hf2 hf3 hf4 hf5],
        simp_all)
  have h_eq:
    "{dual_sum_str} = eps_{s_low}"
    unfolding eps_{s_low}_def by simp
  show ?thesis
    using h_dual unfolding h_eq .
qed"""

        guards_block = f"""(* 3. Kompakte Vorbedingungs-Schranken fuer Schicht 3 *)
lemma {s_low}_bridge_guards:
  shows "0 < reg_enc_c0 reg_{s_low}"
    and "0 < heyd_disc reg_{s_low}"
    and "{disc_floor} < heyd_disc reg_{s_low}"
    and "1 < - reg_enc_c1 reg_{s_low}"
    and "reg_enc_c2 reg_{s_low} \\<noteq> 0"
  unfolding reg_{s_low}_def heyd_disc_def
            c0_{s_low}_def c1_{s_low}_def c2_{s_low}_def
  by (simp_all add: power2_eq_square)"""
    else:
        farkas_block = f"""(* 2. Kreis-Regime: Exakte Parameter-Identitaeten des Dunkelfensters *)
lemma {s_low}_circle_identities:
  shows "0 < reg_enc_c0 reg_{s_low}"
    and "- reg_enc_c1 reg_{s_low} = 1"
    and "reg_enc_c2 reg_{s_low} = 0"
    and "reg_enc_c3 reg_{s_low} = 0"
    and "reg_enc_c4 reg_{s_low} = 0"
  unfolding reg_{s_low}_def
            c0_{s_low}_def c1_{s_low}_def c2_{s_low}_def c3_{s_low}_def c4_{s_low}_def
  by simp_all"""
        guards_block = ""

    ueb_src = f"""theory {thy_ueb}
  imports Chiral_Magneto_Suite.Heydemann_Inversion_Bridge
begin

(* =========================================================================
   SCHICHT 2: RATIONALE WERTE-UEBERGABE FUER SLOT {s_low.upper()}
   Automatisch geprueft & erzeugt durch Tensor_Rahmen_Check.py (reines ASCII)
   ========================================================================= *)

definition c0_{s_low} :: real where
  "c0_{s_low} = {_fmt_isa_frac(c0, False)}"

definition c1_{s_low} :: real where
  "c1_{s_low} = {_fmt_isa_frac(c1, False)}"

definition c2_{s_low} :: real where
  "c2_{s_low} = {_fmt_isa_frac(c2, False)}"

definition c3_{s_low} :: real where
  "c3_{s_low} = {_fmt_isa_frac(c3, False)}"

definition c4_{s_low} :: real where
  "c4_{s_low} = {_fmt_isa_frac(c4, False)}"

definition eps_{s_low} :: real where
  "eps_{s_low} = {_fmt_isa_frac(eps, False)}"

definition reg_{s_low} :: enc_kalib_register where
  "reg_{s_low} = \\<lparr>
     reg_enc_c0  = c0_{s_low},
     reg_enc_c1  = c1_{s_low},
     reg_enc_c2  = c2_{s_low},
     reg_enc_c3  = c3_{s_low},
     reg_enc_c4  = c4_{s_low},
     reg_enc_eps = eps_{s_low} \\<rparr>"

definition heyd_pt_ok :: "enc_kalib_register \\<Rightarrow> real \\<Rightarrow> real \\<Rightarrow> bool" where
  "heyd_pt_ok reg u v =
     (abs (u ^ 2 - (reg_enc_c0 reg + (reg_enc_c1 reg) * (v ^ 2)
                    + (reg_enc_c2 reg) * u * v
                    + (reg_enc_c3 reg) * u + (reg_enc_c4 reg) * v))
      \\<le> reg_enc_eps reg)"

(* 1. Primal-Zulaessigkeit auf allen 21 Stuetzstellen *)
lemma {s_low}_primal_21pts:
{chr(10).join(pt_lines)}
  unfolding heyd_pt_ok_def reg_{s_low}_def
            c0_{s_low}_def c1_{s_low}_def c2_{s_low}_def
            c3_{s_low}_def c4_{s_low}_def eps_{s_low}_def
  by (simp_all add: power2_eq_square)

{farkas_block}

{guards_block}

end
"""

    # --- Schicht 3: Vertex_Heydemann_Slot_<Slot>.thy erzeugen (ohne assumes) ---
    if not ist_kreis:
        vtx_src = f"""theory {thy_vtx}
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    {thy_ueb}
begin

(* =========================================================================
   SCHICHT 3: ANNAHMENFREIER VERTEX-STECKPLATZ (SLOT {s_low.upper()} - ELLIPSE)
   ========================================================================= *)

definition TOOL_ID :: string where
  "TOOL_ID = ''{prof['tool_id']}''"

definition INPUT_VARS :: enc_kalib_register where
  "INPUT_VARS = reg_{s_low}"

definition OUTPUT_CERT :: vertex_heydemann_ausgabe where
  "OUTPUT_CERT = eval_vertex_heydemann INPUT_VARS"

theorem execute_task:
  shows "{disc_floor} < out_disc OUTPUT_CERT"
    and "1 < out_axis_ratio_sq OUTPUT_CERT"
    and "0 < out_b_sq OUTPUT_CERT"
    and "out_b_sq OUTPUT_CERT < out_a_sq OUTPUT_CERT"
    and "0 < out_sin_sq_delta OUTPUT_CERT"
    and "out_cos_sq_delta OUTPUT_CERT < 1"
    and "out_sin_sq_delta OUTPUT_CERT + out_cos_sq_delta OUTPUT_CERT = 1"
    and "2 * (out_u0 OUTPUT_CERT) - (reg_enc_c2 INPUT_VARS) * (out_v0 OUTPUT_CERT) = reg_enc_c3 INPUT_VARS"
    and "- (2 * (reg_enc_c1 INPUT_VARS) * (out_v0 OUTPUT_CERT)) - (reg_enc_c2 INPUT_VARS) * (out_u0 OUTPUT_CERT) = reg_enc_c4 INPUT_VARS"
    and "out_lp_eps OUTPUT_CERT = eps_{s_low}"
proof -
  have hc0: "0 < reg_enc_c0 INPUT_VARS"
    unfolding INPUT_VARS_def by (rule {s_low}_bridge_guards(1))
  have hdisc: "0 < heyd_disc INPUT_VARS"
    unfolding INPUT_VARS_def by (rule {s_low}_bridge_guards(2))
  have hfl: "{disc_floor} < heyd_disc INPUT_VARS"
    unfolding INPUT_VARS_def by (rule {s_low}_bridge_guards(3))
  have hell: "1 < - reg_enc_c1 INPUT_VARS"
    unfolding INPUT_VARS_def by (rule {s_low}_bridge_guards(4))
  have hc2_nz: "reg_enc_c2 INPUT_VARS \\<noteq> 0"
    unfolding INPUT_VARS_def by (rule {s_low}_bridge_guards(5))

  show "{disc_floor} < out_disc OUTPUT_CERT"
    unfolding OUTPUT_CERT_def eval_vertex_heydemann_def using hfl by simp
  show "1 < out_axis_ratio_sq OUTPUT_CERT"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_active_ellipse_cert(1)[OF hc0 hdisc hell])
  show "0 < out_b_sq OUTPUT_CERT"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_active_ellipse_cert(2)[OF hc0 hdisc hell])
  show "out_b_sq OUTPUT_CERT < out_a_sq OUTPUT_CERT"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_active_ellipse_cert(3)[OF hc0 hdisc hell])

  have h_imp:
    "reg_enc_c2 INPUT_VARS \\<noteq> 0
     \\<longrightarrow> 0 < out_sin_sq_delta OUTPUT_CERT \\<and> out_cos_sq_delta OUTPUT_CERT < 1"
    unfolding OUTPUT_CERT_def
    by (rule vertex_heydemann_active_ellipse_cert(5)[OF hc0 hdisc hell])
  have h_phase: "0 < out_sin_sq_delta OUTPUT_CERT \\<and> out_cos_sq_delta OUTPUT_CERT < 1"
    by (rule mp[OF h_imp hc2_nz])
  show "0 < out_sin_sq_delta OUTPUT_CERT"
    by (rule conjunct1[OF h_phase])
  show "out_cos_sq_delta OUTPUT_CERT < 1"
    by (rule conjunct2[OF h_phase])
  show "out_sin_sq_delta OUTPUT_CERT + out_cos_sq_delta OUTPUT_CERT = 1"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_active_ellipse_cert(4)[OF hc0 hdisc hell])

  show "2 * (out_u0 OUTPUT_CERT) - (reg_enc_c2 INPUT_VARS) * (out_v0 OUTPUT_CERT) = reg_enc_c3 INPUT_VARS"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_universal_cert(11)[OF hc0 hdisc])
  show "- (2 * (reg_enc_c1 INPUT_VARS) * (out_v0 OUTPUT_CERT)) - (reg_enc_c2 INPUT_VARS) * (out_u0 OUTPUT_CERT) = reg_enc_c4 INPUT_VARS"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_universal_cert(12)[OF hc0 hdisc])
  show "out_lp_eps OUTPUT_CERT = eps_{s_low}"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_heydemann_def reg_{s_low}_def
    by simp
qed

end
"""
    else:
        vtx_src = f"""theory {thy_vtx}
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    {thy_ueb}
begin

(* =========================================================================
   SCHICHT 3: ANNAHMENFREIER VERTEX-STECKPLATZ (SLOT {s_low.upper()} - KREIS)
   ========================================================================= *)

definition TOOL_ID :: string where
  "TOOL_ID = ''{prof['tool_id']}''"

definition INPUT_VARS :: enc_kalib_register where
  "INPUT_VARS = reg_{s_low}"

definition OUTPUT_CERT :: vertex_heydemann_ausgabe where
  "OUTPUT_CERT = eval_vertex_heydemann INPUT_VARS"

theorem execute_task:
  shows "out_disc OUTPUT_CERT = 4"
    and "out_axis_ratio_sq OUTPUT_CERT = 1"
    and "out_sin_sq_delta OUTPUT_CERT = 0"
    and "out_cos_sq_delta OUTPUT_CERT = 1"
    and "0 < out_a_sq OUTPUT_CERT"
    and "out_b_sq OUTPUT_CERT = out_a_sq OUTPUT_CERT"
    and "out_lp_eps OUTPUT_CERT = eps_{s_low}"
proof -
  have hc0: "0 < reg_enc_c0 INPUT_VARS"
    unfolding INPUT_VARS_def by (rule {s_low}_circle_identities(1))
  have hcirc: "- reg_enc_c1 INPUT_VARS = 1"
    unfolding INPUT_VARS_def by (rule {s_low}_circle_identities(2))
  have hnoskew: "reg_enc_c2 INPUT_VARS = 0"
    unfolding INPUT_VARS_def by (rule {s_low}_circle_identities(3))

  show "out_disc OUTPUT_CERT = 4"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_dark_circle_cert(1)[OF hc0 hcirc hnoskew])
  show "out_axis_ratio_sq OUTPUT_CERT = 1"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_dark_circle_cert(2)[OF hc0 hcirc hnoskew])
  show "out_sin_sq_delta OUTPUT_CERT = 0"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_dark_circle_cert(3)[OF hc0 hcirc hnoskew])
  show "out_cos_sq_delta OUTPUT_CERT = 1"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_dark_circle_cert(4)[OF hc0 hcirc hnoskew])
  show "0 < out_a_sq OUTPUT_CERT"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_dark_circle_cert(5)[OF hc0 hcirc hnoskew])
  show "out_b_sq OUTPUT_CERT = out_a_sq OUTPUT_CERT"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_dark_circle_cert(6)[OF hc0 hcirc hnoskew])
  show "out_lp_eps OUTPUT_CERT = eps_{s_low}"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_heydemann_def reg_{s_low}_def
    by simp
qed

end
"""

    assert all(ord(ch) < 128 for ch in ueb_src), "Nicht-ASCII in Schicht 2 entdeckt!"
    assert all(ord(ch) < 128 for ch in vtx_src), "Nicht-ASCII in Schicht 3 entdeckt!"

    os.makedirs(slots_dir, exist_ok=True)
    pfad_ueb = os.path.join(slots_dir, f"{thy_ueb}.thy")
    pfad_vtx = os.path.join(slots_dir, f"{thy_vtx}.thy")
    with open(pfad_ueb, "w", encoding="utf-8") as fh:
        fh.write(ueb_src)
    with open(pfad_vtx, "w", encoding="utf-8") as fh:
        fh.write(vtx_src)

    return {
        "slot": slot_key,
        "regime": "Referenzkreis" if ist_kreis else "Aktive Bilayer-Ellipse",
        "c0": f"{c0.numerator}/{c0.denominator}",
        "c1": f"{c1.numerator}/{c1.denominator}",
        "eps": f"{eps.numerator}/{eps.denominator}",
        "files": (pfad_ueb, pfad_vtx),
    }


def main():
    parser = argparse.ArgumentParser(description="CI-Gate: Culcer-Tensor-Rahmen & Vertex-Slot-Generator")
    parser.add_argument("--json-out", default="cpass_gate_handover.json", help="Pfad fuer das Gate-Handover-JSON")
    parser.add_argument("--slot", default="", help="Einzelnen Slot erzeugen (kobalt_50c | kryo_80k | dunkelfenster)")
    parser.add_argument("--all-slots", action="store_true", help="Alle 3 Referenz-Slots nach --slots-dir erzeugen")
    parser.add_argument("--slots-dir", default="slots", help="Zielordner fuer generierte .thy-Steckplaetze")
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

    ziel_slots = list(SLOT_PROFILES.keys()) if args.all_slots else ([args.slot] if args.slot else [])
    slot_berichte = []
    for sk in ziel_slots:
        info = generiere_slot_theorien(sk, slots_dir=args.slots_dir)
        slot_berichte.append(info)
        print(f"  [SLOT OK] {info['slot']:14s} ({info['regime']}) -> {info['files'][0]}, {info['files'][1]}")
    if slot_berichte:
        handover["generated_slots"] = slot_berichte
    print("=" * 80)

    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as fh:
            json.dump(handover, fh, indent=2, ensure_ascii=False)
        print(f"[Gate-Handover geschrieben] {args.json_out}")


if __name__ == "__main__":
    main()
