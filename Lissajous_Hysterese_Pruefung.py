#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
PRÜF- UND PLOT-SUITE (v2 — BILAYER + SML + SMR + ENCODER-LP-CHECK):
Verbindet: Spintronic.py <-> Spinmodul.py <-> Isabelle/HOL-Zertifikate
  - Panel A: Encoder-Quadraturkanäle (Cosine / Sine / Reference-Fenster)
  - Panel B: Relativistisch-Spintronische Lissajous-Ellipse & Heydemann-Fit
  - Panel C: Dynamische Bilayer-Hystereseschleife E_cpass(dT_junction) [µV/m, mK]
  - Panel D: Mikroskopische NEGF-Spin-Dioden-Kennlinie & Gleichrichtung eta(dT)
=============================================================================
"""

import math
import os
import sys
import types
import argparse
import numpy as np

# Headless-Absicherung fuer Server/CI ohne installiertes Tk-Display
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
from matplotlib.collections import LineCollection

import importlib.util


def pruefe_culcer_tensor_rahmen(sp_mod, sm_mod):
    """
    Koeffizientenfreier Struktur-, Gradienten- und Paritäts-Check zur Culcer-Zerlegung
    (Damping-like beta_1..6 vs. Field-like P_1..6) gekoppelt an den CPASS-Bilayer-Port.
    """
    z = np.linspace(0.0, 1.0, 201)
    dz = float(z[1] - z[0])
    phi_z = 0.7 * np.sin(2.0 * np.pi * z)
    theta_z = 0.4 * np.cos(np.pi * z)
    m_unit = np.stack(
        [np.sin(theta_z) * np.cos(phi_z), np.sin(theta_z) * np.sin(phi_z), np.cos(theta_z)],
        axis=-1,
    )
    E_vec = np.broadcast_to(np.array([0.3, -0.5, 0.8]), m_unit.shape)

    # 1. Norm-Invarianz im gesättigten Volumen: |m(z)| = 1 => d_z(m . m) = 0 (beta_4, P_4 = 0)
    grad_m_sq = float(np.max(np.abs(np.gradient(np.sum(m_unit * m_unit, axis=-1), dz))))
    assert grad_m_sq < 1e-12, f"Einheitsnorm-Gradient verletzt: {grad_m_sq}"

    # 2. Homogenitäts-Nullgesetz: m = const => alle Gradiententerme exakt 0
    m_const = np.broadcast_to(np.array([0.6, 0.0, 0.8]), m_unit.shape)
    assert float(np.max(np.abs(np.gradient(m_const, dz, axis=0)))) == 0.0

    # 3. Exakte m- und E-Parität der 4 Farbblöcke an einer Bilayer-Grenzflächenstufe
    stufe = 0.5 * (1.0 - np.tanh((z - 0.5) / 0.08))[:, None]
    m_step = m_unit * stufe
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
        return blau_dl + gelb_dl, rot_fl + gruen_fl

    dl_0, fl_0 = _farbblock_kanaele(m_step, E_vec)
    dl_m, fl_m = _farbblock_kanaele(-m_step, E_vec)
    dl_e, fl_e = _farbblock_kanaele(m_step, -E_vec)
    assert np.allclose(dl_m, -dl_0, atol=1e-13) and np.allclose(fl_m, +fl_0, atol=1e-13)
    assert np.allclose(dl_e, -dl_0, atol=1e-13) and np.allclose(fl_e, -fl_0, atol=1e-13)

    # 4. End-to-End Antisymmetrie & Heydemann-Kanaltrennung an Spintronic.py / Spinmodul.py
    basis = {
        "d1_val": 0.1, "diam_val": 0.3, "gas_pressure_pa": 2.0, "gas_distance": 0.1,
        "E0_val": 50.0, "lambda_val": 0.1, "theta_deg": 45.0, "oam_ell": 1,
        "ambient_temp": 50.0, "sam_sigma": 1.0, "d_film_nm": 10.0, "d_ci_nm": 500.0,
        "material_typ": "Kobalt-Einkristall (hcp)", "gas_typ": "Iridium-Staub",
        "highz_active": False, "eemd_active": False,
    }
    s_45 = sp_mod.fuehre_simulation_mit_option({**basis, "theta_pol_deg": 45.0})["signals"]
    s_135 = sp_mod.fuehre_simulation_mit_option({**basis, "theta_pol_deg": 135.0})["signals"]
    s_hel = sp_mod.fuehre_simulation_mit_option({**basis, "oam_ell": -1, "sam_sigma": -1.0})["signals"]
    assert float(np.max(np.abs(s_45["u_cpass_sig"] + s_135["u_cpass_sig"]))) == 0.0
    assert float(np.max(np.abs(s_45["j_L_sig"] + s_hel["j_L_sig"]))) == 0.0

    kobalt = sp_mod.MATERIAL_PROPERTIES["Kobalt-Einkristall (hcp)"]
    solver = sm_mod.CPASS_NEGF_Solver(kobalt, alpha_kopplung=5.0, aspect_ratio=10e-9 / 0.3, n_grid=201)
    delta = solver.loese_selbstkonsistentes_system(323.15, 443.15, mu_L=15.0, ed_shift=-135.0)["spin_scatter_phase_rad"]
    phi = np.linspace(0.0, 2.0 * np.pi, 200, endpoint=False)
    fit_p = sp_mod.kalibriere_heydemann_ellipse(-0.023 + 0.68 * np.cos(phi - 0.5 * delta), 0.50 * np.sin(phi + 0.5 * delta))
    fit_m = sp_mod.kalibriere_heydemann_ellipse(-0.023 + 0.68 * np.cos(phi + 0.5 * delta), 0.50 * np.sin(phi - 0.5 * delta))
    assert abs(fit_p["coeffs"][2] + fit_m["coeffs"][2]) < 1e-13  # Field-like c2 ungerade
    assert abs(fit_p["coeffs"][1] - fit_m["coeffs"][1]) < 1e-13  # Damping-like c1 gerade
    assert 4.0 * (-fit_p["coeffs"][1]) - (fit_p["coeffs"][2] ** 2) > 0.0

def _lade_aktuelles_modul(basis_name, kandidaten, pflicht_marker):
    '''
    Sucht im Skript-Ordner automatisch nach der aktuellsten Bilayer-Version (-v3 / -v2 / Standard),
    damit eine im selben Ordner verbliebene ältere v1-Datei keinen KeyError auslöst.
    '''
    skript_dir = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    gefundene_pfade = []
    for dateiname in kandidaten:
        pfad = os.path.join(skript_dir, dateiname)
        if os.path.isfile(pfad):
            gefundene_pfade.append(pfad)
            with open(pfad, "r", encoding="utf-8") as _fh:
                inhalt = _fh.read()
            if all(m in inhalt for m in pflicht_marker):
                spec = importlib.util.spec_from_file_location(basis_name, pfad)
                mod = importlib.util.module_from_spec(spec)
                sys.modules[basis_name] = mod
                spec.loader.exec_module(mod)
                print(f"[Modul geladen] {basis_name} <- {os.path.basename(pfad)}")
                return mod

    raise ImportError(
        f"Keine aktuelle Bilayer-Version für '{basis_name}' in '{skript_dir}' gefunden!\n"
        f"Geprüfte Dateien: {[os.path.basename(p) for p in gefundene_pfade]}\n"
        f"Benötigte Bilayer-Erweiterung fehlt: {pflicht_marker}.\n"
        f"Bitte Spinmodul-v3.py & Spintronic-v3.py (oder das v3-ZIP) im Ordner '{skript_dir}' ablegen."
    )


sm = _lade_aktuelles_modul(
    "Spinmodul",
    ("Spinmodul-v3.py", "Spinmodul-v2.py", "Spinmodul.py", "Spinmodul_3.py"),
    ("def berechne_iridium_spin_memory_loss", "def berechne_smr_cpass_mod"),
)
sp = _lade_aktuelles_modul(
    "Spintronic",
    ("Spintronic-v3.py", "Spintronic-v2.py", "Spintronic.py", "Spintronic_2.py"),
    ("u_cpass_sig", "zeta_sml_sig"),
)


REQUIRED_SIGNAL_KEYS = (
    "zeit",
    "T_FRONT",
    "lissajous_I",
    "lissajous_Q",
    "lissajous_ref",
    "dT_junction_sig",
    "ed_shift_sig",
    "cluster_cov_sig",
    "u_cpass_sig",
    "zeta_sml_sig",
    "j_L_sig",
    "e_cpass_sig",
    "oes_raw",
    "oes_emission",
    "Vx_raw",
    "Vy_raw",
)

# Exakte 21 gerundete Stuetzstellen (tau = 3.50 .. 6.50 s, dt = 0.15 s) aus Encoder_Helix_LP_Cert.thy
CERTIFIED_ENCODER_UV_100 = (
    (61, 16), (54, 28), (42, 39), (26, 46), (8, 50),
    (-11, 49), (-30, 45), (-47, 37), (-60, 27), (-68, 14),
    (-71, 0), (-68, -14), (-59, -27), (-46, -38), (-29, -45),
    (-10, -49), (9, -50), (27, -46), (42, -38), (54, -28),
    (61, -15),
)


def kalibriere_heydemann_ellipse(u_arr, v_arr):
    """
    Algebraischer Heydemann-Quadratur-Fit auf (u = lissajous_I, v = lissajous_Q):
        u^2 = c0 + c1 * v^2 + c2 * u * v + c3 * u + c4 * v + r
    Liefert Halbachsen-Verhaeltnis, DC-Offsets, Quadratur-Phasenfehler und L_inf-Residuum.
    """
    u = np.asarray(u_arr, dtype=float)
    v = np.asarray(v_arr, dtype=float)
    design = np.column_stack([np.ones_like(u), v ** 2, u * v, u, v])
    target = u ** 2

    coeffs, _, _, _ = np.linalg.lstsq(design, target, rcond=None)
    c0, c1, c2, c3, c4 = [float(x) for x in coeffs]
    res = target - (design @ coeffs)
    eps_inf = float(np.max(np.abs(res)))

    C_val = max(1e-9, -c1)
    gain_ratio = math.sqrt(C_val)
    sin_skew = float(np.clip(-c2 / (2.0 * math.sqrt(C_val)), -0.99, 0.99))
    phase_skew_deg = math.degrees(math.asin(sin_skew))

    det_center = 4.0 * C_val - (c2 ** 2)
    if abs(det_center) > 1e-12:
        u0 = (2.0 * C_val * c3 + c2 * c4) / det_center
        v0 = (2.0 * c4 + c2 * c3) / det_center
    else:
        u0, v0 = 0.0, 0.0

    r_eff_sq = max(1e-12, c0 + (u0 ** 2) + C_val * (v0 ** 2) - c2 * u0 * v0)
    a_semi = math.sqrt(r_eff_sq)
    b_semi = a_semi / gain_ratio

    return {
        "coeffs": (c0, c1, c2, c3, c4),
        "a_semi": a_semi,
        "b_semi": b_semi,
        "gain_ratio": gain_ratio,
        "phase_skew_deg": phase_skew_deg,
        "offset_u0": u0,
        "offset_v0": v0,
        "eps_inf": eps_inf,
    }


def farbige_trajektorie(ax, x, y, c, cmap="plasma", lw=2.0, norm=None):
    """Zeichnet eine kontinuierlich eingefärbte Phasenraum-Trajektorie (x(t), y(t))."""
    pts = np.array([x, y]).T.reshape(-1, 1, 2)
    segs = np.concatenate([pts[:-1], pts[1:]], axis=1)
    lc = LineCollection(segs, cmap=cmap, norm=norm)
    lc.set_array(np.asarray(c[:-1], dtype=float))
    lc.set_linewidth(lw)
    line = ax.add_collection(lc)
    return line


def fuehre_zertifikats_checks_aus():
    """Prüft die zentralen Isabelle/HOL-Invarianten direkt gegen die Bilayer-Simulation."""
    basis_kobalt = {
        "d1_val": 0.1,
        "diam_val": 0.3,
        "gas_pressure_pa": 2.0,
        "gas_distance": 0.1,
        "E0_val": 50.0,
        "lambda_val": 0.1,
        "theta_deg": 45.0,
        "oam_ell": 1,
        "ambient_temp": 50.0,
        "sam_sigma": 1.0,
        "d_film_nm": 10.0,
        "d_ci_nm": 500.0,
        "material_typ": "Kobalt-Einkristall (hcp)",
        "gas_typ": "Iridium-Staub",
        "highz_active": False,
        "eemd_active": False,
    }

    basis_monolith = {
        **basis_kobalt,
        "d_film_nm": 0.0,
        "d_ci_nm": 0.0,
    }

    basis_kryo = {
        **basis_kobalt,
        "material_typ": "Supraleiter",
        "d1_val": 0.04,          # 1/25 m wie in kryo_supraleiter_puls
        "ambient_temp": -193.15, # 80.0 K (< Tc = 92 K)
    }

    res_co = sp.fuehre_simulation_mit_option(basis_kobalt)
    sig_co = res_co["signals"]
    fehlende_keys = [k for k in REQUIRED_SIGNAL_KEYS if k not in sig_co]
    if fehlende_keys:
        raise KeyError(f"Fehlende Schlüssel in signals_dict: {fehlende_keys}")

    res_mono = sp.fuehre_simulation_mit_option(basis_monolith)
    res_kryo = sp.fuehre_simulation_mit_option(basis_kryo)

    # 1. Dunkelfenster-Prüfung (Optik_Drift_LP_Cert.thy)
    t_arr = sig_co["zeit"]
    t_front = float(sig_co["T_FRONT"])
    dark_mask = (t_arr < t_front) | (t_arr > t_front + 10.0)
    oes_dark_max = float(np.max(np.abs(sig_co["oes_raw"][dark_mask])))
    oes_smooth_dark_max = float(np.max(np.abs(sig_co["oes_emission"][dark_mask])))

    # 2. 21-Punkt-Stützstellen-Abgleich gegen Encoder_Helix_LP_Cert.thy
    enc_indices = [int(round((t_front + 3.50 + k * 0.15) / 0.01)) for k in range(21)]
    gemessene_uv_100 = tuple(
        (int(round(sig_co["lissajous_I"][i] * 100)), int(round(sig_co["lissajous_Q"][i] * 100)))
        for i in enc_indices
    )
    encoder_21pt_ok = (gemessene_uv_100 == CERTIFIED_ENCODER_UV_100)

    # 3. Polarisations-Symmetrie & Null-Kippung (Baustein 3B)
    kobalt_props = sp.MATERIAL_PROPERTIES["Kobalt-Einkristall (hcp)"]
    alpha_0 = sm.berechne_effektives_alpha_aus_reglern({**basis_kobalt, "theta_pol_deg": 0.0}, kobalt_props)
    alpha_90 = sm.berechne_effektives_alpha_aus_reglern({**basis_kobalt, "theta_pol_deg": 90.0}, kobalt_props)
    alpha_30 = sm.berechne_effektives_alpha_aus_reglern({**basis_kobalt, "theta_pol_deg": 30.0}, kobalt_props)
    alpha_60 = sm.berechne_effektives_alpha_aus_reglern({**basis_kobalt, "theta_pol_deg": 60.0}, kobalt_props)
    sym_diff = abs(alpha_30 - alpha_60)

    # 4. NEGF KMS-Detailgleichgewicht, Kausalitaet & Stromerhaltung (Bausteine 1, 2 & 2B)
    alpha_45 = sm.berechne_effektives_alpha_aus_reglern(basis_kobalt, kobalt_props)
    solver = sm.CPASS_NEGF_Solver(
        kobalt_props, alpha_kopplung=alpha_45, aspect_ratio=(10.0e-9 / 0.3), n_grid=301
    )
    kms_eq = solver.loese_selbstkonsistentes_system(323.15, 323.15, mu_L=15.0, ed_shift=-135.0)
    pump_act = solver.loese_selbstkonsistentes_system(323.15, 443.15, mu_L=15.0, ed_shift=-135.0)

    # 5. Hysterese-Quantifizierung bei 50 % Peak-dT_junction
    puls_mask = (t_arr >= t_front) & (t_arr <= t_front + 10.0)
    dt_p = sig_co["dT_junction_sig"][puls_mask]
    ec_p = sig_co["e_cpass_sig"][puls_mask]
    jl_p = sig_co["j_L_sig"][puls_mask]
    ed_p = sig_co["ed_shift_sig"][puls_mask]
    cov_p = sig_co["cluster_cov_sig"][puls_mask]
    zeta_p = sig_co["zeta_sml_sig"][puls_mask]

    idx_pk = int(np.argmax(dt_p))
    dt_half = 0.5 * float(dt_p[idx_pk])
    i_up = int(np.argmin(np.abs(dt_p[:idx_pk] - dt_half)))
    i_dn = idx_pk + int(np.argmin(np.abs(dt_p[idx_pk:] - dt_half)))
    hyst_gain_E = float(ec_p[i_dn] / max(1e-30, ec_p[i_up]))
    hyst_gain_JL = float(jl_p[i_dn] / max(1e-30, jl_p[i_up]))
    bilayer_gain_vs_mono = float(res_co["max_e_cpass"] / max(1e-30, res_mono["max_e_cpass"]))

    # 6. Heydemann-Fits im Scheitelfenster vs. Nachlauf-Dunkelfenster
    tau_arr = t_arr - t_front
    peak_liss_mask = (tau_arr >= 3.5) & (tau_arr <= 6.5)
    dark_liss_mask = tau_arr > 10.05
    heyd_peak = kalibriere_heydemann_ellipse(
        sig_co["lissajous_I"][peak_liss_mask], sig_co["lissajous_Q"][peak_liss_mask]
    )
    heyd_dark = kalibriere_heydemann_ellipse(
        sig_co["lissajous_I"][dark_liss_mask], sig_co["lissajous_Q"][dark_liss_mask]
    )

    # 7. Mikroskopische Spin-Dioden-Kennlinien (rein vs. Iridium-Dipol ed = -135 meV)
    dt_grid = np.linspace(-180.0, 180.0, 25)
    diode_clean = solver.berechne_dioden_kennlinie(T_0=323.15, delta_T_array=dt_grid, mu_L=15.0, ed_shift=0.0)
    diode_ir = solver.berechne_dioden_kennlinie(T_0=323.15, delta_T_array=dt_grid, mu_L=15.0, ed_shift=-135.0)

    checks = [
        ("OES-Dunkelfenster exakt null (roh & geglaettet)", max(oes_dark_max, oes_smooth_dark_max) == 0.0),
        ("Encoder_Helix_LP_Cert.thy: 21/21 Stuetzstellen exakt", encoder_21pt_ok),
        ("Null-Chiralitaet ohne Kippung (theta = 0° & 90°)", max(abs(alpha_0), abs(alpha_90)) < 1e-15),
        ("Spiegelsymmetrie alpha(30°) == alpha(60°)", sym_diff < 1e-14),
        ("KMS-Detailgleichgewicht I_s(T_L = T_R) == 0", abs(kms_eq["I_s_mev"]) < 1e-13),
        ("Ungeklemmte SCBA-Kausalitaet (scba_clip_res == 0)", pump_act["scba_clip_res"] == 0.0),
        ("Kadanoff-Baym |I_s - I_ph| <= 1e-2 * |I_s|", pump_act["conservation_res"] <= 1e-2 * abs(pump_act["I_s_mev"])),
        ("Kobalt-Schmelzschutz & SML in (0, 1]", (res_co["temperatur"] < kobalt_props["t_melt"]) and (0.0 < float(np.min(zeta_p)) <= 1.0)),
        ("Kryo-Meissner-Garantie (T_max < Tc & U_cpass > 100 µV)", (res_kryo["temperatur"] + 273.15 < 92.0) and (res_kryo["max_u_cpass"] > 1e-4)),
    ]

    print("=" * 80)
    print("CPASS-BILAYER & LISSAJOUS VERIFIKATIONS-PROTOKOLL (PYTHON <-> ISABELLE/HOL)")
    print("=" * 80)
    for titel, ok in checks:
        status = "[OK]" if ok else "[FEHLER]"
        print(f"  {status:8s} {titel}")
    print("-" * 80)
    print(f"  Bilayer vs. Monolith (10 nm / 500 nm): dT_peak = {np.max(dt_p)*1e3:.4f} mK | "
          f"E_cpass = {res_co['max_e_cpass']*1e6:.2f} µV/m | U_cpass = {res_co['max_u_cpass']*1e6:.2f} µV ({bilayer_gain_vs_mono:.2e}x)")
    print(f"  Heydemann-Pulsmitte (tau=3.5..6.5s)  : a={heyd_peak['a_semi']:.4f}, b={heyd_peak['b_semi']:.4f}, "
          f"a/b={heyd_peak['gain_ratio']:.4f}, Skew={heyd_peak['phase_skew_deg']:+.3e}°, eps_inf={heyd_peak['eps_inf']:.2e}")
    print(f"  Heydemann-Nachlauf  (tau>10.05s)     : a={heyd_dark['a_semi']:.4f}, b={heyd_dark['b_semi']:.4f}, "
          f"a/b={heyd_dark['gain_ratio']:.4f}, eps_inf={heyd_dark['eps_inf']:.2e}")
    print(f"  Iridium-Cluster-Hysterese (50% dT)   : Aufheizflanke cov={cov_p[i_up]:.3f}, zeta={zeta_p[i_up]:.3f} (ed={ed_p[i_up]:+.1f} meV) "
          f"-> Abkuehlflanke cov={cov_p[i_dn]:.3f}, zeta={zeta_p[i_dn]:.3f} (ed={ed_p[i_dn]:+.1f} meV)")
    print(f"                                         Verstaerkung J_L: {hyst_gain_JL:.3f}x | Verstaerkung E_cpass: {hyst_gain_E:.3f}x")
    print(f"  Kryo-Supraleiter (80 K, d1=4 cm)     : Peak E_cpass = {res_kryo['max_e_cpass']*1e6:.2f} µV/m | "
          f"Peak U_cpass = {res_kryo['max_u_cpass']*1e6:.2f} µV")
    print("=" * 80)

    if not all(ok for _, ok in checks):
        raise RuntimeError("Mindestens eine formale Schnittstellen-Invariante wurde verletzt!")

    return {
        "res_co": res_co,
        "res_mono": res_mono,
        "res_kryo": res_kryo,
        "heyd_peak": heyd_peak,
        "heyd_dark": heyd_dark,
        "hyst_idx": (i_up, idx_pk, i_dn),
        "hyst_gains": (hyst_gain_JL, hyst_gain_E, bilayer_gain_vs_mono),
        "diode_clean": diode_clean,
        "diode_ir": diode_ir,
    }


def erstelle_diagnose_plots(daten, output_png="CPASS_Lissajous_Hysterese_Dashboard_v2.png", show_gui=False):
    """Erzeugt das 4-Panel-Dashboard im dunklen Oszilloskop-Design von Spintronic.py."""
    sig_co = daten["res_co"]["signals"]
    heyd_peak = daten["heyd_peak"]
    i_up, idx_pk, i_dn = daten["hyst_idx"]
    gain_jl, gain_ec, gain_bi = daten["hyst_gains"]
    diode_clean = daten["diode_clean"]
    diode_ir = daten["diode_ir"]

    t_arr = sig_co["zeit"]
    t_front = float(sig_co["T_FRONT"])
    tau_arr = t_arr - t_front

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

    fig, axes = plt.subplots(2, 2, figsize=(15.5, 11.0), dpi=160)
    fig.suptitle(
        "CPASS-NEGF Bilayer (10 nm Film / 500 nm CI) — Lissajous-Quadratur & Spin-Dioden-Hysterese",
        fontsize=13.5, fontweight="bold", color="#90E0EF", y=0.975
    )

    # -------------------------------------------------------------------------
    # PANEL A: Encoder-Quadratursignale (Cosine / Sine / Reference-Fenster)
    # -------------------------------------------------------------------------
    ax_a = axes[0, 0]
    vis_mask = tau_arr >= -0.35
    tau_vis = tau_arr[vis_mask]
    liss_i_vis = sig_co["lissajous_I"][vis_mask]
    liss_q_vis = sig_co["lissajous_Q"][vis_mask]
    liss_ref_vis = sig_co["lissajous_ref"][vis_mask]

    ax_a.axvspan(tau_vis[0], 0.0, color="#1C2541", alpha=0.45, label="Dunkelfenster (Vor-/Nachlauf)")
    ax_a.axvspan(10.0, tau_vis[-1], color="#1C2541", alpha=0.45)
    ax_a.plot(tau_vis, liss_i_vis, color="#4CC9F0", lw=1.8, label="Cosine-Kanal I (metrisch + SMR)")
    ax_a.plot(tau_vis, liss_q_vis, color="#F72585", lw=1.7, label="Sine-Kanal Q (radial)")
    ax_a.step(tau_vis, liss_ref_vis, where="post", color="#70E000", lw=1.4, alpha=0.9, label="Reference-Rechteckpuls")
    ax_a.axvline(0.0, color="#FFD166", ls="--", lw=1.0)
    ax_a.axvline(10.0, color="#FFD166", ls="--", lw=1.0)
    ax_a.set_title("A. Quadratur- & Referenzkanäle (x / 20 µm = φ / 2π)", fontsize=11, fontweight="bold", color="#00F5D4")
    ax_a.set_xlabel("Pulszeit τ = t - T_FRONT [s]")
    ax_a.set_ylabel("Normierte Signalamplitude [V]")
    ax_a.set_ylim(-0.82, 0.88)
    ax_a.grid(True, ls=":", alpha=0.7)
    ax_a.legend(loc="upper right", fontsize=8, facecolor="#1C2541", edgecolor="#2B3A67")

    # -------------------------------------------------------------------------
    # PANEL B: Relativistisch-Spintronische Lissajous-Ellipse (Q ueber I)
    # -------------------------------------------------------------------------
    ax_b = axes[0, 1]
    act_liss_mask = tau_arr >= 0.0
    u_tr = sig_co["lissajous_I"][act_liss_mask]
    v_tr = sig_co["lissajous_Q"][act_liss_mask]
    tau_tr = tau_arr[act_liss_mask]

    phi_grid = np.linspace(0.0, 2.0 * math.pi, 400)
    ax_b.plot(
        0.5 * np.cos(phi_grid), 0.5 * np.sin(phi_grid),
        color="#FFFFFF", ls="--", lw=1.3, alpha=0.80, label="Referenzkreis Dunkelfenster (R = 0.50)"
    )

    lc_b = farbige_trajektorie(ax_b, u_tr, v_tr, tau_tr, cmap="cool", lw=1.9)
    cbar_b = fig.colorbar(lc_b, ax=ax_b, pad=0.02, fraction=0.046)
    cbar_b.set_label("Pulszeit τ [s]", color="#E0E1DD")

    a_fit = heyd_peak["a_semi"]
    b_fit = heyd_peak["b_semi"]
    skew_rad = math.radians(heyd_peak["phase_skew_deg"])
    ax_b.plot(
        heyd_peak["offset_u0"] + a_fit * np.cos(phi_grid - 0.5 * skew_rad),
        heyd_peak["offset_v0"] + b_fit * np.sin(phi_grid + 0.5 * skew_rad),
        color="#FFD166", ls="-.", lw=1.9,
        label=f"Heydemann-Fit Pulsmitte (a/b = {heyd_peak['gain_ratio']:.3f})"
    )

    ax_b.axhline(0.0, color="#2B3A67", lw=0.8)
    ax_b.axvline(0.0, color="#2B3A67", lw=0.8)
    ax_b.set_aspect("equal", adjustable="box")
    ax_b.set_xlim(-0.78, 0.78)
    ax_b.set_ylim(-0.66, 0.66)
    ax_b.set_title("B. Lissajous-Phasenporträt & Heydemann-Ellipseneichung", fontsize=11, fontweight="bold", color="#00F5D4")
    ax_b.set_xlabel("Cosine-Kanal lissajous_I (√g_φφ + SMR-CPASS)")
    ax_b.set_ylabel("Sine-Kanal lissajous_Q (√g_rr)")
    ax_b.grid(True, ls=":", alpha=0.7)
    ax_b.legend(loc="lower left", fontsize=8, facecolor="#1C2541", edgecolor="#2B3A67")

    # -------------------------------------------------------------------------
    # PANEL C: Dynamische Iridium-Cluster-Hystereseschleife E_cpass(dT_junction)
    # -------------------------------------------------------------------------
    ax_c = axes[1, 0]
    puls_mask = (tau_arr >= 0.0) & (tau_arr <= 10.0)
    dt_raw = sig_co["dT_junction_sig"][puls_mask]
    ec_raw = sig_co["e_cpass_sig"][puls_mask]
    ed_mv = sig_co["ed_shift_sig"][puls_mask]
    cov_p = sig_co["cluster_cov_sig"][puls_mask]
    zeta_p = sig_co.get("zeta_sml_sig", np.ones_like(sig_co["zeit"]))[puls_mask]
    u_max_uv = float(np.max(np.abs(sig_co.get("u_cpass_sig", np.zeros(1))))) * 1e6

    ist_bilayer = float(np.max(ec_raw)) >= 1e-9
    dt_plot = dt_raw * (1e3 if ist_bilayer else 1e6)
    ec_plot = ec_raw * (1e6 if ist_bilayer else 1e15)
    dt_unit = "mK" if ist_bilayer else "µK"
    ec_unit = "µV/m" if ist_bilayer else "10⁻¹⁵ V/m"

    lc_c = farbige_trajektorie(ax_c, dt_plot, ec_plot, ed_mv, cmap="viridis", lw=2.4)
    x_span = max(1e-9, float(np.max(dt_plot)))
    y_span = max(1e-9, float(np.max(ec_plot)))
    ax_c.set_xlim(-0.03 * x_span, x_span * 1.12)
    ax_c.set_ylim(-0.03 * y_span, y_span * 1.22)
    cbar_c = fig.colorbar(lc_c, ax=ax_c, pad=0.02, fraction=0.046)
    cbar_c.set_label("Grenzflächenpotenzial ε_d [meV]", color="#E0E1DD")

    step_up = min(len(dt_plot) - 1, i_up + 30)
    ax_c.annotate(
        "",
        xy=(dt_plot[step_up], ec_plot[step_up]),
        xytext=(dt_plot[i_up], ec_plot[i_up]),
        arrowprops=dict(arrowstyle="->", color="#4CC9F0", lw=2.2),
    )
    ax_c.scatter([dt_plot[i_up]], [ec_plot[i_up]], color="#4CC9F0", s=42, zorder=5)
    ax_c.annotate(
        f"Aufheizflanke\n(cov={cov_p[i_up]:.2f}, ζ={zeta_p[i_up]:.2f}, ε_d={ed_mv[i_up]:+.0f} meV)",
        xy=(dt_plot[i_up], ec_plot[i_up]),
        xytext=(dt_plot[i_up] + 0.12 * x_span, max(0.03 * y_span, ec_plot[i_up] - 0.15 * y_span)),
        color="#4CC9F0", fontsize=8.0, fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#4CC9F0", lw=1.0, ls=":"),
    )

    step_dn = min(len(dt_plot) - 1, i_dn + 30)
    ax_c.annotate(
        "",
        xy=(dt_plot[step_dn], ec_plot[step_dn]),
        xytext=(dt_plot[i_dn], ec_plot[i_dn]),
        arrowprops=dict(arrowstyle="->", color="#FFD166", lw=2.2),
    )
    ax_c.scatter([dt_plot[i_dn]], [ec_plot[i_dn]], color="#FFD166", s=42, zorder=5)
    ax_c.annotate(
        f"Abkühlflanke ({gain_ec:.2f}×)\n(cov={cov_p[i_dn]:.2f}, ζ={zeta_p[i_dn]:.2f}, ε_d={ed_mv[i_dn]:+.0f} meV)",
        xy=(dt_plot[i_dn], ec_plot[i_dn]),
        xytext=(max(0.03 * x_span, dt_plot[i_dn] - 0.34 * x_span), ec_plot[i_dn] + 0.16 * y_span),
        color="#FFD166", fontsize=8.0, fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#FFD166", lw=1.0, ls=":"),
    )

    ax_c.text(
        0.03, 0.77,
        f"Bilayer-Hysterese (50 % Peak-ΔT | {gain_bi:.1e}× vs. Monolith):\n"
        f"• J_L-Gain : {gain_jl:.2f}× | E_cpass-Gain : {gain_ec:.2f}×\n"
        f"• Peak U_cpass : {u_max_uv:.2f} µV (ζ_min = {float(np.min(zeta_p)):.3f})",
        transform=ax_c.transAxes, fontsize=8.2,
        bbox=dict(boxstyle="round,pad=0.4", facecolor="#1C2541", edgecolor="#00F5D4", alpha=0.92)
    )
    ax_c.set_title("C. Dynamische CPASS-Bilayer-Hysterese (10 nm Co / 500 nm CI / Ir)", fontsize=11, fontweight="bold", color="#FFD166")
    ax_c.set_xlabel(f"Kapitza-Grenzflächengradient ΔT_junction = T_R - T_L [{dt_unit}]")
    ax_c.set_ylabel(f"Induziertes ISHE-Feld E_cpass [{ec_unit}]")
    ax_c.grid(True, ls=":", alpha=0.7)

    # -------------------------------------------------------------------------
    # PANEL D: Mikroskopische Spin-Dioden-Kennlinie & Gleichrichtung eta(Delta_T)
    # -------------------------------------------------------------------------
    ax_d = axes[1, 1]
    dt_k = diode_ir["delta_T"]
    is_clean_uv = -diode_clean["I_s_mev"] * 1e3  # in ueV
    is_ir_uv = -diode_ir["I_s_mev"] * 1e3

    ax_d.plot(dt_k, is_clean_uv, color="#4CC9F0", ls="--", lw=1.9, label="Reines hcp-Kobalt (ε_d = 0 meV)")
    ax_d.plot(dt_k, is_ir_uv, color="#F72585", lw=2.3, label="Kobalt + Ir-Dipolschicht (ε_d = -135 meV)")
    ax_d.axhline(0.0, color="#2B3A67", lw=0.9)
    ax_d.axvline(0.0, color="#2B3A67", lw=0.9)

    ax_d2 = ax_d.twinx()
    eta_x = sorted(diode_ir["rectification_eta"].keys())
    eta_y_ir = [diode_ir["rectification_eta"][k] for k in eta_x]
    eta_y_cl = [diode_clean["rectification_eta"][k] for k in eta_x]
    ax_d2.plot(eta_x, eta_y_cl, "o:", color="#90E0EF", lw=1.3, ms=4, label="Gleichrichtung η (ε_d = 0)")
    ax_d2.plot(eta_x, eta_y_ir, "s-", color="#70E000", lw=1.7, ms=5, label="Gleichrichtung η (ε_d = -135 meV)")
    ax_d2.set_ylabel("Dioden-Gleichrichtungsverhältnis η(|ΔT|)", color="#70E000")
    ax_d2.tick_params(axis="y", colors="#70E000")

    lines_1, labels_1 = ax_d.get_legend_handles_labels()
    lines_2, labels_2 = ax_d2.get_legend_handles_labels()
    ax_d.legend(lines_1 + lines_2, labels_1 + labels_2, loc="upper right", fontsize=7.8, facecolor="#1C2541", edgecolor="#2B3A67")

    ax_d.set_title("D. Thermische NEGF-Spin-Diode & Gleichrichtung η(ΔT) [Gl. 15]", fontsize=11, fontweight="bold", color="#FFD166")
    ax_d.set_xlabel("Reservoir-Differenz ΔT = T_L - T_R [K]  (links: Plasma heizt Front T_R > T_L)")
    ax_d.set_ylabel("Gepumpter Spinstrom -I_s [µeV]")
    ax_d.grid(True, ls=":", alpha=0.7)

    plt.tight_layout(rect=[0.0, 0.0, 1.0, 0.955])
    fig.savefig(output_png, dpi=160)
    print(f"[Plot gespeichert] {output_png}")

    if show_gui:
        plt.show()
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description="Prüf- und Plot-Suite (v2) für CPASS-Bilayer, Lissajous & Spin-Diode")
    parser.add_argument("--out", default="CPASS_Lissajous_Hysterese_Dashboard_v2.png", help="Dateiname des PNG-Dashboards")
    parser.add_argument("--no-gui", action="store_true", help="Unterdrückt das interaktive Matplotlib-Fenster")
    args = parser.parse_args()

    daten = fuehre_zertifikats_checks_aus()
    interaktiv = (not args.no_gui) and (os.environ.get("DISPLAY", "") != "" or sys.platform == "win32")
    erstelle_diagnose_plots(daten, output_png=args.out, show_gui=interaktiv)


if __name__ == "__main__":
    main()
