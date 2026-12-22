#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
CI-ÜBERGANGS-GATE: CULCER-TENSOR-RAHMEN, HCP-SCBA & ISABELLE-SYNCHRONISATION
Datei: Tensor_Rahmen_Check.py (13 Checks, frei von .thy-Textzitaten)

Prüft parameterfrei vor dem Start von Pass 2 / Isabelle2026:
  1-4.  Koeffizientenfreier Culcer-Tensor-Rahmen (beta_1..6, P_1..6 & Paritäten)
  5-7.  Dualpol-, OAM-, Rein-SAM(45° & 0°)-, Doppel-Beth- & Heydemann-Projektion
  8-9.  Exakte 21-Punkt- & 6-Punkt-Farkas-Synchronisation zu Encoder_Helix_LP_Cert.thy
  10-12. WKB/Tinkham-5F, 950-K-Energiegitter-Guard (2B) & 5G.2-Shift-Adjungiertheit
  13.   Zweiatomige hcp-E_2g-SCBA (komplexes Sigma_R^r, Grüneisen-Dehnung, PMA & Fidelity)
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


# Eingefrorene Session-1-Referenzwerte aus Encoder_Helix_LP_Cert.thy & Optik_Drift_LP_Cert.thy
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
        ("def berechne_wkb_ci_isolation", "def berechne_hcp_komplexen_phonon_propagator"),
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
    # STUFE 1: KOEFFIZIENTENFREIER 3D-CULCER-RAHMEN AUF DEM 20x32-BRAGG-GITTER
    # Nutzt direkt erzeuge_kreisscheiben_gitter(20x32), fcc-Iridium-Bragg-Ringe
    # und berechne_native_negf_parameter aus Spintronic.py / Spinmodul.py.
    # =========================================================================
    diam_cul = float(sp_mod.DEFAULT_REGLER["diam_val"])
    n_r_cul, n_phi_cul, n_z_cul = 20, 32, 21
    gitter_640 = sp_mod.erzeuge_kreisscheiben_gitter(diam_cul, n_radial=n_r_cul, n_winkel=n_phi_cul)
    r_cul = np.array([gitter_640[r_i * n_phi_cul]["r"] for r_i in range(n_r_cul)], dtype=float)
    phi_cul = np.array([gitter_640[w_i]["phi"] for w_i in range(n_phi_cul)], dtype=float)
    z_cul = np.linspace(0.0, 1.0, n_z_cul)
    dr_cul = float(r_cul[1] - r_cul[0])
    dphi_cul = float(phi_cul[1] - phi_cul[0])
    dz_cul = float(z_cul[1] - z_cul[0])

    R_cul, PHI_cul, Z_cul = np.meshgrid(r_cul, phi_cul, z_cul, indexing="ij")
    R_REL_cul = R_cul / (diam_cul / 2.0)
    X_cul = R_cul * np.cos(PHI_cul)
    Y_cul = R_cul * np.sin(PHI_cul)
    MIRROR_W_32 = (-np.arange(n_phi_cul)) % n_phi_cul
    MY_DIAG = np.diag([1.0, -1.0, 1.0])

    # Kanonische fcc-Iridium-Bragg-Ringe (111), (200), (220), (311) aus Spintronic.py
    a_lat_ir = float(sp_mod.get_gas_profile("Iridium-Staub")["a_lattice"])
    d_hkl_ir = np.array([
        a_lat_ir / math.sqrt(3.0),
        a_lat_ir / 2.0,
        a_lat_ir / math.sqrt(8.0),
        a_lat_ir / math.sqrt(11.0),
    ])
    bragg_peaks_ir = np.clip((d_hkl_ir / np.max(d_hkl_ir)) * 0.85 + 0.10, 0.05, 0.95)
    diffs_ir = R_REL_cul[..., None] - bragg_peaks_ir[None, None, None, :]
    asym_ir = np.where(diffs_ir > 0.0, 1.8, 1.0)
    ir_bragg_ringe = np.minimum(
        1.0, np.sum(np.exp(-(diffs_ir ** 2) / (2.0 * ((0.025 * asym_ir) ** 2))), axis=-1)
    )

    def _grad_zylindrisch_kartesisch(f_arr):
        """3D-Gradient (dx, dy, dz) auf dem 20x32x21-Scheibengitter inkl. Zentrum r = 0."""
        df_dr = np.gradient(f_arr, dr_cul, axis=0)
        k_freq = np.fft.fftfreq(n_phi_cul, d=dphi_cul / (2.0 * math.pi))
        k_freq[n_phi_cul // 2] = 0.0
        ik_shape = [1] * f_arr.ndim
        ik_shape[1] = n_phi_cul
        ik = (1j * k_freq).reshape(ik_shape)
        df_dphi = np.real(np.fft.ifft(ik * np.fft.fft(f_arr, axis=1), axis=1))
        df_dz = np.gradient(f_arr, dz_cul, axis=2)

        c_p = np.cos(PHI_cul)[..., None] if f_arr.ndim == 4 else np.cos(PHI_cul)
        s_p = np.sin(PHI_cul)[..., None] if f_arr.ndim == 4 else np.sin(PHI_cul)
        r_exp = R_cul[..., None] if f_arr.ndim == 4 else R_cul
        r_safe = np.where(r_exp > 1e-12, r_exp, 1.0)
        df_dx = c_p * df_dr - (s_p / r_safe) * df_dphi
        df_dy = s_p * df_dr + (c_p / r_safe) * df_dphi

        w_px, w_mx = 0, n_phi_cul // 2
        w_py, w_my = n_phi_cul // 4, (3 * n_phi_cul) // 4
        df_dx[0, :, ...] = 0.5 * (df_dr[0, w_px : w_px + 1, ...] - df_dr[0, w_mx : w_mx + 1, ...])
        df_dy[0, :, ...] = 0.5 * (df_dr[0, w_py : w_py + 1, ...] - df_dr[0, w_my : w_my + 1, ...])
        return np.stack([df_dx, df_dy, df_dz], axis=-1)

    def _culcer_12_einzelkanaele(m, E, A_tensor):
        """Liefert alle 12 Culcer-Basistensoren (beta_1..6, P_1..6) einzeln auf dem 20x32x21-Gitter."""
        grad_m = _grad_zylindrisch_kartesisch(m)
        div_m = (grad_m[..., 0, 0] + grad_m[..., 1, 1] + grad_m[..., 2, 2])[..., None]
        m_dot_E = np.sum(m * E, axis=-1, keepdims=True)

        e_nabla_m = np.einsum("...j,...ij->...i", E, grad_m)
        grad_mE = np.einsum("...ji,...j->...i", grad_m, E)
        divm_E = div_m * E

        grad_msq = _grad_zylindrisch_kartesisch(np.sum(m * m, axis=-1))
        e_nabla_msq = np.sum(E * grad_msq, axis=-1, keepdims=True)
        m_nabla_mE = np.sum(m * grad_mE, axis=-1, keepdims=True)
        mE_divm = m_dot_E * div_m

        if A_tensor.ndim == 2:
            m_anis = np.einsum("ij,...j->...i", A_tensor, m)
        else:
            m_anis = np.einsum("...ij,...j->...i", A_tensor, m)

        betas = (
            e_nabla_m,
            grad_mE,
            divm_E,
            m_anis * e_nabla_msq,
            m_anis * m_nabla_mE,
            m_anis * mE_divm,
        )
        ps = tuple(np.cross(m, b_k) for b_k in betas)
        return betas, ps

    alpha_x = (X_cul / 0.15) * 0.9 + 0.7 * np.sin(2.0 * math.pi * Z_cul)
    beta_y = (Y_cul / 0.15) * 1.1 + 0.4 * np.cos(math.pi * Z_cul) + 0.3 * ((X_cul ** 2 - Y_cul ** 2) / (0.15 ** 2))
    m_unit = np.stack(
        [np.sin(beta_y) * np.cos(alpha_x), np.sin(beta_y) * np.sin(alpha_x), np.cos(beta_y)],
        axis=-1,
    )
    bilayer_z_stufe = 0.5 * (1.0 - np.tanh((Z_cul - 0.5) / 0.10))
    m_step = m_unit * ((1.0 - 0.65 * ir_bragg_ringe) * bilayer_z_stufe)[..., None]

    E_vec = np.broadcast_to(np.array([0.35, -0.45, 0.65]), m_unit.shape)
    E_inplane = np.broadcast_to(np.array([0.45, -0.35, 0.0]), m_unit.shape)

    A_cryst_sym = np.diag([0.8, -0.2, -0.6])
    er_vec = np.stack([np.cos(PHI_cul), np.sin(PHI_cul), np.zeros_like(PHI_cul)], axis=-1)
    ephi_vec = np.stack([-np.sin(PHI_cul), np.cos(PHI_cul), np.zeros_like(PHI_cul)], axis=-1)
    A_ir_ring = (R_REL_cul ** 2)[..., None, None] * (
        np.einsum("...i,...j->...ij", er_vec, er_vec) - np.einsum("...i,...j->...ij", ephi_vec, ephi_vec)
    )
    A_anis = 0.6 * A_cryst_sym + 0.8 * A_ir_ring

    # Check 1: Einzelkanal-Homogenitaets- & Nullfeldgesetz auf allen 12 Termen (m = const oder E = 0)
    m_const = np.broadcast_to(np.array([0.6, 0.0, 0.8]), m_unit.shape)
    b_const, p_const = _culcer_12_einzelkanaele(m_const, E_vec, A_anis)
    b_zero_e, p_zero_e = _culcer_12_einzelkanaele(m_step, np.zeros_like(E_vec), A_anis)
    hom_max_12 = max(float(np.max(np.abs(x))) for x in (b_const + p_const + b_zero_e + p_zero_e))
    registriere(
        "1. Culcer 12-Kanal-Homogenitaets-Nullgesetz (grad m = 0 oder E = 0 => alle 12 Terme = 0)",
        hom_max_12 == 0.0,
        f"max_12|<s>|={hom_max_12:.2e}",
    )

    # Check 2: Saettigungsnorm (|m|=1 => Rang 10, b4=P4=0) vs. 4 fcc-Iridium-Bragg-Ringe (Rang 12 & In-Plane > 0)
    b_unit, p_unit = _culcer_12_einzelkanaele(m_unit, E_vec, A_anis)
    b_step, p_step = _culcer_12_einzelkanaele(m_step, E_vec, A_anis)
    b_inp, p_inp = _culcer_12_einzelkanaele(m_step, E_inplane, A_anis)
    b4_p4_bulk = max(float(np.max(np.abs(b_unit[3]))), float(np.max(np.abs(p_unit[3]))))
    b4_p4_bragg_inp = min(float(np.max(np.abs(b_inp[3]))), float(np.max(np.abs(p_inp[3]))))
    rk_bulk = int(np.linalg.matrix_rank(np.column_stack([x.ravel() for x in (b_unit + p_unit)]), tol=1e-8))
    rk_bragg = int(np.linalg.matrix_rank(np.column_stack([x.ravel() for x in (b_step + p_step)]), tol=1e-8))
    registriere(
        "2. Saettigungsnorm & fcc-Ir-Bragg-Ringe (|m|=1: b4=P4=0, Rang 10 -> Bragg-Stufe: Rang 12 & In-Plane > 0)",
        (b4_p4_bulk < 1e-12) and (rk_bulk == 10) and (rk_bragg == 12) and (b4_p4_bragg_inp > 1.0),
        f"bulk_b4P4={b4_p4_bulk:.2e} (rk={rk_bulk}), bragg_inplane={b4_p4_bragg_inp:.2f} (rk={rk_bragg})",
    )

    # Check 3: Spurfreiheit, m.FL=0 & 10nm-Co-In-Plane-Freischaltung (d_SRT < 10nm: A_hcp_z=0 vs. A_Ir_ring>0)
    pma_10nm_cul = sm_mod.berechne_native_negf_parameter(
        sp_mod.MATERIAL_PROPERTIES["Kobalt-Einkristall (hcp)"],
        temp_celsius=50.0, aspect_ratio=10.0e-9 / diam_cul,
        d_film_m=10.0e-9, cluster_coverage=0.5, diam_m=diam_cul,
    )
    b_iso, p_iso = _culcer_12_einzelkanaele(m_step, E_vec, 1.75 * np.eye(3))
    b_tr, p_tr = _culcer_12_einzelkanaele(m_step, E_vec, A_anis + 2.35 * np.eye(3))
    iso_null_max = max(
        max(float(np.max(np.abs(p_iso[k]))) for k in (3, 4, 5)),
        max(float(np.max(np.abs(np.cross(m_step, b_iso[k])))) for k in (3, 4, 5)),
    )
    spur_inv_err = max(
        max(float(np.max(np.abs(p_tr[k] - p_step[k]))) for k in (3, 4, 5)),
        max(float(np.max(np.abs(np.cross(m_step, b_tr[k]) - np.cross(m_step, b_step[k])))) for k in (3, 4, 5)),
    )
    fl_transv_err = max(float(np.max(np.abs(np.sum(m_step * p_step[k], axis=-1)))) for k in range(6))

    m_inplane_film = np.stack([np.cos(alpha_x), np.sin(alpha_x), np.zeros_like(alpha_x)], axis=-1) * (
        (1.0 - 0.65 * ir_bragg_ringe) * bilayer_z_stufe
    )[..., None]
    A_hcp_z = np.diag([-1.0 / 3.0, -1.0 / 3.0, 2.0 / 3.0])
    _, p_hcp_z_inp = _culcer_12_einzelkanaele(m_inplane_film, E_inplane, A_hcp_z)
    _, p_ir_ring_inp = _culcer_12_einzelkanaele(m_inplane_film, E_inplane, A_ir_ring)
    t_hcp_z_inp = max(float(np.max(np.abs(p_hcp_z_inp[k]))) for k in (3, 4, 5))
    t_ir_ring_inp = float(np.max(np.abs(p_ir_ring_inp[3])))
    registriere(
        "3. Spurfreiheit, m.FL=0 & 10nm-In-Plane-Freischaltung (d_SRT<10nm: A_hcp_z=0 vs. A_Ir_ring>0)",
        (0.0 < pma_10nm_cul["d_srt_nm"] < 10.0)
        and (pma_10nm_cul["k_eff_j_m3"] < 0.0)
        and (0.0 < pma_10nm_cul["m_z_proj"] < 1.0)
        and (iso_null_max < 1e-13) and (spur_inv_err < 1e-13) and (fl_transv_err < 1e-13)
        and (t_hcp_z_inp < 1e-14) and (t_ir_ring_inp > 1.0),
        f"d_SRT={pma_10nm_cul['d_srt_nm']:.2f}nm, A_hcp_z={t_hcp_z_inp:.1e}, A_Ir_ring={t_ir_ring_inp:.2f}",
    )

    # Check 4: 12-Kanal-Inversionsparitaet (-m, -E) & echte 3D-O(3)-Pseudovektor-Kovarianz auf dem 32er-Ring
    b_neg_m, p_neg_m = _culcer_12_einzelkanaele(-m_step, E_vec, A_anis)
    b_neg_e, p_neg_e = _culcer_12_einzelkanaele(m_step, -E_vec, A_anis)
    par_dl_m = max(float(np.max(np.abs(b_neg_m[k] + b_step[k]))) for k in range(6))
    par_fl_m = max(float(np.max(np.abs(p_neg_m[k] - p_step[k]))) for k in range(6))
    par_all_e = max(
        max(float(np.max(np.abs(b_neg_e[k] + b_step[k]))) for k in range(6)),
        max(float(np.max(np.abs(p_neg_e[k] + p_step[k]))) for k in range(6)),
    )
    m_mir_axial = -np.einsum("ij,...j->...i", MY_DIAG, m_step[:, MIRROR_W_32, :, :])
    E_mir_polar = np.einsum("ij,...j->...i", MY_DIAG, E_vec[:, MIRROR_W_32, :, :])
    b_mir, p_mir = _culcer_12_einzelkanaele(m_mir_axial, E_mir_polar, A_anis)
    o3_ring_cov_err = max(
        max(float(np.max(np.abs(b_mir[k] + np.einsum("ij,...j->...i", MY_DIAG, b_step[k][:, MIRROR_W_32, :, :])))) for k in range(6)),
        max(float(np.max(np.abs(p_mir[k] + np.einsum("ij,...j->...i", MY_DIAG, p_step[k][:, MIRROR_W_32, :, :])))) for k in range(6)),
    )
    registriere(
        "4. 12-Kanal-Inversionsparitaet (-m, -E) & O(3)-Pseudovektor-Spiegelkovarianz auf 32-Pt.-Ring",
        (par_dl_m < 1e-13) and (par_fl_m < 1e-13) and (par_all_e < 1e-13) and (o3_ring_cov_err < 1e-12),
        f"dDL_m={par_dl_m:.1e}, dFL_m={par_fl_m:.1e}, dE={par_all_e:.1e}, O3_ring32={o3_ring_cov_err:.2e}",
    )

    # =========================================================================
    # STUFE 2: SPIN-ORBIT-TAFEL (CHECK 5) & HEYDEMANN-PROJEKTION (CHECKS 6-7)
    # =========================================================================
    basis_kobalt = sp_mod.hole_slot_regler("kobalt_50c")
    res_p45 = sp_mod.fuehre_simulation_mit_option({**basis_kobalt, "theta_pol_deg": 45.0})
    res_135 = sp_mod.fuehre_simulation_mit_option({**basis_kobalt, "theta_pol_deg": 135.0})
    res_mhel = sp_mod.fuehre_simulation_mit_option({**basis_kobalt, "theta_pol_deg": 45.0, "oam_ell": -1, "sam_sigma": -1.0})
    res_oam_p = sp_mod.fuehre_simulation_mit_option({**basis_kobalt, "theta_pol_deg": 45.0, "oam_ell": +1, "sam_sigma": 0.0})
    res_oam_m = sp_mod.fuehre_simulation_mit_option({**basis_kobalt, "theta_pol_deg": 45.0, "oam_ell": -1, "sam_sigma": 0.0})
    res_sam_p = sp_mod.fuehre_simulation_mit_option({**basis_kobalt, "theta_pol_deg": 45.0, "oam_ell": 0, "sam_sigma": +1.0})
    res_sam_m = sp_mod.fuehre_simulation_mit_option({**basis_kobalt, "theta_pol_deg": 45.0, "oam_ell": 0, "sam_sigma": -1.0})
    res_sam_n0_p = sp_mod.fuehre_simulation_mit_option({**basis_kobalt, "theta_deg": 0.0, "theta_pol_deg": 45.0, "oam_ell": 0, "sam_sigma": +1.0})
    res_sam_n0_m = sp_mod.fuehre_simulation_mit_option({**basis_kobalt, "theta_deg": 0.0, "theta_pol_deg": 45.0, "oam_ell": 0, "sam_sigma": -1.0})
    res_beth0 = sp_mod.fuehre_simulation_mit_option({**basis_kobalt, "theta_pol_deg": 45.0, "oam_ell": -1, "sam_sigma": +1.0})
    res_beth_pm = sp_mod.fuehre_simulation_mit_option({**basis_kobalt, "theta_pol_deg": 45.0, "oam_ell": +1, "sam_sigma": -1.0})
    res_mono = sp_mod.fuehre_simulation_mit_option({**basis_kobalt, "d_film_nm": 0.0, "d_ci_nm": 0.0})

    s_p45, s_135, s_mhel = res_p45["signals"], res_135["signals"], res_mhel["signals"]
    s_oam_p, s_oam_m = res_oam_p["signals"], res_oam_m["signals"]
    s_sam_p, s_sam_m = res_sam_p["signals"], res_sam_m["signals"]
    s_sam_n0_p, s_sam_n0_m = res_sam_n0_p["signals"], res_sam_n0_m["signals"]
    s_beth0, s_beth_pm = res_beth0["signals"], res_beth_pm["signals"]

    # Check 5: Vollständige Spin-Bahn-Tafel inkl. Rein-SAM (45° & 0°), beiden Beth-Singuletts & B_phonon-Stufung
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
    sam_circ_peak = float(np.max(np.abs(s_sam_p["e_cpass_raw"])))
    sam_n0_peak = float(np.max(np.abs(s_sam_n0_p["e_cpass_raw"])))
    anti_sam_circ = max(
        float(np.max(np.abs(s_sam_p["e_cpass_raw"] + s_sam_m["e_cpass_raw"]))),
        float(np.max(np.abs(s_sam_p["spin_phase_sig"] + s_sam_m["spin_phase_sig"]))),
        float(np.max(np.abs(s_sam_p["u_cpass_sig"] + s_sam_m["u_cpass_sig"]))),
        float(np.max(np.abs(s_sam_n0_p["e_cpass_raw"] + s_sam_n0_m["e_cpass_raw"]))),
    )
    vortex_node_split_ok = (
        float(s_sam_p["gitter_ne"][0]) > sp_mod.N_E_BODEN * 10.0
        and float(s_oam_p["gitter_ne"][0]) == sp_mod.N_E_BODEN
        and float(s_beth0["gitter_ne"][0]) == sp_mod.N_E_BODEN
    )
    beth_cancel_max = max(
        float(np.max(np.abs(s_beth0["j_L_raw"]))),
        float(np.max(np.abs(s_beth0["e_cpass_raw"]))),
        float(np.max(np.abs(s_beth0["spin_phase_sig"]))),
        float(np.max(np.abs(s_beth_pm["j_L_raw"]))),
        float(np.max(np.abs(s_beth_pm["e_cpass_raw"]))),
        float(np.max(np.abs(s_beth_pm["spin_phase_sig"]))),
    )
    jf_beth_pk = float(np.max(np.abs(s_beth0["j_front"])))
    beth_jf_split_ok = (jf_beth_pk > 0.0) and (
        float(np.max(np.abs(s_beth0["j_front"] + s_beth_pm["j_front"]))) <= 1e-12 * jf_beth_pk
    )
    b_ph_quant_ok = (
        res_beth0["max_b_phonon"] == 0.0
        and res_beth_pm["max_b_phonon"] == 0.0
        and abs(res_sam_p["max_b_phonon"] - 25.0) < 1e-9
        and abs(res_oam_p["max_b_phonon"] - 25.0) < 1e-9
        and abs(res_p45["max_b_phonon"] - 50.0) < 1e-9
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
        and (sam_circ_peak > 0.0 and sam_n0_peak > 0.0)
        and (anti_sam_circ <= 1e-13 * max(e_ref_peak, ph_ref_peak))
        and vortex_node_split_ok
        and (beth_cancel_max == 0.0)
        and beth_jf_split_ok
        and b_ph_quant_ok
        and (raw_dark_leak == 0.0)
    )
    registriere(
        "5. Dualpol-, Helizitaets-, OAM(sam=0)-, SAM(ell=0, 45°/0°)- & Doppel-Beth-Tafel",
        check5_ok,
        f"dPol={anti_pol:.1e}, dOAM={anti_oam_lin:.1e}, dSAM={anti_sam_circ:.1e}, B_ph=(0/25/50T)",
    )

    # Check 6: Orthogonale Heydemann-Kanaltrennung (Damping-like -c1 vs. Field-like c2)
    kobalt_props = sp_mod.MATERIAL_PROPERTIES["Kobalt-Einkristall (hcp)"]
    solver = sm_mod.CPASS_NEGF_Solver(kobalt_props, alpha_kopplung=5.0, aspect_ratio=10e-9 / 0.3, n_grid=201)
    negf_out = solver.loese_selbstkonsistentes_system(323.15, 443.15, mu_L=15.0, ed_shift=-135.0)
    delta_rad = float(negf_out["spin_scatter_phase_rad"])

    u_pk_45 = float(s_p45["u_cpass_sig"][int(np.argmax(np.abs(s_p45["u_cpass_sig"])))])
    u_pk_135 = float(s_135["u_cpass_sig"][int(np.argmax(np.abs(s_135["u_cpass_sig"])))])
    a_plus = 0.68 + sm_mod.berechne_smr_cpass_mod(0.02, 0.98, 0.85, u_pk_45, 383.15)
    a_minus = 0.68 + sm_mod.berechne_smr_cpass_mod(0.02, 0.98, 0.85, u_pk_135, 383.15)
    phi_test = np.linspace(0.0, 2.0 * math.pi, 200, endpoint=False)
    fit_plus = heyd_fn(-0.023 + a_plus * np.cos(phi_test - 0.5 * delta_rad), 0.50 * np.sin(phi_test + 0.5 * delta_rad))
    fit_minus = heyd_fn(-0.023 + a_minus * np.cos(phi_test + 0.5 * delta_rad), 0.50 * np.sin(phi_test - 0.5 * delta_rad))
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
    # STUFE 3: ÜBERGANGS-VERIFIKATION GEGEN ENCODER_HELIX_LP_CERT.THY & 5F/5G/HCP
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

    # Check 10: Abschnitt 5F — Strikte WKB- & Tinkham-G0-Monotonie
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

    # Check 11: Baustein 2B (2.3) — Hochtemperatur-Energiegitter-Guard fuer T_L > 750 K
    solver_ht = sm_mod.CPASS_NEGF_Solver(kobalt_props, alpha_kopplung=5.0, aspect_ratio=10e-9 / 0.3, n_grid=201)
    dE_std = solver_ht.dE
    out_std = solver_ht.loese_selbstkonsistentes_system(323.15, 443.15, mu_L=15.0, ed_shift=-135.0)
    out_ht = solver_ht.loese_selbstkonsistentes_system(950.0, 1100.0, mu_L=15.0, ed_shift=-135.0)
    dE_ht = solver_ht.dE
    ht_guard_ok = (
        (not out_std["grid_expanded"])
        and (out_std["grid_n_pts"] == 201)
        and out_ht["grid_expanded"]
        and (out_ht["grid_n_pts"] == 259)
        and (abs(dE_ht - dE_std) < 1e-12)
        and (out_ht["scba_clip_res"] == 0.0)
    )
    registriere(
        "11. Hochtemperatur-Energiegitter-Guard (T_L = 950 K -> N = 259, dE = const)",
        ht_guard_ok,
        f"n_pts: 201->{out_ht['grid_n_pts']}, E_max={out_ht['grid_e_max_mev']:.1f} meV, |ddE|={abs(dE_ht-dE_std):.1e}",
    )

    # Check 12: Abschnitt 5G — Diskrete Gitter-Shift-Adjungiertheit & SCBA-Port-Wächter
    adj_info = sm_mod.pruefe_gitter_shift_adjungiertheit_5g(solver, T_L=323.15, T_R=443.15)
    adj_err = float(adj_info["rect_adjoint_res_mev"])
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

    # Check 13: Zweiatomige hcp-E_2g-SCBA (komplexes Sigma_R^r, Grueneisen, PMA & Encoder/Fidelity-Bruecke)
    hcp_co = sm_mod.berechne_hcp_gitter_profil(kobalt_props)
    hcp_ir = sm_mod.berechne_hcp_gitter_profil(sp_mod.MATERIAL_PROPERTIES["Iridium"])
    solver_base = sm_mod.CPASS_NEGF_Solver(
        kobalt_props, alpha_kopplung=5.0, aspect_ratio=10e-9 / 0.3, n_grid=201, enable_hcp_scba=False
    )
    out_base = solver_base.loese_selbstkonsistentes_system(323.15, 443.15, mu_L=15.0, ed_shift=-135.0)
    out_kms_hcp = solver.loese_selbstkonsistentes_system(323.15, 323.15, mu_L=15.0, ed_shift=-135.0)
    out_strain_tens = solver.loese_selbstkonsistentes_system(
        323.15, 443.15, mu_L=15.0, ed_shift=-135.0, strain_fvk=+0.015
    )
    out_strain_comp = solver.loese_selbstkonsistentes_system(
        323.15, 443.15, mu_L=15.0, ed_shift=-135.0, strain_fvk=-0.015
    )

    pma_1nm = sm_mod.berechne_native_negf_parameter(
        kobalt_props, b_field_tesla=0.0, temp_celsius=50.0, aspect_ratio=1.0e-9 / 0.3, d_film_m=1.0e-9
    )
    pma_10nm = sm_mod.berechne_native_negf_parameter(
        kobalt_props, b_field_tesla=0.0, temp_celsius=50.0, aspect_ratio=10.0e-9 / 0.3, d_film_m=10.0e-9
    )

    # Drei-Regime-Trennung auf den 21 Scheitelpunkten (Check 5 <-> Encoder_Helix_LP_Cert.thy)
    fit_sam_crest_p = heyd_fn(s_sam_p["lissajous_I"][enc_indices], s_sam_p["lissajous_Q"][enc_indices])
    fit_beth_crest = heyd_fn(s_beth0["lissajous_I"][enc_indices], s_beth0["lissajous_Q"][enc_indices])
    sam_ph_crest_p = np.asarray(s_sam_p["spin_phase_sig"], dtype=float)[enc_indices]
    sam_ph_crest_m = np.asarray(s_sam_m["spin_phase_sig"], dtype=float)[enc_indices]
    beth_ph_crest = np.asarray(s_beth0["spin_phase_sig"], dtype=float)[enc_indices]

    sv_p45 = res_p45.get("step_vertex_cert", {})
    fid_eps_q = Fraction(sv_p45.get("fidelity_ec_eps_uVm_q", "1/1"))

    d_comp = abs(out_strain_comp["I_s_mev"]) - abs(negf_out["I_s_mev"])
    d_tens = abs(out_strain_tens["I_s_mev"]) - abs(negf_out["I_s_mev"])

    hcp_scba_ok = (
        hcp_co["ist_hcp"]
        and (not hcp_ir["ist_hcp"])
        and (hcp_co["eps_ca"] < 0.0)
        and (hcp_co["geom_faktor_real_ca"] > hcp_co["geom_faktor_ideal"] > 1.29)
        and negf_out["hcp_scba_active"]
        and (not out_base["hcp_scba_active"])
        and (abs(negf_out["I_s_mev"]) > abs(out_base["I_s_mev"]) > 0.0)
        and (abs(negf_out["re_sigma_ph_up_mu_mev"] - out_base["re_sigma_ph_up_mu_mev"]) > 1e-4)
        and (abs(negf_out["spin_scatter_phase_rad"] - out_base["spin_scatter_phase_rad"]) > 1e-6)
        and (abs(out_kms_hcp["I_s_mev"]) < 1e-13 and abs(out_kms_hcp["spin_scatter_phase_rad"]) < 1e-13)
        and (out_strain_tens["effective_cutoff_mev"] < negf_out["effective_cutoff_mev"] < out_strain_comp["effective_cutoff_mev"])
        and (d_comp > 0.0 > d_tens)
        and (out_strain_tens["scba_clip_res"] == 0.0 and out_strain_comp["scba_clip_res"] == 0.0)
        and (pma_1nm["zeeman_split_mev"] > pma_10nm["zeeman_split_mev"] > 0.0)
        and (abs(-fit_sam_crest_p["coeffs"][1] - 1.0) < 0.02 and (-fit_beth_crest["coeffs"][1] > 1.8))
        and (float(np.min(np.abs(sam_ph_crest_p))) > 0.0)
        and (float(np.max(np.abs(sam_ph_crest_p + sam_ph_crest_m))) == 0.0)
        and (float(np.max(np.abs(beth_ph_crest))) == 0.0)
        and (sv_p45.get("heydemann_mode") == "step_substitution_kobalt_50c")
        and (Fraction(0, 1) < fid_eps_q < Fraction(1, 5))
    )
    registriere(
        "13. Zweiatomige hcp-E_2g-SCBA (komplexes Sigma_R^r, Grueneisen, PMA & Encoder/Fidelity)",
        hcp_scba_ok,
        f"dReSig={negf_out['re_sigma_ph_up_mu_mev']-out_base['re_sigma_ph_up_mu_mev']:+.2e}meV, "
        f"fid_eps={fid_eps_q.numerator}/{fid_eps_q.denominator}uV/m",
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
            "hcp_re_sigma_ph_up_mu_mev": round(float(negf_out["re_sigma_ph_up_mu_mev"]), 6),
            "fidelity_ec_eps_uVm_q": f"{fid_eps_q.numerator}/{fid_eps_q.denominator}",
        },
        "certified_heydemann_rationals": {
            k: f"{v.numerator}/{v.denominator}" for k, v in EXPECTED_ENC_RATIONALS.items()
        },
        "checks": protokoll,
    }
    return handover


def generiere_slot_theorien(slot_key, slots_dir="slots", scale=100):
    """Delegiert die .thy-Erzeugung an das ausgelagerte Modul Pass1_Slot_Thy_Generator.py."""
    gen_mod, _ = _lade_aktuelles_modul(
        "Pass1_Slot_Thy_Generator",
        ("Pass1_Slot_Thy_Generator.py",),
        ("def generiere_heydemann_slot_thy",),
    )
    return gen_mod.generiere_heydemann_slot_thy(slot_key, slots_dir=slots_dir, scale=scale)


def main():
    parser = argparse.ArgumentParser(description="CI-Gate: Culcer-Tensor-Rahmen, hcp-SCBA & Zertifikats-Sync")
    parser.add_argument("--json-out", default="cpass_gate_handover.json", help="Pfad fuer das Gate-Handover-JSON")
    parser.add_argument("--slot", default="", help="Delegiert Slot-Export an Pass1_Slot_Thy_Generator.py")
    parser.add_argument("--all-slots", action="store_true", help="Delegiert alle 3 Heydemann-Slots an Pass1_Slot_Thy_Generator.py")
    parser.add_argument("--slots-dir", default="slots", help="Zielordner fuer generierte .thy-Steckplaetze")
    args = parser.parse_args()

    handover = fuehre_gate_pruefung_aus()
    print("=" * 84)
    print("PYTHON -> ISABELLE2026 GATE: TENSOR-RAHMEN, HCP-SCBA & ZERTIFIKATS-SYNCHRONISATION")
    print("=" * 84)
    for eintrag in handover["checks"]:
        print(f"  [OK] {eintrag['check']}  ({eintrag['detail']})")
    print("-" * 84)
    bm = handover["bilayer_metrics"]
    print(f"  Module : {handover['loaded_modules']['Spinmodul']} + {handover['loaded_modules']['Spintronic']}")
    print(f"  Bilayer: E_cpass={bm['max_e_cpass_uV_m']:.2f} µV/m | U_cpass={bm['max_u_cpass_uV']:.2f} µV | "
          f"Gain={bm['gain_vs_monolith']:.2e}x | delta_NEGF={bm['negf_spin_scatter_phase_deg']:+.3f}° | "
          f"Fidelity_eps={bm['fidelity_ec_eps_uVm_q']} µV/m")

    ziel_slots = ["kobalt_50c", "kryo_80k", "dunkelfenster"] if args.all_slots else ([args.slot] if args.slot else [])
    slot_berichte = []
    for sk in ziel_slots:
        info = generiere_slot_theorien(sk, slots_dir=args.slots_dir)
        slot_berichte.append(info)
        print(f"  [SLOT OK] {info['slot']:14s} ({info['regime']}) -> {info['files'][0]}")
    if slot_berichte:
        handover["generated_slots"] = slot_berichte
    print("=" * 84)

    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as fh:
            json.dump(handover, fh, indent=2, ensure_ascii=False)
        print(f"[Gate-Handover geschrieben] {args.json_out}")


if __name__ == "__main__":
    main()
