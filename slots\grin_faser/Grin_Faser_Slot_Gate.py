#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
STANDALONE GRIN-FASER SPIN-BAHN-QUDIT-SLOT & ZITATENSCHREIBER (SAITO 2023)
Datei: Grin_Faser_Slot_Gate.py

Komplett unabhaengig von Spinmodul.py, Spintronic.py und Iridiumringen.
Physikalische Grundlage:
  - Shinichi Saito, "Spin and orbital angular momentum of coherent photons
    in a waveguide", Front. Phys. 11:1225360 (2023)
  - Parabolischer GRIN-Wellenleiter mu_0 * eps(r) = (1 - g^2 * r^2) / v_0^2:
      1. 2D-Laguerre-Gauss-Eigenmoden (Orthonormalitaet, Zentrumsknoten r^|ell|,
         exakte 2D-Helmholtz-Eigenwerte, Virialsatz & eichinvarianter Saito-Split
         von L_z und S_z ueber das endliche Modenprofil auf 2401x32-Zylindergitter)
      2. Wurzel-Radialgesetz r_peak = w_0 * sqrt(|ell|/2) & Kaustik-Kern-Cutoff
         (|ell| <= 5 gefuehrt vs. |ell| >= 6 Mantel-Cutoff) im Vergleich zum
         linearen Bessel-Radialgesetz
      3. Kohaerente QFT-Operatoren fuer SAM (Poincare-Kugel), OAM (Higher-Order-
         Bloch-Kugel) & blinde 33-Zustands-Tomographie (Kalibrierung nur auf
         ell in {0..5}, 15/15 negative OAM-Zustaende inkl. ell = +-2, +-4 ueber
         den dielektrischen 32-Punkte-Ringkanal I_odd)
      4. Vektorielle grad(ln n^2)-Spin-Bahn-Kopplung d(beta^2) = -g^2*(1 + sigma*ell),
         verschwindende TE01/TM01-Beth-Mischung, Rytov-Berry-Polarisationsrotation
         und Phasenstabilitaet aller 4 Spin-Bahn-Bell-Dichtematrizen Tr(rho(L)*O)
=============================================================================
"""

import argparse
import datetime
from fractions import Fraction
import json
import math
import os
import sys
import numpy as np

import matplotlib
if os.environ.get("DISPLAY", "") == "" and sys.platform != "win32":
    matplotlib.use("Agg")
import matplotlib.pyplot as plt


# --- Geometrie- & Gitterkonstanten (kompatibel zum 32-Punkte-Azimutring) ---
N_RADIAL_FINE = 2401  # ungerade fuer exakte Simpson-1/3-Quadratur
N_WINKEL = 32
MIRROR_W_IDX = (-np.arange(N_WINKEL)) % N_WINKEL
OAM_MAX_GUIDED = 5

# --- Referenzprofil: Few-Mode Quarzglas-GRIN-Faser bei lambda_0 = 1550 nm ---
DEFAULT_GRIN_CFG = {
    "slot_id": "grin_silica_1550",
    "lambda_0_m": 1.55e-6,     # 31 / 20000000 m
    "n_0": 1.46,               # 73 / 50 (SiO2-Kernachse)
    "w_0_m": 5.5e-6,           # 11 / 2000000 m (z-invariante LG-Grundmodentaille)
    "r_core_m": 14.0e-6,       # 7 / 500000 m   ((R_core/w_0)^2 = 784/121 = 6.4793 -> |ell| <= 5)
    "n_photons": 1.0,          # normiert pro kohaerentem Photon (hbar = 1)
}


def _simpson_weights(x: np.ndarray) -> np.ndarray:
    """Simpson-1/3-Gewichte ohne scipy- oder np.trapz-Abhaengigkeit (NumPy 1.x/2.x)."""
    n = len(x)
    if n < 3 or (n % 2) == 0:
        raise ValueError("Simpson-Quadratur erfordert ungerade Stuetzstellenzahl >= 3.")
    dx = float(x[1] - x[0])
    w = np.ones(n, dtype=float)
    w[1:-1:2] = 4.0
    w[2:-2:2] = 2.0
    return w * (dx / 3.0)


def _assoc_laguerre(nr: int, alpha: int, x: np.ndarray) -> np.ndarray:
    """Verallgemeinertes Laguerre-Polynom L_{nr}^{(alpha)}(x) ueber 3-Term-Rekursion."""
    x_arr = np.asarray(x, dtype=float)
    if nr < 0:
        return np.zeros_like(x_arr)
    if nr == 0:
        return np.ones_like(x_arr)
    L_prev = np.ones_like(x_arr)
    L_curr = (1.0 + alpha) - x_arr
    for k in range(1, nr):
        L_next = ((2.0 * k + 1.0 + alpha - x_arr) * L_curr - (k + alpha) * L_prev) / (k + 1.0)
        L_prev, L_curr = L_curr, L_next
    return L_curr


def berechne_grin_wellenleiter_parameter(cfg: dict) -> dict:
    """Leitet g, k, L_pitch, Modenkapazitaet und Rytov-Berry-Laengen exakt ab."""
    lam0 = float(cfg["lambda_0_m"])
    n0 = float(cfg["n_0"])
    w0 = float(cfg["w_0_m"])
    rc = float(cfg["r_core_m"])

    k0 = (2.0 * math.pi) / lam0
    k_axis = n0 * k0
    # Aus Saito Abschn. 2.5 / 4.2: w_0 = sqrt(2 / (k * g))  <=>  g = 2 / (k * w_0^2)
    g_grad = 2.0 / (k_axis * (w0 ** 2))
    delta_rel = 0.5 * ((g_grad * rc) ** 2)
    if g_grad * rc >= 1.0:
        raise ValueError("Ungueltiges GRIN-Profil: g * R_core muss strikt < 1 sein.")

    n_clad = n0 * math.sqrt(1.0 - (g_grad * rc) ** 2)
    k_clad_sq = (k0 * n_clad) ** 2
    cap_ratio = (rc / w0) ** 2
    ell_max_guided = int(math.floor(cap_ratio - 1.0))

    kappa_soi = (g_grad ** 2) / (2.0 * k_axis)       # rad/m pro (sigma * ell) fuer Polarisationswinkel
    l_pitch_m = (2.0 * math.pi) / g_grad             # Selbstabbildungs-Pitch
    l_sorter_m = (math.pi / 4.0) / kappa_soi         # |Delta theta_pol| = 45 deg bei |ell| = 1
    l_dualpol_m = (math.pi / 2.0) / kappa_soi        # |Delta theta_pol| = 90 deg (45 -> 135 deg)

    return {
        "k_0_m1": k0,
        "k_axis_m1": k_axis,
        "g_grad_m1": g_grad,
        "delta_rel": delta_rel,
        "n_clad": n_clad,
        "k_clad_sq_m2": k_clad_sq,
        "core_to_waist_sq": cap_ratio,
        "ell_max_guided": ell_max_guided,
        "kappa_soi_rad_m": kappa_soi,
        "l_pitch_m": l_pitch_m,
        "l_sorter_m": l_sorter_m,
        "l_dualpol_m": l_dualpol_m,
    }


def lg_radial_mode_und_ableitung(nr: int, ell: int, r: np.ndarray, w0: float):
    """
    Normierte radiale Laguerre-Gauss-Eigenfunktion u_{nr,|ell|}(r),
    exakte Radialableitung du/dr sowie singularitaetsfreier Term (|ell|/r)*u(r).
    """
    m = abs(int(ell))
    r_arr = np.asarray(r, dtype=float)
    s2_over_w0 = math.sqrt(2.0) / w0
    xi = s2_over_w0 * r_arr
    rho = xi ** 2
    norm = math.sqrt((2.0 * math.factorial(nr)) / (math.pi * math.factorial(nr + m))) / w0
    gauss = np.exp(-0.5 * rho)

    L_m = _assoc_laguerre(nr, m, rho)
    L_m_deriv = -_assoc_laguerre(nr - 1, m + 1, rho) if nr >= 1 else np.zeros_like(r_arr)

    xi_pow_m = np.ones_like(r_arr) if m == 0 else (xi ** m)
    u_r = norm * xi_pow_m * L_m * gauss

    # du/dr ohne 0/0-Division am Ursprung r = 0
    drho_dr = (4.0 * r_arr) / (w0 ** 2)
    poly_exp_part = norm * xi_pow_m * (L_m_deriv - 0.5 * L_m) * gauss * drho_dr
    if m == 0:
        m_u_over_r = np.zeros_like(r_arr)
        du_dr = poly_exp_part
    else:
        xi_pow_m1 = np.ones_like(r_arr) if m == 1 else (xi ** (m - 1))
        centrifugal_deriv = norm * m * s2_over_w0 * xi_pow_m1 * L_m * gauss
        m_u_over_r = centrifugal_deriv
        du_dr = centrifugal_deriv + poly_exp_part

    return u_r, du_dr, m_u_over_r


def propagations_konstanten_grin(nr: int, ell: int, sam_s3: float, cfg: dict, wp: dict) -> dict:
    """Skalare + vektorielle Ausbreitungskonstante beta(nr, ell, sigma) im GRIN-Wellenleiter."""
    m = abs(int(ell))
    k_ax = wp["k_axis_m1"]
    g = wp["g_grad_m1"]
    w0 = float(cfg["w_0_m"])
    mode_order = 2 * int(nr) + m + 1

    beta_sq_scalar = (k_ax ** 2) - 2.0 * k_ax * g * mode_order
    guided_in_core = bool(beta_sq_scalar > wp["k_clad_sq_m2"])
    beta_scalar_parax = k_ax - g * mode_order

    # Vektorielle Gradienten-SOI-Korrektur: d(beta^2)_vec = -g^2 * (1 + s_3 * ell)
    dbeta_sq_vec = -(g ** 2) * (1.0 + float(sam_s3) * int(ell))
    dbeta_vec = dbeta_sq_vec / (2.0 * k_ax)
    beta_total = beta_scalar_parax + dbeta_vec

    r_peak = 0.0 if m == 0 else w0 * math.sqrt(0.5 * m)
    r_rms = w0 * math.sqrt(0.5 * mode_order)
    r_caustic = w0 * math.sqrt(float(mode_order))

    return {
        "mode_group_N": mode_order,
        "beta_sq_scalar": beta_sq_scalar,
        "beta_scalar_parax": beta_scalar_parax,
        "dbeta_sq_vec": dbeta_sq_vec,
        "dbeta_vec": dbeta_vec,
        "beta_total": beta_total,
        "guided_in_core": guided_in_core,
        "r_peak_m": r_peak,
        "r_rms_m": r_rms,
        "r_caustic_m": r_caustic,
    }


def berechne_poincare_und_bloch_zustand(
    ell: int,
    sam_s3: float,
    theta_pol_deg: float = 45.0,
    z_m: float = 0.0,
    n_photons: float = 1.0,
    oam_bloch_theta_rad: float = 0.0,
    oam_bloch_phi_rad: float = 0.0,
    wp: dict | None = None,
) -> dict:
    """
    Saito (2023), Abschn. 4.1, 5 & 7:
      - Kohaerenter Polarisations-Stokes-Vektor (S_0, S_1, S_2, S_3) inkl. Rytov-Berry-Drehung
      - Higher-Order-OAM-Bloch-Kugel (L_1, L_2, L_3) auf {|+ell>, |-ell>}
    """
    s3 = float(np.clip(sam_s3, -1.0, 1.0))
    trans_amp = math.sqrt(max(0.0, 1.0 - s3 * s3))
    theta_0 = math.radians(float(theta_pol_deg))
    delta_theta_rytov = 0.0 if wp is None else wp["kappa_soi_rad_m"] * int(ell) * float(z_m)
    theta_z = theta_0 + delta_theta_rytov

    s1 = trans_amp * math.cos(2.0 * theta_z)
    s2 = trans_amp * math.sin(2.0 * theta_z)
    S0 = float(n_photons)
    S_vec = (S0 * s1, S0 * s2, S0 * s3)

    # Higher-Order OAM Bloch-Zustand cos(Theta/2)|+ell> + exp(i*Phi)*sin(Theta/2)|-ell>
    L_scale = float(n_photons) * float(ell)
    L1 = L_scale * math.sin(oam_bloch_theta_rad) * math.cos(oam_bloch_phi_rad)
    L2 = L_scale * math.sin(oam_bloch_theta_rad) * math.sin(oam_bloch_phi_rad)
    L3 = L_scale * math.cos(oam_bloch_theta_rad)

    return {
        "s1": s1,
        "s2": s2,
        "s3": s3,
        "stokes_norm_sq": s1 * s1 + s2 * s2 + s3 * s3,
        "S0": S0,
        "S_vec": S_vec,
        "delta_theta_rytov_rad": delta_theta_rytov,
        "theta_pol_out_deg": math.degrees(theta_z),
        "L_vec": (L1, L2, L3),
        "L_norm_sq": L1 * L1 + L2 * L2 + L3 * L3,
        "L_expected_norm_sq": L_scale * L_scale,
        "J_z_total": L3 + S0 * s3,
    }


def simuliere_grin_ausgangs_observablen(
    ell: int,
    sam_s3: float,
    cfg: dict,
    wp: dict,
    r_grid: np.ndarray,
    w_simp: np.ndarray,
    phi_grid: np.ndarray,
    z_m: float,
    theta_pol_deg: float = 45.0,
) -> dict:
    """
    Erzeugt ausschliesslich physikalische Messkanaele am GRIN-Faserausgang z = L
    (kennt beim spaeteren Dekodieren weder `ell` noch `sam_s3` direkt):
      - Radiales Intensitaetsprofil I(r) = |psi_{0,ell}(r)|^2
      - 2D-Off-Axis-Interferogramm delta_I(r, phi) auf 20 Radialringen x 32 Winkelknoten
      - Ausgangs-Stokes-Polarimetrie (s1, s2, s3)
      - Skalare Dispersions-/Gouy-Phasenrate
    """
    w0 = float(cfg["w_0_m"])
    prop = propagations_konstanten_grin(0, ell, sam_s3, cfg, wp)
    stokes = berechne_poincare_und_bloch_zustand(
        ell, sam_s3, theta_pol_deg=theta_pol_deg, z_m=z_m, n_photons=cfg["n_photons"], wp=wp
    )

    u_r, _, _ = lg_radial_mode_und_ableitung(0, ell, r_grid, w0)
    intensity_r = u_r ** 2
    norm_2d = float(2.0 * math.pi * np.sum(r_grid * intensity_r * w_simp))
    r2_mean = float(2.0 * math.pi * np.sum((r_grid ** 3) * intensity_r * w_simp))

    # 20x32-Detektorgitter am Faserausgang (kompatibel zur 32-Punkte-Ringzerlegung)
    r_rings = np.linspace(0.05 * w0, float(cfg["r_core_m"]), 20)
    u_rings, _, _ = lg_radial_mode_und_ableitung(0, ell, r_rings, w0)
    # Gekippte ko-propagierende Referenzwelle k_tilt * r < pi/2 (analog Baustein 3.3: 2*k_tr*r < pi)
    k_tilt = 0.65 / float(cfg["r_core_m"])
    gouy_offset = 0.35  # fester lokaler Oszillator-Phasenarbeitspunkt
    spatial_arg = (
        gouy_offset
        + k_tilt * (r_rings[:, None] * np.cos(phi_grid[None, :]))
        + int(ell) * phi_grid[None, :]
    )
    interf_2d = u_rings[:, None] * np.cos(spatial_arg)
    interf_even = 0.5 * (interf_2d + interf_2d[:, MIRROR_W_IDX])
    interf_odd = 0.5 * (interf_2d - interf_2d[:, MIRROR_W_IDX])

    int_unit = u_rings ** 2
    int_unit = int_unit / max(1e-30, float(np.linalg.norm(int_unit)))

    return {
        "intensity_center": float(intensity_r[0]),
        "norm_2d": norm_2d,
        "r2_mean_m2": r2_mean,
        "gouy_rate_rad_m": wp["g_grad_m1"] * prop["mode_group_N"],
        "int_rings_unit": int_unit,
        "interf_even": interf_even,
        "interf_odd": interf_odd,
        "interf_1d_ring_sum": float(np.sum(interf_2d[4, :])),
        "stokes_s1": stokes["s1"],
        "stokes_s2": stokes["s2"],
        "stokes_s3": stokes["s3"],
        "stokes_norm_sq": stokes["stokes_norm_sq"],
        "theta_pol_out_deg": stokes["theta_pol_out_deg"],
    }


def _normierter_korrelator(a: np.ndarray, b: np.ndarray) -> float:
    na = float(np.linalg.norm(a))
    nb = float(np.linalg.norm(b))
    if na <= 1e-30 or nb <= 1e-30:
        return 0.0
    return float(np.sum(a * b) / (na * nb))


def baue_grin_kalibrierbank(
    cfg: dict, wp: dict, r_grid: np.ndarray, w_simp: np.ndarray, phi_grid: np.ndarray, z_m: float
) -> dict:
    """Kalibriert ausschliesslich auf dem nichtnegativen Halbraum ell in {0..5}."""
    bank = {
        "r2_ref": {},
        "int_unit_ref": {},
        "interf_even_ref": {},
        "interf_odd_ref": {},
        "s3_anchors_pos": {},
    }
    for m in range(0, OAM_MAX_GUIDED + 1):
        obs_0 = simuliere_grin_ausgangs_observablen(
            m, 0.0, cfg, wp, r_grid, w_simp, phi_grid, z_m=z_m
        )
        obs_p1 = simuliere_grin_ausgangs_observablen(
            m, +1.0, cfg, wp, r_grid, w_simp, phi_grid, z_m=z_m
        )
        obs_m1 = simuliere_grin_ausgangs_observablen(
            m, -1.0, cfg, wp, r_grid, w_simp, phi_grid, z_m=z_m
        )
        bank["r2_ref"][m] = obs_0["r2_mean_m2"]
        bank["int_unit_ref"][m] = obs_0["int_rings_unit"]
        bank["interf_even_ref"][m] = obs_0["interf_even"]
        bank["interf_odd_ref"][m] = obs_0["interf_odd"]
        bank["s3_anchors_pos"][m] = (obs_m1["stokes_s3"], obs_0["stokes_s3"], obs_p1["stokes_s3"])
    return bank


def dekodiere_grin_zustand_blind(obs: dict, bank: dict, w0: float) -> dict:
    """
    Blinde 3-Stufen-Tomographie am GRIN-Faserausgang (ohne Kenntnis von ell, sam):
      1. |ell| aus Zentrumsknoten I(0), radialem <r^2>-Moment und LG-Ringprofil
      2. sgn(ell) fuer ALLE |ell| >= 1 (gerade & ungerade!) aus dem 2D-Spiegelkanal I_odd
      3. SAM (diskret {-1,0,+1} & kontinuierlich s_3) aus Stokes-S_3
    """
    i0_thresh = 0.05 * (2.0 / (math.pi * (w0 ** 2)))
    hat_zentrumspeak = obs["intensity_center"] > i0_thresh

    best_m = 0
    best_score = -1e9
    radial_corrs = {}
    for m in range(0, OAM_MAX_GUIDED + 1):
        c_rad = _normierter_korrelator(obs["int_rings_unit"], bank["int_unit_ref"][m])
        radial_corrs[m] = c_rad
        r2_rel_err = abs(obs["r2_mean_m2"] - bank["r2_ref"][m]) / max(1e-30, bank["r2_ref"][m])
        node_bonus = 0.25 if ((m == 0) == hat_zentrumspeak) else -0.25
        score = c_rad - r2_rel_err + node_bonus
        if score > best_score:
            best_score = score
            best_m = m

    if best_m == 0:
        ell_hat = 0
        parity_corr = 1.0
        parity_channel = "center_LG00_gaussian_peak"
    else:
        # Dielektrischer Wellenleiter (hat_spp = False): I_odd trennt gerade UND ungerade |ell|!
        parity_corr = _normierter_korrelator(obs["interf_odd"], bank["interf_odd_ref"][best_m])
        ell_hat = best_m if parity_corr >= 0.0 else -best_m
        parity_channel = "2D_dielectric_I_odd_32pt_ring"

    s3_meas = float(np.clip(obs["stokes_s3"], -1.0, 1.0))
    y_m1, y_0, y_p1 = bank["s3_anchors_pos"][best_m]
    anchors = ((-1, y_m1), (0, y_0), (+1, y_p1))
    sam_disc = min(anchors, key=lambda it: abs(s3_meas - it[1]))[0]

    return {
        "ell_hat": int(ell_hat),
        "abs_ell_hat": int(best_m),
        "sam_hat": int(sam_disc),
        "sam_continuous_s3": round(s3_meas, 6),
        "j_z_hat": round(float(ell_hat) + s3_meas, 6),
        "parity_channel": parity_channel,
        "parity_corr": round(parity_corr, 6),
        "radial_corr": round(radial_corrs[best_m], 6),
    }


def pruefe_vektorielle_4x4_soi_matrix_numerisch(
    cfg: dict, wp: dict, r_grid: np.ndarray, w_simp: np.ndarray, phi_grid: np.ndarray
) -> dict:
    """
    Integriert den vektoriellen Maxwell-Gradientenoperator grad_perp(E . grad_perp(ln n^2))
    numerisch auf dem 2D-Zylindergitter in der Basis {|+1,+1>, |+1,-1>, |-1,+1>, |-1,-1>}.
    Belegt numerisch:
      M_4x4 = diag(-2*g^2, 0, 0, -2*g^2)  (keine TE01/TM01-Mischung der Beth-Singuletts!)
    """
    w0 = float(cfg["w_0_m"])
    g = wp["g_grad_m1"]
    dphi = (2.0 * math.pi) / len(phi_grid)
    basis = ((+1, +1), (+1, -1), (-1, +1), (-1, -1))
    u1, du1_dr, _ = lg_radial_mode_und_ableitung(0, 1, r_grid, w0)

    M_num = np.zeros((4, 4), dtype=complex)
    for i, (ell_1, sig_1) in enumerate(basis):
        psi1_conj = u1[:, None] * np.exp(-1j * ell_1 * phi_grid[None, :])
        for j, (ell_2, sig_2) in enumerate(basis):
            jz_2 = ell_2 + sig_2
            rad_bracket = (1.0 + sig_1 * jz_2) * u1 + r_grid * du1_dr
            ang_factor = np.exp(1j * (jz_2 - sig_1) * phi_grid[None, :])
            op_psi2 = -(g ** 2) * rad_bracket[:, None] * ang_factor
            integrand_r = np.sum(psi1_conj * op_psi2, axis=1) * dphi
            M_num[i, j] = np.sum(r_grid * integrand_r * w_simp)

    M_exact = np.diag([-2.0 * (g ** 2), 0.0, 0.0, -2.0 * (g ** 2)]).astype(complex)
    rel_err = float(np.max(np.abs(M_num - M_exact)) / (g ** 2))
    beth_offdiag_rel = float(abs(M_num[1, 2]) / (g ** 2))
    assert rel_err < 1e-6 and beth_offdiag_rel < 1e-7

    return {
        "basis": ["|+1,+1>", "|+1,-1>_Beth", "|-1,+1>_Beth", "|-1,-1>"],
        "diag_over_g2_num": [round(float(np.real(M_num[k, k])) / (g ** 2), 8) for k in range(4)],
        "diag_over_g2_exact": [-2.0, 0.0, 0.0, -2.0],
        "beth_offdiag_TE_TM_over_g2": round(beth_offdiag_rel, 10),
        "max_rel_matrix_err": rel_err,
    }


def evaluiere_grin_bell_propagation(cfg: dict, wp: dict, z_m: float) -> dict:
    """
    Propagiert alle 4 Spin-Bahn-Bell-Dichtematrizen rho(0) -> U(z) rho(0) U(z)^dagger
    durch die GRIN-Faser der Laenge z_m und wertet Tr(rho(z) * O) aus.
    """
    basis = ((+1, +1), (+1, -1), (-1, +1), (-1, -1))
    betas = np.array(
        [propagations_konstanten_grin(0, el, sg, cfg, wp)["beta_total"] for el, sg in basis],
        dtype=float,
    )
    U_prop = np.diag(np.exp(1j * betas * float(z_m)))

    Jz_op = np.diag([float(el + sg) for el, sg in basis]).astype(complex)
    SOI_op = np.diag([float(el * sg) for el, sg in basis]).astype(complex)
    sigma_x = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
    W_so_op = np.kron(sigma_x, sigma_x)

    s2 = 1.0 / math.sqrt(2.0)
    ket_psi_p = np.array([0.0, s2, s2, 0.0], dtype=complex)
    ket_psi_m = np.array([0.0, s2, -s2, 0.0], dtype=complex)
    ket_phi_p = np.array([s2, 0.0, 0.0, s2], dtype=complex)
    ket_phi_m = np.array([s2, 0.0, 0.0, -s2], dtype=complex)

    initial_states = {
        "Psi_plus_Beth": np.outer(ket_psi_p, np.conj(ket_psi_p)),
        "Psi_minus_Beth": np.outer(ket_psi_m, np.conj(ket_psi_m)),
        "Phi_plus_Hel": np.outer(ket_phi_p, np.conj(ket_phi_p)),
        "Phi_minus_Hel": np.outer(ket_phi_m, np.conj(ket_phi_m)),
        "Beth_klassisches_Gemisch": np.diag([0.0, 0.5, 0.5, 0.0]).astype(complex),
        "Hel_klassisches_Gemisch": np.diag([0.5, 0.0, 0.0, 0.5]).astype(complex),
    }

    report = {}
    for name, rho0 in initial_states.items():
        rho_z = U_prop @ rho0 @ np.conj(U_prop.T)
        eigvals = np.linalg.eigvalsh(rho_z)
        tr_val = float(np.real(np.trace(rho_z)))
        purity = float(np.real(np.trace(rho_z @ rho_z)))
        fidelity_vs_0 = float(np.real(np.trace(rho_z @ rho0))) / max(1e-15, purity)
        assert abs(tr_val - 1.0) < 1e-13 and float(np.min(eigvals)) >= -1e-13

        exp_jz = float(np.real(np.trace(rho_z @ Jz_op)))
        std_jz = math.sqrt(max(0.0, float(np.real(np.trace(rho_z @ (Jz_op @ Jz_op)))) - exp_jz ** 2))
        exp_soi = float(np.real(np.trace(rho_z @ SOI_op)))
        w_so = float(np.real(np.trace(rho_z @ W_so_op)))

        report[name] = {
            "trace": round(tr_val, 8),
            "purity_Tr_rho2": round(purity, 6),
            "subspace_phase_stability": round(fidelity_vs_0, 8),
            "exp_Jz_hbar": round(exp_jz, 6),
            "std_Jz_hbar": round(std_jz, 6),
            "exp_sigma_ell": round(exp_soi, 6),
            "bell_witness_W_SO": round(w_so, 6),
        }

    assert report["Psi_plus_Beth"]["std_Jz_hbar"] == 0.0
    assert abs(report["Phi_plus_Hel"]["std_Jz_hbar"] - 2.0) < 1e-12
    assert report["Psi_plus_Beth"]["bell_witness_W_SO"] == 1.0
    assert report["Psi_minus_Beth"]["bell_witness_W_SO"] == -1.0
    assert report["Phi_plus_Hel"]["bell_witness_W_SO"] == 1.0
    assert report["Phi_minus_Hel"]["bell_witness_W_SO"] == -1.0
    assert report["Beth_klassisches_Gemisch"]["bell_witness_W_SO"] == 0.0
    return report


def _rat_str(val: float, max_den: int = 100_000_000) -> str:
    fr = Fraction(val).limit_denominator(max_den)
    if fr.denominator == 1:
        return f"{fr.numerator}"
    if fr.numerator < 0:
        return f"- ({abs(fr.numerator)} / {fr.denominator})"
    return f"{fr.numerator} / {fr.denominator}"


def schreibe_werte_uebergabe_grin_thy(cfg: dict, pfad: str) -> str:
    """
    Zitatenschreiber: Schreibt Schicht 2 (Werte_Uebergabe_Grin_Faser.thy)
    in reinem 7-Bit-ASCII auf Complex_Main (ohne linarith+ und ohne Iridium-Abhaengigkeit).
    """
    lam_rat = _rat_str(cfg["lambda_0_m"])
    n0_rat = _rat_str(cfg["n_0"])
    w0_rat = _rat_str(cfg["w_0_m"])
    rc_rat = _rat_str(cfg["r_core_m"])
    nph_rat = _rat_str(cfg["n_photons"])

    thy = f"""theory Werte_Uebergabe_Grin_Faser
  imports Complex_Main
begin

(* =========================================================================
   SCHICHT 2 (STANDALONE-SUBSLOT GRIN_FASER): SAITO-2023-WELLENLEITER,
   WURZEL-APERTURGESETZ, POINCARE-/BLOCH-INVARIANTEN & GRADIENTEN-SOI
   Automatisch synchronisiert durch Grin_Faser_Slot_Gate.py (--write-thy).
   Reines 7-Bit-ASCII auf Complex_Main ohne Iridium- oder CPASS-Imports.
   ========================================================================= *)

record grin_faser_register =
  gf_lambda_0_m :: real
  gf_n_0        :: real
  gf_w_0_m      :: real
  gf_r_core_m   :: real
  gf_n_photons  :: real

definition reg_grin_silica_1550 :: grin_faser_register where
  "reg_grin_silica_1550 = \\<lparr>
     gf_lambda_0_m = {lam_rat},
     gf_n_0        = {n0_rat},
     gf_w_0_m      = {w0_rat},
     gf_r_core_m   = {rc_rat},
     gf_n_photons  = {nph_rat} \\<rparr>"

(* --- 1. Parabolisches GRIN-Profil & Wurzel-Radialgesetz vs. Bessel --- *)

definition grin_eps_profile :: "real \\<Rightarrow> real \\<Rightarrow> real" where
  "grin_eps_profile g r = 1 - (g * r) ^ 2"

definition grin_lg_peak_r_sq :: "real \\<Rightarrow> int \\<Rightarrow> real" where
  "grin_lg_peak_r_sq w0 ell = ((w0 ^ 2) / 2) * real_of_int (abs ell)"

definition grin_bessel_matched_r_sq :: "real \\<Rightarrow> int \\<Rightarrow> real" where
  "grin_bessel_matched_r_sq w0 ell = ((w0 ^ 2) / 2) * ((real_of_int (abs ell)) ^ 2)"

definition grin_caustic_r_sq :: "real \\<Rightarrow> nat \\<Rightarrow> int \\<Rightarrow> real" where
  "grin_caustic_r_sq w0 nr ell =
     (w0 ^ 2) * (2 * real nr + real_of_int (abs ell) + 1)"

lemma grin_lg_sublinear_vs_bessel_sq:
  fixes w0 :: real
    and ell :: int
  assumes hw0: "0 < w0"
  shows "grin_lg_peak_r_sq w0 (- ell) = grin_lg_peak_r_sq w0 ell"
    and "abs ell = 1 \\<Longrightarrow> grin_lg_peak_r_sq w0 ell = grin_bessel_matched_r_sq w0 ell"
    and "2 \\<le> abs ell \\<Longrightarrow> grin_lg_peak_r_sq w0 ell < grin_bessel_matched_r_sq w0 ell"
proof -
  show "grin_lg_peak_r_sq w0 (- ell) = grin_lg_peak_r_sq w0 ell"
    unfolding grin_lg_peak_r_sq_def by simp

  show "abs ell = 1 \\<Longrightarrow> grin_lg_peak_r_sq w0 ell = grin_bessel_matched_r_sq w0 ell"
  proof -
    assume h1: "abs ell = 1"
    show "grin_lg_peak_r_sq w0 ell = grin_bessel_matched_r_sq w0 ell"
      unfolding grin_lg_peak_r_sq_def grin_bessel_matched_r_sq_def h1 by simp
  qed

  show "2 \\<le> abs ell \\<Longrightarrow> grin_lg_peak_r_sq w0 ell < grin_bessel_matched_r_sq w0 ell"
  proof -
    assume hge2: "2 \\<le> abs ell"
    have hw0_sq: "0 < w0 ^ 2"
      using hw0 by simp
    have h2_pos: "(0 :: real) < 2"
      by simp
    have hw_sq: "0 < (w0 ^ 2) / 2"
      by (rule divide_pos_pos[OF hw0_sq h2_pos])
    have h_int2: "real_of_int 2 \\<le> real_of_int (abs ell)"
      unfolding of_int_le_iff by (rule hge2)
    have hm_real: "(2 :: real) \\<le> real_of_int (abs ell)"
      using h_int2 by simp
    have hm_pos: "(0 :: real) < real_of_int (abs ell)"
      using hm_real by linarith
    have hm_gt1: "(1 :: real) < real_of_int (abs ell)"
      using hm_real by linarith
    have h_mul:
      "real_of_int (abs ell) * 1 < real_of_int (abs ell) * real_of_int (abs ell)"
      by (rule mult_strict_left_mono[OF hm_gt1 hm_pos])
    have h_sq_gt: "real_of_int (abs ell) < (real_of_int (abs ell)) ^ 2"
      using h_mul unfolding mult_1_right power2_eq_square[symmetric] .
    show "grin_lg_peak_r_sq w0 ell < grin_bessel_matched_r_sq w0 ell"
      unfolding grin_lg_peak_r_sq_def grin_bessel_matched_r_sq_def
      by (rule mult_strict_left_mono[OF h_sq_gt hw_sq])
  qed
qed

(* --- 2. Vektorielle GRIN-Spin-Bahn-Kopplung & Beth-Drehimpuls (Saito 2023) --- *)

definition grin_vec_dbeta_sq :: "real \\<Rightarrow> int \\<Rightarrow> real \\<Rightarrow> real" where
  "grin_vec_dbeta_sq g ell s3 = - ((g ^ 2) * (1 + s3 * real_of_int ell))"

definition saito_total_jz :: "real \\<Rightarrow> int \\<Rightarrow> real \\<Rightarrow> real" where
  "saito_total_jz n_phot ell s3 = n_phot * (real_of_int ell + s3)"

lemma grin_soi_splitting_and_beth_degeneracy:
  fixes g n_phot :: real
    and ell :: int
    and s3 :: real
  assumes hg: "0 < g"
  shows "grin_vec_dbeta_sq g (- ell) (- s3) = grin_vec_dbeta_sq g ell s3"
    and "grin_vec_dbeta_sq g 1 (- 1) = 0 \\<and> grin_vec_dbeta_sq g (- 1) 1 = 0"
    and "saito_total_jz n_phot 1 (- 1) = 0 \\<and> saito_total_jz n_phot (- 1) 1 = 0"
    and "0 < ell \\<Longrightarrow> grin_vec_dbeta_sq g ell 1 < grin_vec_dbeta_sq g ell (- 1)"
proof -
  show "grin_vec_dbeta_sq g (- ell) (- s3) = grin_vec_dbeta_sq g ell s3"
    unfolding grin_vec_dbeta_sq_def by (simp add: algebra_simps)

  show "grin_vec_dbeta_sq g 1 (- 1) = 0 \\<and> grin_vec_dbeta_sq g (- 1) 1 = 0"
    unfolding grin_vec_dbeta_sq_def by simp

  show "saito_total_jz n_phot 1 (- 1) = 0 \\<and> saito_total_jz n_phot (- 1) 1 = 0"
    unfolding saito_total_jz_def by simp

  show "0 < ell \\<Longrightarrow> grin_vec_dbeta_sq g ell 1 < grin_vec_dbeta_sq g ell (- 1)"
  proof -
    assume hell: "0 < ell"
    have hg2: "0 < g ^ 2"
      using hg by simp
    have h_int_pos: "real_of_int 0 < real_of_int ell"
      unfolding of_int_less_iff by (rule hell)
    have hr_pos: "(0 :: real) < real_of_int ell"
      using h_int_pos by simp
    have h_diff: "(1 - real_of_int ell) < (1 + real_of_int ell)"
      using hr_pos by linarith
    have h_mul: "(g ^ 2) * (1 - real_of_int ell) < (g ^ 2) * (1 + real_of_int ell)"
      by (rule mult_strict_left_mono[OF h_diff hg2])
    have h_neg: "- ((g ^ 2) * (1 + real_of_int ell)) < - ((g ^ 2) * (1 - real_of_int ell))"
      using h_mul by linarith
    have h_lhs: "grin_vec_dbeta_sq g ell 1 = - ((g ^ 2) * (1 + real_of_int ell))"
      unfolding grin_vec_dbeta_sq_def by (simp add: algebra_simps)
    have h_rhs: "grin_vec_dbeta_sq g ell (- 1) = - ((g ^ 2) * (1 - real_of_int ell))"
      unfolding grin_vec_dbeta_sq_def by (simp add: algebra_simps)
    show "grin_vec_dbeta_sq g ell 1 < grin_vec_dbeta_sq g ell (- 1)"
      unfolding h_lhs h_rhs by (rule h_neg)
  qed
qed

(* --- 3. Gefuehrter Kern-Cutoff |ell| <= 5 vs. |ell| >= 6 auf Silica-1550 --- *)

lemma silica_1550_core_aperture_cutoff:
  fixes ell :: int
  defines "w0 \\<equiv> gf_w_0_m reg_grin_silica_1550"
    and "rc \\<equiv> gf_r_core_m reg_grin_silica_1550"
  shows "abs ell \\<le> 5 \\<Longrightarrow> grin_caustic_r_sq w0 0 ell < rc ^ 2"
    and "6 \\<le> abs ell \\<Longrightarrow> rc ^ 2 < grin_caustic_r_sq w0 0 ell"
proof -
  have hw0_sq_nn: "(0 :: real) \\<le> w0 ^ 2"
    by simp

  show "abs ell \\<le> 5 \\<Longrightarrow> grin_caustic_r_sq w0 0 ell < rc ^ 2"
  proof -
    assume h5: "abs ell \\<le> 5"
    have h_int5: "real_of_int (abs ell) \\<le> real_of_int 5"
      unfolding of_int_le_iff by (rule h5)
    have hr5: "real_of_int (abs ell) \\<le> 5"
      using h_int5 by simp
    have h_arg_le6: "2 * real (0 :: nat) + real_of_int (abs ell) + 1 \\<le> 6"
      using hr5 by linarith
    have h_mul_le:
      "(w0 ^ 2) * (2 * real (0 :: nat) + real_of_int (abs ell) + 1) \\<le> (w0 ^ 2) * 6"
      by (rule mult_left_mono[OF h_arg_le6 hw0_sq_nn])
    have h_6_lt_rc: "(w0 ^ 2) * 6 < rc ^ 2"
      unfolding w0_def rc_def reg_grin_silica_1550_def
      by (simp add: power2_eq_square)
    show "grin_caustic_r_sq w0 0 ell < rc ^ 2"
      unfolding grin_caustic_r_sq_def
      by (rule le_less_trans[OF h_mul_le h_6_lt_rc])
  qed

  show "6 \\<le> abs ell \\<Longrightarrow> rc ^ 2 < grin_caustic_r_sq w0 0 ell"
  proof -
    assume h6: "6 \\<le> abs ell"
    have h_int6: "real_of_int 6 \\<le> real_of_int (abs ell)"
      unfolding of_int_le_iff by (rule h6)
    have hr6: "(6 :: real) \\<le> real_of_int (abs ell)"
      using h_int6 by simp
    have h_arg_ge7: "(7 :: real) \\<le> 2 * real (0 :: nat) + real_of_int (abs ell) + 1"
      using hr6 by linarith
    have h_rc_lt_7: "rc ^ 2 < (w0 ^ 2) * 7"
      unfolding w0_def rc_def reg_grin_silica_1550_def
      by (simp add: power2_eq_square)
    have h_mul_ge:
      "(w0 ^ 2) * 7 \\<le> (w0 ^ 2) * (2 * real (0 :: nat) + real_of_int (abs ell) + 1)"
      by (rule mult_left_mono[OF h_arg_ge7 hw0_sq_nn])
    show "rc ^ 2 < grin_caustic_r_sq w0 0 ell"
      unfolding grin_caustic_r_sq_def
      by (rule less_le_trans[OF h_rc_lt_7 h_mul_ge])
  qed
qed

end
"""
    assert all(ord(c) < 128 for c in thy), "7-Bit-ASCII-Verletzung im generierten .thy!"
    assert "linarith+" not in thy
    os.makedirs(os.path.dirname(os.path.abspath(pfad)), exist_ok=True)
    with open(pfad, "w", encoding="ascii", newline="\n") as fh:
        fh.write(thy)
    return os.path.abspath(pfad)


def fuehre_grin_faser_slot_gate_aus(cfg: dict | None = None) -> dict:
    cfg_use = dict(DEFAULT_GRIN_CFG if cfg is None else cfg)
    wp = berechne_grin_wellenleiter_parameter(cfg_use)
    w0 = float(cfg_use["w_0_m"])
    rc = float(cfg_use["r_core_m"])
    z_test = wp["l_sorter_m"]  # 7.45 cm: passiver OAM-Vorzeichensorter fuer |ell|=1

    r_grid = np.linspace(0.0, 8.5 * w0, N_RADIAL_FINE)
    w_simp = _simpson_weights(r_grid)
    phi_grid = (2.0 * math.pi * np.arange(N_WINKEL, dtype=float)) / N_WINKEL

    # 1. 2D-Orthonormalitaet, Zentrumsknoten, 2D-Helmholtz-Eigenwerte &
    #    endlicher Querschnitts-Spin/Bahn-Split nach Saito (2023), Abschn. 2.5, 4 & 5
    mode_list = [(nr, el) for nr in (0, 1) for el in range(-OAM_MAX_GUIDED, OAM_MAX_GUIDED + 1)]
    dphi = (2.0 * math.pi) / N_WINKEL
    psi_cache = {}
    max_helmholtz_rel_err = 0.0
    max_virial_rel_err = 0.0
    max_saito_lz_err = 0.0
    max_saito_sz_err = 0.0

    for nr, el in mode_list:
        u_r, du_dr, m_u_over_r = lg_radial_mode_und_ableitung(nr, el, r_grid, w0)
        psi_2d = u_r[:, None] * np.exp(1j * el * phi_grid[None, :])
        psi_cache[(nr, el)] = psi_2d

        # Zentrumsknoten: nur ell == 0 besitzt endliche Achsenamplitude bei r = 0
        if el == 0:
            assert abs(u_r[0]) > 0.0
        else:
            assert abs(u_r[0]) == 0.0

        # Exakter 2D-Oszillator-Eigenwert: <T_perp> + k^2*g^2*<r^2> == 2*k*g*(2*nr + |el| + 1)
        t_kin = float(2.0 * math.pi * np.sum(r_grid * (du_dr ** 2 + m_u_over_r ** 2) * w_simp))
        v_pot = float(
            (wp["k_axis_m1"] ** 2) * (wp["g_grad_m1"] ** 2)
            * 2.0 * math.pi * np.sum((r_grid ** 3) * (u_r ** 2) * w_simp)
        )
        eig_exact = 2.0 * wp["k_axis_m1"] * wp["g_grad_m1"] * (2 * nr + abs(el) + 1)
        max_helmholtz_rel_err = max(max_helmholtz_rel_err, abs((t_kin + v_pot) - eig_exact) / eig_exact)
        max_virial_rel_err = max(max_virial_rel_err, abs(t_kin - v_pot) / eig_exact)

        # Saito (2023), Abschn. 4 & 5: Eichinvarianter L_z- & S_z-Split durch endliches Modenprofil
        lz_int = float(2.0 * math.pi * np.sum(r_grid * (float(el) * (u_r ** 2)) * w_simp))
        sz_plus_int = float(2.0 * math.pi * np.sum((r_grid ** 2) * (-u_r * du_dr) * w_simp))
        max_saito_lz_err = max(max_saito_lz_err, abs(lz_int - float(el)))
        max_saito_sz_err = max(max_saito_sz_err, abs(sz_plus_int - 1.0))

    gram_max_err = 0.0
    for idx_a, ma in enumerate(mode_list):
        for idx_b, mb in enumerate(mode_list):
            ang_ov = np.sum(np.conj(psi_cache[ma]) * psi_cache[mb], axis=1) * dphi
            ov = complex(np.sum(r_grid * ang_ov * w_simp))
            target = 1.0 if idx_a == idx_b else 0.0
            gram_max_err = max(gram_max_err, abs(ov - target))

    assert gram_max_err < 1e-9
    assert max_helmholtz_rel_err < 1e-9 and max_virial_rel_err < 1e-9
    assert max_saito_lz_err < 1e-9 and max_saito_sz_err < 1e-9

    # 2. Blinde 33-Zustands-Tomographie (Kalibrierung nur auf ell in {0..5})
    bank = baue_grin_kalibrierbank(cfg_use, wp, r_grid, w_simp, phi_grid, z_m=z_test)
    obs_map = {}
    decode_table = []
    exact_matches = 0
    total_states = 0
    dielectric_odd_corrs = {}

    for ell in range(-OAM_MAX_GUIDED, OAM_MAX_GUIDED + 1):
        for sam in (-1, 0, +1):
            total_states += 1
            obs = simuliere_grin_ausgangs_observablen(
                ell, float(sam), cfg_use, wp, r_grid, w_simp, phi_grid, z_m=z_test
            )
            obs_map[(ell, sam)] = obs
            dec = dekodiere_grin_zustand_blind(obs, bank, w0)
            ok = (dec["ell_hat"] == ell) and (dec["sam_hat"] == sam)
            if ok:
                exact_matches += 1
            decode_table.append({
                "true_ell": ell,
                "true_sam": sam,
                "decoded_ell": dec["ell_hat"],
                "decoded_sam": dec["sam_hat"],
                "sam_cont_s3": dec["sam_continuous_s3"],
                "r2_over_w02": round(obs["r2_mean_m2"] / (w0 ** 2), 5),
                "theta_pol_out_deg": round(obs["theta_pol_out_deg"], 4),
                "parity_channel": dec["parity_channel"],
                "parity_corr": dec["parity_corr"],
                "exact_match": ok,
            })
            assert ok, f"GRIN-Tomographiefehler bei |ell={ell}, sam={sam}>: {dec}"

    assert exact_matches == total_states == 33

    for m in range(1, OAM_MAX_GUIDED + 1):
        c_odd = _normierter_korrelator(obs_map[(-m, 0)]["interf_odd"], bank["interf_odd_ref"][m])
        s_p = obs_map[(+m, 0)]["interf_1d_ring_sum"]
        s_m = obs_map[(-m, 0)]["interf_1d_ring_sum"]
        ring_scale = max(1e-30, float(N_WINKEL * np.max(np.abs(obs_map[(+m, 0)]["interf_even"][4, :]))))
        d_1d_rel = abs(s_p - s_m) / ring_scale
        # Dielektrischer Zweig (hat_spp = False in Baustein 3.2):
        # 1D-Ringsumme ist gerade in ell, 2D-Kanal I_odd ist fuer ALLE m antipodal (-1)!
        assert c_odd < -0.999999 and d_1d_rel < 1e-12
        dielectric_odd_corrs[f"m{m}_2D_I_odd_corr"] = round(c_odd, 6)

    # 3. Kontinuierliche Poincare-s3- & Higher-Order-Bloch-Pruefung (Saito Abschn. 6 & 7)
    poincare_bloch_checks = []
    for ell_e, s3_e, th_b in ((-2, +0.5, math.pi / 3.0), (+2, -0.5, math.pi / 4.0), (+1, 0.0, math.pi / 2.0)):
        pb = berechne_poincare_und_bloch_zustand(
            ell_e, s3_e, theta_pol_deg=45.0, z_m=z_test,
            n_photons=cfg_use["n_photons"], oam_bloch_theta_rad=th_b, oam_bloch_phi_rad=0.4, wp=wp
        )
        assert abs(pb["stokes_norm_sq"] - 1.0) < 1e-12
        assert abs(pb["L_norm_sq"] - pb["L_expected_norm_sq"]) < 1e-12
        obs_e = simuliere_grin_ausgangs_observablen(
            ell_e, s3_e, cfg_use, wp, r_grid, w_simp, phi_grid, z_m=z_test
        )
        dec_e = dekodiere_grin_zustand_blind(obs_e, bank, w0)
        assert dec_e["ell_hat"] == ell_e and abs(dec_e["sam_continuous_s3"] - s3_e) < 1e-5
        poincare_bloch_checks.append({
            "ell": ell_e,
            "true_s3": s3_e,
            "reconstructed_s3": dec_e["sam_continuous_s3"],
            "theta_pol_out_deg": round(pb["theta_pol_out_deg"], 4),
            "S_norm_sq": round(pb["stokes_norm_sq"], 8),
            "L_norm_sq": round(pb["L_norm_sq"], 8),
        })

    # Passiver OAM-Vorzeichensorter bei L_sorter (45 deg -> +90 deg fuer ell=+1, 0 deg fuer ell=-1)
    assert abs(obs_map[(+1, 0)]["theta_pol_out_deg"] - 90.0) < 1e-9
    assert abs(obs_map[(-1, 0)]["theta_pol_out_deg"] - 0.0) < 1e-9
    pb_dual = berechne_poincare_und_bloch_zustand(+1, 0.0, theta_pol_deg=45.0, z_m=wp["l_dualpol_m"], wp=wp)
    assert abs(pb_dual["theta_pol_out_deg"] - 135.0) < 1e-9

    # 4. Wurzel-Radialgesetz (LG vs. Bessel) & Kaustik-Kern-Cutoff (|ell| <= 5 vs. >= 6)
    aperture_profile = []
    for m_ap in range(0, 9):
        pr = propagations_konstanten_grin(0, m_ap, 0.0, cfg_use, wp)
        r_bessel_matched = 0.0 if m_ap == 0 else (w0 / math.sqrt(2.0)) * m_ap
        u_ap, _, _ = lg_radial_mode_und_ableitung(0, m_ap, r_grid, w0)
        core_mask = r_grid <= rc
        eta_core = float(2.0 * math.pi * np.sum(r_grid[core_mask] * (u_ap[core_mask] ** 2) * w_simp[core_mask]))
        aperture_profile.append({
            "abs_ell": m_ap,
            "r_peak_lg_um": round(pr["r_peak_m"] * 1e6, 4),
            "r_peak_bessel_matched_um": round(r_bessel_matched * 1e6, 4),
            "r_caustic_um": round(pr["r_caustic_m"] * 1e6, 4),
            "guided_in_core": pr["guided_in_core"],
            "core_power_fraction": round(eta_core, 6),
        })
    assert aperture_profile[5]["guided_in_core"] and (not aperture_profile[6]["guided_in_core"])
    assert aperture_profile[2]["r_peak_lg_um"] < aperture_profile[2]["r_peak_bessel_matched_um"]

    # 5. Vektorielle 4x4-SOI-Matrix & Higher-Order-Poincare-/Bell-Dichtematrizen (Saito Abschn. 7)
    soi_4x4 = pruefe_vektorielle_4x4_soi_matrix_numerisch(cfg_use, wp, r_grid, w_simp, phi_grid)
    bell_report = evaluiere_grin_bell_propagation(cfg_use, wp, z_m=wp["l_dualpol_m"])

    return {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "status": "GRIN_FASER_SAITO2023_STANDALONE_GATE_OK",
        "all_passed": True,
        "config": cfg_use,
        "waveguide_params": {k: round(v, 8) if isinstance(v, float) else v for k, v in wp.items()},
        "helmholtz_and_saito_qft_split": {
            "modes_checked_22": len(mode_list),
            "max_gram_orthonorm_err": gram_max_err,
            "max_helmholtz_eig_rel_err": max_helmholtz_rel_err,
            "max_virial_rel_err": max_virial_rel_err,
            "max_saito_finite_profile_Lz_err": max_saito_lz_err,
            "max_saito_finite_profile_Sz_err": max_saito_sz_err,
        },
        "tomography_33_states": {
            "calibrated_only_on_nonnegative_ell": [0, 1, 2, 3, 4, 5],
            "blind_negative_oam_states_tested": 15,
            "total_states_tested": total_states,
            "exact_matches": exact_matches,
            "dielectric_32pt_odd_correlators": dielectric_odd_corrs,
            "states": decode_table,
        },
        "poincare_and_higher_order_bloch_checks": poincare_bloch_checks,
        "aperture_sqrt_vs_bessel_profile": aperture_profile,
        "vector_soi_4x4_perturbation": soi_4x4,
        "bell_density_matrices_propagated": bell_report,
        "_plot_bundle": {
            "r_grid": r_grid,
            "obs_map": obs_map,
            "wp": wp,
        },
    }


def erstelle_grin_faser_dashboard(report: dict, out_png: str):
    cfg = report["config"]
    wp = report["_plot_bundle"]["wp"]
    r_grid = report["_plot_bundle"]["r_grid"]
    ap = report["aperture_sqrt_vs_bessel_profile"]
    bell = report["bell_density_matrices_propagated"]

    w0 = float(cfg["w_0_m"])
    rc_um = float(cfg["r_core_m"]) * 1e6

    fig, axes = plt.subplots(2, 2, figsize=(14.4, 9.4), dpi=150)
    fig.patch.set_facecolor("#0B132B")
    fig.suptitle(
        "Standalone GRIN-Faser-Slot (Saito 2023): Laguerre-Gauß-Qudits (ℓ = -5..+5), √|ℓ|-Apertur & Spin-Bahn-SOI",
        color="#00F5D4", fontsize=11.5, fontweight="bold", y=0.978,
    )
    for ax in axes.flat:
        ax.set_facecolor("#050A14")
        ax.tick_params(colors="#E0E1DD", labelsize=8.5)
        ax.grid(True, ls=":", alpha=0.65, color="#1C2541")
        for sp_e in ax.spines.values():
            sp_e.set_color("#2B3A67")

    # Panel A: Radiale LG_{0,|ell|}-Moden im parabolischen Kern (0 .. 22 um)
    mask_plot = (r_grid * 1e6) <= 22.0
    r_um = r_grid[mask_plot] * 1e6
    palette = ("#00F5D4", "#4CC9F0", "#FFD166", "#F72585", "#E0AAFF", "#70E000")
    for m in range(0, OAM_MAX_GUIDED + 1):
        u_m, _, _ = lg_radial_mode_und_ableitung(0, m, r_grid[mask_plot], w0)
        i_norm = (u_m ** 2) / max(1e-30, float(np.max(u_m ** 2)))
        axes[0, 0].plot(r_um, i_norm, color=palette[m], lw=1.75, label=f"LG_(0,{m}): <r²>/w₀²={0.5*(m+1):.1f}")
    axes[0, 0].axvline(rc_um, color="#FF595E", lw=1.4, ls="--", label=f"Kernrand R_core = {rc_um:.1f} µm")
    axes[0, 0].set_title("A. Geführte Laguerre-Gauß-Moden |ψ_(0,ℓ)(r)|² (|ℓ| ≤ 5 im Kern)", color="#90E0EF", fontsize=10.2)
    axes[0, 0].set_xlabel("Radialkoordinate r [µm]", color="#E0E1DD")
    axes[0, 0].set_ylabel("Spitzennormierte Intensität", color="#E0E1DD")
    axes[0, 0].legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.3, ncol=2)

    # Panel B: Wurzel-Radialgesetz (GRIN LG) vs. lineares Bessel-Gesetz
    ms = [row["abs_ell"] for row in ap]
    axes[0, 1].plot(ms, [row["r_peak_lg_um"] for row in ap], "o-", color="#00F5D4", lw=1.9, label="GRIN LG Peak r_peak = w₀·√(|ℓ|/2)")
    axes[0, 1].plot(ms, [row["r_caustic_um"] for row in ap], "s-", color="#FFD166", lw=1.8, label="GRIN Kaustik r_turn = w₀·√(|ℓ|+1)")
    axes[0, 1].plot(ms, [row["r_peak_bessel_matched_um"] for row in ap], "^--", color="#F72585", lw=1.6, label="Lineares Bessel-Gesetz (skaliert)")
    axes[0, 1].axhline(rc_um, color="#FF595E", lw=1.3, ls=":", label=f"R_core = {rc_um:.1f} µm (Cutoff ab |ℓ|=6)")
    axes[0, 1].set_title("B. Sublineares √|ℓ|-Radialgesetz (GRIN) vs. lineares Bessel-Wachstum", color="#90E0EF", fontsize=10.2)
    axes[0, 1].set_xlabel("OAM-Betrag |ℓ|", color="#E0E1DD")
    axes[0, 1].set_ylabel("Radius [µm]", color="#E0E1DD")
    axes[0, 1].legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.4)

    # Panel C: Rytov-Berry-Polarisationsrotation entlang der Faser z in [0 .. L_dualpol]
    z_cm = np.linspace(0.0, wp["l_dualpol_m"] * 100.0, 160)
    for ell_c, col_c, ls_c in ((+2, "#70E000", "-"), (+1, "#00F5D4", "-"), (0, "#FFD166", ":"), (-1, "#F72585", "--"), (-2, "#E0AAFF", "--")):
        th_deg = 45.0 + np.degrees(wp["kappa_soi_rad_m"] * ell_c * (z_cm / 100.0))
        axes[1, 0].plot(z_cm, th_deg, ls_c, color=col_c, lw=1.8, label=f"ℓ = {ell_c:+d} (σ = 0 linear)")
    axes[1, 0].axvline(wp["l_sorter_m"] * 100.0, color="#90E0EF", lw=1.1, ls=":", label=f"L_sorter = {wp['l_sorter_m']*100:.2f} cm")
    axes[1, 0].set_title("C. Vektorielle ∇ln(n²)-SOI: Rytov-Berry-Polarisationsrotation θ_pol(z)", color="#90E0EF", fontsize=10.2)
    axes[1, 0].set_xlabel("Faserlänge z [cm]", color="#E0E1DD")
    axes[1, 0].set_ylabel("Polarisationswinkel θ_pol [Grad]", color="#E0E1DD")
    axes[1, 0].legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.3, ncol=2)

    # Panel D: Higher-Order-Poincare / 4 Spin-Bahn-Bell-Zustaende nach Faserpropagation
    b_keys = ["Psi_plus_Beth", "Psi_minus_Beth", "Beth_klassisches_Gemisch", "Phi_plus_Hel", "Phi_minus_Hel"]
    b_lbls = ["|Ψ+⟩ Beth", "|Ψ-⟩ Beth", "ρ_mix Beth", "|Φ+⟩ Hel", "|Φ-⟩ Hel"]
    xb = np.arange(len(b_keys))
    std_jz = [bell[k]["std_Jz_hbar"] for k in b_keys]
    w_so = [bell[k]["bell_witness_W_SO"] for k in b_keys]
    axes[1, 1].bar(xb - 0.17, std_jz, width=0.33, color="#FFD166", label="Drehimpuls-Fluktuation ΔJ_z [ℏ] (⟨J_z⟩=0)")
    ax_d2 = axes[1, 1].twinx()
    ax_d2.bar(xb + 0.17, w_so, width=0.33, color="#70E000", alpha=0.88, label="Bell-Zeuge ⟨W_SO(L)⟩ = ⟨σ_x⊗σ_x⟩")
    ax_d2.set_ylim(-1.35, 1.35)
    ax_d2.tick_params(axis="y", colors="#70E000", labelsize=8.5)
    ax_d2.set_ylabel("Phasenstabiler Zeuge ⟨W_SO(L)⟩", color="#70E000")
    axes[1, 1].set_xticks(xb)
    axes[1, 1].set_xticklabels(b_lbls)
    axes[1, 1].set_title("D. Higher-Order-Poincaré / Bell-Dichtematrizen bei z = L_dualpol (33/33 Tomographie OK)", color="#90E0EF", fontsize=10.0)
    axes[1, 1].set_ylabel("Standardabweichung ΔJ_z [ℏ]", color="#FFD166")
    l1, lb1 = axes[1, 1].get_legend_handles_labels()
    l2, lb2 = ax_d2.get_legend_handles_labels()
    axes[1, 1].legend(l1 + l2, lb1 + lb2, loc="upper left", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.3)

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.955])
    os.makedirs(os.path.dirname(os.path.abspath(out_png)), exist_ok=True)
    fig.savefig(out_png, dpi=150)
    plt.close(fig)




# =============================================================================
# ZUSATZ-TESTMODUL (OPTIONAL, NICHT NOETIG FUER `pi5_4rail_lockin_bridge.py`):
# DIREKT-ROEHRCKEN 650 nm (`LDM-10-650-M.1`) + 5-mm-PCX-SAMMELLINSE (`#8032`)
# + 3x `BPW 34 S` + OFFENE `PLUTO+`-AKUSTO-OPTIK-BRUECKE (70 MHz .. 6 GHz)
# =============================================================================
DEFAULT_DIRECT_TUBE_650_CFG = {
    "laser_model": "LDM-10-650-M.1",
    "lambda_0_m": 650.0e-9,
    "p_laser_mW": 10.0,
    "tube_transmission": 0.92,
    "input_collimated_diam_mm": 3.0,
    "target_cone_diam_mm": 16.4,
    "quadrant_offset_mm": 4.0,
    "pcx_lens_diam_mm": 5.0,          # Edmund Optics #8032 (5.0 mm D x 5.0 mm FL, Rand geschwaerzt)
    "pcx_lens_fl_mm": 5.0,
    "pcx_focused_spot_um": 100.0,
    "s4_bare_active_area_mm2": 0.24,  # 0.6 mm x 0.4 mm ohne Linse
    "bpw34s_area_mm2": 7.5,           # ams OSRAM BPW 34 S SMD transparent
    "bpw34s_responsivity_AW": 0.43,   # bei 650 nm
    "bpw34s_shunt_ohm": 10.0,
    "preamp_gains_4ch": [250.0, 250.0, 250.0, 994.4],
    "ads131m04_fs_V": 1.2,            # +/-1.2 V Vollaussteuerung bei PGA = 1
    "quartz_v_sound_ms": 5720.0,      # Longitudinal-/SAW-Schallgeschwindigkeit Quarz [m/s]
    "pluto_rf_test_mhz": [80.0, 110.0, 200.0],
    "pluto_forbidden_40mhz": 40.0,    # < 70 MHz Untergrenze des Pluto+ SDR!
}


def fuehre_direktroehrchen_650nm_pcx5mm_gate_aus(cfg: dict | None = None) -> dict:
    """
    Reiner Optik- & Akusto-Optik-Prueftest fuer den luefterlosen Tischaufbau
    (unabhaengig vom Pi-5-Laufzeitskript, schuetzt gleichzeitig den Isabelle-.thy-Slot):
      1. Strahlaufweitung im geschlossenen Direkt-Roehrchen auf Ø16,4 mm (alle 4 Quadranten Q1..Q4).
      2. Sammlungsgewinn der geschwaerzten 5-mm-PCX-Linse (#8032) ueber Quadrant Q4 (> 80x vs. ohne Linse).
      3. Aussteuerung der 3x BPW 34 S (G=250) + Co/Ir-S4 (G=994,4) innerhalb des +/-1,2-V-ADS131M04-Fensters.
      4. Akusto-optische Bragg-Beugung fuer den offenen Pluto+-Port (70 MHz .. 6 GHz, z.B. 80/110/200 MHz).
    """
    c = dict(DEFAULT_DIRECT_TUBE_650_CFG if cfg is None else cfg)
    d_in = float(c["input_collimated_diam_mm"])
    d_cone = float(c["target_cone_diam_mm"])
    f_pcx = float(c["pcx_lens_fl_mm"])
    d_pcx = float(c["pcx_lens_diam_mm"])
    q_off = float(c["quadrant_offset_mm"])

    tube_length_mm = f_pcx + f_pcx * (d_cone / max(0.1, d_in))
    r_cone = 0.5 * d_cone
    r_quad_center = math.hypot(q_off, q_off)
    r_pcx_outer = r_quad_center + 0.5 * d_pcx
    assert d_pcx <= 8.0 and r_quad_center < r_cone and r_pcx_outer <= (r_cone + 0.5)

    a_cone_mm2 = math.pi * (r_cone ** 2)
    a_pcx_mm2 = math.pi * ((0.5 * d_pcx) ** 2)
    a_bare_mm2 = float(c["s4_bare_active_area_mm2"])
    collection_gain_pcx = a_pcx_mm2 / max(1e-6, a_bare_mm2)
    assert collection_gain_pcx > 80.0

    p_tube_mW = float(c["p_laser_mW"]) * float(c["tube_transmission"])
    p_bpw_pol_mW = p_tube_mW * (float(c["bpw34s_area_mm2"]) / a_cone_mm2) * 0.5
    p_s4_pcx_mW = p_tube_mW * (a_pcx_mm2 / a_cone_mm2)

    g1, g2, g3, g4 = [float(g) for g in c["preamp_gains_4ch"]]
    v_bpw_shunt_mV = p_bpw_pol_mW * float(c["bpw34s_responsivity_AW"]) * float(c["bpw34s_shunt_ohm"])
    v_bpw_adc_V = (v_bpw_shunt_mV * 1e-3) * max(g1, g2, g3)
    assert 0.05 < v_bpw_adc_V < (0.85 * float(c["ads131m04_fs_V"])), "BPW 34 S Pegel verletzt ADS131M04-Fenster!"

    d_th_q = 6.5 / (2650.0 * 740.0)
    spot_m = float(c["pcx_focused_spot_um"]) * 1e-6
    mosfet_rates = {}
    for f_hz in (400.0, 1000.0, 2000.0, 4000.0):
        delta_th = math.sqrt(d_th_q / (math.pi * f_hz))
        asymp = (8.0 / (math.pi * math.sqrt(2.0))) * (delta_th / spot_m)
        ac_fac = 1.0 / math.sqrt(1.0 + (1.0 / asymp) ** 2)
        mosfet_rates[f"{int(f_hz)}Hz"] = {
            "delta_th_um": round(delta_th * 1e6, 2),
            "ac_thermal_factor_pct": round(ac_fac * 100.0, 2),
            "newman_87cycles_ms": round(87.0 * (1000.0 / f_hz), 2),
        }
    assert mosfet_rates["1000Hz"]["ac_thermal_factor_pct"] > 45.0

    lam_m = float(c["lambda_0_m"])
    v_s = float(c["quartz_v_sound_ms"])
    pluto_ao_table = []
    for f_mhz in c["pluto_rf_test_mhz"]:
        f_rf = float(f_mhz) * 1e6
        in_pluto_band = (70.0 <= float(f_mhz) <= 6000.0)
        assert in_pluto_band
        Lambda_ac_um = (v_s / f_rf) * 1e6
        theta_bragg_mrad = (lam_m / (2.0 * (v_s / f_rf))) * 1e3
        pluto_ao_table.append({
            "rf_freq_mhz": float(f_mhz),
            "pluto_band_ok": in_pluto_band,
            "acoustic_wavelength_um": round(Lambda_ac_um, 3),
            "bragg_angle_650nm_mrad": round(theta_bragg_mrad, 4),
        })
    assert not (70.0 <= float(c["pluto_forbidden_40mhz"]) <= 6000.0)

    return {
        "status": "DIRECT_TUBE_650NM_PCX5MM_PLUTO_AO_TEST_OK",
        "required_by_pi5_bridge": False,
        "tube_geometry": {
            "recommended_tube_length_mm": round(tube_length_mm, 2),
            "cone_diam_mm": d_cone,
            "pcx_lens_area_mm2": round(a_pcx_mm2, 3),
            "s4_pcx_collection_gain_x": round(collection_gain_pcx, 2),
        },
        "power_and_ads131m04_headroom": {
            "p_bpw34s_after_pol_uW": round(p_bpw_pol_mW * 1e3, 2),
            "p_s4_focused_by_pcx5mm_uW": round(p_s4_pcx_mW * 1e3, 2),
            "bpw34s_peak_at_ads131m04_V": round(v_bpw_adc_V, 4),
            "ads131m04_limit_V": float(c["ads131m04_fs_V"]),
            "s4_gain_G4": g4,
        },
        "mosfet_clock_thermal_response": mosfet_rates,
        "pluto_plus_ao_bragg_check": pluto_ao_table,
    }


def main():
    parser = argparse.ArgumentParser(
        description="Optik-Test & Isabelle-.thy-Generator (Saito-2023-GRIN fuer GitHub + 650nm-Direktroehrchen/5mm-PCX/Pluto+ Test; nicht noetig fuer pi5_4rail_lockin_bridge.py)"
    )
    parser.add_argument(
        "--optic-mode",
        choices=("both", "grin_thy", "direct_650_pcx5mm"),
        default="both",
        help="grin_thy = nur Isabelle/Saito-1550nm-Slot; direct_650_pcx5mm = nur 650nm-Direktroehrchen+5mm-Linse+Pluto+; both = beides (Standard)",
    )
    parser.add_argument("--gate-only", action="store_true", help="Nur Zertifikats-Gate ohne PNG-Dashboard")
    parser.add_argument("--out", default="GRIN_Faser_Saito2023_Tomographie.png", help="Ausgabepfad des 4-Panel-PNGs")
    parser.add_argument("--json-out", default="grin_faser_saito2023_handover.json", help="JSON-Zertifikatspfad")
    parser.add_argument("--write-thy", default="", help="Optionaler Zielpfad fuer Werte_Uebergabe_Grin_Faser.thy (GitHub Isabelle-Slot)")
    args = parser.parse_args()

    clean_rep = {}
    if args.optic_mode in ("both", "grin_thy"):
        rep = fuehre_grin_faser_slot_gate_aus(DEFAULT_GRIN_CFG)
        if not args.gate_only and args.out:
            erstelle_grin_faser_dashboard(rep, args.out)
        if args.write_thy:
            thy_pfad = schreibe_werte_uebergabe_grin_thy(rep["config"], args.write_thy)
            rep["generated_thy_path"] = thy_pfad
        clean_rep.update({k: v for k, v in rep.items() if not k.startswith("_")})

        t33 = clean_rep["tomography_33_states"]
        hs = clean_rep["helmholtz_and_saito_qft_split"]
        wp = clean_rep["waveguide_params"]
        print(
            f"[{clean_rep['status']}] Guided |ell|<={wp['ell_max_guided']} | "
            f"Saito-Split dLz={hs['max_saito_finite_profile_Lz_err']:.1e}, dSz={hs['max_saito_finite_profile_Sz_err']:.1e} | "
            f"Blind-Tomographie={t33['exact_matches']}/{t33['total_states_tested']} | "
            f"L_sorter={wp['l_sorter_m']*100:.2f}cm | Bell=4/4 phasenstabil"
        )
        if not args.gate_only and args.out:
            print(f"[Dashboard gespeichert] {args.out}")
        if args.write_thy:
            print(f"[Input-Slot .thy geschrieben] {clean_rep['generated_thy_path']}")

    if args.optic_mode in ("both", "direct_650_pcx5mm"):
        direct_rep = fuehre_direktroehrchen_650nm_pcx5mm_gate_aus(DEFAULT_DIRECT_TUBE_650_CFG)
        if args.optic_mode == "direct_650_pcx5mm":
            clean_rep = direct_rep
        else:
            clean_rep["direct_tube_650nm_pcx5mm_pluto_test"] = direct_rep
        tg = direct_rep["tube_geometry"]
        ph = direct_rep["power_and_ads131m04_headroom"]
        mr = direct_rep["mosfet_clock_thermal_response"]["1000Hz"]
        print(
            f"[{direct_rep['status']}] Roehrchen={tg['recommended_tube_length_mm']:.1f}mm -> Ø{tg['cone_diam_mm']:.1f}mm | "
            f"5mm-PCX-Gain={tg['s4_pcx_collection_gain_x']:.1f}x (P_S4={ph['p_s4_focused_by_pcx5mm_uW']:.0f}uW) | "
            f"BPW34S@ADS131M04={ph['bpw34s_peak_at_ads131m04_V']:.3f}V (<{ph['ads131m04_limit_V']:.1f}V) | "
            f"1kHz-Quarz={mr['ac_thermal_factor_pct']:.1f}% (87-Takt={mr['newman_87cycles_ms']:.1f}ms) | PlutoAO=80..200MHz OK"
        )

    if args.json_out:
        os.makedirs(os.path.dirname(os.path.abspath(args.json_out)) or ".", exist_ok=True)
        with open(args.json_out, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(clean_rep, fh, indent=2, ensure_ascii=False)


if __name__ == "__main__":
    main()
