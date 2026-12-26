#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
VEREINTES STANDALONE-MODUL: SPINMODUL-KERN + CO/IR-STREIFEN & 4-SCHIENEN-BUS
Datei: co_ir_strip_node_standalone.py

Vereint den gesamten fuer die Streifen- und Bus-Kette genutzten NEGF- und
Duennschicht-Physikkern aus Spinmodul.py (inkl. KOBALT_BILAYER_REFERENZ und
versionssicherer NumPy-1.x/2.x-Trapezintegration) direkt mit Schritt 1 & 2
aus co_ir_strip_node.py in einer einzigen, komplett eigenstaendigen Datei:

  - Teil I  (Spinmodul-Kern): Naturkonstanten, trapz_integral, hcp-Gitterprofil,
            Bilayer-PMA & d_SRT, Valet-Fert-Spindiffusion, 5d-Iridium-SML,
            WKB-Isolation, Fuchs-Sondheimer/Tinkham, Fermi/Bose-Statistik,
            hcp-E_2g-Phonon-Propagator, CPASS_NEGF_Solver, Landauer-G_0-Bruecke
            und 5G.2-Gitter-Shift-Adjungiertheitstest (ohne alte 30-cm-Scheiben-
            Altlasten aus Spintronic.py).
  - Teil II (Einzelstreifen & 4-Schienen-Lock-in-Bus): CoIrQuartzStripNode,
            Hysterese-/SOT-Creep-/Beam-Walk-ANE-Waechter, Gleichtakt-Diagnose,
            OES-Boltzmann-Thermometrie und FourRailLockinBus (S_1..S_4).

Benoetigt zur Laufzeit weder eine externe Spinmodul.py noch Planck.py und
laesst bestehende Dateien sowie deren SHA-256-Waechter unangetastet.
=============================================================================
"""

import argparse
import datetime
import hashlib
import json
import math
import os
import sys

sys.dont_write_bytecode = True

import numpy as np

import matplotlib
if os.environ.get("DISPLAY", "") == "" and sys.platform != "win32":
    matplotlib.use("Agg")
import matplotlib.pyplot as plt


# =============================================================================
# TEIL I: AKTIVER SPINMODUL-KERN (NEGF-SCBA, DUENNSCHICHT & LANDAUER-BRUECKE)
# =============================================================================
HBAR_SI = 1.054571817e-34                         # Reduziertes Plancksches Wirkungsquantum [Js]
H_PLANCK = 2.0 * math.pi * HBAR_SI                # Plancksches Wirkungsquantum h [Js]
E_CHARGE = 1.602176634e-19                        # Elementarladung [C]
M_ELEC = 9.1093837015e-31                         # Elektronenmasse [kg]
KB_BOLTZMANN = 1.380649e-23                       # Boltzmann-Konstante [J/K]
EPSILON_0 = 8.8541878128e-12                      # Elektrische Feldkonstante [F/m]
MU_0 = 4.0 * math.pi * 1e-7                       # Magnetische Feldkonstante [H/m]
C_LIGHT = 1.0 / math.sqrt(EPSILON_0 * MU_0)       # Vakuum-Lichtgeschwindigkeit [m/s]
Z_VAKUUM = math.sqrt(MU_0 / EPSILON_0)            # Vakuum-Wellenwiderstand Z_0 (~376.73 Ohm)
G_0_QUANTUM = (2.0 * (E_CHARGE ** 2)) / H_PLANCK  # Landauer-Quantenleitwert G_0 = 2*e^2/h [S]
ALPHA_QED = (E_CHARGE ** 2) / (2.0 * EPSILON_0 * H_PLANCK * C_LIGHT)  # Feinstrukturkonstante
KB_MEV_K = (KB_BOLTZMANN / E_CHARGE) * 1000.0     # k_B in [meV/K] (~0.086173 meV/K)
HCP_CA_IDEAL = math.sqrt(8.0 / 3.0)               # Ideale dichteste hcp-Kugelpackung (~1.632993)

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


def _self_module():
    return sys.modules[__name__]


def _self_sha256() -> str:
    pfad = os.path.abspath(__file__) if "__file__" in globals() else ""
    if not pfad or not os.path.isfile(pfad):
        return "in_memory"
    h = hashlib.sha256()
    with open(pfad, "rb") as fb:
        for chunk in iter(lambda: fb.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def trapz_integral(y_arr, dx):
    """Versionssichere Trapez-Integration fuer NumPy 1.x und NumPy 2.x."""
    if hasattr(np, "trapezoid"):
        return float(np.trapezoid(y_arr, dx=dx))
    return float(np.trapz(y_arr, dx=dx))


def berechne_hcp_gitter_profil(material_prop, c_over_a_override=None):
    """Bestimmt die kristallographischen Kenngroessen der 2-atomigen hcp-Basis (P6_3/mmc)."""
    mp = material_prop if isinstance(material_prop, dict) else {}
    d_atomic = float(mp.get("d_atomic", 2.034e-10))
    ist_hcp = bool(
        mp.get("ist_hcp", ("Ku" in mp) or (abs(d_atomic - 2.034e-10) < 1e-13))
    )
    if not ist_hcp:
        return {
            "ist_hcp": False,
            "c_over_a": HCP_CA_IDEAL,
            "eps_ca": 0.0,
            "geom_faktor_ideal": 1.0,
            "geom_faktor_real_ca": 1.0,
            "geom_faktor": 1.0,
        }

    ca_real = (
        float(c_over_a_override)
        if c_over_a_override is not None
        else float(mp.get("c_over_a", 1.623))
    )
    eps_ca = (ca_real - HCP_CA_IDEAL) / HCP_CA_IDEAL
    geom_ideal = 3.0 * math.sqrt(3.0) / 4.0
    geom_real = (2.0 * math.sqrt(3.0)) / (ca_real ** 2)
    use_real = (c_over_a_override is not None) or ("c_over_a" in mp)
    return {
        "ist_hcp": True,
        "c_over_a": ca_real,
        "eps_ca": float(eps_ca),
        "geom_faktor_ideal": float(geom_ideal),
        "geom_faktor_real_ca": float(geom_real),
        "geom_faktor": float(geom_real if use_real else geom_ideal),
    }


def berechne_native_negf_parameter(
    material_prop, b_field_tesla=0.0, temp_celsius=50.0, aspect_ratio=0.333,
    d_film_m=None, d_ci_m=None, cluster_coverage=0.0, diam_m=0.3
):
    """
    Berechnet Hopping t, Phononen-Referenzenergie hbar*omega_0 und die dynamische
    hcp-Anisotropie-/Zeeman-Modulation inkl. asymmetrischer Bilayer-PMA und d_SRT.
    """
    hcp_prof = berechne_hcp_gitter_profil(material_prop)
    d_atomic = float(material_prop.get("d_atomic", 2.034e-10))
    omega_ph = float(material_prop.get("omega_ph", 5.5e13))

    t_joule = (HBAR_SI ** 2) / (2.0 * M_ELEC * (d_atomic ** 2))
    t_mev = (t_joule / E_CHARGE) * 1000.0
    cutoff_mev = ((HBAR_SI * omega_ph) / E_CHARGE) * 1000.0

    ku_0 = float(material_prop.get("Ku", 0.0))
    ms_0 = float(material_prop.get("Ms", 0.0))
    t_curie_c = float(material_prop.get("t_curie", 1115.0))

    zeeman_split_mev = 0.0
    k_eff = 0.0
    m_z_proj = 1.0
    d_srt_nm = 0.0

    if ms_0 > 0.0 and temp_celsius < t_curie_c:
        t_curie_k = t_curie_c + 273.15
        t_akt_k = max(4.0, float(temp_celsius) + 273.15)
        t_ref_k = 293.15
        if t_akt_k <= t_ref_k:
            m_therm = 1.0
        else:
            m_therm = math.sqrt(max(0.0, (t_curie_k - t_akt_k) / max(1.0, t_curie_k - t_ref_k)))
        k_therm = m_therm ** 3

        ms_val = ms_0 * m_therm
        ku_val = ku_0 * k_therm

        nz_demag = 1.0 / (1.0 + 2.7 * max(0.0, float(aspect_ratio)))
        e_demag = 0.5 * MU_0 * nz_demag * (ms_val ** 2)

        ist_duennfilm = (d_film_m is not None and float(d_film_m) > 0.0) or (float(aspect_ratio) < 1e-3)
        if hcp_prof["ist_hcp"] and ist_duennfilm:
            d_eff_pma = (
                float(d_film_m)
                if (d_film_m is not None and float(d_film_m) > 0.0)
                else max(1.0e-9, float(aspect_ratio) * max(1e-4, float(diam_m)))
            )
            cov = float(np.clip(float(cluster_coverage), 0.0, 1.0))
            hat_ci = True if d_ci_m is None else (float(d_ci_m) > 0.0)

            ks_ci = float(material_prop.get("Ks_ci_j_m2", 0.65e-3)) if hat_ci else 0.0
            ks_surf0 = float(material_prop.get("Ks_surf0_j_m2", 0.25e-3))
            ks_ir_add = float(material_prop.get("Ks_ir_j_m2", 0.95e-3)) * cov
            ks_total = (ks_ci + ks_surf0 + ks_ir_add) * k_therm

            k_pma_vol = ks_total / d_eff_pma
            if e_demag > ku_val:
                d_srt_nm = (ks_total / (e_demag - ku_val)) * 1e9
        else:
            k_pma_vol = 0.0

        k_eff = (ku_val + k_pma_vol) - e_demag
        m_z_proj = 1.0 if k_eff > 0.0 else max(0.1, 1.0 + k_eff / max(1e3, e_demag))

        mu_bohr_mev_t = 0.0578838  # [meV/T]
        b_int = float(b_field_tesla) + 0.01 * MU_0 * ms_val * m_z_proj
        zeeman_split_mev = mu_bohr_mev_t * b_int

    return {
        "t_mev": float(t_mev),
        "cutoff_mev": float(cutoff_mev),
        "d_atomic": d_atomic,
        "zeeman_split_mev": float(zeeman_split_mev),
        "k_eff_j_m3": float(k_eff),
        "m_z_proj": float(m_z_proj),
        "d_srt_nm": float(d_srt_nm),
        "ist_hcp": hcp_prof["ist_hcp"],
        "c_over_a": hcp_prof["c_over_a"],
        "eps_ca": hcp_prof["eps_ca"],
    }


def berechne_spin_diffusions_skalierung(
    material_prop, d1_eff, sigma_aktuell=None, sigma_ref=None,
    d_film=None, cluster_coverage=0.0, d_cluster=5.0e-9, lambda_sd_ir=1.5e-9
):
    """Dynamische Spin-Diffusionslaenge lambda_sd(T) (Elliott-Yafet) & Valet-Fert-Faktor."""
    lambda_sd_0 = float(material_prop.get("lambda_sd", 20.0e-9))

    if sigma_aktuell is not None and sigma_ref is not None and sigma_ref > 0.0:
        ey_faktor = float(np.clip(sigma_aktuell / sigma_ref, 0.15, 3.0))
    else:
        ey_faktor = 1.0

    lambda_sd_eff = max(0.5e-9, lambda_sd_0 * ey_faktor)
    d_active = (
        max(0.0, float(d1_eff))
        if (d_film is None or float(d_film) <= 0.0)
        else float(d_film)
    )
    cov = float(np.clip(cluster_coverage, 0.0, 1.0))
    x_sub = d_active / (2.0 * lambda_sd_eff)
    x_ir = (cov * max(0.0, float(d_cluster))) / (2.0 * max(0.5e-9, float(lambda_sd_ir)))
    x_tot = x_sub + x_ir
    eta_spin = 1.0 if x_tot < 1e-4 else (math.tanh(x_tot) / x_tot)

    return float(eta_spin), float(lambda_sd_eff)


def berechne_iridium_spin_memory_loss(cluster_coverage=0.0, delta_sml=0.35):
    """Grenzflaechen-Spin-Memory-Loss zeta_sml(cov) = exp(-delta_sml * cov)."""
    cov = float(np.clip(cluster_coverage, 0.0, 1.0))
    if cov <= 0.0:
        return 1.0
    return float(math.exp(-max(0.0, float(delta_sml)) * cov))


def berechne_wkb_ci_isolation(d_ci_m, d_film_m=None, d1_sub=0.1, phi_b_ev=1.2, m_eff_rel=0.40):
    """Elektrische WKB-Substratisolation ueber die chirale Isolator-Barriere d_ci."""
    if d_film_m is None or float(d_film_m) <= 0.0:
        return 1.0, 0.0

    m_eff = max(0.05, float(m_eff_rel)) * M_ELEC
    phi_b_j = max(0.05, float(phi_b_ev)) * E_CHARGE
    kappa = math.sqrt(2.0 * m_eff * phi_b_j) / HBAR_SI

    d_ci_val = float(d_ci_m) if d_ci_m is not None else 0.0
    if d_ci_val <= 0.0:
        d_f = float(d_film_m)
        eta_shunt = d_f / max(1e-9, float(d1_sub) + d_f)
        return float(eta_shunt), 1.0

    exponent = 2.0 * kappa * d_ci_val
    p_wkb = 0.0 if exponent >= 700.0 else math.exp(-exponent)
    eta_iso = max(0.0, 1.0 - p_wkb)
    return float(eta_iso), float(p_wkb)


def berechne_fuchs_sondheimer_tinkham_schirmung(d_film_m, sigma_bulk, l_mfp_m=22.0e-9):
    """Duennschicht-Leitwert G_sq ueber Fuchs-Sondheimer-Grenzflaechenstreuung & Tinkham-G_0."""
    if d_film_m is None or float(d_film_m) <= 0.0:
        return {
            "G_sq": 0.0,
            "G_over_G0": 0.0,
            "T_tinkham": 1.0,
            "se_tinkham_db": 0.0,
        }

    d_f = float(d_film_m)
    sig0 = max(1.0, float(sigma_bulk))
    l_mfp = max(1.0e-10, float(l_mfp_m))
    kap_fs = d_f / ((3.0 / 8.0) * l_mfp + d_f)
    g_sq = (sig0 * d_f) * kap_fs
    g_over_g0 = g_sq / G_0_QUANTUM
    t_tinkham = 1.0 / ((1.0 + 2.0 * ALPHA_QED * g_over_g0) ** 2)
    se_db = -10.0 * math.log10(max(1e-30, t_tinkham))
    return {
        "G_sq": float(g_sq),
        "G_over_G0": float(g_over_g0),
        "T_tinkham": float(t_tinkham),
        "se_tinkham_db": float(se_db),
    }


def fermi_dirac(energy_mev, mu_mev, temp_kelvin):
    """Fermi-Dirac-Verteilung f_L(E)."""
    if temp_kelvin <= 1e-3:
        return np.where(energy_mev <= mu_mev, 1.0, 0.0)
    arg = np.clip((energy_mev - mu_mev) / (KB_MEV_K * temp_kelvin), -500.0, 500.0)
    return 1.0 / (np.exp(arg) + 1.0)


def bose_einstein(omega_mev, temp_kelvin):
    """Bose-Einstein-Verteilung n_R(omega)."""
    if temp_kelvin <= 1e-3:
        return np.zeros_like(omega_mev)
    arg = np.clip(omega_mev / (KB_MEV_K * temp_kelvin), 1e-5, 500.0)
    return 1.0 / np.expm1(arg)


def super_ohmische_spektraldichte(omega_mev, cutoff_mev, alpha_val):
    """Super-ohmsche Spektraldichte J_R(omega) des chiralen Isolators."""
    w_pos = np.maximum(0.0, omega_mev)
    return alpha_val * ((w_pos ** 3) / (cutoff_mev ** 2)) * np.exp(-w_pos / cutoff_mev)


def berechne_hcp_komplexen_phonon_propagator(
    omega_mev, cutoff_mev, alpha_val, material_prop=None, strain_fvk=0.0, enable_hcp_scba=True
):
    """Komplexer retardierter Phononen-Propagator Sigma_R^r(w) inkl. optischer hcp-E_2g-Obertoene."""
    mp = material_prop if isinstance(material_prop, dict) else {}
    hcp_prof = berechne_hcp_gitter_profil(mp)
    gamma_mech = float(mp.get("gamma_mech", 0.15))

    cutoff_eff = float(cutoff_mev) * max(0.5, 1.0 - gamma_mech * float(strain_fvk))
    w_pos = np.maximum(0.0, np.asarray(omega_mev, dtype=float))
    gamma_base = super_ohmische_spektraldichte(w_pos, cutoff_eff, alpha_val)

    if (not enable_hcp_scba) or (not hcp_prof["ist_hcp"]) or alpha_val <= 1e-12:
        return gamma_base, np.zeros_like(w_pos), cutoff_eff

    eps_ca_abs = abs(hcp_prof["eps_ca"])
    overtone_specs = (
        (2.0, (gamma_mech ** 2) * (1.0 + 2.0 * eps_ca_abs)),
        (3.0, (gamma_mech ** 3) * (1.0 + 3.0 * eps_ca_abs)),
    )
    d_opt_r = np.zeros_like(w_pos, dtype=complex)
    for m_harm, weight_m in overtone_specs:
        om_m = m_harm * cutoff_eff
        gam_m = 0.25 * cutoff_eff
        u_sq = (w_pos / max(1e-9, om_m)) ** 2
        phi_chiral = u_sq / (1.0 + u_sq)
        g_sq = weight_m * float(alpha_val) * (cutoff_eff ** 2)
        d_m = (1.0 / (w_pos - om_m + 1j * gam_m)) - (1.0 / (w_pos + om_m + 1j * gam_m))
        d_opt_r = d_opt_r + (g_sq * phi_chiral) * d_m

    gamma_tot = gamma_base + np.maximum(0.0, -2.0 * np.imag(d_opt_r))
    delta_real = np.real(d_opt_r)
    return gamma_tot, delta_real, cutoff_eff


class CPASS_NEGF_Solver:
    """Selbstkonsistenter Dyson-Keldysh-NEGF-Loeser in Bornscher Naeherung (SCBA)."""

    def __init__(
        self, material_prop, alpha_kopplung=5.0, b_field_tesla=0.0,
        temp_celsius=50.0, aspect_ratio=0.333, n_grid=401,
        strain_fvk=0.0, enable_hcp_scba=True,
        d_film_m=None, d_ci_m=None, cluster_coverage=0.0
    ):
        self._d_film_m = d_film_m
        self._d_ci_m = d_ci_m
        self._cluster_coverage = float(cluster_coverage)
        params = berechne_native_negf_parameter(
            material_prop, b_field_tesla, temp_celsius, aspect_ratio,
            d_film_m=self._d_film_m, d_ci_m=self._d_ci_m,
            cluster_coverage=self._cluster_coverage,
        )
        self.t_mev = params["t_mev"]
        self.cutoff_mev = params["cutoff_mev"]
        self.d_atomic = params["d_atomic"]
        self.zeeman_mev = params["zeeman_split_mev"]
        self.k_eff_j_m3 = params["k_eff_j_m3"]
        self.m_z_proj = params["m_z_proj"]
        self.d_srt_nm = params["d_srt_nm"]
        self.ist_hcp = params["ist_hcp"]
        self.alpha = alpha_kopplung
        self.strain_fvk = float(strain_fvk)
        self.enable_hcp_scba = bool(enable_hcp_scba)
        self._material_prop = material_prop
        self._aspect_ratio = aspect_ratio

        self._base_n_grid = max(51, int(n_grid))
        self._base_e_min = -4.0 * self.cutoff_mev
        self._base_e_max = 8.0 * self.cutoff_mev
        self._base_dE = (self._base_e_max - self._base_e_min) / float(self._base_n_grid - 1)
        self._baue_energiegitter(self._base_e_max, self._base_n_grid)
        self._sichere_energiegitter_abdeckung(T_L=float(temp_celsius) + 273.15, mu_L=15.0)

    def _baue_energiegitter(self, e_max_ziel, n_pts_ziel):
        self.n_pts = int(n_pts_ziel)
        self.energy_grid = np.linspace(self._base_e_min, float(e_max_ziel), self.n_pts)
        self.dE = float(self.energy_grid[1] - self.energy_grid[0])
        self.max_k_shift = min(self.n_pts - 1, int(round(7.0 * self.cutoff_mev / self.dE)))
        self.k_indices = np.arange(1, self.max_k_shift + 1, dtype=int)
        self.omega_grid = self.k_indices * self.dE

    def _sichere_energiegitter_abdeckung(self, T_L, mu_L):
        e_upper_active = float(mu_L) + 4.0 * (KB_MEV_K * max(0.0, float(T_L))) + self.cutoff_mev
        if e_upper_active <= self._base_e_max:
            if self.n_pts != self._base_n_grid:
                self._baue_energiegitter(self._base_e_max, self._base_n_grid)
            return False

        ziel_max = min(4.0 * self.t_mev, e_upper_active + self.cutoff_mev)
        if ziel_max <= float(self.energy_grid[-1]) + 1e-9:
            return True

        n_neu = max(self._base_n_grid, int(round((ziel_max - self._base_e_min) / self._base_dE)) + 1)
        e_max_exakt = self._base_e_min + float(n_neu - 1) * self._base_dE
        self._baue_energiegitter(e_max_exakt, n_neu)
        return True

    def _berechne_linke_zuleitung(self):
        E = self.energy_grid
        t = self.t_mev
        x = (E - 2.0 * t) / (2.0 * t)

        real_part = (E - 2.0 * t) / 2.0
        imag_part = np.zeros_like(E)

        in_band = np.abs(x) < 1.0
        imag_part[in_band] = -t * np.sqrt(1.0 - x[in_band] ** 2)

        out_low = x <= -1.0
        real_part[out_low] = (E[out_low] - 2.0 * t) / 2.0 + t * np.sqrt(x[out_low] ** 2 - 1.0)
        out_high = x >= 1.0
        real_part[out_high] = (E[out_high] - 2.0 * t) / 2.0 - t * np.sqrt(x[out_high] ** 2 - 1.0)

        Sigma_L_r = real_part + 1j * imag_part
        Gamma_L = -2.0 * np.imag(Sigma_L_r)
        return Sigma_L_r, Gamma_L

    def loese_selbstkonsistentes_system(
        self, T_L, T_R, mu_L=1.0, ed_shift=0.0, max_iter=40, tol=1e-7, mix=0.4, strain_fvk=None
    ):
        if self.alpha <= 1e-12:
            null_arr = np.zeros_like(self.energy_grid)
            return {
                "I_s_mev": 0.0, "I_s_dn_mev": 0.0, "I_ph_mev": 0.0, "xi_integral": 0.0,
                "J_eff": null_arr, "J_s_spectrum": null_arr, "J_s_dn_spectrum": null_arr,
                "energy_grid": self.energy_grid, "converged": True, "iterations": 0,
                "scba_clip_res": 0.0, "conservation_res": 0.0,
                "grid_conservation_res": 0.0, "fixed_point_diff": 0.0,
                "spin_phase_rad": 0.0, "spin_scatter_phase_rad": 0.0,
                "grid_n_pts": self.n_pts, "grid_e_max_mev": float(self.energy_grid[-1]),
                "grid_expanded": False, "re_sigma_ph_up_mu_mev": 0.0, "re_sigma_ph_dn_mu_mev": 0.0,
                "effective_cutoff_mev": float(self.cutoff_mev),
                "hcp_scba_active": bool(self.ist_hcp and self.enable_hcp_scba),
            }

        grid_expanded = self._sichere_energiegitter_abdeckung(T_L=T_L, mu_L=mu_L)

        Sigma_L_r, Gamma_L = self._berechne_linke_zuleitung()
        in_band = Gamma_L > 0.0
        f_L = fermi_dirac(self.energy_grid, mu_L, T_L)
        if T_L <= 1e-3:
            one_minus_f_L = np.where(self.energy_grid <= mu_L, 0.0, 1.0)
        else:
            arg_f = np.clip((self.energy_grid - mu_L) / (KB_MEV_K * T_L), -500.0, 500.0)
            one_minus_f_L = 1.0 / (1.0 + np.exp(-arg_f))

        Sigma_L_lesser = 1j * f_L * Gamma_L
        Sigma_L_greater = -1j * one_minus_f_L * Gamma_L

        akt_strain = self.strain_fvk if strain_fvk is None else float(strain_fvk)
        Gamma_R, Delta_R, cutoff_eff = berechne_hcp_komplexen_phonon_propagator(
            self.omega_grid, self.cutoff_mev, self.alpha,
            material_prop=self._material_prop,
            strain_fvk=akt_strain,
            enable_hcp_scba=self.enable_hcp_scba,
        )
        n_R = bose_einstein(self.omega_grid, T_R)
        Sigma_R_lesser = -1j * n_R * Gamma_R
        Sigma_R_greater = -1j * (n_R + 1.0) * Gamma_R
        Sigma_R_r = Delta_R - 0.5j * Gamma_R
        Sigma_R_a = Delta_R + 0.5j * Gamma_R

        H_dot_up = 2.0 * self.t_mev + ed_shift - 0.5 * self.zeeman_mev
        H_dot_dn = 2.0 * self.t_mev + ed_shift + 0.5 * self.zeeman_mev

        pole_guard = np.where(in_band, 0.0, 1j * 1e-6)
        G_up_r = 1.0 / (self.energy_grid - H_dot_up - Sigma_L_r + pole_guard)
        G_dn_r = 1.0 / (self.energy_grid - H_dot_dn - Sigma_L_r + pole_guard)

        G_up_lesser = (np.abs(G_up_r) ** 2) * Sigma_L_lesser
        G_up_greater = (np.abs(G_up_r) ** 2) * Sigma_L_greater
        G_dn_lesser = (np.abs(G_dn_r) ** 2) * Sigma_L_lesser
        G_dn_greater = (np.abs(G_dn_r) ** 2) * Sigma_L_greater

        Bar_Sigma_up_lesser = np.zeros(self.n_pts, dtype=complex)
        Bar_Sigma_up_greater = np.zeros(self.n_pts, dtype=complex)
        Bar_Sigma_dn_lesser = np.zeros(self.n_pts, dtype=complex)
        Bar_Sigma_dn_greater = np.zeros(self.n_pts, dtype=complex)
        Bar_Sigma_up_r = np.zeros(self.n_pts, dtype=complex)
        Bar_Sigma_dn_r = np.zeros(self.n_pts, dtype=complex)
        im_up_r = np.zeros(self.n_pts, dtype=float)
        im_dn_r = np.zeros(self.n_pts, dtype=float)

        converged = False
        iters_done = 0
        diff = 0.0

        for it in range(1, max_iter + 1):
            iters_done = it

            Bar_Sigma_up_greater = 1j * self._faltung_shift(G_dn_greater, Sigma_R_greater, sign_shift=-1)
            Bar_Sigma_up_lesser = 1j * self._faltung_shift(G_dn_lesser, Sigma_R_lesser, sign_shift=-1)
            raw_up_r = 1j * (
                self._faltung_shift(G_dn_r, Sigma_R_lesser, sign_shift=-1)
                + self._faltung_shift(G_dn_greater, Sigma_R_r, sign_shift=-1)
            )
            im_up_r = np.real((Bar_Sigma_up_greater - Bar_Sigma_up_lesser) / 2j)
            Bar_Sigma_up_r = np.real(raw_up_r) + 1j * np.minimum(0.0, im_up_r)

            Bar_Sigma_dn_greater = 1j * self._faltung_shift(G_up_greater, Sigma_R_lesser, sign_shift=+1)
            Bar_Sigma_dn_lesser = 1j * self._faltung_shift(G_up_lesser, Sigma_R_greater, sign_shift=+1)
            raw_dn_r = 1j * (
                self._faltung_shift(G_up_r, Sigma_R_lesser, sign_shift=+1)
                + self._faltung_shift(G_up_lesser, Sigma_R_a, sign_shift=+1)
            )
            im_dn_r = np.real((Bar_Sigma_dn_greater - Bar_Sigma_dn_lesser) / 2j)
            Bar_Sigma_dn_r = np.real(raw_dn_r) + 1j * np.minimum(0.0, im_dn_r)

            G_up_r_new = 1.0 / (self.energy_grid - H_dot_up - Sigma_L_r - Bar_Sigma_up_r + pole_guard)
            G_dn_r_new = 1.0 / (self.energy_grid - H_dot_dn - Sigma_L_r - Bar_Sigma_dn_r + pole_guard)

            diff = max(
                float(np.max(np.abs(G_up_r_new - G_up_r))),
                float(np.max(np.abs(G_dn_r_new - G_dn_r))),
            )

            G_up_r = (1.0 - mix) * G_up_r + mix * G_up_r_new
            G_dn_r = (1.0 - mix) * G_dn_r + mix * G_dn_r_new

            abs_G_up_sq = np.abs(G_up_r) ** 2
            abs_G_dn_sq = np.abs(G_dn_r) ** 2

            G_up_lesser = abs_G_up_sq * (Sigma_L_lesser + Bar_Sigma_up_lesser)
            G_up_greater = abs_G_up_sq * (Sigma_L_greater + Bar_Sigma_up_greater)
            G_dn_lesser = abs_G_dn_sq * (Sigma_L_lesser + Bar_Sigma_dn_lesser)
            G_dn_greater = abs_G_dn_sq * (Sigma_L_greater + Bar_Sigma_dn_greater)

            if diff < tol:
                converged = True
                break

        J_eff = np.real(1j * f_L * Bar_Sigma_up_greater + 1j * one_minus_f_L * Bar_Sigma_up_lesser)
        xi_integral = trapz_integral(J_eff, self.dE)

        abs_G_up_sq = np.abs(G_up_r) ** 2
        J_s_spectrum = abs_G_up_sq * J_eff * Gamma_L
        I_s_mev = trapz_integral(J_s_spectrum, self.dE) / (2.0 * math.pi)

        J_eff_dn = np.real(1j * f_L * Bar_Sigma_dn_greater + 1j * one_minus_f_L * Bar_Sigma_dn_lesser)
        abs_G_dn_sq = np.abs(G_dn_r) ** 2
        J_s_dn_spectrum = abs_G_dn_sq * J_eff_dn * Gamma_L
        I_s_dn_mev = trapz_integral(J_s_dn_spectrum, self.dE) / (2.0 * math.pi)

        ph_bracket = np.real(2.0 * f_L * np.imag(Bar_Sigma_up_r) - 1j * Bar_Sigma_up_lesser)
        J_ph_spectrum = -abs_G_up_sq * Gamma_L * ph_bracket
        I_ph_mev = trapz_integral(J_ph_spectrum, self.dE) / (2.0 * math.pi)

        scba_clip_res = float(max(0.0, float(np.max(im_up_r)), float(np.max(im_dn_r))))
        conservation_res = float(abs(I_s_mev - I_ph_mev))
        grid_conservation_res = float(abs(I_s_mev + I_s_dn_mev))

        idx_mu = int(np.argmin(np.abs(self.energy_grid - mu_L)))
        spin_phase_rad = float(np.angle(G_up_r[idx_mu] * np.conj(G_dn_r[idx_mu])))

        ph_skew_raw = float(np.angle(Bar_Sigma_up_r[idx_mu] * np.conj(Bar_Sigma_dn_r[idx_mu])))
        xi_weight = math.tanh(abs(xi_integral) / max(1e-6, cutoff_eff))
        spin_scatter_phase_rad = ph_skew_raw * xi_weight

        return {
            "I_s_mev": float(I_s_mev),
            "I_s_dn_mev": float(I_s_dn_mev),
            "I_ph_mev": float(I_ph_mev),
            "xi_integral": float(xi_integral),
            "J_eff": J_eff,
            "J_s_spectrum": J_s_spectrum,
            "J_s_dn_spectrum": J_s_dn_spectrum,
            "energy_grid": self.energy_grid,
            "converged": converged,
            "iterations": iters_done,
            "scba_clip_res": scba_clip_res,
            "conservation_res": conservation_res,
            "grid_conservation_res": grid_conservation_res,
            "fixed_point_diff": float(diff),
            "spin_phase_rad": spin_phase_rad,
            "spin_scatter_phase_rad": spin_scatter_phase_rad,
            "re_sigma_ph_up_mu_mev": float(np.real(Bar_Sigma_up_r[idx_mu])),
            "re_sigma_ph_dn_mu_mev": float(np.real(Bar_Sigma_dn_r[idx_mu])),
            "effective_cutoff_mev": float(cutoff_eff),
            "hcp_scba_active": bool(self.ist_hcp and self.enable_hcp_scba),
            "grid_n_pts": self.n_pts,
            "grid_e_max_mev": float(self.energy_grid[-1]),
            "grid_expanded": bool(grid_expanded),
        }

    def _faltung_shift(self, g_arr, weight_omega, sign_shift):
        n = self.n_pts
        k_max = self.max_k_shift
        if k_max <= 0 or len(weight_omega) == 0:
            return np.zeros(n, dtype=complex)

        w_clean = np.where(np.abs(weight_omega) >= 1e-18, weight_omega, 0.0)
        if not np.any(w_clean):
            return np.zeros(n, dtype=complex)

        kernel = np.empty(k_max + 1, dtype=complex)
        kernel[0] = 0.0
        kernel[1 : k_max + 1] = w_clean[:k_max]
        prefactor = self.dE / (2.0 * math.pi)

        if sign_shift == -1:
            return np.convolve(g_arr, kernel, mode="full")[:n] * prefactor
        return np.convolve(g_arr, kernel[::-1], mode="full")[k_max : k_max + n] * prefactor

    def aktualisiere_betriebspunkt(
        self, b_field_tesla=0.0, temp_celsius=50.0, alpha_neu=None,
        strain_fvk=None, cluster_coverage=None
    ):
        if cluster_coverage is not None:
            self._cluster_coverage = float(cluster_coverage)
        params = berechne_native_negf_parameter(
            self._material_prop, b_field_tesla, temp_celsius, self._aspect_ratio,
            d_film_m=self._d_film_m, d_ci_m=self._d_ci_m,
            cluster_coverage=self._cluster_coverage,
        )
        self.zeeman_mev = params["zeeman_split_mev"]
        self.k_eff_j_m3 = params["k_eff_j_m3"]
        self.m_z_proj = params["m_z_proj"]
        self.d_srt_nm = params["d_srt_nm"]
        if alpha_neu is not None:
            self.alpha = float(alpha_neu)
        if strain_fvk is not None:
            self.strain_fvk = float(strain_fvk)

    def berechne_dioden_kennlinie(
        self, T_0, delta_T_array, mu_L=1.0, ed_shift=0.0, chiral_helicity_sign=1.0
    ):
        dt_arr = np.asarray(delta_T_array, dtype=float)
        sgn = float(chiral_helicity_sign)
        if abs(sgn) <= 1e-12 or self.alpha <= 1e-12:
            null_arr = np.zeros_like(dt_arr)
            eta_null = {float(dT): 1.0 for dT in dt_arr if dT > 0}
            return {
                "delta_T": dt_arr,
                "I_s_mev": null_arr,
                "xi_integral": null_arr,
                "rectification_eta": eta_null,
            }

        i_s_list, xi_list = [], []
        for dT in dt_arr:
            T_L = max(5.0, T_0 + 0.5 * dT)
            T_R = max(5.0, T_0 - 0.5 * dT)
            res = self.loese_selbstkonsistentes_system(T_L, T_R, mu_L=mu_L, ed_shift=ed_shift)
            i_s_list.append(res["I_s_mev"] * sgn)
            xi_list.append(res["xi_integral"] * sgn)

        i_s_arr = np.array(i_s_list, dtype=float)
        xi_arr = np.array(xi_list, dtype=float)

        eta_dict = {}
        for idx, dT in enumerate(dt_arr):
            if dT > 0:
                neg_matches = np.where(np.isclose(dt_arr, -dT, atol=1e-5))[0]
                if len(neg_matches) > 0:
                    num = abs(i_s_arr[idx])
                    denom = abs(i_s_arr[neg_matches[0]])
                    eta_dict[float(dT)] = (
                        1.0 if (num <= 1e-14 and denom <= 1e-14) else float(num / max(1e-15, denom))
                    )

        return {
            "delta_T": dt_arr,
            "I_s_mev": i_s_arr,
            "xi_integral": xi_arr,
            "rectification_eta": eta_dict,
        }


def berechne_quantenport_landauer_bruecke(
    I_s_mev, d_atomic, chiral_sign=1.0, helicity_sign=1.0, ist_hexagonal=True, c_over_a=None
):
    """Dreipfadige Landauer-Quantenport-Bruecke (G_0 = 2*e^2/h & Doppel-1/hbar-Schutz)."""
    if not ist_hexagonal:
        geom_faktor = 1.0
    elif c_over_a is None:
        geom_faktor = 3.0 * math.sqrt(3.0) / 4.0
    else:
        geom_faktor = (2.0 * math.sqrt(3.0)) / (float(c_over_a) ** 2)
    a_chan = geom_faktor * (float(d_atomic) ** 2)
    vorzeichen = float(chiral_sign) * float(helicity_sign)

    i_v_volt = (-float(I_s_mev) * 1e-3) * (2.0 * math.pi) * vorzeichen

    n_dot_kanal = (E_CHARGE * i_v_volt) / H_PLANCK
    n_dot_flaeche = n_dot_kanal / a_chan
    j_l_explizit = HBAR_SI * n_dot_flaeche
    j_spin_explizit = E_CHARGE * n_dot_flaeche

    j_l_py = ((-float(I_s_mev) * 1e-3) * E_CHARGE * vorzeichen) / a_chan
    j_spin_py = (j_l_py / HBAR_SI) * E_CHARGE

    j_spin_g0 = (0.5 * G_0_QUANTUM) * (i_v_volt / a_chan)

    j_spin_doppel_hbar_falsch = ((j_l_py / HBAR_SI) / HBAR_SI) * E_CHARGE
    skalenfehler_faktor = abs(j_spin_doppel_hbar_falsch) / max(1e-30, abs(j_spin_explizit))

    return {
        "I_V_volt": float(i_v_volt),
        "A_chan_m2": float(a_chan),
        "N_dot_hz": float(n_dot_kanal),
        "J_L_explizit": float(j_l_explizit),
        "J_L_py": float(j_l_py),
        "j_spin_explizit": float(j_spin_explizit),
        "j_spin_py": float(j_spin_py),
        "j_spin_landauer_G0": float(j_spin_g0),
        "rel_port_abw": abs(j_spin_py - j_spin_g0) / max(1e-30, abs(j_spin_py)),
        "doppel_hbar_faktor": float(skalenfehler_faktor),
    }


def pruefe_gitter_shift_adjungiertheit_5g(
    solver, T_L=323.15, T_R=443.15, mu_L=15.0, ed_shift=-135.0, max_iter=80, tol=1e-16
):
    """Prueft Abschnitt 5G.2 (Rechtecksumme vs. Trapez-Randresiduum am SCBA-Fixpunkt)."""
    res = solver.loese_selbstkonsistentes_system(
        T_L=T_L, T_R=T_R, mu_L=mu_L, ed_shift=ed_shift, max_iter=max_iter, tol=tol
    )
    rect_spin_res = abs(
        float(np.sum(res["J_s_spectrum"] + res["J_s_dn_spectrum"])) * solver.dE / (2.0 * math.pi)
    )
    return {
        "n_pts": res["grid_n_pts"],
        "dE_mev": float(solver.dE),
        "iterations": res["iterations"],
        "converged": res["converged"],
        "I_s_up_mev": res["I_s_mev"],
        "I_s_dn_mev": res["I_s_dn_mev"],
        "rect_adjoint_res_mev": float(rect_spin_res),
        "trapz_rand_res_mev": float(res["grid_conservation_res"]),
        "scba_clip_res_mev": float(res["scba_clip_res"]),
        "spin_scatter_phase_deg": math.degrees(res["spin_scatter_phase_rad"]),
        "energy_grid": res["energy_grid"],
        "J_s_spectrum": res["J_s_spectrum"],
        "J_s_dn_spectrum": res["J_s_dn_spectrum"],
    }


# =============================================================================
# TEIL II: CO/IR-EINZELSTREIFEN-PHYSIK (SCHRITT 1) & 4-SCHIENEN-BUS (SCHRITT 2)
# =============================================================================
FABRICATION_PROFILES = {
    "epitaxial_hcp": {
        "label": "Gezuechtet (hcp-Co[0001] Epitaxie / MBE)",
        "short_label": "Gezüchtet (hcp-Epitaxie)",
        "ku_J_m3": 4.50e5,
        "ms_A_m": 1.40e6,
        "ks_ci_J_m2": 0.65e-3,
        "ks_surf0_J_m2": 0.25e-3,
        "ks_ir_J_m2": 0.95e-3,
        "ir_coverage": 0.50,
        "grain_factor_co": 1.00,
        "grain_factor_ir": 1.00,
        "l_mfp_co_m": 22.0e-9,
        "l_mfp_ir_m": 16.0e-9,
        "delta_sml": 0.35,
        "d_percolation_min_nm": 0.60,
        "eta_coercive_nuc": 0.35,
        "d_nuc_nm": 42.0,
        "xi_sot_defect": 4.0,
        "barkhausen_amp": 0.06,
    },
    "sputtered_poly": {
        "label": "Gesputtert (polykristallin auf Z-Cut-alpha-Quarz)",
        "short_label": "Gesputtert (polykristallin)",
        "ku_J_m3": 0.50e5,
        "ms_A_m": 1.30e6,
        "ks_ci_J_m2": 0.54e-3,
        "ks_surf0_J_m2": 0.21e-3,
        "ks_ir_J_m2": 0.80e-3,
        "ir_coverage": 0.50,
        "grain_factor_co": 0.65,
        "grain_factor_ir": 0.695,
        "l_mfp_co_m": 25.0e-9,
        "l_mfp_ir_m": 16.0e-9,
        "delta_sml": 0.55,
        "d_percolation_min_nm": 0.85,
        "eta_coercive_nuc": 0.12,
        "d_nuc_nm": 39.0,
        "xi_sot_defect": 10.0,
        "barkhausen_amp": 0.14,
    },
}

DEFAULT_STRIP_CFG = {
    "fabrication_mode": "sputtered_poly",
    "stack_order": "quartz_co_ir",
    "quartz_chirality": +1,
    "b_ext_tesla": 0.0,
    "i_dc_default_mA": 3.5,
    "enforce_multidomain_collapse": True,
    "strip_width_m": 0.2e-3,
    "strip_length_m": 5.0e-3,
    "hall_ear_lead_squares": 0.35,
    "d_co_m": 1.0e-9,
    "d_ir_m": 4.0e-9,
    "lambda_sd_ir_m": 1.5e-9,
    "sigma_co_Sm": 1.4e7,
    "sigma_ir_Sm": 1.8e7,
    "theta_sh_co": 0.02,
    "theta_sh_ir": 0.12,
    "n_ane_co_uV_per_K": 1.15,
    "d_quartz_m": 0.5e-3,
    "k_quartz_WmK": 6.5,
    "rho_quartz_kgm3": 2650.0,
    "cp_quartz_JkgK": 740.0,
    "thermal_spread_factor": 2.2,
    "spot_diam_m": 100.0e-6,
    "thermal_spot_sigma_m": 75.0e-6,
    "optical_absorptance": 0.45,
    "t_sink_K": 295.15,
    "f_lockin_hz": 400.0,
    "lockin_bw_hz": 1.0,
    "seebeck_leak_uV_per_K": 4.2,
    "ohmic_pickup_ratio": 1.2e-5,
    "delta_mag_min_guard": 34.0,
}


def _fuchs_sondheimer_faktor(sm_mod, d_film_m: float, l_mfp_m: float) -> float:
    sm_use = _self_module() if sm_mod is None else sm_mod
    d_safe = max(1.0e-10, float(d_film_m))
    fs = sm_use.berechne_fuchs_sondheimer_tinkham_schirmung(d_safe, 1.0, l_mfp_m=float(l_mfp_m))
    return float(fs["G_sq"]) / d_safe


class CoIrQuartzStripNode:
    """
    Physikalisches 4-Pol-Modell eines einzelnen Co/Ir-Hall-Kreuz-Streifens auf
    Z-Cut-(0001)-alpha-Quarz. Nutzt standardmaessig direkt den eingebetteten
    Spinmodul-Kern, bleibt aber voll abwaertskompatibel zu externem sm_mod.
    """

    def __init__(
        self,
        strip_id: int,
        m_z: int,
        eps_d_mev: float = -135.0,
        cfg: dict | None = None,
        sm_mod=None,
        kobalt_prop: dict | None = None,
        thickness_scale: float = 1.0,
        dc_minus_ground_V: float = 0.0,
    ):
        assert m_z in (-1, 1), "Out-of-Plane-Magnetisierung m_z muss +1 oder -1 sein."
        self.strip_id = int(strip_id)
        self.m_z = int(m_z)
        self.eps_d_mev = float(eps_d_mev)
        cfg_use = dict(DEFAULT_STRIP_CFG if cfg is None else cfg)
        self.cfg = cfg_use
        self.sm = _self_module() if sm_mod is None else sm_mod
        kobalt_use = dict(KOBALT_BILAYER_REFERENZ if kobalt_prop is None else kobalt_prop)
        self.thickness_scale = float(thickness_scale)
        self.dc_minus_ground_V = float(dc_minus_ground_V)

        self.fab_mode = str(cfg_use.get("fabrication_mode", "sputtered_poly"))
        if self.fab_mode not in FABRICATION_PROFILES:
            raise ValueError(f"Unbekannter fabrication_mode '{self.fab_mode}'.")
        self.fab = FABRICATION_PROFILES[self.fab_mode]

        self.stack_order = str(cfg_use.get("stack_order", "quartz_co_ir"))
        if self.stack_order not in ("quartz_co_ir", "quartz_ir_co"):
            raise ValueError(f"Unbekannte stack_order '{self.stack_order}'.")

        q_chi = int(cfg_use.get("quartz_chirality", +1))
        if q_chi not in (-1, 0, +1):
            raise ValueError("quartz_chirality muss +1 (D-Quarz), -1 (L-Quarz) oder 0 (SiO2-Glas) sein.")
        self.quartz_chirality = q_chi

        w = float(cfg_use["strip_width_m"])
        L = float(cfg_use["strip_length_m"])
        d_co = float(cfg_use["d_co_m"]) * self.thickness_scale
        d_ir = float(cfg_use["d_ir_m"]) * self.thickness_scale
        self.d_co_m = d_co
        self.d_ir_m = d_ir
        self.d_co_nm = d_co * 1e9
        self.d_ir_nm = d_ir * 1e9
        self.b_ext_tesla = float(cfg_use.get("b_ext_tesla", 0.0))
        self.percolation_warning = bool(self.d_co_nm < float(self.fab["d_percolation_min_nm"]))

        lam_ir = max(0.3e-9, float(cfg_use.get("lambda_sd_ir_m", 1.5e-9)))
        self.stack_spin_injection_factor = (
            1.0 if self.stack_order == "quartz_co_ir" else math.exp(-d_ir / lam_ir)
        )
        self.oxidation_risk_warning = bool(self.stack_order == "quartz_ir_co" and self.d_co_nm <= 2.5)

        self.mat_prop = dict(kobalt_use)
        self.mat_prop["Ku"] = float(self.fab["ku_J_m3"])
        self.mat_prop["Ms"] = float(self.fab["ms_A_m"])
        self.mat_prop["Ks_ci_j_m2"] = float(self.fab["ks_ci_J_m2"]) if self.stack_order == "quartz_co_ir" else 0.0
        self.mat_prop["Ks_surf0_j_m2"] = float(self.fab["ks_surf0_J_m2"])
        self.mat_prop["Ks_ir_j_m2"] = float(self.fab["ks_ir_J_m2"])
        cov_ir = float(self.fab["ir_coverage"])

        kap_co_ref10 = _fuchs_sondheimer_faktor(self.sm, 10.0e-9, FABRICATION_PROFILES["epitaxial_hcp"]["l_mfp_co_m"])
        kap_ir_ref4 = _fuchs_sondheimer_faktor(self.sm, 4.0e-9, FABRICATION_PROFILES["epitaxial_hcp"]["l_mfp_ir_m"])
        kap_co_akt = _fuchs_sondheimer_faktor(self.sm, d_co, self.fab["l_mfp_co_m"])
        kap_ir_akt = _fuchs_sondheimer_faktor(self.sm, d_ir, self.fab["l_mfp_ir_m"])

        sig_co_ref = float(cfg_use["sigma_co_Sm"])
        sig_ir_ref = float(cfg_use["sigma_ir_Sm"])
        self.sigma_co_film = sig_co_ref * float(self.fab["grain_factor_co"]) * (kap_co_akt / kap_co_ref10)
        self.sigma_ir_film = sig_ir_ref * float(self.fab["grain_factor_ir"]) * (kap_ir_akt / kap_ir_ref4)

        self.g_co_sq = self.sigma_co_film * d_co
        self.g_ir_sq = self.sigma_ir_film * d_ir
        self.g_sheet = self.g_co_sq + self.g_ir_sq
        self.r_sheet_ohm_sq = 1.0 / self.g_sheet
        self.ir_current_share = self.g_ir_sq / self.g_sheet
        self.sigma_eff = self.g_sheet / (d_co + d_ir)

        self.r_strip_ohm = L / (w * self.g_sheet)
        ear_sq = float(cfg_use.get("hall_ear_lead_squares", 0.35))
        self.r_trans_ohm = ((w / L) * self.r_strip_ohm) + (2.0 * ear_sq * self.r_sheet_ohm_sq)

        self.theta_sh_eff = (
            float(cfg_use["theta_sh_co"]) * self.g_co_sq
            + float(cfg_use["theta_sh_ir"]) * self.g_ir_sq
        ) / self.g_sheet

        t_sink_c = float(cfg_use["t_sink_K"]) - 273.15
        mag_info = self.sm.berechne_native_negf_parameter(
            self.mat_prop,
            b_field_tesla=self.b_ext_tesla,
            temp_celsius=t_sink_c,
            aspect_ratio=d_co / L,
            d_film_m=d_co,
            d_ci_m=500.0e-9,
            cluster_coverage=cov_ir,
            diam_m=L,
        )
        self.k_eff_J_m3 = float(mag_info["k_eff_j_m3"])
        self.d_srt_nm = float(mag_info["d_srt_nm"])
        self.m_z_macrospin_proj = float(mag_info["m_z_proj"])
        self.zeeman_mev = float(mag_info["zeeman_split_mev"])
        self.magnet_free_oop_stable = bool(self.k_eff_J_m3 > 0.0)

        ms_val = float(self.mat_prop["Ms"])
        if self.magnet_free_oop_stable:
            self.b_anisotropy_T = (2.0 * self.k_eff_J_m3) / ms_val
            self.b_coercive_T = float(self.fab["eta_coercive_nuc"]) * self.b_anisotropy_T
            self.b_sat_oop_T = 0.0
        else:
            self.b_anisotropy_T = (2.0 * self.k_eff_J_m3) / ms_val
            self.b_coercive_T = 0.0
            self.b_sat_oop_T = (2.0 * abs(self.k_eff_J_m3)) / ms_val

        dom_state = self.domaenen_zustand(self.b_ext_tesla, initial_m_z=self.m_z)
        if bool(cfg_use.get("enforce_multidomain_collapse", True)):
            self.m_z_retention = abs(dom_state["m_z_mean"])
            self.barkhausen_sigma = dom_state["barkhausen_sigma"]
        else:
            if self.magnet_free_oop_stable or abs(self.b_ext_tesla) >= 0.35:
                self.m_z_retention = 1.0
            else:
                self.m_z_retention = self.m_z_macrospin_proj + (1.0 - self.m_z_macrospin_proj) * (abs(self.b_ext_tesla) / 0.35)
            self.barkhausen_sigma = 0.0

        sig_ref_ey = None if (self.fab_mode == "epitaxial_hcp" and abs(self.d_co_nm - 10.0) < 1e-9) else sig_co_ref
        self.eta_spin, self.lambda_sd_m = self.sm.berechne_spin_diffusions_skalierung(
            self.mat_prop,
            d_co + d_ir,
            sigma_aktuell=self.sigma_co_film,
            sigma_ref=sig_ref_ey,
            d_film=d_co,
            cluster_coverage=cov_ir,
        )
        self.zeta_sml = self.sm.berechne_iridium_spin_memory_loss(
            cov_ir, delta_sml=float(self.fab["delta_sml"])
        )

        a_eff = w * L * float(cfg_use["thermal_spread_factor"])
        k_q = float(cfg_use["k_quartz_WmK"])
        rho_q = float(cfg_use["rho_quartz_kgm3"])
        cp_q = float(cfg_use["cp_quartz_JkgK"])
        f_mod = float(cfg_use["f_lockin_hz"])

        self.r_th_dc_KW = float(cfg_use["d_quartz_m"]) / (k_q * a_eff)
        self.r_th_spot_KW = 1.0 / (2.0 * k_q * float(cfg_use["spot_diam_m"]))
        d_th_q = k_q / (rho_q * cp_q)
        delta_th = math.sqrt(d_th_q / (math.pi * f_mod))
        c_th_ac = rho_q * cp_q * a_eff * delta_th
        r_th_ac = delta_th / (k_q * a_eff)
        self.tau_th_s = r_th_ac * c_th_ac

        bw = float(cfg_use["lockin_bw_hz"])
        t_sink = float(cfg_use["t_sink_K"])
        self.v_noise_long_rms_V = math.sqrt(4.0 * self.sm.KB_BOLTZMANN * t_sink * self.r_strip_ohm * bw)
        self.v_noise_trans_rms_V = math.sqrt(4.0 * self.sm.KB_BOLTZMANN * t_sink * self.r_trans_ohm * bw)
        self.v_noise_rms_V = self.v_noise_long_rms_V

        self.solver = self.sm.CPASS_NEGF_Solver(
            material_prop=self.mat_prop,
            alpha_kopplung=5.0,
            b_field_tesla=self.b_ext_tesla,
            temp_celsius=t_sink_c,
            aspect_ratio=d_co / L,
            n_grid=201,
            d_film_m=d_co,
            d_ci_m=500.0e-9,
            cluster_coverage=cov_ir,
        )

    def domaenen_zustand(self, b_field_T: float, initial_m_z: int = 1) -> dict:
        m_hist = 1 if int(initial_m_z) >= 0 else -1
        b_val = float(b_field_T)
        if self.magnet_free_oop_stable:
            bc = max(1e-4, self.b_coercive_T)
            if m_hist == 1 and b_val < -bc:
                m_now = -1.0
            elif m_hist == -1 and b_val > bc:
                m_now = +1.0
            else:
                m_now = float(m_hist)
            near_sw = (
                max(0.0, 1.0 - abs(b_val + m_now * bc) / (0.15 * bc))
                if abs(b_val + m_now * bc) < 0.15 * bc
                else 0.0
            )
            return {
                "regime": "single_domain_pma_hysteresis",
                "m_z_mean": m_now * (1.0 - 0.04 * near_sw),
                "barkhausen_sigma": 0.02 * near_sw,
                "b_coercive_mT": bc * 1e3,
                "b_sat_oop_mT": 0.0,
            }
        bsat = max(1e-3, self.b_sat_oop_T)
        if abs(b_val) >= bsat:
            return {
                "regime": "field_pinned_saturated",
                "m_z_mean": math.copysign(1.0, b_val),
                "barkhausen_sigma": 0.0,
                "b_coercive_mT": 0.0,
                "b_sat_oop_mT": bsat * 1e3,
            }
        u = b_val / bsat
        m_rem_pin = 0.03 * float(m_hist) * (1.0 - abs(u))
        m_multi = float(np.clip(u + m_rem_pin, -1.0, 1.0))
        bark_sig = float(self.fab["barkhausen_amp"]) * math.sqrt(max(0.0, 1.0 - u * u))
        return {
            "regime": "multidomain_labyrinth_barkhausen",
            "m_z_mean": m_multi,
            "barkhausen_sigma": bark_sig,
            "b_coercive_mT": 0.0,
            "b_sat_oop_mT": bsat * 1e3,
        }

    def pruefe_sot_thermo_creep_waechter(
        self, i_dc_mA: float, p_laser_mW: float = 25.0, dwell_seconds: float = 1800.0
    ) -> dict:
        ap = self.dc_arbeitspunkt(i_dc_mA)
        p_abs_W = max(0.0, float(p_laser_mW)) * 1e-3 * float(self.cfg["optical_absorptance"])
        dt_spot_K = p_abs_W * self.r_th_spot_KW
        t_spot_K = ap["t_base_K"] + dt_spot_K

        w = float(self.cfg["strip_width_m"])
        L = float(self.cfg["strip_length_m"])
        i_a = abs(float(i_dc_mA)) * 1e-3
        j_ir_Am2 = (i_a * self.ir_current_share) / (w * self.d_ir_m)
        ms_val = float(self.mat_prop["Ms"])

        b_sot_T = (self.sm.HBAR_SI * float(self.cfg["theta_sh_ir"]) * j_ir_Am2) / (
            2.0 * self.sm.E_CHARGE * ms_val * self.d_co_m
        )
        b_oe_T = (self.sm.MU_0 * i_a) / (2.0 * w)
        b_drive_eff_T = float(self.fab["xi_sot_defect"]) * b_sot_T + b_oe_T

        mag_spot = self.sm.berechne_native_negf_parameter(
            self.mat_prop,
            b_field_tesla=self.b_ext_tesla,
            temp_celsius=t_spot_K - 273.15,
            aspect_ratio=self.d_co_m / L,
            d_film_m=self.d_co_m,
            d_ci_m=500.0e-9,
            cluster_coverage=float(self.fab["ir_coverage"]),
            diam_m=L,
        )
        k_eff_spot = float(mag_spot["k_eff_j_m3"])
        b_pin_extra = (
            max(0.0, abs(self.b_ext_tesla) - self.b_sat_oop_T)
            if k_eff_spot <= 0.0
            else abs(self.b_ext_tesla)
        )
        k_barrier_eff = max(0.0, k_eff_spot) + 0.5 * ms_val * b_pin_extra

        if k_barrier_eff <= 0.0:
            delta_mag = 0.0
            bc_spot_T = 0.0
        else:
            bc_spot_T = float(self.fab["eta_coercive_nuc"]) * ((2.0 * k_barrier_eff) / ms_val) + b_pin_extra
            d_nuc_m = float(self.fab["d_nuc_nm"]) * 1e-9
            v_nuc_m3 = (math.pi / 4.0) * (d_nuc_m ** 2) * self.d_co_m
            ratio = min(1.0, b_drive_eff_T / max(1e-9, bc_spot_T))
            delta_mag = (k_barrier_eff * v_nuc_m3 / (self.sm.KB_BOLTZMANN * t_spot_K)) * ((1.0 - ratio) ** 1.5)

        f0_hz = 1.0e9
        rate_hz = f0_hz if delta_mag <= 0.0 else (f0_hz * math.exp(-min(700.0, delta_mag)))
        p_creep = 1.0 - math.exp(-min(700.0, float(dwell_seconds) * rate_hz))
        d_min = float(self.cfg.get("delta_mag_min_guard", 34.0))
        return {
            "i_dc_mA": float(i_dc_mA),
            "t_spot_K": round(t_spot_K, 3),
            "j_ir_GA_m2": round(j_ir_Am2 * 1e-9, 3),
            "b_sot_mT": round(b_sot_T * 1e3, 4),
            "b_oersted_mT": round(b_oe_T * 1e3, 4),
            "b_drive_eff_mT": round(b_drive_eff_T * 1e3, 4),
            "b_coercive_spot_mT": round(bc_spot_T * 1e3, 3),
            "delta_mag_barrier": round(delta_mag, 3),
            "p_creep_1h": float(p_creep),
            "creep_safe": bool(delta_mag >= d_min),
        }

    def berechne_i_dc_safe_max_mA(self, p_laser_mW: float = 25.0, i_max_search_mA: float = 40.0) -> float:
        if not self.pruefe_sot_thermo_creep_waechter(0.0, p_laser_mW=p_laser_mW)["creep_safe"]:
            return 0.0
        if self.pruefe_sot_thermo_creep_waechter(i_max_search_mA, p_laser_mW=p_laser_mW)["creep_safe"]:
            return float(i_max_search_mA)
        lo, hi = 0.0, float(i_max_search_mA)
        for _ in range(32):
            mid = 0.5 * (lo + hi)
            if self.pruefe_sot_thermo_creep_waechter(mid, p_laser_mW=p_laser_mW)["creep_safe"]:
                lo = mid
            else:
                hi = mid
        return round(lo, 3)

    def berechne_beam_walk_ane_fehler(self, beam_walk_dx_um: float, p_laser_mW: float = 25.0) -> float:
        if abs(beam_walk_dx_um) <= 1e-12:
            return 0.0
        p_abs_W = max(0.0, float(p_laser_mW)) * 1e-3 * float(self.cfg["optical_absorptance"])
        dt_spot_K = p_abs_W * self.r_th_spot_KW
        w_half_um = 0.5 * float(self.cfg["strip_width_m"]) * 1e6
        sig_th_um = float(self.cfg["thermal_spot_sigma_m"]) * 1e6
        x0 = 0.5 * float(beam_walk_dx_um)
        t_edge_p = dt_spot_K * math.exp(-((w_half_um - x0) ** 2) / (2.0 * (sig_th_um ** 2)))
        t_edge_m = dt_spot_K * math.exp(-((-w_half_um - x0) ** 2) / (2.0 * (sig_th_um ** 2)))
        dt_asym_K = t_edge_p - t_edge_m
        co_voltage_share = 1.0 - self.ir_current_share
        l_act_over_w = (float(self.cfg["spot_diam_m"]) * 6.0) / float(self.cfg["strip_width_m"])
        return (
            float(self.cfg["n_ane_co_uV_per_K"])
            * float(self.m_z)
            * self.m_z_retention
            * co_voltage_share
            * l_act_over_w
            * dt_asym_K
        )

    def berechne_rc_einschwing_restfehler(self, t_wait_ms: float) -> float:
        return math.exp(-max(0.0, float(t_wait_ms) * 1e-3) / max(1e-9, self.tau_th_s))

    def dc_arbeitspunkt(self, i_dc_mA: float) -> dict:
        i_a = max(0.0, float(i_dc_mA)) * 1e-3
        v_long_drop_V = i_a * self.r_strip_ohm
        v_cm_mid_V = self.dc_minus_ground_V + 0.5 * v_long_drop_V
        p_dc_W = (i_a ** 2) * self.r_strip_ohm
        dt_dc_K = p_dc_W * self.r_th_dc_KW
        mu_l_mev = 1.5 + 0.22 * float(i_dc_mA)
        wake_gate = 0.0 if abs(i_dc_mA) <= 1e-9 else math.tanh(abs(float(i_dc_mA)) / 8.0)
        return {
            "i_dc_mA": float(i_dc_mA),
            "v_long_drop_V": v_long_drop_V,
            "v_cm_mid_V": v_cm_mid_V,
            "p_dc_mW": p_dc_W * 1e3,
            "dt_dc_K": dt_dc_K,
            "t_base_K": float(self.cfg["t_sink_K"]) + dt_dc_K,
            "mu_L_mev": mu_l_mev,
            "wake_gate": wake_gate,
            "ohmic_offset_uV": v_long_drop_V * float(self.cfg["ohmic_pickup_ratio"]) * 1e6,
        }

    def messe_streifen_puls(
        self,
        i_dc_mA: float,
        p_laser_mW: float,
        ell: int,
        sam_s3: float,
        theta_pol_deg: float = 45.0,
        rng: np.random.Generator | None = None,
        mult_drift_factor: float = 1.0,
        beam_walk_dx_um: float = 0.0,
    ) -> dict:
        ap = self.dc_arbeitspunkt(i_dc_mA)
        p_eff_mW = max(0.0, float(p_laser_mW))
        p_abs_W = p_eff_mW * 1e-3 * float(self.cfg["optical_absorptance"])
        dt_opt_spot_K = p_abs_W * self.r_th_spot_KW

        v_achiral_uV = (
            ap["ohmic_offset_uV"]
            + float(self.cfg["seebeck_leak_uV_per_K"]) * (0.25 * ap["dt_dc_K"] + dt_opt_spot_K)
        )

        s2th = math.sin(2.0 * math.radians(float(theta_pol_deg)))
        jz_phot = float(ell) + float(np.clip(sam_s3, -1.0, 1.0))
        chiral_drive = float(self.quartz_chirality) * s2th * (0.5 * jz_phot)

        mz_eff = self.m_z_retention
        if rng is not None and self.barkhausen_sigma > 0.0:
            mz_eff = float(np.clip(mz_eff + float(rng.normal(0.0, self.barkhausen_sigma)), -1.0, 1.0))

        if ap["wake_gate"] <= 1e-12 or abs(chiral_drive) <= 1e-12 or p_abs_W <= 1e-15:
            v_chiral_uV = 0.0
            i_s_mev = 0.0
            cons_res = 0.0
        else:
            self.solver.alpha = 5.0 * abs(chiral_drive)
            t_l = ap["t_base_K"]
            t_r = ap["t_base_K"] + dt_opt_spot_K
            negf = self.solver.loese_selbstkonsistentes_system(
                T_L=t_l, T_R=t_r, mu_L=ap["mu_L_mev"], ed_shift=self.eps_d_mev
            )
            i_s_mev = float(negf["I_s_mev"])
            cons_res = float(negf["conservation_res"])
            sgn_tot = math.copysign(1.0, chiral_drive) * float(self.m_z)
            br = self.sm.berechne_quantenport_landauer_bruecke(
                i_s_mev, self.solver.d_atomic, chiral_sign=sgn_tot, helicity_sign=1.0, ist_hexagonal=True
            )
            l_active = float(self.cfg["spot_diam_m"]) * 6.0
            e_ishe = (
                (self.theta_sh_eff / self.sigma_eff)
                * br["j_spin_landauer_G0"]
                * self.eta_spin
                * self.zeta_sml
                * self.stack_spin_injection_factor
                * ap["wake_gate"]
                * mz_eff
                * float(mult_drift_factor)
            )
            v_chiral_uV = e_ishe * l_active * 1e6

        pol_sgn = 1.0 if s2th >= 0.0 else -1.0
        v_ane_uV = pol_sgn * self.berechne_beam_walk_ane_fehler(beam_walk_dx_um, p_laser_mW=p_eff_mW)
        noise_uV = 0.0 if rng is None else float(rng.normal(0.0, self.v_noise_trans_rms_V * 1e6))

        v_diff_total_uV = v_achiral_uV + v_chiral_uV + v_ane_uV + noise_uV
        v_ear_plus_V = ap["v_cm_mid_V"] + 0.5 * (v_diff_total_uV * 1e-6)
        v_ear_minus_V = ap["v_cm_mid_V"] - 0.5 * (v_diff_total_uV * 1e-6)

        return {
            "strip_id": self.strip_id,
            "v_total_uV": v_diff_total_uV,
            "v_chiral_true_uV": v_chiral_uV,
            "v_achiral_drift_uV": v_achiral_uV,
            "v_ane_beamwalk_uV": v_ane_uV,
            "noise_uV": noise_uV,
            "v_cm_dc_V": ap["v_cm_mid_V"],
            "v_long_drop_V": ap["v_long_drop_V"],
            "v_ear_plus_V": v_ear_plus_V,
            "v_ear_minus_V": v_ear_minus_V,
            "r_trans_ohm": self.r_trans_ohm,
            "r_long_ohm": self.r_strip_ohm,
            "dt_opt_spot_K": dt_opt_spot_K,
            "t_spot_true_K": ap["t_base_K"] + dt_opt_spot_K,
            "i_s_mev": i_s_mev,
            "conservation_res_mev": cons_res,
            "jz_photon_hbar": jz_phot,
        }


def analysiere_galvanischen_reihenschluss_konflikt(strips: list, i_dc_mA: float, p_laser_mW: float = 25.0) -> dict:
    evals = [
        st.messe_streifen_puls(i_dc_mA, p_laser_mW, ell=+1, sam_s3=+1.0, theta_pol_deg=45.0)
        for st in strips
    ]
    cm_volts = [e["v_cm_dc_V"] for e in evals]
    ishe_abs_uV = max(1e-9, max(abs(e["v_chiral_true_uV"]) for e in evals))
    cm_mean_V = float(np.mean(cm_volts))
    cm_spread_uV = (max(cm_volts) - min(cm_volts)) * 1e6

    dv_bridge_V = abs(evals[0]["v_ear_plus_V"] - evals[1]["v_ear_minus_V"])
    r_loop_ohm = evals[0]["r_trans_ohm"] + evals[1]["r_trans_ohm"]
    i_leak_mA = (dv_bridge_V / max(1e-6, r_loop_ohm)) * 1e3

    return {
        "common_mode_mid_V": round(cm_mean_V, 4),
        "ishe_signal_uV": round(ishe_abs_uV, 3),
        "cm_to_signal_ratio": round((cm_mean_V * 1e6) / ishe_abs_uV, 1),
        "sputter_1pct_cm_spread_uV": round(cm_spread_uV, 2),
        "galvanic_series_leak_current_mA": round(i_leak_mA, 4),
        "requires_ac_4rail_isolation": bool(cm_spread_uV > 10.0 * ishe_abs_uV),
    }


DEFAULT_4RAIL_BUS_CFG = {
    "c_couple_leg_F": 2.2e-6,
    "r_cap_leak_ohm": 10.0e9,
    "r_amp_in_ohm": 100.0e3,
    "cmrr_dB": 110.0,
    "amp_noise_nV_rtHz": 1.10,
    "f_lockin_hz": 400.0,
    "lockin_bw_hz": 1.0,
    "t_wait_ms": 15.0,
    "quartz_raman_mode_mev": 57.53,
    "mz_collapse_guard_min": 0.15,
    "auto_derate_i_dc": True,
}

M_4RAILS_TOMO = np.array(
    [[ 1.0,  0.0,  0.0, -1.0],
     [ 0.0,  1.0, -1.0,  0.0],
     [ 1.0, -1.0, -1.0,  1.0],
     [ 1.0,  1.0,  1.0,  1.0]],
    dtype=float,
)
INV_M_4RAILS_TOMO = np.linalg.inv(M_4RAILS_TOMO)


def oes_boltzmann_Te(delta_e: float, i1_red: float, i2_red: float) -> float:
    if i1_red <= 0.0 or i2_red <= i1_red:
        raise ValueError(f"Ungueltige Boltzmann-Intensitaeten: I1={i1_red}, I2={i2_red}")
    return float(delta_e) / math.log(float(i2_red) / float(i1_red))


def pass1_i_red_true(g_slot: float, k_slot_ref: float, raw_val: float, k_atom_val: float) -> float:
    return (float(g_slot) * float(raw_val)) / (float(k_atom_val) / float(k_slot_ref))


def millikan_g_cal(i1_target: float, raw_1: float, guard_min: float = 1e-12) -> float:
    if abs(float(raw_1)) < float(guard_min):
        raise ZeroDivisionError(
            f"Schiene-4 g_cal-Kollapswaechter angeschlagen: |raw_1|={abs(float(raw_1)):.4f} < {float(guard_min):.4f}!"
        )
    return float(i1_target) / float(raw_1)


def messe_quarz_spot_stokes_antistokes(
    sm_mod=None,
    t_spot_true_K: float = 300.0,
    gamma_opt_drift: float = 1.0,
    dE_phonon_mev: float = 57.53,
    verify_sputter_oes_anchor: bool = True,
) -> dict:
    sm_use = _self_module() if sm_mod is None else sm_mod
    sputter_te_ev = None
    if verify_sputter_oes_anchor:
        e_u1, e_u2 = 21.0 / 5.0, 27.0 / 10.0
        dE_ir = e_u1 - e_u2
        i1_5s, i2_5s = 43.0 / 20.0, 45.0 / 4.0
        sputter_te_ev = oes_boltzmann_Te(dE_ir, i1_5s, i2_5s)
        assert sputter_te_ev > (3.0 / 25.0) and e_u1 <= 50.0 * sputter_te_ev
        th1 = (2.0 - math.exp(-3.5 / 1000.0)) / 4.5
        th2 = (2.0 - math.exp(-1.8 / 1000.0)) / 2.8
        nem, nec, cc, gp = 1.0e12, 1.0e16, 3.2e-13, 0.15
        for plte in (False, True):
            if plte:
                r1 = (nem * 1.2 * math.exp(-e_u1 / sputter_te_ev) * 5.2e7) * th1
                r2 = (nem * 1.0 * math.exp(-e_u2 / sputter_te_ev) * 2.1e7) * th2
                k1, k2 = (1.2 * 5.2e7) * th1, (1.0 * 2.1e7) * th2
            else:
                r1 = (nec * nem * (cc * 0.097 * (math.sqrt(sputter_te_ev) / e_u1) * math.exp(-e_u1 / sputter_te_ev) * gp)) * th1
                r2 = (nec * nem * (cc * 0.065 * (math.sqrt(sputter_te_ev) / e_u2) * math.exp(-e_u2 / sputter_te_ev) * gp)) * th2
                k1, k2 = (0.097 / e_u1) * th1, (0.065 / e_u2) * th2
            gc = millikan_g_cal(i1_5s, r1)
            te_rec = oes_boltzmann_Te(dE_ir, pass1_i_red_true(gc, k1, r1, k1), pass1_i_red_true(gc, k1, r2, k2))
            assert abs(te_rec - sputter_te_ev) < 1e-14

    kb_t_true = sm_use.KB_MEV_K * float(t_spot_true_K)
    assert float(dE_phonon_mev) <= 50.0 * kb_t_true
    n_bose = 1.0 / math.expm1(float(dE_phonon_mev) / kb_t_true)

    g_drift = max(1e-12, float(gamma_opt_drift))
    k_as, k_s = 1.37, 1.09
    raw_as = g_drift * k_as * n_bose
    raw_s = g_drift * k_s * (n_bose + 1.0)
    g_ram = millikan_g_cal(1.0, raw_as)
    i_as_red = pass1_i_red_true(g_ram, k_as, raw_as, k_as)
    i_s_red = pass1_i_red_true(g_ram, k_as, raw_s, k_s)
    t_rec_K = oes_boltzmann_Te(dE_phonon_mev, i_as_red, i_s_red) / sm_use.KB_MEV_K
    return {
        "sputter_anchor_te_eV": round(sputter_te_ev, 6) if sputter_te_ev is not None else None,
        "t_spot_true_K": float(t_spot_true_K),
        "t_spot_oes_K": float(t_rec_K),
        "abs_err_K": abs(float(t_rec_K) - float(t_spot_true_K)),
    }


class FourRailLockinBus:
    """AC-gekoppelter 4-Schienen-Lock-in-Transkonduktanz-Bus (S_1, S_2, S_3, S_4)."""

    def __init__(
        self,
        strips: list[CoIrQuartzStripNode],
        bus_cfg: dict | None = None,
        i_dc_mA: float | None = None,
        p_laser_cal_mW: float = 25.0,
    ):
        if len(strips) < 1:
            raise ValueError("FourRailLockinBus benoetigt mindestens einen CoIrQuartzStripNode.")
        self.strips = list(strips)
        self.sm = self.strips[0].sm
        self.bus_cfg = dict(DEFAULT_4RAIL_BUS_CFG if bus_cfg is None else {**DEFAULT_4RAIL_BUS_CFG, **bus_cfg})
        self.p_laser_cal_mW = float(p_laser_cal_mW)

        req_i_dc = float(self.strips[0].cfg["i_dc_default_mA"] if i_dc_mA is None else i_dc_mA)
        self.bank_i_dc_safe_max_mA = min(
            st.berechne_i_dc_safe_max_mA(p_laser_mW=self.p_laser_cal_mW) for st in self.strips
        )
        if bool(self.bus_cfg.get("auto_derate_i_dc", True)) and self.bank_i_dc_safe_max_mA > 0.0:
            self.i_dc_mA = min(req_i_dc, round(0.95 * self.bank_i_dc_safe_max_mA, 4))
        else:
            self.i_dc_mA = req_i_dc

        f_mod = float(self.bus_cfg["f_lockin_hz"])
        omega = 2.0 * math.pi * f_mod
        c_ser = 0.5 * float(self.bus_cfg["c_couple_leg_F"])
        self.x_cap_ohm = 1.0 / (omega * c_ser)
        r_in = float(self.bus_cfg["r_amp_in_ohm"])
        r_leak = float(self.bus_cfg["r_cap_leak_ohm"])
        cmrr_lin = 10.0 ** (-float(self.bus_cfg["cmrr_dB"]) / 20.0)
        bw = float(self.bus_cfg["lockin_bw_hz"])
        amp_nv = float(self.bus_cfg["amp_noise_nV_rtHz"])

        self.ac_gain_per_strip = []
        self.ac_phase_deg_per_strip = []
        self.dc_cm_gain_per_strip = []
        self.amp_noise_uV_rms = (amp_nv * math.sqrt(bw)) * 1e-3

        for st in self.strips:
            h_complex = r_in / complex(r_in + st.r_trans_ohm, -self.x_cap_ohm)
            self.ac_gain_per_strip.append(abs(h_complex))
            self.ac_phase_deg_per_strip.append(math.degrees(math.atan2(h_complex.imag, h_complex.real)))
            self.dc_cm_gain_per_strip.append((r_in / (r_in + 2.0 * r_leak)) * cmrr_lin)

        self.u_hel_ref_uV = 0.0
        self.g_trim_per_strip = [1.0] * len(self.strips)
        self.kalibriere_streifen_bank()

    def _lese_ac_gekoppelte_klemme_uV(
        self,
        strip_idx: int,
        meas_dict: dict,
        seebeck_extra_uV: float = 0.0,
        rng: np.random.Generator | None = None,
    ) -> dict:
        v_ep = float(meas_dict["v_ear_plus_V"]) + 0.5 * (float(seebeck_extra_uV) * 1e-6)
        v_em = float(meas_dict["v_ear_minus_V"]) - 0.5 * (float(seebeck_extra_uV) * 1e-6)
        v_diff_in_uV = (v_ep - v_em) * 1e6
        v_cm_in_V = 0.5 * (v_ep + v_em)

        ac_gain = self.ac_gain_per_strip[strip_idx]
        dc_cm_leak_uV = (v_cm_in_V * 1e6) * self.dc_cm_gain_per_strip[strip_idx]
        amp_n_uV = 0.0 if rng is None else float(rng.normal(0.0, self.amp_noise_uV_rms))
        i_dc_leak_pA = (v_cm_in_V / (2.0 * float(self.bus_cfg["r_cap_leak_ohm"]))) * 1e12

        return {
            "v_ac_out_uV": ac_gain * v_diff_in_uV + dc_cm_leak_uV + amp_n_uV,
            "dc_cm_leak_uV": dc_cm_leak_uV,
            "i_dc_leak_pA": i_dc_leak_pA,
        }

    def kalibriere_streifen_bank(self) -> dict:
        hel_amps = []
        for k, st in enumerate(self.strips):
            m45 = st.messe_streifen_puls(self.i_dc_mA, self.p_laser_cal_mW, ell=+1, sam_s3=+1.0, theta_pol_deg=45.0)
            m135 = st.messe_streifen_puls(self.i_dc_mA, self.p_laser_cal_mW, ell=+1, sam_s3=+1.0, theta_pol_deg=135.0)
            v45 = self._lese_ac_gekoppelte_klemme_uV(k, m45)["v_ac_out_uV"]
            v135 = self._lese_ac_gekoppelte_klemme_uV(k, m135)["v_ac_out_uV"]
            hel_amps.append(abs(0.5 * (v45 - v135)))

        self.u_hel_ref_uV = float(hel_amps[0])
        self.g_trim_per_strip = [(self.u_hel_ref_uV / amp) if amp > 1e-12 else 1.0 for amp in hel_amps]
        return {
            "i_dc_active_mA": self.i_dc_mA,
            "bank_i_dc_safe_max_mA": self.bank_i_dc_safe_max_mA,
            "u_hel_ref_uV": round(self.u_hel_ref_uV, 5),
            "g_trim_per_strip": [round(g, 6) for g in self.g_trim_per_strip],
        }

    def messe_streifen_3phasen_lockin(
        self,
        strip_idx: int,
        ell: int,
        sam_s3: float,
        p_laser_mW: float | None = None,
        mult_drift_factor: float = 1.0,
        seebeck_extra_uV: float = 0.0,
        beam_walk_dx_um: float = 0.0,
        t_wait_ms: float | None = None,
        rng: np.random.Generator | None = None,
    ) -> dict:
        st = self.strips[strip_idx]
        p_use = self.p_laser_cal_mW if p_laser_mW is None else float(p_laser_mW)
        tw_ms = float(self.bus_cfg["t_wait_ms"] if t_wait_ms is None else t_wait_ms)
        carry = st.berechne_rc_einschwing_restfehler(tw_ms)

        m_beth = st.messe_streifen_puls(
            self.i_dc_mA, p_use, +1, -1.0, 45.0, rng=rng,
            mult_drift_factor=mult_drift_factor, beam_walk_dx_um=beam_walk_dx_um,
        )
        m_45 = st.messe_streifen_puls(
            self.i_dc_mA, p_use, ell, sam_s3, 45.0, rng=rng,
            mult_drift_factor=mult_drift_factor, beam_walk_dx_um=beam_walk_dx_um,
        )
        m_135 = st.messe_streifen_puls(
            self.i_dc_mA, p_use, ell, sam_s3, 135.0, rng=rng,
            mult_drift_factor=mult_drift_factor, beam_walk_dx_um=beam_walk_dx_um,
        )

        ac_b = self._lese_ac_gekoppelte_klemme_uV(strip_idx, m_beth, seebeck_extra_uV, rng)
        ac_45 = self._lese_ac_gekoppelte_klemme_uV(strip_idx, m_45, seebeck_extra_uV, rng)
        ac_135 = self._lese_ac_gekoppelte_klemme_uV(strip_idx, m_135, seebeck_extra_uV, rng)

        v_b_eff = (1.0 - carry) * ac_b["v_ac_out_uV"]
        v_45_eff = (1.0 - carry) * ac_45["v_ac_out_uV"] + carry * v_b_eff
        v_135_eff = (1.0 - carry) * ac_135["v_ac_out_uV"] + carry * v_45_eff

        g_trim = self.g_trim_per_strip[strip_idx]
        return {
            "strip_id": st.strip_id,
            "v_dualpol_uV": 0.5 * (v_45_eff - v_135_eff) * g_trim,
            "v_beth_drift_uV": v_b_eff * g_trim,
            "dc_cm_leak_uV": max(abs(ac_45["dc_cm_leak_uV"]), abs(ac_135["dc_cm_leak_uV"])),
            "i_dc_leak_pA": ac_45["i_dc_leak_pA"],
            "rc_carryover_ratio": carry,
            "t_spot_true_K": m_45["t_spot_true_K"],
            "conservation_res_mev": max(m_45["conservation_res_mev"], m_135["conservation_res_mev"]),
        }

    def messe_dioden_kruemmung_2harm_uV(
        self,
        strip_idx: int,
        u_signal: float,
        alpha_dT_K: float = 14.0,
        h_dT_K: float = 2.0,
        mu_L_mev: float = 3.0,
    ) -> dict:
        st = self.strips[strip_idx]
        t0_k = float(st.cfg["t_sink_K"]) + 8.0
        l_act = float(st.cfg["spot_diam_m"]) * 6.0
        st.solver.alpha = 5.0
        ac_gain = self.ac_gain_per_strip[strip_idx]
        g_trim = self.g_trim_per_strip[strip_idx]

        def _rho_ac_uV(dT_val: float) -> float:
            t_l = max(20.0, t0_k - 0.5 * dT_val)
            t_r = max(20.0, t0_k + 0.5 * dT_val)
            res = st.solver.loese_selbstkonsistentes_system(
                T_L=t_l, T_R=t_r, mu_L=mu_L_mev, ed_shift=st.eps_d_mev
            )
            sgn_tot = float(st.quartz_chirality) * float(st.m_z)
            br = self.sm.berechne_quantenport_landauer_bruecke(
                res["I_s_mev"], st.solver.d_atomic, chiral_sign=sgn_tot, helicity_sign=1.0, ist_hexagonal=True
            )
            e_ishe = (
                (st.theta_sh_eff / st.sigma_eff)
                * br["j_spin_landauer_G0"]
                * st.eta_spin
                * st.zeta_sml
                * st.stack_spin_injection_factor
                * st.m_z_retention
            )
            return (e_ishe * l_act * 1e6) * ac_gain * g_trim

        r0 = _rho_ac_uV(alpha_dT_K)
        rp = _rho_ac_uV(alpha_dT_K + h_dT_K * float(u_signal))
        rm = _rho_ac_uV(alpha_dT_K - h_dT_K * float(u_signal))
        return {
            "rho_center_uV": r0,
            "diff1_lin_uV": 0.5 * (rp - rm),
            "diff2_quad_uV": rp - 2.0 * r0 + rm,
        }

    def messe_4schienen_zyklus(
        self,
        strip_inputs: list[dict],
        routing_W_4xN: np.ndarray | None = None,
        gamma_env: float = 1.0,
        seebeck_extra_uV: float = 0.0,
        beam_walk_dx_um: float = 0.0,
        t_wait_ms: float | None = None,
        verify_sputter_oes: bool = False,
        rng: np.random.Generator | None = None,
    ) -> dict:
        n_st = len(self.strips)
        if len(strip_inputs) != n_st:
            raise ValueError(f"Erwarte {n_st} strip_inputs, erhalten: {len(strip_inputs)}")

        if routing_W_4xN is None:
            if n_st != 4:
                raise ValueError("Ohne routing_W_4xN benoetigt der Bus genau 4 Streifen.")
            W_mat = np.eye(4, dtype=float)
        else:
            W_mat = np.asarray(routing_W_4xN, dtype=float)
            if W_mat.shape != (4, n_st):
                raise ValueError(f"routing_W_4xN muss Form (4, {n_st}) haben.")

        ch_results = []
        v_strip_vec = np.zeros(n_st, dtype=float)
        max_cm_leak_uV, max_i_leak_pA, max_cons_res = 0.0, 0.0, 0.0

        for k, sinp in enumerate(strip_inputs):
            scale_k = float(gamma_env) * float(sinp.get("scale", 1.0))
            p_k = sinp.get("p_laser_mW", self.p_laser_cal_mW)
            res_k = self.messe_streifen_3phasen_lockin(
                k,
                ell=int(sinp.get("ell", +1)),
                sam_s3=float(sinp.get("s3", +1.0)),
                p_laser_mW=p_k,
                mult_drift_factor=scale_k,
                seebeck_extra_uV=seebeck_extra_uV,
                beam_walk_dx_um=beam_walk_dx_um,
                t_wait_ms=t_wait_ms,
                rng=rng,
            )
            ch_results.append(res_k)
            v_strip_vec[k] = res_k["v_dualpol_uV"]
            max_cm_leak_uV = max(max_cm_leak_uV, res_k["dc_cm_leak_uV"])
            max_i_leak_pA = max(max_i_leak_pA, abs(res_k["i_dc_leak_pA"]))
            max_cons_res = max(max_cons_res, res_k["conservation_res_mev"])

        rails_raw_uV = W_mat @ v_strip_vec
        s1_uV, s2_uV, s3_uV, s4_uV = (float(rails_raw_uV[r]) for r in range(4))

        oes_info = messe_quarz_spot_stokes_antistokes(
            self.sm,
            t_spot_true_K=ch_results[-1]["t_spot_true_K"],
            gamma_opt_drift=max(1e-9, abs(s4_uV) / max(1e-12, self.u_hel_ref_uV)),
            dE_phonon_mev=float(self.bus_cfg["quartz_raman_mode_mev"]),
            verify_sputter_oes_anchor=verify_sputter_oes,
        )
        creep_checks = [
            st.pruefe_sot_thermo_creep_waechter(self.i_dc_mA, p_laser_mW=self.p_laser_cal_mW)
            for st in self.strips
        ]
        all_creep_safe = all(c["creep_safe"] for c in creep_checks)
        min_delta_mag = min(c["delta_mag_barrier"] for c in creep_checks)

        guard_uV = float(self.bus_cfg["mz_collapse_guard_min"]) * self.u_hel_ref_uV
        g_cal = millikan_g_cal(self.u_hel_ref_uV, abs(s4_uV), guard_min=guard_uV)
        spectator_scale_est = abs(s4_uV) / self.u_hel_ref_uV

        s1_norm = pass1_i_red_true(g_cal, 1.0, s1_uV, 1.0) / self.u_hel_ref_uV
        s2_norm = pass1_i_red_true(g_cal, 1.0, s2_uV, 1.0) / self.u_hel_ref_uV
        s3_norm = pass1_i_red_true(g_cal, 1.0, s3_uV, 1.0) / self.u_hel_ref_uV
        s4_norm = pass1_i_red_true(g_cal, 1.0, abs(s4_uV), 1.0) / self.u_hel_ref_uV

        rc_carry = ch_results[0]["rc_carryover_ratio"]
        return {
            "i_dc_active_mA": self.i_dc_mA,
            "rails_raw_uV": [round(s1_uV, 6), round(s2_uV, 6), round(s3_uV, 6), round(s4_uV, 6)],
            "rails_norm": [round(s1_norm, 6), round(s2_norm, 6), round(s3_norm, 6), round(s4_norm, 6)],
            "s1_plus_s2": round(s1_norm + s2_norm, 6),
            "s1_minus_s2": round(s1_norm - s2_norm, 6),
            "g_cal_factor": round(g_cal, 6),
            "spectator_scale_est": round(spectator_scale_est, 6),
            "t_spot_oes_K": round(oes_info["t_spot_oes_K"], 4),
            "oes_spot_err_K": oes_info["abs_err_K"],
            "all_creep_safe": all_creep_safe,
            "min_delta_mag": round(min_delta_mag, 3),
            "settling_ok": bool(rc_carry < 1e-4),
            "rc_carryover_ratio": rc_carry,
            "max_dc_cm_leak_uV": max_cm_leak_uV,
            "max_dc_leak_current_pA": max_i_leak_pA,
            "max_kb_cons_res_mev": max_cons_res,
            "strip_channels": ch_results,
        }

    @staticmethod
    def rekonstruiere_4basis_gewichte(rails_vec_4) -> np.ndarray:
        return INV_M_4RAILS_TOMO @ np.asarray(rails_vec_4, dtype=float).reshape(4)


# =============================================================================
# TEIL III: SELBSTTESTS, 4-PANEL-DASHBOARDS & CLI (100 % EIGENSTAENDIG)
# =============================================================================
def fuehre_schritt1_einzelstreifen_pruefung_aus(cfg: dict | None = None) -> dict:
    cfg_base = dict(DEFAULT_STRIP_CFG if cfg is None else cfg)
    sm = _self_module()
    kobalt = dict(KOBALT_BILAYER_REFERENZ)
    sha0 = _self_sha256()

    node_d = CoIrQuartzStripNode(0, m_z=+1, eps_d_mev=-135.0, cfg=cfg_base, sm_mod=sm, kobalt_prop=kobalt)
    i_dc_nom = float(cfg_base["i_dc_default_mA"])
    i_dc_safe_max = node_d.berechne_i_dc_safe_max_mA(p_laser_mW=25.0)
    creep_nom = node_d.pruefe_sot_thermo_creep_waechter(i_dc_nom, p_laser_mW=25.0)
    assert node_d.magnet_free_oop_stable and creep_nom["creep_safe"]

    cfg_l = {**cfg_base, "quartz_chirality": -1}
    cfg_g = {**cfg_base, "quartz_chirality": 0}
    node_l = CoIrQuartzStripNode(1, m_z=+1, eps_d_mev=-135.0, cfg=cfg_l, sm_mod=sm, kobalt_prop=kobalt)
    node_g = CoIrQuartzStripNode(2, m_z=+1, eps_d_mev=-135.0, cfg=cfg_g, sm_mod=sm, kobalt_prop=kobalt)

    m_d = node_d.messe_streifen_puls(i_dc_nom, 25.0, ell=+1, sam_s3=+1.0, theta_pol_deg=45.0)
    m_l = node_l.messe_streifen_puls(i_dc_nom, 25.0, ell=+1, sam_s3=+1.0, theta_pol_deg=45.0)
    m_g = node_g.messe_streifen_puls(i_dc_nom, 25.0, ell=+1, sam_s3=+1.0, theta_pol_deg=45.0)
    assert abs(m_d["v_chiral_true_uV"] + m_l["v_chiral_true_uV"]) < 1e-12
    assert m_g["v_chiral_true_uV"] == 0.0 and m_g["v_achiral_drift_uV"] > 50.0

    cfg_inv = {**cfg_base, "stack_order": "quartz_ir_co"}
    node_inv = CoIrQuartzStripNode(3, m_z=+1, eps_d_mev=-135.0, cfg=cfg_inv, sm_mod=sm, kobalt_prop=kobalt)
    m_inv = node_inv.messe_streifen_puls(i_dc_nom, 25.0, ell=+1, sam_s3=+1.0, theta_pol_deg=45.0)
    assert abs(m_inv["v_chiral_true_uV"]) < 0.08 * abs(m_d["v_chiral_true_uV"])

    tol_scales = (1.000, 1.010, 0.990, 1.004)
    four_strips = [
        CoIrQuartzStripNode(k, m_z=(+1 if k != 2 else -1), eps_d_mev=-135.0,
                            cfg=cfg_base, sm_mod=sm, kobalt_prop=kobalt, thickness_scale=sc)
        for k, sc in enumerate(tol_scales)
    ]
    cm_conflict = analysiere_galvanischen_reihenschluss_konflikt(four_strips, i_dc_mA=i_dc_nom)
    assert cm_conflict["requires_ac_4rail_isolation"]

    b_mT = np.linspace(-100.0, 100.0, 101)
    cfg_epi15 = {**cfg_base, "fabrication_mode": "epitaxial_hcp", "d_co_m": 1.5e-9}
    cfg_spu15 = {**cfg_base, "fabrication_mode": "sputtered_poly", "d_co_m": 1.5e-9}
    nd_epi15 = CoIrQuartzStripNode(4, m_z=+1, eps_d_mev=-135.0, cfg=cfg_epi15, sm_mod=sm, kobalt_prop=kobalt)
    nd_spu15 = CoIrQuartzStripNode(5, m_z=+1, eps_d_mev=-135.0, cfg=cfg_spu15, sm_mod=sm, kobalt_prop=kobalt)

    rng_b = np.random.default_rng(20261221)

    def _loop(nd_obj):
        dn, up = [], []
        st = +1
        for bv in reversed(b_mT):
            dz = nd_obj.domaenen_zustand(float(bv) * 1e-3, initial_m_z=st)
            v = dz["m_z_mean"] + (float(rng_b.normal(0.0, dz["barkhausen_sigma"])) if dz["barkhausen_sigma"] > 0 else 0.0)
            if nd_obj.magnet_free_oop_stable:
                st = +1 if dz["m_z_mean"] >= 0 else -1
            dn.append(float(np.clip(v, -1.0, 1.0)))
        dn = np.array(list(reversed(dn)))
        st = -1
        for bv in b_mT:
            dz = nd_obj.domaenen_zustand(float(bv) * 1e-3, initial_m_z=st)
            v = dz["m_z_mean"] + (float(rng_b.normal(0.0, dz["barkhausen_sigma"])) if dz["barkhausen_sigma"] > 0 else 0.0)
            if nd_obj.magnet_free_oop_stable:
                st = +1 if dz["m_z_mean"] >= 0 else -1
            up.append(float(np.clip(v, -1.0, 1.0)))
        return dn, np.array(up)

    h_spu10 = _loop(node_d)
    h_epi15 = _loop(nd_epi15)
    h_spu15 = _loop(nd_spu15)

    idc_arr = np.linspace(0.0, 25.0, 51)
    cr_spu10 = np.array([node_d.pruefe_sot_thermo_creep_waechter(float(im))["delta_mag_barrier"] for im in idc_arr])
    cr_epi15 = np.array([nd_epi15.pruefe_sot_thermo_creep_waechter(float(im))["delta_mag_barrier"] for im in idc_arr])

    s3_arr = np.linspace(-1.0, 1.0, 17)
    en_d = np.array([node_d.messe_streifen_puls(i_dc_nom, 25.0, +1, float(s), 45.0)["v_chiral_true_uV"] for s in s3_arr])
    en_l = np.array([node_l.messe_streifen_puls(i_dc_nom, 25.0, +1, float(s), 45.0)["v_chiral_true_uV"] for s in s3_arr])
    en_g = np.array([node_g.messe_streifen_puls(i_dc_nom, 25.0, +1, float(s), 45.0)["v_chiral_true_uV"] for s in s3_arr])
    en_inv = np.array([node_inv.messe_streifen_puls(i_dc_nom, 25.0, +1, float(s), 45.0)["v_chiral_true_uV"] for s in s3_arr])

    assert _self_sha256() == sha0

    return {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "status": "SCHRITT_1_CO_IR_STRIP_NODE_STANDALONE_OK",
        "sha256_guard": {"standalone_module_sha256": sha0},
        "reference_strip_1nm_sputter_0T": {
            "fabrication_mode": node_d.fab_mode,
            "stack_order": node_d.stack_order,
            "quartz_chirality": node_d.quartz_chirality,
            "d_co_nm": round(node_d.d_co_nm, 3),
            "d_ir_nm": round(node_d.d_ir_nm, 3),
            "d_srt_nm": round(node_d.d_srt_nm, 3),
            "k_eff_kJ_m3": round(node_d.k_eff_J_m3 / 1e3, 2),
            "b_coercive_mT": round(node_d.b_coercive_T * 1e3, 2),
            "r_long_ohm": round(node_d.r_strip_ohm, 3),
            "r_trans_hall_ohm": round(node_d.r_trans_ohm, 3),
            "ir_current_share_pct": round(node_d.ir_current_share * 100.0, 2),
            "theta_sh_eff": round(node_d.theta_sh_eff, 5),
            "tau_thermal_rc_ms": round(node_d.tau_th_s * 1e3, 4),
            "noise_trans_hall_nV_rtHz": round(node_d.v_noise_trans_rms_V * 1e9, 4),
            "noise_long_nV_rtHz": round(node_d.v_noise_long_rms_V * 1e9, 4),
            "i_dc_nominal_mA": i_dc_nom,
            "i_dc_safe_max_mA": i_dc_safe_max,
            "delta_mag_at_nominal": creep_nom["delta_mag_barrier"],
            "v_ishe_hel_uV": round(m_d["v_chiral_true_uV"], 4),
        },
        "zcut_enantiomer_and_stack_checks": {
            "d_quartz_uV": round(m_d["v_chiral_true_uV"], 4),
            "l_quartz_uV": round(m_l["v_chiral_true_uV"], 4),
            "amorphous_sio2_glass_uV": round(m_g["v_chiral_true_uV"], 4),
            "inverted_quartz_ir_co_uV": round(m_inv["v_chiral_true_uV"], 4),
            "inverted_stack_attenuation_pct": round((1.0 - abs(m_inv["v_chiral_true_uV"] / m_d["v_chiral_true_uV"])) * 100.0, 2),
        },
        "galvanic_series_clash_diagnosis": cm_conflict,
        "_plot": {
            "b_mT": b_mT, "h_spu10": h_spu10, "h_epi15": h_epi15, "h_spu15": h_spu15,
            "idc_arr": idc_arr, "cr_spu10": cr_spu10, "cr_epi15": cr_epi15, "i_safe": i_dc_safe_max,
            "s3_arr": s3_arr, "en_d": en_d, "en_l": en_l, "en_g": en_g, "en_inv": en_inv,
            "cm_volts_mV": [st.dc_arbeitspunkt(i_dc_nom)["v_cm_mid_V"] * 1e3 for st in four_strips],
            "ishe_uV": abs(m_d["v_chiral_true_uV"]),
        },
    }


def fuehre_schritt2_vier_schienen_pruefung_aus(cfg: dict | None = None) -> dict:
    cfg_base = dict(DEFAULT_STRIP_CFG if cfg is None else cfg)
    sm = _self_module()
    kobalt = dict(KOBALT_BILAYER_REFERENZ)
    sha0 = _self_sha256()

    tol_scales = (1.000, 1.010, 0.990, 1.004)
    strips_4 = [
        CoIrQuartzStripNode(k, m_z=+1, eps_d_mev=-135.0, cfg=cfg_base,
                            sm_mod=sm, kobalt_prop=kobalt, thickness_scale=sc)
        for k, sc in enumerate(tol_scales)
    ]
    galvanic_clash = analysiere_galvanischen_reihenschluss_konflikt(
        strips_4, i_dc_mA=float(cfg_base["i_dc_default_mA"])
    )
    bus = FourRailLockinBus(strips_4, i_dc_mA=float(cfg_base["i_dc_default_mA"]))
    assert np.linalg.matrix_rank(M_4RAILS_TOMO) == 4 and abs(np.linalg.det(M_4RAILS_TOMO) + 8.0) < 1e-12

    p_prob_true = np.array([0.62, 0.11, 0.19, 0.08], dtype=float)
    spectator_w = 7.40
    s_ideal_norm = M_4RAILS_TOMO @ p_prob_true

    inputs_tomo = []
    for r_idx in range(4):
        val_r = float(s_ideal_norm[r_idx]) * spectator_w
        if abs(val_r) < 1e-12:
            inputs_tomo.append({"ell": +1, "s3": -1.0, "scale": 1.0})
        elif val_r > 0:
            inputs_tomo.append({"ell": +1, "s3": +1.0, "scale": abs(val_r)})
        else:
            inputs_tomo.append({"ell": -1, "s3": -1.0, "scale": abs(val_r)})

    bus_out = bus.messe_4schienen_zyklus(
        inputs_tomo, gamma_env=0.64, seebeck_extra_uV=85.0, t_wait_ms=15.0, verify_sputter_oes=True
    )
    assert bus_out["max_dc_cm_leak_uV"] < 1e-4
    assert bus_out["max_dc_leak_current_pA"] < 100.0
    assert bus_out["all_creep_safe"] and bus_out["settling_ok"]
    assert bus_out["oes_spot_err_K"] < 1e-12

    p_rec_norm = bus.rekonstruiere_4basis_gewichte(bus_out["rails_norm"])
    max_tomo_rec_err = float(np.max(np.abs(p_rec_norm - p_prob_true)))
    assert max_tomo_rec_err < 1e-5

    gamma_sweep = np.linspace(0.25, 1.20, 20)
    rng_bus = np.random.default_rng(20261221)
    err_uncal_sum, err_cal_sum, err_cal_dif = [], [], []
    sum_true = float(s_ideal_norm[0] + s_ideal_norm[1])
    dif_true = float(s_ideal_norm[0] - s_ideal_norm[1])

    for gv in gamma_sweep:
        bo = bus.messe_4schienen_zyklus(
            inputs_tomo, gamma_env=float(gv), seebeck_extra_uV=65.0, t_wait_ms=15.0, rng=rng_bus
        )
        raw_s12_uncal = (bo["rails_raw_uV"][0] + bo["rails_raw_uV"][1]) / (bus.u_hel_ref_uV * spectator_w)
        err_uncal_sum.append(abs(raw_s12_uncal - sum_true))
        err_cal_sum.append(abs(bo["s1_plus_s2"] - sum_true))
        err_cal_dif.append(abs(bo["s1_minus_s2"] - dif_true))

    assert max(err_cal_sum) < 0.005 and max(err_cal_dif) < 0.005

    cfg_bad15 = {
        **cfg_base,
        "fabrication_mode": "sputtered_poly",
        "d_co_m": 1.5e-9,
        "b_ext_tesla": 0.0,
        "enforce_multidomain_collapse": True,
    }
    strips_bad = [
        CoIrQuartzStripNode(k, m_z=+1, eps_d_mev=-135.0, cfg=cfg_bad15, sm_mod=sm, kobalt_prop=kobalt)
        for k in range(4)
    ]
    bus_bad = FourRailLockinBus(strips_bad, i_dc_mA=bus.i_dc_mA)
    bus_bad.u_hel_ref_uV = bus.u_hel_ref_uV
    bus_bad.g_trim_per_strip = [1.0] * 4
    s4_bad_uV = abs(bus_bad.messe_streifen_3phasen_lockin(3, ell=+1, sam_s3=+1.0)["v_dualpol_uV"])
    bad15_s4_pct = 100.0 * s4_bad_uV / max(1e-12, bus.u_hel_ref_uV)
    collapse_blocked = False
    try:
        bus_bad.messe_4schienen_zyklus([{"ell": +1, "s3": +1.0, "scale": 1.0}] * 4)
    except ZeroDivisionError:
        collapse_blocked = True
    assert collapse_blocked

    tw_grid = np.linspace(0.5, 18.0, 36)
    tw_errs_uV = [
        abs(
            bus.messe_4schienen_zyklus(
                inputs_tomo, gamma_env=1.0, seebeck_extra_uV=85.0, t_wait_ms=float(tw)
            )["rails_norm"][0]
            - s_ideal_norm[0]
        )
        * bus.u_hel_ref_uV
        for tw in tw_grid
    ]

    assert _self_sha256() == sha0

    return {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "status": "SCHRITT_2_FOUR_RAIL_LOCKIN_BUS_STANDALONE_OK",
        "sha256_guard": {"standalone_module_sha256": sha0},
        "ac_coupling_vs_galvanic_clash": {
            "bank_i_dc_safe_max_mA": round(bus.bank_i_dc_safe_max_mA, 4),
            "active_bus_i_dc_mA": bus.i_dc_mA,
            "galvanic_cm_clash_uV": galvanic_clash["sputter_1pct_cm_spread_uV"],
            "galvanic_leak_current_mA": galvanic_clash["galvanic_series_leak_current_mA"],
            "ac_bus_residual_cm_leak_uV": bus_out["max_dc_cm_leak_uV"],
            "ac_bus_dc_leak_current_pA": round(bus_out["max_dc_leak_current_pA"], 6),
            "factory_g_trim_1pct_strips": [round(g, 6) for g in bus.g_trim_per_strip],
            "u_hel_ref_ac_uV": round(bus.u_hel_ref_uV, 4),
        },
        "four_rail_rank4_tomography_check": {
            "matrix_rank": int(np.linalg.matrix_rank(M_4RAILS_TOMO)),
            "matrix_det": round(float(np.linalg.det(M_4RAILS_TOMO)), 4),
            "true_basis_weights": [round(float(x), 5) for x in p_prob_true],
            "recovered_basis_weights": [round(float(x), 5) for x in p_rec_norm],
            "max_basis_recovery_err": round(max_tomo_rec_err, 8),
            "spectator_rail4_est": bus_out["spectator_scale_est"],
            "t_spot_oes_K": bus_out["t_spot_oes_K"],
            "oes_spot_err_K": bus_out["oes_spot_err_K"],
            "multidomain_1p5nm_collapse_blocked": collapse_blocked,
        },
        "noisy_1Hz_drift_sweep_summary": {
            "max_cal_sum_S1_plus_S2_err": round(float(max(err_cal_sum)), 6),
            "max_cal_diff_S1_minus_S2_err": round(float(max(err_cal_dif)), 6),
            "max_uncal_sum_err": round(float(max(err_uncal_sum)), 4),
        },
        "_plot2": {
            "galvanic_clash_uV": galvanic_clash["sputter_1pct_cm_spread_uV"],
            "galvanic_leak_mA": galvanic_clash["galvanic_series_leak_current_mA"],
            "ac_cm_leak_uV": max(1e-10, bus_out["max_dc_cm_leak_uV"]),
            "ac_leak_pA": bus_out["max_dc_leak_current_pA"],
            "u_hel_uV": bus.u_hel_ref_uV,
            "g_trim": list(bus.g_trim_per_strip),
            "p_prob_true": p_prob_true,
            "p_rec_norm": p_rec_norm,
            "gamma_sweep": gamma_sweep,
            "err_uncal_sum": np.array(err_uncal_sum, dtype=float),
            "err_cal_sum": np.array(err_cal_sum, dtype=float),
            "err_cal_dif": np.array(err_cal_dif, dtype=float),
            "tw_grid": tw_grid,
            "tw_errs_uV": np.array(tw_errs_uV, dtype=float),
            "noise_floor_uV": math.hypot(strips_4[0].v_noise_trans_rms_V * 1e6, bus.amp_noise_uV_rms),
            "collapse_guard_pct": float(bus.bus_cfg["mz_collapse_guard_min"]) * 100.0,
            "bad15_s4_pct": bad15_s4_pct,
        },
    }


def erstelle_schritt1_dashboard(rep: dict, out_png: str):
    p = rep["_plot"]
    rf = rep["reference_strip_1nm_sputter_0T"]
    gc = rep["galvanic_series_clash_diagnosis"]

    fig, axes = plt.subplots(2, 2, figsize=(14.6, 9.5), dpi=150)
    fig.patch.set_facecolor("#0B132B")
    fig.suptitle(
        f"Standalone Schritt 1 (`co_ir_strip_node_standalone.py`): Z-Cut-Quarz-Einzelstreifen & Spinmodul-NEGF "
        f"[R_long={rf['r_long_ohm']:.1f} Ω, R_quer={rf['r_trans_hall_ohm']:.1f} Ω]",
        color="#00F5D4", fontsize=10.8, fontweight="bold", y=0.978,
    )
    for ax in axes.flat:
        ax.set_facecolor("#050A14")
        ax.tick_params(colors="#E0E1DD", labelsize=8.4)
        ax.grid(True, ls=":", alpha=0.65, color="#1C2541")
        for sp_e in ax.spines.values():
            sp_e.set_color("#2B3A67")

    axes[0, 0].plot(p["s3_arr"], p["en_d"], "o-", color="#00F5D4", lw=2.0, ms=4.2, label="Z-Cut D-Quarz (+1): Quarz / Co / Ir")
    axes[0, 0].plot(p["s3_arr"], p["en_l"], "s--", color="#4CC9F0", lw=1.9, ms=4.0, label="Z-Cut L-Quarz (-1): Vorzeichenspiegelung")
    axes[0, 0].plot(p["s3_arr"], p["en_inv"], "^-.", color="#FFD166", lw=1.8, ms=4.0, label="Invertierter Stapel (Quarz / Ir / Co)")
    axes[0, 0].plot(p["s3_arr"], p["en_g"], ":", color="#F72585", lw=2.0, label="Achirales Quarzglas (SiO₂-Nullprobe ≡ 0 µV)")
    axes[0, 0].axvline(-1.0, color="#70E000", ls=":", lw=1.1, label="Beth-Nullpunkt (ℓ=+1, s₃=-1 → J_z=0)")
    axes[0, 0].axhline(0.0, color="#2B3A67", lw=0.9)
    axes[0, 0].set_title("A. Z-Cut-(0001)-Enantiomer-Spiegelung & Schichtfolge-Wächter", color="#90E0EF", fontsize=9.9)
    axes[0, 0].set_xlabel("Photonenspin s₃ ∈ [-1, +1] bei OAM ℓ = +1", color="#E0E1DD")
    axes[0, 0].set_ylabel("Chiraler ISHE-Spannungshub [µV]", color="#E0E1DD")
    axes[0, 0].legend(loc="upper left", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.0)

    bm = p["b_mT"]
    axes[0, 1].plot(bm, p["h_epi15"][0], "-", color="#00F5D4", lw=1.9, label="1.5 nm Gezüchtet (OOP stabil)")
    axes[0, 1].plot(bm, p["h_epi15"][1], "--", color="#00F5D4", lw=1.4)
    axes[0, 1].plot(bm, p["h_spu10"][0], "-", color="#FFD166", lw=2.0, label=f"{rf['d_co_nm']:.2f} nm Gesputtert (B_c = ±{rf['b_coercive_mT']:.1f} mT)")
    axes[0, 1].plot(bm, p["h_spu10"][1], "--", color="#FFD166", lw=1.4)
    axes[0, 1].plot(bm, p["h_spu15"][0], "-", color="#F72585", lw=1.4, label="1.5 nm Gesputtert (Labyrinth-Domänen)")
    axes[0, 1].axvline(0.0, color="#90E0EF", ls=":", lw=1.0)
    axes[0, 1].set_ylim(-1.18, 1.28)
    axes[0, 1].set_title("B. Wächter 1: Eindomänen-Remanenz (0 T) vs. Labyrinth-Zerfall", color="#90E0EF", fontsize=9.9)
    axes[0, 1].set_xlabel("Externes Magnetfeld B_ext [mT]", color="#E0E1DD")
    axes[0, 1].set_ylabel("Normierte OOP-Magnetisierung m_z", color="#E0E1DD")
    axes[0, 1].legend(loc="upper left", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.1)

    axes[1, 0].plot(p["idc_arr"], p["cr_epi15"], "-", color="#00F5D4", lw=2.1, label="1.5 nm Gezüchtet (MBE)")
    axes[1, 0].plot(p["idc_arr"], p["cr_spu10"], "-", color="#FFD166", lw=2.1, label=f"{rf['d_co_nm']:.2f} nm Gesputtert (I_safe = {p['i_safe']:.2f} mA)")
    axes[1, 0].axhline(34.0, color="#70E000", ls=":", lw=1.3, label="Arrhenius-Schwelle Δ_min = 34.0")
    axes[1, 0].axvline(p["i_safe"], color="#F72585", ls="--", lw=1.2, label=f"Sichere Grenze {p['i_safe']:.2f} mA")
    axes[1, 0].set_title("C. Wächter 2: SOT-/Thermo-Creep Δ_mag(I_DC, T_spot) bei 0 T", color="#90E0EF", fontsize=9.9)
    axes[1, 0].set_xlabel("Lateraler Gleichstrom I_DC [mA]", color="#E0E1DD")
    axes[1, 0].set_ylabel("Stabilitätsbarriere Δ_mag = E_b / (k_B T_spot)", color="#E0E1DD")
    axes[1, 0].legend(loc="upper right", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.1)

    idx4 = np.arange(4)
    cm_diff_uV = (np.array(p["cm_volts_mV"]) - np.min(p["cm_volts_mV"])) * 1e3
    axes[1, 1].bar(idx4 - 0.17, cm_diff_uV, width=0.34, color="#F72585",
                   label=f"DC-Gleichtakt-Versatz ±1% Dicke (bis {gc['sputter_1pct_cm_spread_uV']:.0f} µV)")
    axes[1, 1].bar(idx4 + 0.17, [p["ishe_uV"]] * 4, width=0.34, color="#00F5D4",
                   label=f"Nutzbares ISHE-Quersignal ({p['ishe_uV']:.1f} µV)")
    axes[1, 1].set_yscale("log")
    axes[1, 1].set_ylim(10.0, 1.0e5)
    axes[1, 1].set_xticks(idx4)
    axes[1, 1].set_xticklabels(["Streifen 1\n(100.0%)", "Streifen 2\n(101.0%)", "Streifen 3\n(99.0%)", "Streifen 4\n(100.4%)"])
    axes[1, 1].set_title(f"D. Hall-Klemmen-Diagnose ({gc['cm_to_signal_ratio']:.0f}:1 DC-Gleichtakt)", color="#90E0EF", fontsize=9.8)
    axes[1, 1].set_ylabel("Spannung an Hall-Ohren [µV, log-Skala]", color="#E0E1DD")
    axes[1, 1].legend(loc="upper right", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.0)

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.955])
    fig.savefig(out_png, dpi=150)
    plt.close(fig)


def erstelle_schritt2_dashboard(rep2: dict, out_png: str):
    p2 = rep2["_plot2"]
    ac = rep2["ac_coupling_vs_galvanic_clash"]
    tm = rep2["four_rail_rank4_tomography_check"]
    sw = rep2["noisy_1Hz_drift_sweep_summary"]

    fig, axes = plt.subplots(2, 2, figsize=(14.6, 9.5), dpi=150)
    fig.patch.set_facecolor("#0B132B")
    fig.suptitle(
        f"Standalone Schritt 2 (`FourRailLockinBus`): AC-4-Schienen-Entkopplung, Rang-4-Tomographie & OES-Normierung "
        f"[I_DC={ac['active_bus_i_dc_mA']:.3f} mA, U_hel={ac['u_hel_ref_ac_uV']:.2f} µV]",
        color="#00F5D4", fontsize=10.7, fontweight="bold", y=0.978,
    )
    for ax in axes.flat:
        ax.set_facecolor("#050A14")
        ax.tick_params(colors="#E0E1DD", labelsize=8.4)
        ax.grid(True, ls=":", alpha=0.65, color="#1C2541")
        for sp_e in ax.spines.values():
            sp_e.set_color("#2B3A67")

    cats = ["Galvanischer\nGleichtakt (±1%)", "AC-Nutzsignal\nU_hel (400 Hz)", "AC-Bus DC-Restleck\n(2.2 µF + 110 dB)"]
    vals = [max(1e-10, p2["galvanic_clash_uV"]), max(1e-10, p2["u_hel_uV"]), max(1e-10, p2["ac_cm_leak_uV"])]
    cols = ["#F72585", "#00F5D4", "#70E000"]
    bars = axes[0, 0].bar(np.arange(3), vals, width=0.52, color=cols)
    axes[0, 0].set_yscale("log")
    axes[0, 0].set_ylim(1e-8, 1e6)
    axes[0, 0].set_xticks(np.arange(3))
    axes[0, 0].set_xticklabels(cats)
    for b_rect, val in zip(bars, vals):
        axes[0, 0].text(
            b_rect.get_x() + 0.5 * b_rect.get_width(), val * 1.9,
            f"{val:.2e} µV" if val < 0.01 else f"{val:.1f} µV",
            ha="center", va="bottom", color="#E0E1DD", fontsize=8.0, fontweight="bold",
        )
    axes[0, 0].set_title(
        f"A. Gleichtakt-Trennung: {p2['galvanic_leak_mA']:.3f} mA Querleck → {p2['ac_leak_pA']:.1f} pA",
        color="#90E0EF", fontsize=9.6,
    )
    axes[0, 0].set_ylabel("Spannungspegel am Bus [µV, log-Skala]", color="#E0E1DD")

    idx_b = np.arange(4)
    axes[0, 1].bar(idx_b - 0.17, p2["p_prob_true"], width=0.33, color="#FFD166", label="Wahre Basisgewichte p_ij")
    axes[0, 1].bar(
        idx_b + 0.17, p2["p_rec_norm"], width=0.33, color="#00F5D4",
        label=f"Aus S_1..S_4 rekonstruiert (max |Δ| = {tm['max_basis_recovery_err']:.1e})",
    )
    axes[0, 1].set_xticks(idx_b)
    axes[0, 1].set_xticklabels(["p_00\n|+1,+1⟩", "p_01\n|+1,-1⟩_Beth", "p_10\n|-1,+1⟩_Beth", "p_11\n|-1,-1⟩"])
    axes[0, 1].set_ylim(0.0, 0.82)
    axes[0, 1].set_title("B. Rang-4-Schieneninversion & Schiene-4-OES-Zuschauernormierung", color="#90E0EF", fontsize=9.8)
    axes[0, 1].set_ylabel("Normiertes Zustandsgewicht", color="#E0E1DD")
    axes[0, 1].legend(loc="upper left", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.2)

    gs = p2["gamma_sweep"] * 100.0
    guard_pct = float(p2.get("collapse_guard_pct", 15.0))
    bad15_pct = float(p2.get("bad15_s4_pct", 3.05))
    axes[1, 0].axvspan(0.0, guard_pct, color="#F72585", alpha=0.20, label=f"S₄-Kollapssperre (<{guard_pct:.0f}%)")
    axes[1, 0].axvline(guard_pct, color="#F72585", ls=":", lw=1.3)
    axes[1, 0].axvline(bad15_pct, color="#FFD166", ls="--", lw=1.4, label=f"1.5-nm-Labyrinth ({bad15_pct:.1f}%)")
    axes[1, 0].semilogy(gs, np.maximum(1e-7, p2["err_uncal_sum"]), "s--", color="#F72585", lw=1.8, ms=4.2,
                        label=f"Ohne S₄-Normierung |Δ(S₁+S₂)| (bis {sw['max_uncal_sum_err']:.3f})")
    axes[1, 0].semilogy(gs, np.maximum(1e-7, p2["err_cal_sum"]), "o-", color="#00F5D4", lw=2.0, ms=4.2,
                        label=f"Mit S₄-g_cal: Summe ≤ {sw['max_cal_sum_S1_plus_S2_err']:.2e}")
    axes[1, 0].semilogy(gs, np.maximum(1e-7, p2["err_cal_dif"]), "^-.", color="#70E000", lw=1.8, ms=4.2,
                        label=f"Mit S₄-g_cal: Differenz ≤ {sw['max_cal_diff_S1_minus_S2_err']:.2e}")
    axes[1, 0].set_xlim(0.0, 125.0)
    axes[1, 0].set_ylim(5.0e-8, 8.0)
    axes[1, 0].set_title("C. 1-Hz-Drift-Sweep (+65 µV Seebeck) & S₄-Kollapssperre", color="#90E0EF", fontsize=9.7)
    axes[1, 0].set_xlabel("Übertragungs- / Remanenzfaktor γ_env · |m_z| [%]", color="#E0E1DD")
    axes[1, 0].set_ylabel("Absoluter Normierungsfehler [log-Skala]", color="#E0E1DD")
    axes[1, 0].legend(loc="upper right", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=6.8)

    axes[1, 1].semilogy(p2["tw_grid"], np.maximum(1e-10, p2["tw_errs_uV"]), "o-", color="#FFD166", lw=2.0, ms=3.8,
                        label="Thermischer RC-Übersprechfehler auf S₁ [µV]")
    axes[1, 1].axhline(p2["noise_floor_uV"], color="#00F5D4", ls="--", lw=1.4,
                       label=f"1-Hz-Rauschgrenze ({p2['noise_floor_uV']*1e3:.2f} nV)")
    axes[1, 1].axvline(15.0, color="#70E000", ls=":", lw=1.4, label="t_wait = 15.0 ms")
    axes[1, 1].set_title("D. Thermisches Quarz-RC-Abklingen vor der 4-Schienen-Demodulation", color="#90E0EF", fontsize=9.8)
    axes[1, 1].set_xlabel("Einschwing-Wartezeit t_wait [ms]", color="#E0E1DD")
    axes[1, 1].set_ylabel("Restfehler auf Schiene S₁ [µV, log-Skala]", color="#E0E1DD")
    axes[1, 1].legend(loc="upper right", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.1)

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.955])
    fig.savefig(out_png, dpi=150)
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(
        description="Eigenstaendige Kombi-Datei: Spinmodul-NEGF + Co/Ir-Einzelstreifen & 4-Schienen-Lock-in-Bus"
    )
    parser.add_argument("--mode", choices=tuple(FABRICATION_PROFILES.keys()), default="sputtered_poly")
    parser.add_argument("--d-co-nm", type=float, default=1.0)
    parser.add_argument("--d-ir-nm", type=float, default=4.0)
    parser.add_argument("--b-ext-T", type=float, default=0.0)
    parser.add_argument("--i-dc-mA", type=float, default=3.5)
    parser.add_argument("--quartz-chirality", type=int, choices=(-1, 0, 1), default=1)
    parser.add_argument("--step", choices=("all", "1", "2"), default="all")
    parser.add_argument("--gate-only", action="store_true")
    parser.add_argument("--out", default="co_ir_strip_node_standalone_step1.png")
    parser.add_argument("--bus-out", default="co_ir_4rail_bus_standalone_step2.png")
    parser.add_argument("--json-out", default="co_ir_strip_node_standalone_report.json")
    args = parser.parse_args()

    cfg = dict(DEFAULT_STRIP_CFG)
    cfg["fabrication_mode"] = args.mode
    cfg["d_co_m"] = float(args.d_co_nm) * 1e-9
    cfg["d_ir_m"] = float(args.d_ir_nm) * 1e-9
    cfg["b_ext_tesla"] = float(args.b_ext_T)
    cfg["i_dc_default_mA"] = float(args.i_dc_mA)
    cfg["quartz_chirality"] = int(args.quartz_chirality)

    clean_out = {}
    if args.step in ("all", "1"):
        rep1 = fuehre_schritt1_einzelstreifen_pruefung_aus(cfg)
        if not args.gate_only and args.out:
            erstelle_schritt1_dashboard(rep1, args.out)
        clean1 = {k: v for k, v in rep1.items() if not k.startswith("_")}
        clean_out.update(clean1)

        rf = clean1["reference_strip_1nm_sputter_0T"]
        zc = clean1["zcut_enantiomer_and_stack_checks"]
        gc = clean1["galvanic_series_clash_diagnosis"]
        print(
            f"[{clean1['status']}] R_long={rf['r_long_ohm']:.1f} Ohm | R_trans={rf['r_trans_hall_ohm']:.2f} Ohm "
            f"(Ir_share={rf['ir_current_share_pct']:.2f}%) | I_DC,safe_max={rf['i_dc_safe_max_mA']:.2f} mA | "
            f"D/L/SiO2=({zc['d_quartz_uV']:+.1f}/{zc['l_quartz_uV']:+.1f}/{zc['amorphous_sio2_glass_uV']:.1f}) uV | "
            f"GalvanicClash={gc['sputter_1pct_cm_spread_uV']:.0f} uV ({gc['galvanic_series_leak_current_mA']:.3f} mA leak)"
        )

    if args.step in ("all", "2"):
        rep2 = fuehre_schritt2_vier_schienen_pruefung_aus(cfg)
        if not args.gate_only and args.bus_out:
            erstelle_schritt2_dashboard(rep2, args.bus_out)
        clean2 = {k: v for k, v in rep2.items() if not k.startswith("_")}
        if args.step == "2":
            clean_out = clean2
        else:
            clean_out["step2_four_rail_lockin_bus"] = clean2

        ac = clean2["ac_coupling_vs_galvanic_clash"]
        tm = clean2["four_rail_rank4_tomography_check"]
        sw = clean2["noisy_1Hz_drift_sweep_summary"]
        print(
            f"[{clean2['status']}] Bank_I_safe={ac['bank_i_dc_safe_max_mA']:.3f} mA -> I_active={ac['active_bus_i_dc_mA']:.4f} mA | "
            f"U_hel={ac['u_hel_ref_ac_uV']:.4f} uV | CM_Leak={ac['ac_bus_residual_cm_leak_uV']:.2e} uV | "
            f"Rank4_Tomo_Err={tm['max_basis_recovery_err']:.1e} | OES_Spot_Err={tm['oes_spot_err_K']:.1e} K | "
            f"Drift_S1+S2_Err={sw['max_cal_sum_S1_plus_S2_err']:.2e}"
        )

    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(clean_out, fh, indent=2, ensure_ascii=False)


if __name__ == "__main__":
    main()
