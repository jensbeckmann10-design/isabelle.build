#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
SCHRITT 1 & 2 VON 4 — EINZELSTREIFEN-PHYSIK, 4-SCHIENEN-LOCK-IN-BUS & OES-BOLTZMANN
Datei: co_ir_strip_node.py

Vereint Schritt 1 (reine 4-Pol-Einzelstreifen-Physik eines Co/Ir-Hall-Kreuzes
auf Z-Cut-(0001)-alpha-Quarz inkl. Hysteresewaechtern) und Schritt 2 (direkt an
die Hall-Ohren angekoppelter AC-4-Schienen-Lock-in-Bus S_1..S_4 mit driftfreier
OES-Boltzmann-Spot-Thermometrie & Millikan-Quotienteneichung g_cal) als Basis
fuer Schritt 3 (holstermann_4rail_arithmetic.py) und Schritt 4
(tensor_mbob_4rail_analyzer.py):

  1. Z-Cut-(0001)-Quarz-Chiralitaet & Schichtreihenfolge:
     - quartz_chirality in {+1 (D-Quarz P3_221), -1 (L-Quarz P3_121), 0 (SiO2-Glas)}
     - stack_order: "quartz_co_ir" (direkter Chiral-Spin-Eintritt ins Co) vs.
       "quartz_ir_co" (invertierter Stapel: exp(-d_Ir / lambda_sd,Ir)-Daempfung!)
     - Fertigungsprofile: "sputtered_poly" (polykristallin, d_SRT ~ 1.14 nm) vs.
       "epitaxial_hcp" (MBE-Einkristall, d_SRT ~ 1.76 nm) inkl. realer Dickenstreuung.

  2. Reales 4-Pol-Hall-Kreuz-Klemmenmodell (Laengs-DC vs. Quer-Hall-Ohren):
     - Laengswiderstand R_long (~484.1 Ohm bei 1.0 nm Sputter-Co / 4.0 nm Ir) und
       transversaler Hall-Quellwiderstand R_trans (~19.4 Ohm + Zuleitung).
     - Liefert die absoluten Klemmenpotenziale (V_ear+, V_ear-) inklusive des
       ~0.85-V-Gleichtaktpotenzials (10.989x groesser als das 154-uV-ISHE-Signal!)
       und weist quantitativ nach, warum eine starre galvanische Reihenschaltung
       mehrerer Streifen an Gleichtakt-Querleckstroemen scheitert.

  3. Drei physikalische Hysterese- & Vorgeschichtswaechter auf Streifenebene:
     - Waechter 1 (domaenen_zustand): Rechteck-Koerzitivhysterese M_z(B_ext) fuer
       K_eff > 0 vs. Mehrdomaenen-Labyrinthzerfall + Barkhausen-Rauschen bei K_eff <= 0.
     - Waechter 2 (pruefe_sot_thermo_creep_waechter & berechne_i_dc_safe_max_mA):
       Arrhenius-Neel-Stabilitaet Delta_mag(I_DC, T_spot) >= 34 unter SOT + Oersted.
     - Waechter 3 (berechne_beam_walk_ane_fehler & berechne_rc_einschwing_restfehler):
       Anomaler Nernst-Leckterm V_ANE(dx) mit Ir-Nebenschluss & Quarz-RC-Nachlaufen.

Arbeitet strikt lesend (SHA-256-ueberwacht) auf Spinmodul.py und Planck.py.
=============================================================================
"""

import argparse
import datetime
import hashlib
import importlib.util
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


def _sha256(pfad: str) -> str:
    h = hashlib.sha256()
    with open(pfad, "rb") as fb:
        for chunk in iter(lambda: fb.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _lade_modul(name: str, kandidaten: tuple):
    basis = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    for d in (basis, os.getcwd(), os.path.dirname(basis)):
        for datei in kandidaten:
            pfad = os.path.join(os.path.abspath(d), datei)
            if os.path.isfile(pfad):
                if name in sys.modules:
                    return sys.modules[name], os.path.abspath(pfad)
                spec = importlib.util.spec_from_file_location(name, pfad)
                mod = importlib.util.module_from_spec(spec)
                sys.modules[name] = mod
                spec.loader.exec_module(mod)
                return mod, os.path.abspath(pfad)
    raise FileNotFoundError(f"Keines der Module {kandidaten} gefunden.")


# =============================================================================
# 1. FERTIGUNGSPROFILE & EINZELSTREIFEN-STANDARDKONFIGURATION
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
    "fabrication_mode": "sputtered_poly",   # Standard-Tischaufbau: magnetfreier 1.0-nm-Sputterfilm
    "stack_order": "quartz_co_ir",          # "quartz_co_ir" (korrekt) | "quartz_ir_co" (invertiert!)
    "quartz_chirality": +1,                 # +1 = D-Quarz (P3_221), -1 = L-Quarz (P3_121), 0 = amorphes SiO2
    "b_ext_tesla": 0.0,                     # 0.0 T = permanentmagnetfrei im Remanenzbetrieb
    "i_dc_default_mA": 3.5,                 # Kriechsicherer Start-Gleichstrom fuer 1.0 nm Sputter-Co
    "enforce_multidomain_collapse": True,   # Reale Mehrdomaenen-Physik bei K_eff <= 0
    "strip_width_m": 0.2e-3,                # 200 um Streifenbreite
    "strip_length_m": 5.0e-3,               # 5.0 mm Streifenlaenge
    "hall_ear_lead_squares": 0.35,          # Geometriefaktor der seitlichen Hall-Abgriffsohren
    "d_co_m": 1.0e-9,                       # 1.0 nm Co (< d_SRT = 1.14 nm fuer Sputtern!)
    "d_ir_m": 4.0e-9,                       # 4.0 nm Ir Deck- & ISHE-Konverterschicht
    "lambda_sd_ir_m": 1.5e-9,               # Kurze Spindiffusionslaenge in 5d-Iridium [m]
    "sigma_co_Sm": 1.4e7,                   # Referenzleitfaehigkeit Co (10 nm Epitaxie) [S/m]
    "sigma_ir_Sm": 1.8e7,                   # Referenzleitfaehigkeit Ir (4 nm Epitaxie) [S/m]
    "theta_sh_co": 0.02,
    "theta_sh_ir": 0.12,
    "n_ane_co_uV_per_K": 1.15,              # Anomaler Nernst-Koeffizient Co [uV/K]
    "d_quartz_m": 0.5e-3,                   # 0.5 mm Z-Cut-(0001)-alpha-Quarz-Wafer
    "k_quartz_WmK": 6.5,
    "rho_quartz_kgm3": 2650.0,
    "cp_quartz_JkgK": 740.0,
    "thermal_spread_factor": 2.2,
    "spot_diam_m": 100.0e-6,                # 100 um Faser-Fokusfleck
    "thermal_spot_sigma_m": 75.0e-6,
    "optical_absorptance": 0.45,            # Mit Rueckseitenspiegel / Doppeldurchgang bei 1550 nm
    "t_sink_K": 295.15,                     # 22.0 C Kupfer-Waermesenke
    "f_lockin_hz": 400.0,                   # 400 Hz Lock-in-Trägerfrequenz
    "lockin_bw_hz": 1.0,                    # 1 Hz Lock-in-Rauschbandbreite
    "seebeck_leak_uV_per_K": 4.2,           # Achiraler Kontakt-Seebeck-Drift [uV/K]
    "ohmic_pickup_ratio": 1.2e-5,           # Geometrischer Hall-Ohren-Laengsversatz (~0.3 um)
    "delta_mag_min_guard": 34.0,            # Thermische Stabilitaetsschwelle (1h-Creep < 0.3 %)
}


def _fuchs_sondheimer_faktor(sm_mod, d_film_m: float, l_mfp_m: float) -> float:
    d_safe = max(1.0e-10, float(d_film_m))
    fs = sm_mod.berechne_fuchs_sondheimer_tinkham_schirmung(d_safe, 1.0, l_mfp_m=float(l_mfp_m))
    return float(fs["G_sq"]) / d_safe


# =============================================================================
# 2. EINZELSTREIFEN-KLASSE: CoIrQuartzStripNode
# =============================================================================
class CoIrQuartzStripNode:
    """
    Physikalisches 4-Pol-Modell eines einzelnen Co/Ir-Hall-Kreuz-Streifens auf
    Z-Cut-(0001)-alpha-Quarz. Liefert alle realen Klemmenpotenziale, Impedanzen
    und Hysteresewaechter-Daten fuer den in Schritt 2 folgenden 4-Schienen-Bus.
    """

    def __init__(
        self,
        strip_id: int,
        m_z: int,
        eps_d_mev: float,
        cfg: dict,
        sm_mod,
        kobalt_prop: dict,
        thickness_scale: float = 1.0,
        dc_minus_ground_V: float = 0.0,
    ):
        assert m_z in (-1, 1), "Out-of-Plane-Magnetisierung m_z muss +1 oder -1 sein."
        self.strip_id = int(strip_id)
        self.m_z = int(m_z)
        self.eps_d_mev = float(eps_d_mev)
        self.cfg = dict(cfg)
        self.sm = sm_mod
        self.thickness_scale = float(thickness_scale)
        self.dc_minus_ground_V = float(dc_minus_ground_V)

        self.fab_mode = str(cfg.get("fabrication_mode", "sputtered_poly"))
        if self.fab_mode not in FABRICATION_PROFILES:
            raise ValueError(f"Unbekannter fabrication_mode '{self.fab_mode}'.")
        self.fab = FABRICATION_PROFILES[self.fab_mode]

        self.stack_order = str(cfg.get("stack_order", "quartz_co_ir"))
        if self.stack_order not in ("quartz_co_ir", "quartz_ir_co"):
            raise ValueError(f"Unbekannte stack_order '{self.stack_order}'.")

        q_chi = int(cfg.get("quartz_chirality", +1))
        if q_chi not in (-1, 0, +1):
            raise ValueError("quartz_chirality muss +1 (D-Quarz), -1 (L-Quarz) oder 0 (SiO2-Glas) sein.")
        self.quartz_chirality = q_chi

        w = float(cfg["strip_width_m"])
        L = float(cfg["strip_length_m"])
        # Reale Sputter-/Wachstums-Dickenstreuung pro Streifen (z.B. +-1 %)
        d_co = float(cfg["d_co_m"]) * self.thickness_scale
        d_ir = float(cfg["d_ir_m"]) * self.thickness_scale
        self.d_co_m = d_co
        self.d_ir_m = d_ir
        self.d_co_nm = d_co * 1e9
        self.d_ir_nm = d_ir * 1e9
        self.b_ext_tesla = float(cfg.get("b_ext_tesla", 0.0))
        self.percolation_warning = bool(self.d_co_nm < float(self.fab["d_percolation_min_nm"]))

        # Invertierter Schichtstapel (Quarz / Ir 4 nm / Co 1 nm):
        # Chiraler Spinstrom aus dem Quarz muss erst durch 4 nm Ir (lambda_sd,Ir = 1.5 nm),
        # bevor er die magnetische Co-Schicht erreicht -> exp(-d_Ir / lambda_sd,Ir)-Verlust!
        lam_ir = max(0.3e-9, float(cfg.get("lambda_sd_ir_m", 1.5e-9)))
        self.stack_spin_injection_factor = (
            1.0 if self.stack_order == "quartz_co_ir" else math.exp(-d_ir / lam_ir)
        )
        self.oxidation_risk_warning = bool(self.stack_order == "quartz_ir_co" and self.d_co_nm <= 2.5)

        # 1. Material- & Grenzflaechenanisotropie (Zuechten vs. Sputtern)
        self.mat_prop = dict(kobalt_prop)
        self.mat_prop["Ku"] = float(self.fab["ku_J_m3"])
        self.mat_prop["Ms"] = float(self.fab["ms_A_m"])
        # Bei invertiertem Stapel fehlt der direkte Quarz/Co-Grenzflaechenbeitrag Ks_ci!
        self.mat_prop["Ks_ci_j_m2"] = float(self.fab["ks_ci_J_m2"]) if self.stack_order == "quartz_co_ir" else 0.0
        self.mat_prop["Ks_surf0_j_m2"] = float(self.fab["ks_surf0_J_m2"])
        self.mat_prop["Ks_ir_j_m2"] = float(self.fab["ks_ir_J_m2"])
        cov_ir = float(self.fab["ir_coverage"])

        # 2. Fuchs-Sondheimer- + Mayadas-Shatzkes-Schichtleitwert sowie Laengs- & Querwiderstand
        kap_co_ref10 = _fuchs_sondheimer_faktor(sm_mod, 10.0e-9, FABRICATION_PROFILES["epitaxial_hcp"]["l_mfp_co_m"])
        kap_ir_ref4 = _fuchs_sondheimer_faktor(sm_mod, 4.0e-9, FABRICATION_PROFILES["epitaxial_hcp"]["l_mfp_ir_m"])
        kap_co_akt = _fuchs_sondheimer_faktor(sm_mod, d_co, self.fab["l_mfp_co_m"])
        kap_ir_akt = _fuchs_sondheimer_faktor(sm_mod, d_ir, self.fab["l_mfp_ir_m"])

        sig_co_ref = float(cfg["sigma_co_Sm"])
        sig_ir_ref = float(cfg["sigma_ir_Sm"])
        self.sigma_co_film = sig_co_ref * float(self.fab["grain_factor_co"]) * (kap_co_akt / kap_co_ref10)
        self.sigma_ir_film = sig_ir_ref * float(self.fab["grain_factor_ir"]) * (kap_ir_akt / kap_ir_ref4)

        self.g_co_sq = self.sigma_co_film * d_co
        self.g_ir_sq = self.sigma_ir_film * d_ir
        self.g_sheet = self.g_co_sq + self.g_ir_sq
        self.r_sheet_ohm_sq = 1.0 / self.g_sheet
        self.ir_current_share = self.g_ir_sq / self.g_sheet
        self.sigma_eff = self.g_sheet / (d_co + d_ir)

        # Laengswiderstand R_long (fuer I_DC) & Quer-Quellwiderstand R_trans (an den Hall-Ohren!)
        self.r_strip_ohm = L / (w * self.g_sheet)
        ear_sq = float(cfg.get("hall_ear_lead_squares", 0.35))
        self.r_trans_ohm = ((w / L) * self.r_strip_ohm) + (2.0 * ear_sq * self.r_sheet_ohm_sq)

        self.theta_sh_eff = (
            float(cfg["theta_sh_co"]) * self.g_co_sq
            + float(cfg["theta_sh_ir"]) * self.g_ir_sq
        ) / self.g_sheet

        # 3. Magnetische Anisotropie, d_SRT & Domaenenzustand
        t_sink_c = float(cfg["t_sink_K"]) - 273.15
        mag_info = sm_mod.berechne_native_negf_parameter(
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
        if bool(cfg.get("enforce_multidomain_collapse", True)):
            self.m_z_retention = abs(dom_state["m_z_mean"])
            self.barkhausen_sigma = dom_state["barkhausen_sigma"]
        else:
            if self.magnet_free_oop_stable or abs(self.b_ext_tesla) >= 0.35:
                self.m_z_retention = 1.0
            else:
                self.m_z_retention = self.m_z_macrospin_proj + (1.0 - self.m_z_macrospin_proj) * (abs(self.b_ext_tesla) / 0.35)
            self.barkhausen_sigma = 0.0

        # 4. Elliott-Yafet-Spindiffusion & Iridium-Spin-Memory-Loss
        sig_ref_ey = None if (self.fab_mode == "epitaxial_hcp" and abs(self.d_co_nm - 10.0) < 1e-9) else sig_co_ref
        self.eta_spin, self.lambda_sd_m = sm_mod.berechne_spin_diffusions_skalierung(
            self.mat_prop,
            d_co + d_ir,
            sigma_aktuell=self.sigma_co_film,
            sigma_ref=sig_ref_ey,
            d_film=d_co,
            cluster_coverage=cov_ir,
        )
        self.zeta_sml = sm_mod.berechne_iridium_spin_memory_loss(
            cov_ir, delta_sml=float(self.fab["delta_sml"])
        )

        # 5. Thermisches Z-Cut-Quarz-RC-Netzwerk & Johnson-Nyquist-Rauschen (Laengs vs. Hall-Quer)
        a_eff = w * L * float(cfg["thermal_spread_factor"])
        k_q = float(cfg["k_quartz_WmK"])
        rho_q = float(cfg["rho_quartz_kgm3"])
        cp_q = float(cfg["cp_quartz_JkgK"])
        f_mod = float(cfg["f_lockin_hz"])

        self.r_th_dc_KW = float(cfg["d_quartz_m"]) / (k_q * a_eff)
        self.r_th_spot_KW = 1.0 / (2.0 * k_q * float(cfg["spot_diam_m"]))
        d_th_q = k_q / (rho_q * cp_q)
        delta_th = math.sqrt(d_th_q / (math.pi * f_mod))
        c_th_ac = rho_q * cp_q * a_eff * delta_th
        r_th_ac = delta_th / (k_q * a_eff)
        self.tau_th_s = r_th_ac * c_th_ac

        bw = float(cfg["lockin_bw_hz"])
        t_sink = float(cfg["t_sink_K"])
        self.v_noise_long_rms_V = math.sqrt(4.0 * sm_mod.KB_BOLTZMANN * t_sink * self.r_strip_ohm * bw)
        self.v_noise_trans_rms_V = math.sqrt(4.0 * sm_mod.KB_BOLTZMANN * t_sink * self.r_trans_ohm * bw)
        # Konservativer oberer Rauschwert kompatibel zu v3
        self.v_noise_rms_V = self.v_noise_long_rms_V

        self.solver = sm_mod.CPASS_NEGF_Solver(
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

    # --- Waechter 1: Koerzitiv-Hysterese vs. Mehrdomaenen-Labyrinthzerfall ---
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

    # --- Waechter 2: Arrhenius-Neel SOT-/Thermo-Creep & maximaler sicherer I_DC ---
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
        """Binaersuche nach dem maximalen kriechsicheren Gleichstrom I_DC (Delta_mag >= 34.0)."""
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

    # --- Waechter 3: Beam-Walk-ANE & thermisches RC-Einschwingen ---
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
        """Relativer thermischer Restuebertrag exp(-t_wait / tau_th) nach Polarisationswechsel."""
        return math.exp(-max(0.0, float(t_wait_ms) * 1e-3) / max(1e-9, self.tau_th_s))

    # --- Gleichstrom-Arbeitspunkt & 4-Pol-Hall-Klemmenmessung ---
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
        """
        Misst den Einzelstreifen unter I_DC und 1550-nm-Faserpuls und gibt sowohl die
        differentiellen Mikrovolt-Anteile als auch die absoluten Hall-Ohren-Klemmenpotenziale
        (V_ear_plus_V, V_ear_minus_V, R_trans_ohm) fuer den Bus-Koppler in Schritt 2 aus.
        """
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


# =============================================================================
# 3. NACHWEIS DES GALVANISCHEN GLEICHTAKT-KONFLIKTS (MOTIVATION FUER SCHRITT 2)
# =============================================================================
def analysiere_galvanischen_reihenschluss_konflikt(strips: list, i_dc_mA: float, p_laser_mW: float = 25.0) -> dict:
    """
    Zeigt quantitativ an echten Streifeninstanzen mit +-1 % Sputter-Dickentoleranz,
    warum eine starre galvanische Verbindung der Hall-Ohren bei gemeinsamer DC-Masse
    einen >10.000:1-Gleichtakt-Kurzschluss verursacht.
    """
    evals = [
        st.messe_streifen_puls(i_dc_mA, p_laser_mW, ell=+1, sam_s3=+1.0, theta_pol_deg=45.0)
        for st in strips
    ]
    cm_volts = [e["v_cm_dc_V"] for e in evals]
    ishe_abs_uV = max(1e-9, max(abs(e["v_chiral_true_uV"]) for e in evals))
    cm_mean_V = float(np.mean(cm_volts))
    cm_spread_uV = (max(cm_volts) - min(cm_volts)) * 1e6

    # Kurzschlussstrom zwischen Ear_1(+) und Ear_2(-) bei starrer Drahtbruecke:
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


# =============================================================================
# 4. SCHRITT 2 VON 4 — AC-GEKOPPELTER 4-SCHIENEN-LOCK-IN-BUS & OES-BOLTZMANN
#    (Direkt angekoppelt an v_ear_plus_V, v_ear_minus_V, r_trans_ohm)
# =============================================================================
DEFAULT_4RAIL_BUS_CFG = {
    "c_couple_leg_F": 2.2e-6,               # Symmetrischer AC-Koppelkondensator je Hall-Ohr [F]
    "r_cap_leak_ohm": 10.0e9,               # Isolationswiderstand Folienkondensator [Ohm]
    "r_amp_in_ohm": 100.0e3,                # Differentieller Instrumenteneingang [Ohm]
    "cmrr_dB": 110.0,                       # Gleichtaktunterdrueckung Vorverstaerker [dB]
    "amp_noise_nV_rtHz": 1.10,              # Spannungsrauschen Vorverstaerker [nV/sqrt(Hz)]
    "f_lockin_hz": 400.0,                   # Lock-in-Modulationsfrequenz [Hz]
    "lockin_bw_hz": 1.0,                    # Effektive Lock-in-Rauschbandbreite [Hz]
    "t_wait_ms": 15.0,                      # Einschwingwartezeit vor Lock-in-Integration [ms]
    "quartz_raman_mode_mev": 57.53,         # Z-Cut-alpha-Quarz A1-Chiral-Mode (464 cm^-1)
    "mz_collapse_guard_min": 0.15,          # Sperrschwelle fuer millikan_g_cal (<15% = Domaenenkollaps)
    "auto_derate_i_dc": True,               # Begrenzt I_DC automatisch auf das Bank-Minimum aller Streifen
}

# Invertierbare 4x4-Schienen-Tomographiematrix (Rang 4, det = -8):
M_4RAILS_TOMO = np.array(
    [[ 1.0,  0.0,  0.0, -1.0],   # Schiene 1 (S_1): Vorwaerts / Pfad A (p_00 - p_11)
     [ 0.0,  1.0, -1.0,  0.0],   # Schiene 2 (S_2): Gegenpol  / Pfad B lambda/2 (p_01 - p_10)
     [ 1.0, -1.0, -1.0,  1.0],   # Schiene 3 (S_3): Beth-Paritaet / Akkumulator
     [ 1.0,  1.0,  1.0,  1.0]],  # Schiene 4 (S_4): Boltzmann- & Zuschauer-Referenzspur
    dtype=float,
)
INV_M_4RAILS_TOMO = np.linalg.inv(M_4RAILS_TOMO)


def oes_boltzmann_Te(delta_e: float, i1_red: float, i2_red: float) -> float:
    """1:1 aus OES_Boltzmann_Driftfrei_Bridge.thy: delta_E / ln(I2 / I1)."""
    if i1_red <= 0.0 or i2_red <= i1_red:
        raise ValueError(f"Ungueltige Boltzmann-Intensitaeten: I1={i1_red}, I2={i2_red}")
    return float(delta_e) / math.log(float(i2_red) / float(i1_red))


def pass1_i_red_true(g_slot: float, k_slot_ref: float, raw_val: float, k_atom_val: float) -> float:
    """1:1 aus OES_Boltzmann_Driftfrei_Bridge.thy: (g_slot * raw_val) / (k_atom_val / k_slot_ref)."""
    return (float(g_slot) * float(raw_val)) / (float(k_atom_val) / float(k_slot_ref))


def millikan_g_cal(i1_target: float, raw_1: float, guard_min: float = 1e-12) -> float:
    """1:1 aus OES_Boltzmann_Driftfrei_Bridge.thy inkl. Nicht-Kollaps-Waechter."""
    if abs(float(raw_1)) < float(guard_min):
        raise ZeroDivisionError(
            f"Schiene-4 g_cal-Kollapswaechter angeschlagen: |raw_1|={abs(float(raw_1)):.4f} < {float(guard_min):.4f}!"
        )
    return float(i1_target) / float(raw_1)


def messe_quarz_spot_stokes_antistokes(
    sm_mod,
    t_spot_true_K: float,
    gamma_opt_drift: float = 1.0,
    dE_phonon_mev: float = 57.53,
    verify_sputter_oes_anchor: bool = True,
) -> dict:
    """Stokes/Anti-Stokes-Thermometrie (57.53 meV) + Ir-I-322/459-nm-Sputteranker."""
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

    kb_t_true = sm_mod.KB_MEV_K * float(t_spot_true_K)
    assert float(dE_phonon_mev) <= 50.0 * kb_t_true
    n_bose = 1.0 / math.expm1(float(dE_phonon_mev) / kb_t_true)

    g_drift = max(1e-12, float(gamma_opt_drift))
    k_as, k_s = 1.37, 1.09
    raw_as = g_drift * k_as * n_bose
    raw_s = g_drift * k_s * (n_bose + 1.0)
    g_ram = millikan_g_cal(1.0, raw_as)
    i_as_red = pass1_i_red_true(g_ram, k_as, raw_as, k_as)
    i_s_red = pass1_i_red_true(g_ram, k_as, raw_s, k_s)
    t_rec_K = oes_boltzmann_Te(dE_phonon_mev, i_as_red, i_s_red) / sm_mod.KB_MEV_K
    return {
        "sputter_anchor_te_eV": round(sputter_te_ev, 6) if sputter_te_ev is not None else None,
        "t_spot_true_K": float(t_spot_true_K),
        "t_spot_oes_K": float(t_rec_K),
        "abs_err_K": abs(float(t_rec_K) - float(t_spot_true_K)),
    }


class FourRailLockinBus:
    """
    AC-gekoppelter 4-Schienen-Lock-in-Transkonduktanz-Bus (S_1, S_2, S_3, S_4)
    fuer reale CoIrQuartzStripNode-Instanzen (Grundlage fuer Schritt 3 & Schritt 4).
    """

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
        """2.-Ordnung-Diodenkrümmung (Holstermann Lemma 6.2) direkt auf demselben Streifentyp."""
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
        """Invertiert M_4RAILS_TOMO (Rang 4, det = -8) auf (p_00, p_01, p_10, p_11)."""
        return INV_M_4RAILS_TOMO @ np.asarray(rails_vec_4, dtype=float).reshape(4)


def fuehre_schritt2_vier_schienen_pruefung_aus(cfg: dict | None = None) -> dict:
    cfg_base = dict(DEFAULT_STRIP_CFG if cfg is None else cfg)
    sm, sm_pfad = _lade_modul("Spinmodul", ("Spinmodul.py",))
    pl, pl_pfad = _lade_modul("Planck", ("Planck.py",))
    sm_sha0, pl_sha0 = _sha256(sm_pfad), _sha256(pl_pfad)
    kobalt = dict(pl.KOBALT_BILAYER_REFERENZ)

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

    assert _sha256(sm_pfad) == sm_sha0 and _sha256(pl_pfad) == pl_sha0

    return {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "status": "SCHRITT_2_FOUR_RAIL_LOCKIN_BUS_OK",
        "sha256_guard": {"spinmodul_sha256": sm_sha0, "planck_sha256": pl_sha0},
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


def erstelle_schritt2_dashboard(rep2: dict, out_png: str):
    p2 = rep2["_plot2"]
    ac = rep2["ac_coupling_vs_galvanic_clash"]
    tm = rep2["four_rail_rank4_tomography_check"]
    sw = rep2["noisy_1Hz_drift_sweep_summary"]

    fig, axes = plt.subplots(2, 2, figsize=(14.6, 9.5), dpi=150)
    fig.patch.set_facecolor("#0B132B")
    fig.suptitle(
        f"Schritt 2/4 (`FourRailLockinBus`): AC-4-Schienen-Entkopplung, Rang-4-Tomographie & OES-Boltzmann-Normierung "
        f"[I_DC={ac['active_bus_i_dc_mA']:.3f} mA, U_hel={ac['u_hel_ref_ac_uV']:.2f} µV]",
        color="#00F5D4", fontsize=10.7, fontweight="bold", y=0.978,
    )
    for ax in axes.flat:
        ax.set_facecolor("#050A14")
        ax.tick_params(colors="#E0E1DD", labelsize=8.4)
        ax.grid(True, ls=":", alpha=0.65, color="#1C2541")
        for sp_e in ax.spines.values():
            sp_e.set_color("#2B3A67")

    # Panel A: Galvanischer Gleichtakt-Konflikt vs. AC-4-Schienen-Bus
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
        f"A. Gleichtakt-Trennung: {p2['galvanic_leak_mA']:.3f} mA Querleck → {p2['ac_leak_pA']:.1f} pA "
        f"(Bank-Limit I_safe={ac['bank_i_dc_safe_max_mA']:.2f} mA)",
        color="#90E0EF", fontsize=9.6,
    )
    axes[0, 0].set_ylabel("Spannungspegel am Bus [µV, log-Skala]", color="#E0E1DD")

    # Panel B: Rang-4-Tomographie-Rekonstruktion (M_4RAILS_TOMO, det = -8)
    idx_b = np.arange(4)
    axes[0, 1].bar(idx_b - 0.17, p2["p_prob_true"], width=0.33, color="#FFD166", label="Wahre Basisgewichte p_ij")
    axes[0, 1].bar(
        idx_b + 0.17, p2["p_rec_norm"], width=0.33, color="#00F5D4",
        label=f"Aus S_1..S_4 rekonstruiert (max |Δ| = {tm['max_basis_recovery_err']:.1e})",
    )
    axes[0, 1].set_xticks(idx_b)
    axes[0, 1].set_xticklabels(["p_00\n|+1,+1⟩", "p_01\n|+1,-1⟩_Beth", "p_10\n|-1,+1⟩_Beth", "p_11\n|-1,-1⟩"])
    axes[0, 1].set_ylim(0.0, 0.82)
    axes[0, 1].text(
        0.34, 0.56,
        f"• Rang(M_4RAILS) = {tm['matrix_rank']}, det = {tm['matrix_det']:.0f}\n"
        f"• Zuschauer-Spur S_4: {tm['spectator_rail4_est']:.3f} (γ=0.64 × 7.40)\n"
        f"• OES-Spot T_R = {tm['t_spot_oes_K']:.2f} K (|ΔT|={tm['oes_spot_err_K']:.1e} K)\n"
        f"• 1.5-nm-Kollapssperre aktiv: {tm['multidomain_1p5nm_collapse_blocked']}",
        transform=axes[0, 1].transAxes, fontsize=7.6, color="#E0E1DD",
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#1C2541", edgecolor="#00F5D4", alpha=0.92),
    )
    axes[0, 1].set_title("B. Rang-4-Schieneninversion & Schiene-4-OES-Zuschauernormierung", color="#90E0EF", fontsize=9.8)
    axes[0, 1].set_ylabel("Normiertes Zustandsgewicht", color="#E0E1DD")
    axes[0, 1].legend(loc="upper left", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.2)

    # Panel C: Verrauschter 1-Hz-Umweltdrift-Sweep + schattierte S_4-Kollapssperre per axvspan
    gs = p2["gamma_sweep"] * 100.0
    guard_pct = float(p2.get("collapse_guard_pct", 15.0))
    bad15_pct = float(p2.get("bad15_s4_pct", 3.05))
    axes[1, 0].axvspan(
        0.0, guard_pct, color="#F72585", alpha=0.20,
        label=f"S₄-Domänenkollaps-Sperre (<{guard_pct:.0f}% von U_hel)",
    )
    axes[1, 0].axvline(guard_pct, color="#F72585", ls=":", lw=1.3)
    axes[1, 0].axvline(
        bad15_pct, color="#FFD166", ls="--", lw=1.4,
        label=f"1.5-nm-Labyrinthzerfall ({bad15_pct:.1f}% → blockiert)",
    )
    axes[1, 0].semilogy(
        gs, np.maximum(1e-7, p2["err_uncal_sum"]), "s--", color="#F72585", lw=1.8, ms=4.2,
        label=f"Ohne S_4-Normierung |Δ(S₁+S₂)| (bis {sw['max_uncal_sum_err']:.3f})",
    )
    axes[1, 0].semilogy(
        gs, np.maximum(1e-7, p2["err_cal_sum"]), "o-", color="#00F5D4", lw=2.0, ms=4.2,
        label=f"Mit S_4-g_cal: Summe |Δ(S₁+S₂)| ≤ {sw['max_cal_sum_S1_plus_S2_err']:.2e}",
    )
    axes[1, 0].semilogy(
        gs, np.maximum(1e-7, p2["err_cal_dif"]), "^-.", color="#70E000", lw=1.8, ms=4.2,
        label=f"Mit S_4-g_cal: Differenz |Δ(S₁-S₂)| ≤ {sw['max_cal_diff_S1_minus_S2_err']:.2e}",
    )
    axes[1, 0].set_xlim(0.0, 125.0)
    axes[1, 0].set_ylim(5.0e-8, 8.0)
    axes[1, 0].set_title("C. 1-Hz-Drift-Sweep (+65 µV Seebeck) & S₄-Kollapssperre (<15%)", color="#90E0EF", fontsize=9.7)
    axes[1, 0].set_xlabel("Multiplikativer Übertragungs- / Remanenzfaktor γ_env · |m_z| [%]", color="#E0E1DD")
    axes[1, 0].set_ylabel("Absoluter Normierungsfehler [log-Skala]", color="#E0E1DD")
    axes[1, 0].legend(loc="upper right", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=6.8)

    # Panel D: Quarz-RC-Einschwingzeit t_wait zwischen den 3 Lock-in-Phasen
    axes[1, 1].semilogy(
        p2["tw_grid"], np.maximum(1e-10, p2["tw_errs_uV"]), "o-", color="#FFD166", lw=2.0, ms=3.8,
        label="Thermischer RC-Übersprechfehler auf S₁ [µV]",
    )
    axes[1, 1].axhline(
        p2["noise_floor_uV"], color="#00F5D4", ls="--", lw=1.4,
        label=f"1-Hz-Rauschgrenze (Hall + Amp = {p2['noise_floor_uV']*1e3:.2f} nV)",
    )
    axes[1, 1].axvline(15.0, color="#70E000", ls=":", lw=1.4, label="Gewähltes Lock-in-Wartefenster t_wait = 15.0 ms")
    axes[1, 1].set_title("D. Thermisches Quarz-RC-Abklingen vor der 4-Schienen-Demodulation", color="#90E0EF", fontsize=9.8)
    axes[1, 1].set_xlabel("Einschwing-Wartezeit t_wait nach Phasenwechsel [ms]", color="#E0E1DD")
    axes[1, 1].set_ylabel("Restfehler auf Schiene S₁ [µV, log-Skala]", color="#E0E1DD")
    axes[1, 1].legend(loc="upper right", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.1)

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.955])
    fig.savefig(out_png, dpi=150)
    plt.close(fig)


# =============================================================================
# 5. SELBSTTEST & 4-PANEL-DIAGNOSE FUER SCHRITT 1 + KOMBINIERTE CLI (1 & 2)
# =============================================================================
def fuehre_schritt1_einzelstreifen_pruefung_aus(cfg: dict | None = None) -> dict:
    cfg_base = dict(DEFAULT_STRIP_CFG if cfg is None else cfg)
    sm, sm_pfad = _lade_modul("Spinmodul", ("Spinmodul.py",))
    pl, pl_pfad = _lade_modul("Planck", ("Planck.py",))
    sm_sha0, pl_sha0 = _sha256(sm_pfad), _sha256(pl_pfad)
    kobalt = dict(pl.KOBALT_BILAYER_REFERENZ)

    # 1. Referenzstreifen: 1.0 nm Sputter-Co / 4.0 nm Ir auf D-Quarz (Z-Cut, 0 T, 3.5 mA)
    node_d = CoIrQuartzStripNode(0, m_z=+1, eps_d_mev=-135.0, cfg=cfg_base, sm_mod=sm, kobalt_prop=kobalt)
    i_dc_nom = float(cfg_base["i_dc_default_mA"])
    i_dc_safe_max = node_d.berechne_i_dc_safe_max_mA(p_laser_mW=25.0)
    creep_nom = node_d.pruefe_sot_thermo_creep_waechter(i_dc_nom, p_laser_mW=25.0)
    assert node_d.magnet_free_oop_stable and creep_nom["creep_safe"]

    # 2. Z-Cut-(0001)-Quarz Enantiomer-Test (+1 D-Quarz vs. -1 L-Quarz vs. 0 SiO2-Glas)
    cfg_l = {**cfg_base, "quartz_chirality": -1}
    cfg_g = {**cfg_base, "quartz_chirality": 0}
    node_l = CoIrQuartzStripNode(1, m_z=+1, eps_d_mev=-135.0, cfg=cfg_l, sm_mod=sm, kobalt_prop=kobalt)
    node_g = CoIrQuartzStripNode(2, m_z=+1, eps_d_mev=-135.0, cfg=cfg_g, sm_mod=sm, kobalt_prop=kobalt)

    m_d = node_d.messe_streifen_puls(i_dc_nom, 25.0, ell=+1, sam_s3=+1.0, theta_pol_deg=45.0)
    m_l = node_l.messe_streifen_puls(i_dc_nom, 25.0, ell=+1, sam_s3=+1.0, theta_pol_deg=45.0)
    m_g = node_g.messe_streifen_puls(i_dc_nom, 25.0, ell=+1, sam_s3=+1.0, theta_pol_deg=45.0)
    assert abs(m_d["v_chiral_true_uV"] + m_l["v_chiral_true_uV"]) < 1e-12
    assert m_g["v_chiral_true_uV"] == 0.0 and m_g["v_achiral_drift_uV"] > 50.0

    # 3. Schichtreihenfolge-Pruefung ("quartz_co_ir" vs. invertiert "quartz_ir_co")
    cfg_inv = {**cfg_base, "stack_order": "quartz_ir_co"}
    node_inv = CoIrQuartzStripNode(3, m_z=+1, eps_d_mev=-135.0, cfg=cfg_inv, sm_mod=sm, kobalt_prop=kobalt)
    m_inv = node_inv.messe_streifen_puls(i_dc_nom, 25.0, ell=+1, sam_s3=+1.0, theta_pol_deg=45.0)
    assert abs(m_inv["v_chiral_true_uV"]) < 0.08 * abs(m_d["v_chiral_true_uV"])

    # 4. 4-Streifen-Sputter-Toleranztest (+-1 % Dicke) -> Nachweis des Gleichtakt-Kurzschlusses
    tol_scales = (1.000, 1.010, 0.990, 1.004)
    four_strips = [
        CoIrQuartzStripNode(k, m_z=(+1 if k != 2 else -1), eps_d_mev=-135.0,
                            cfg=cfg_base, sm_mod=sm, kobalt_prop=kobalt, thickness_scale=sc)
        for k, sc in enumerate(tol_scales)
    ]
    cm_conflict = analysiere_galvanischen_reihenschluss_konflikt(four_strips, i_dc_mA=i_dc_nom)
    assert cm_conflict["requires_ac_4rail_isolation"]

    # 5. Kurven fuer das 4-Panel-Einzelstreifen-Dashboard (Hysterese, Creep, Enantiomere, Klemmen-CM)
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

    assert _sha256(sm_pfad) == sm_sha0 and _sha256(pl_pfad) == pl_sha0

    return {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "status": "SCHRITT_1_CO_IR_STRIP_NODE_OK",
        "sha256_guard": {"spinmodul_sha256": sm_sha0, "planck_sha256": pl_sha0},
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


def erstelle_schritt1_dashboard(rep: dict, out_png: str):
    p = rep["_plot"]
    rf = rep["reference_strip_1nm_sputter_0T"]
    gc = rep["galvanic_series_clash_diagnosis"]

    fig, axes = plt.subplots(2, 2, figsize=(14.6, 9.5), dpi=150)
    fig.patch.set_facecolor("#0B132B")
    fig.suptitle(
        f"Schritt 1/4 (`co_ir_strip_node.py`): Z-Cut-Quarz-Einzelstreifen, Klemmen-Impedanz & Hysterese-Wächter "
        f"[R_long={rf['r_long_ohm']:.1f} Ω, R_quer={rf['r_trans_hall_ohm']:.1f} Ω]",
        color="#00F5D4", fontsize=10.9, fontweight="bold", y=0.978,
    )
    for ax in axes.flat:
        ax.set_facecolor("#050A14")
        ax.tick_params(colors="#E0E1DD", labelsize=8.4)
        ax.grid(True, ls=":", alpha=0.65, color="#1C2541")
        for sp_e in ax.spines.values():
            sp_e.set_color("#2B3A67")

    # Panel A: Z-Cut-Enantiomere (D- vs. L-Quarz vs. SiO2-Glas) & Schichtfolge
    axes[0, 0].plot(p["s3_arr"], p["en_d"], "o-", color="#00F5D4", lw=2.0, ms=4.2, label="Z-Cut D-Quarz (+1): Quarz / Co 1 nm / Ir 4 nm")
    axes[0, 0].plot(p["s3_arr"], p["en_l"], "s--", color="#4CC9F0", lw=1.9, ms=4.0, label="Z-Cut L-Quarz (-1): Exakte Vorzeichenspiegelung")
    axes[0, 0].plot(p["s3_arr"], p["en_inv"], "^-.", color="#FFD166", lw=1.8, ms=4.0, label="Falscher Stapel (Quarz / Ir 4 nm / Co 1 nm: -99% Verlust!)")
    axes[0, 0].plot(p["s3_arr"], p["en_g"], ":", color="#F72585", lw=2.0, label="Achirales Quarzglas (SiO₂-Nullprobe ≡ 0 µV)")
    axes[0, 0].axvline(-1.0, color="#70E000", ls=":", lw=1.1, label="Beth-Nullpunkt (ℓ=+1, s₃=-1 → J_z=0)")
    axes[0, 0].axhline(0.0, color="#2B3A67", lw=0.9)
    axes[0, 0].set_title("A. Z-Cut-(0001)-Enantiomer-Spiegelung & Schichtfolge-Wächter", color="#90E0EF", fontsize=9.9)
    axes[0, 0].set_xlabel("Photonenspin s₃ ∈ [-1, +1] bei OAM ℓ = +1 (I_DC = 3.5 mA, 0 T)", color="#E0E1DD")
    axes[0, 0].set_ylabel("Chiraler ISHE-Spannungshub [µV]", color="#E0E1DD")
    axes[0, 0].legend(loc="upper left", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.0)

    # Panel B: Waechter 1 (Koerzitiv-Hysterese vs. Mehrdomaenen-Barkhausen)
    bm = p["b_mT"]
    axes[0, 1].plot(bm, p["h_epi15"][0], "-", color="#00F5D4", lw=1.9, label="1.5 nm Gezüchtet (B_c = ±66.8 mT, OOP stabil)")
    axes[0, 1].plot(bm, p["h_epi15"][1], "--", color="#00F5D4", lw=1.4)
    axes[0, 1].plot(bm, p["h_spu10"][0], "-", color="#FFD166", lw=2.0, label=f"1.0 nm Gesputtert (B_c = ±{rf['b_coercive_mT']:.1f} mT, OOP stabil)")
    axes[0, 1].plot(bm, p["h_spu10"][1], "--", color="#FFD166", lw=1.4)
    axes[0, 1].plot(bm, p["h_spu15"][0], "-", color="#F72585", lw=1.4, label="1.5 nm Gesputtert (Labyrinth-Domänen + Barkhausen)")
    axes[0, 1].axvline(0.0, color="#90E0EF", ls=":", lw=1.0)
    axes[0, 1].set_ylim(-1.18, 1.28)
    axes[0, 1].set_title("B. Wächter 1: Eindomänen-Remanenz (0 T) vs. Labyrinth-Zerfall", color="#90E0EF", fontsize=9.9)
    axes[0, 1].set_xlabel("Externes Magnetfeld B_ext [mT]", color="#E0E1DD")
    axes[0, 1].set_ylabel("Normierte OOP-Magnetisierung m_z", color="#E0E1DD")
    axes[0, 1].legend(loc="upper left", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.1)

    # Panel C: Waechter 2 (Arrhenius-Neel SOT-Creep & automatische I_DC,safe-Grenze)
    axes[1, 0].plot(p["idc_arr"], p["cr_epi15"], "-", color="#00F5D4", lw=2.1, label="1.5 nm Gezüchtet (MBE)")
    axes[1, 0].plot(p["idc_arr"], p["cr_spu10"], "-", color="#FFD166", lw=2.1,
                    label=f"1.0 nm Gesputtert (I_DC,safe,max = {p['i_safe']:.2f} mA)")
    axes[1, 0].axhline(34.0, color="#70E000", ls=":", lw=1.3, label="Arrhenius-Schwelle Δ_min = 34.0")
    axes[1, 0].axvline(p["i_safe"], color="#F72585", ls="--", lw=1.2, label=f"Sichere Grenze {p['i_safe']:.2f} mA")
    axes[1, 0].set_title("C. Wächter 2: SOT-/Thermo-Creep Δ_mag(I_DC, T_spot) bei 0 T", color="#90E0EF", fontsize=9.9)
    axes[1, 0].set_xlabel("Lateraler Gleichstrom I_DC [mA]", color="#E0E1DD")
    axes[1, 0].set_ylabel("Stabilitätsbarriere Δ_mag = E_b / (k_B T_spot)", color="#E0E1DD")
    axes[1, 0].legend(loc="upper right", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.1)

    # Panel D: Warum Schritt 2 (AC-4-Schienen-Bus) zwingend ist: 0.85 V Gleichtakt vs. 0.15 mV ISHE
    idx4 = np.arange(4)
    cm_diff_uV = (np.array(p["cm_volts_mV"]) - np.min(p["cm_volts_mV"])) * 1e3
    axes[1, 1].bar(idx4 - 0.17, cm_diff_uV, width=0.34, color="#F72585",
                   label=f"DC-Gleichtakt-Versatz bei ±1% Dicke (bis {gc['sputter_1pct_cm_spread_uV']:.0f} µV → {gc['galvanic_series_leak_current_mA']:.2f} mA Leck!)")
    axes[1, 1].bar(idx4 + 0.17, [p["ishe_uV"]] * 4, width=0.34, color="#00F5D4",
                   label=f"Nutzbares ISHE-Quersignal ({p['ishe_uV']:.1f} µV an R_quer = {rf['r_trans_hall_ohm']:.1f} Ω)")
    axes[1, 1].set_yscale("log")
    axes[1, 1].set_ylim(10.0, 1.0e5)
    axes[1, 1].set_xticks(idx4)
    axes[1, 1].set_xticklabels(["Streifen 1\n(100.0%)", "Streifen 2\n(101.0%)", "Streifen 3\n(99.0%)", "Streifen 4\n(100.4%)"])
    axes[1, 1].set_title(
        f"D. Hall-Klemmen-Diagnose ({gc['cm_to_signal_ratio']:.0f}:1 DC-Gleichtakt → motiviert AC-4-Schienen-Bus)",
        color="#90E0EF", fontsize=9.8,
    )
    axes[1, 1].set_ylabel("Spannung an Hall-Ohren [µV, log-Skala]", color="#E0E1DD")
    axes[1, 1].legend(loc="upper right", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.0)

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.955])
    fig.savefig(out_png, dpi=150)
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(
        description="Schritt 1 & 2 von 4: Einzelstreifen-Physik, AC-4-Schienen-Lock-in-Bus & OES-Boltzmann (co_ir_strip_node.py)"
    )
    parser.add_argument("--mode", choices=tuple(FABRICATION_PROFILES.keys()), default="sputtered_poly")
    parser.add_argument("--d-co-nm", type=float, default=1.0)
    parser.add_argument("--d-ir-nm", type=float, default=4.0)
    parser.add_argument("--b-ext-T", type=float, default=0.0)
    parser.add_argument("--i-dc-mA", type=float, default=3.5)
    parser.add_argument("--quartz-chirality", type=int, choices=(-1, 0, 1), default=1)
    parser.add_argument(
        "--step", choices=("all", "1", "2"), default="all",
        help="Ausfuehrungsumfang: '1' = nur Einzelstreifen, '2' = nur 4-Schienen-Bus, 'all' = Schritt 1 + 2",
    )
    parser.add_argument("--gate-only", action="store_true")
    parser.add_argument("--out", default="co_ir_strip_node_step1.png")
    parser.add_argument("--bus-out", default="co_ir_4rail_bus_step2.png")
    parser.add_argument("--json-out", default="co_ir_strip_node_report.json")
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
            f"(noise_Hall={rf['noise_trans_hall_nV_rtHz']:.3f} nV/rtHz) | "
            f"I_DC,safe_max={rf['i_dc_safe_max_mA']:.2f} mA | "
            f"D/L/SiO2=({zc['d_quartz_uV']:+.1f}/{zc['l_quartz_uV']:+.1f}/{zc['amorphous_sio2_glass_uV']:.1f}) uV | "
            f"InvStackLoss={zc['inverted_stack_attenuation_pct']:.1f}% | "
            f"GalvanicClash={gc['sputter_1pct_cm_spread_uV']:.0f} uV ({gc['galvanic_series_leak_current_mA']:.3f} mA leak)"
        )
        if not args.gate_only and args.out:
            print(f"[Schritt-1-Dashboard gespeichert] {args.out}")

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
            f"CM_Leak={ac['ac_bus_residual_cm_leak_uV']:.2e} uV ({ac['ac_bus_dc_leak_current_pA']:.2f} pA) | "
            f"Rank4_Tomo_Err={tm['max_basis_recovery_err']:.1e} | "
            f"OES_Spot_Err={tm['oes_spot_err_K']:.1e} K | "
            f"Drift_S1+S2_Err={sw['max_cal_sum_S1_plus_S2_err']:.2e} | "
            f"CollapseGuard_1p5nm={tm['multidomain_1p5nm_collapse_blocked']}"
        )
        if not args.gate_only and args.bus_out:
            print(f"[Schritt-2-Dashboard gespeichert] {args.bus_out}")

    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(clean_out, fh, indent=2, ensure_ascii=False)
        print(f"[JSON-Report gespeichert] {args.json_out}")


if __name__ == "__main__":
    main()
