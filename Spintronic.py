import argparse
import hashlib
import importlib.util
import json
import math
import os
import sys
import tempfile

try:
    import tkinter as tk
    from tkinter import ttk, messagebox, filedialog
    HAS_TKINTER = True
except ImportError:
    tk = None
    ttk = None
    messagebox = None
    filedialog = None
    HAS_TKINTER = False

import numpy as np
from scipy.signal import hilbert
from scipy.interpolate import CubicSpline
from scipy.special import j1, hyp1f1, hyperu, gamma, j0, jv


def _lade_kompatibles_spinmodul():
    """Lädt ausschließlich das kanonische Spinmodul.py aus dem Hauptverzeichnis."""
    basis_dir = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    kandidat = os.path.join(basis_dir, "Spinmodul.py")
    if os.path.isfile(kandidat):
        spec = importlib.util.spec_from_file_location("Spinmodul", kandidat)
        mod = importlib.util.module_from_spec(spec)
        sys.modules["Spinmodul"] = mod
        spec.loader.exec_module(mod)
        return mod

    import Spinmodul as _sm
    return _sm

_SPINMODUL = _lade_kompatibles_spinmodul()
SPINMODUL_PFAD = os.path.abspath(getattr(_SPINMODUL, "__file__", "")) if getattr(_SPINMODUL, "__file__", None) else ""
CPASS_NEGF_Solver = _SPINMODUL.CPASS_NEGF_Solver
berechne_effektives_alpha_aus_reglern = _SPINMODUL.berechne_effektives_alpha_aus_reglern
berechne_spin_diffusions_skalierung = _SPINMODUL.berechne_spin_diffusions_skalierung
berechne_iridium_spin_memory_loss = _SPINMODUL.berechne_iridium_spin_memory_loss
berechne_smr_cpass_mod = _SPINMODUL.berechne_smr_cpass_mod
berechne_kapitza_grenzflaechen_temperaturen = _SPINMODUL.berechne_kapitza_grenzflaechen_temperaturen
ermittle_effektiven_kegelwinkel_deg = getattr(
    _SPINMODUL, "ermittle_effektiven_kegelwinkel_deg",
    lambda r: abs(float(r["cone_deg"])) if r.get("cone_deg") is not None else (
        abs(float(r.get("theta_deg", 45.0))) if abs(float(r.get("theta_deg", 45.0))) > 1e-6
        else (0.0 if int(round(float(r.get("oam_ell", 1)))) == 0 else 45.0)
    ),
)
berechne_wkb_ci_isolation = getattr(
    _SPINMODUL, "berechne_wkb_ci_isolation", lambda d_ci_m, **kw: (1.0, 0.0)
)
berechne_fuchs_sondheimer_tinkham_schirmung = getattr(
    _SPINMODUL, "berechne_fuchs_sondheimer_tinkham_schirmung",
    lambda d_film_m, sigma_bulk, **kw: {"G_sq": 0.0, "G_over_G0": 0.0, "T_tinkham": 1.0, "se_tinkham_db": 0.0}
)
berechne_schelkunoff_mehrfachreflexion_db = getattr(
    _SPINMODUL, "berechne_schelkunoff_mehrfachreflexion_db", lambda d1_eff, delta_skin, sigma_dyn, **kw: (0.0, 1.0)
)

from fractions import Fraction


def _lade_kompatibles_planckmodul():
    """Lädt Planck.py (v5) einmalig vorab ohne Zirkularimport (Planck lädt nur Spinmodul)."""
    if "Planck" in sys.modules and hasattr(sys.modules["Planck"], "berechne_eb_winkelkopplung_5h"):
        return sys.modules["Planck"]
    basis_dir = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    kandidat = os.path.join(basis_dir, "Planck.py")
    if os.path.isfile(kandidat):
        spec = importlib.util.spec_from_file_location("Planck", kandidat)
        mod = importlib.util.module_from_spec(spec)
        sys.modules["Planck"] = mod
        spec.loader.exec_module(mod)
        return mod
    return None


_PLANCK_MODUL = _lade_kompatibles_planckmodul()

# Exakte rationale Referenz-Zertifikate (Säule A) für O(1)-Einsetzprobe im Zeitschritt ohne Löser-Aufruf
_STEP_REF_HEYDEMANN_Q = {
    "kobalt_50c": (
        Fraction(642660376641, 1408233460000),
        Fraction(-128016969, 70411673),
        Fraction(-305958, 70411673),
        Fraction(-81082198, 1760291825),
        Fraction(7211988, 1760291825),
        Fraction(21175422081, 1408233460000),
    ),
    "kryo_80K": (
        Fraction(3364596947557, 11848506368000),
        Fraction(-16829068513, 14810632960),
        Fraction(-6608019, 370265824),
        Fraction(-179156109, 18513291200),
        Fraction(-43827779, 185132912000),
        Fraction(292485798607, 59242531840000),
    ),
}


class StepVertexCollector:
    """
    Stufe-1-Zeitschritt-Brücke (ohne front_back_daempfung in der Schleife):
      1. vorab_uebergabe_5h(...)          : O(1)-Vorab-Weitergabe an Planck.py in jedem dt-Schritt
      2. registriere_zeitschritt_zeilen(...): Baut an den 21 Scheitelpunkten beide Primal-Zeilen (+1/-1)
                                            auf; prüft Referenz-Slots sofort per Einsetzprobe ohne Löser
      3. finalisiere_zertifikat()         : Ruft den rationalen Farkas-Löser maximal 1x nach Schleifenende
    """
    def __init__(self, regler: dict, props_mat: dict, t_front: float, t_hop_mev: float):
        self.pl = _PLANCK_MODUL
        self.t_front = float(t_front)
        self.t_hop_mev = float(t_hop_mev)
        self.theta_deg = float(regler["theta_deg"])
        self.lambda_val = float(regler["lambda_val"])
        self.diam_val = float(regler["diam_val"])
        self.t_melt_k = float(props_mat.get("t_melt", 1495.0)) + 273.15
        self.material_typ = str(regler.get("material_typ", "Supraleiter"))
        self.ambient_k = float(regler.get("ambient_temp", -196.0)) + 273.15
        self.ist_kryo_sl = (self.material_typ == "Supraleiter") and (self.ambient_k < T_CRIT_KELVIN)
        self.strict_assert = bool(regler.get("strict_vertex_assert", False))

        # Frame-Zuordnung für die 21 Pulsscheitel-Punkte (tau = 3.50..6.50 s) & 21 Nachlauf-Punkte
        self._crest_map = {
            int(round((self.t_front + 3.50 + k * 0.15) / 0.01)): k for k in range(21)
        }
        self._dark_tail_map = {
            int(round((self.t_front + 10.10 + k * 0.09) / 0.01)): k for k in range(21)
        }

        # Erkennt zertifizierte Standard-Referenzprofile für löserfreie Sofort-Einsetzprobe
        self.ref_slot_name = self._erkenne_referenz_slot(regler)
        self.ref_heyd_q = _STEP_REF_HEYDEMANN_Q.get(self.ref_slot_name)

        # Passive 5H-Zeitreihen (aus Vorab-Übergabe in jedem Zeitschritt)
        self.n_eff_5h_list = []
        self.theta_eff_5h_list = []
        self.eta_airy_5h_list = []
        self.z_wave_5h_list = []

        # Rationale LP-Zeilenpuffer (je 2 Zeilen +1/-1 pro Stützstelle -> 42 Zeilen)
        self.M_heyd_rows = []
        self.rhs_heyd_vals = []
        self.uv_crest_fracs = []
        self.uv_dark_radii_sq = []
        self.M_ec_rows = []
        self.rhs_ec_vals = []

        # Laufzeit-Wächter über alle Frames
        self.ref_heyd_rows_ok_count = 0
        self.cap_50t_ok = True
        self.env_112t_ok = True
        self.dyson_pole_free = True
        self.min_dyson_gap_mev = float("inf")
        self.melt_safe = True
        self.kryo_back_meissner_safe = True
        self.dark_oes_zero = True

    @staticmethod
    def _erkenne_referenz_slot(regler: dict) -> str:
        theta_d = float(regler.get("theta_deg", 45.0))
        std_gemeinsam = (
            abs(float(regler.get("diam_val", 0.3)) - 0.3) < 1e-12
            and abs(float(regler.get("gas_pressure_pa", 2.0)) - 2.0) < 1e-12
            and abs(float(regler.get("gas_distance", 0.1)) - 0.1) < 1e-12
            and abs(float(regler.get("E0_val", 50.0)) - 50.0) < 1e-12
            and abs(float(regler.get("lambda_val", 0.1)) - 0.1) < 1e-12
            and abs(theta_d - 45.0) < 1e-12
            and abs(float(regler.get("theta_pol_deg", theta_d)) - 45.0) < 1e-12
            and int(regler.get("oam_ell", 1)) == 1
            and abs(float(regler.get("sam_sigma", 1.0)) - 1.0) < 1e-12
            and abs(float(regler.get("d_film_nm", 10.0)) - 10.0) < 1e-12
            and abs(float(regler.get("d_ci_nm", 500.0)) - 500.0) < 1e-12
            and str(regler.get("gas_typ", "")) == "Iridium-Staub"
            and (not bool(regler.get("highz_active", False)))
            and (not bool(regler.get("eemd_active", False)))
            and bool(regler.get("platte_fest", True))
        )
        if not std_gemeinsam:
            return ""
        mat = str(regler.get("material_typ", ""))
        d1 = float(regler.get("d1_val", 0.0))
        t_amb = float(regler.get("ambient_temp", 0.0))
        if mat == "Kobalt-Einkristall (hcp)" and abs(d1 - 0.1) < 1e-12 and abs(t_amb - 50.0) < 1e-12:
            return "kobalt_50c"
        if mat == "Supraleiter" and abs(d1 - 0.04) < 1e-12 and abs(t_amb - (-193.15)) < 1e-12:
            return "kryo_80K"
        return ""

    def vorab_uebergabe_5h(
        self, t_akt: float, tau_akt: float, e0_eff_gas: float, b_total_tesla: float, b_phonon: float
    ) -> dict:
        """Übergibt Feld- & Geometriewerte VOR schild.update_schild an Planck.py (Stufe 1: passiv)."""
        if b_phonon < -1e-12 or b_phonon > 50.0 + 1e-9:
            self.cap_50t_ok = False
        if b_total_tesla > 112.0:
            self.env_112t_ok = False

        if self.pl is not None:
            p5h = self.pl.berechne_eb_winkelkopplung_5h(
                self.theta_deg,
                float(e0_eff_gas),
                B_ext_T=float(b_total_tesla),
                lambda_m=self.lambda_val,
                diam_m=self.diam_val,
            )
            n_eff = float(p5h["n_eff"])
            th_eff = float(p5h["theta_eff_deg"])
            eta_airy = float(p5h["eta_airy"])
            z_wave = float(p5h["Z_wave_ohm"])
        else:
            n_eff, th_eff, eta_airy, z_wave = 1.0, self.theta_deg, 1.0, Z_VAKUUM
            p5h = {"n_eff": n_eff, "theta_eff_deg": th_eff, "eta_airy": eta_airy, "Z_wave_ohm": z_wave}

        self.n_eff_5h_list.append(n_eff)
        self.theta_eff_5h_list.append(th_eff)
        self.eta_airy_5h_list.append(eta_airy)
        self.z_wave_5h_list.append(z_wave)

        if self.strict_assert:
            assert self.cap_50t_ok and self.env_112t_ok and n_eff >= 1.0 - 1e-12
        return p5h

    def registriere_zeitschritt_zeilen(
        self,
        frame_idx: int,
        t_akt: float,
        tau_akt: float,
        mean_t_k: float,
        t_back_k: float,
        ed_mev: float,
        zeeman_mev: float,
        e_cpass_raw: float,
        liss_i: float,
        liss_q: float,
        oes_322: float,
        oes_459: float,
    ) -> None:
        """Prüft Frame-Wächter und baut an Stützstellen sofort beide Primal-Zeilen (+1 / -1) in Q auf."""
        dyson_gap = self.t_hop_mev - abs(float(ed_mev) - 0.5 * float(zeeman_mev))
        if dyson_gap < self.min_dyson_gap_mev:
            self.min_dyson_gap_mev = dyson_gap
        if dyson_gap <= 0.0:
            self.dyson_pole_free = False
        if mean_t_k >= self.t_melt_k:
            self.melt_safe = False
        if self.ist_kryo_sl and t_back_k >= T_CRIT_KELVIN:
            self.kryo_back_meissner_safe = False
        if (t_akt < self.t_front or tau_akt > 10.0) and (abs(oes_322) > 0.0 or abs(oes_459) > 0.0):
            self.dark_oes_zero = False

        if frame_idx in self._crest_map:
            k = self._crest_map[frame_idx]
            u_f = Fraction(int(round(float(liss_i) * 100.0)), 100)
            v_f = Fraction(int(round(float(liss_q) * 100.0)), 100)
            self.uv_crest_fracs.append((u_f, v_f))

            # Beide Primal-Zeilen (+1 = ober, -1 = unter) für Heydemann (5 Parameter)
            row_h_pos = [Fraction(1), v_f * v_f, u_f * v_f, u_f, v_f]
            rhs_h_pos = u_f * u_f
            row_h_neg = [-x for x in row_h_pos]
            rhs_h_neg = -rhs_h_pos
            self.M_heyd_rows.append(row_h_pos)
            self.rhs_heyd_vals.append(rhs_h_pos)
            self.M_heyd_rows.append(row_h_neg)
            self.rhs_heyd_vals.append(rhs_h_neg)

            # Bei Referenz-Slot: sofortige O(1)-Einsetzprobe beider Zeilen ohne Zertifikats-Löser!
            if self.ref_heyd_q is not None:
                c0, c1, c2, c3, c4, eps_ref = self.ref_heyd_q
                c_vec = (c0, c1, c2, c3, c4)
                ok_pos = sum(m_j * c_j for m_j, c_j in zip(row_h_pos, c_vec)) + eps_ref >= rhs_h_pos
                ok_neg = sum(m_j * c_j for m_j, c_j in zip(row_h_neg, c_vec)) + eps_ref >= rhs_h_neg
                if ok_pos:
                    self.ref_heyd_rows_ok_count += 1
                if ok_neg:
                    self.ref_heyd_rows_ok_count += 1
                if self.strict_assert:
                    assert ok_pos and ok_neg, f"Primal-Zeile an Stützstelle k={k} verletzt!"

            # Beide Primal-Zeilen (+1 / -1) für Fidelity e_cpass_raw [uV/m] (3 Parameter)
            u_g = Fraction(k - 10, 10)
            y_ec = Fraction(int(round(float(e_cpass_raw) * 1e9)), 1000)
            row_e_pos = [Fraction(1), u_g, u_g * u_g]
            self.M_ec_rows.append(row_e_pos)
            self.rhs_ec_vals.append(y_ec)
            self.M_ec_rows.append([-x for x in row_e_pos])
            self.rhs_ec_vals.append(-y_ec)

        if frame_idx in self._dark_tail_map:
            u_d = Fraction(int(round(float(liss_i) * 100.0)), 100)
            v_d = Fraction(int(round(float(liss_q) * 100.0)), 100)
            self.uv_dark_radii_sq.append(u_d * u_d + v_d * v_d)

    def finalisiere_zertifikat(self):
        """Einmaliger Abschluss nach Schleifenende (max. 1x Farkas-Löser pro Kanal, JSON-sicher)."""
        heyd_mode = "unverified"
        heyd_eps_str = "0/1"
        heyd_neg_c1_float = 1.0
        ec_eps_str = "0/1"
        farkas_solver_calls = 0

        if self.ref_heyd_q is not None and self.ref_heyd_rows_ok_count == 42:
            # Referenz-Profil bereits komplett im Zeitschritt per Einsetzprobe zertifiziert (0 Löser-Aufrufe)
            c0, c1, _, _, _, eps_h = self.ref_heyd_q
            heyd_mode = f"step_substitution_{self.ref_slot_name}"
            heyd_eps_str = f"{eps_h.numerator}/{eps_h.denominator}"
            heyd_neg_c1_float = float(-c1)
        elif len(self.uv_crest_fracs) == 21:
            radii_crest = [u * u + v * v for u, v in self.uv_crest_fracs]
            r_span = max(radii_crest) - min(radii_crest)
            if r_span <= Fraction(3, 250) or self.pl is None or not hasattr(self.pl, "loese_exaktes_farkas_zertifikat"):
                eps_c = r_span / 2
                heyd_mode = "circle_minimax_exact"
                heyd_eps_str = f"{eps_c.numerator}/{eps_c.denominator}"
                heyd_neg_c1_float = 1.0
            else:
                c_h, eps_h, _ = self.pl.loese_exaktes_farkas_zertifikat(self.M_heyd_rows, self.rhs_heyd_vals)
                farkas_solver_calls += 1
                heyd_mode = "farkas_6pt_solved_once"
                heyd_eps_str = f"{eps_h.numerator}/{eps_h.denominator}"
                heyd_neg_c1_float = float(-c_h[1])

        if len(self.M_ec_rows) == 42 and self.pl is not None and hasattr(self.pl, "loese_exaktes_farkas_zertifikat"):
            _, eps_ec, _ = self.pl.loese_exaktes_farkas_zertifikat(self.M_ec_rows, self.rhs_ec_vals)
            farkas_solver_calls += 1
            ec_eps_str = f"{eps_ec.numerator}/{eps_ec.denominator}"

        dark_circle_eps_str = "0/1"
        if self.uv_dark_radii_sq:
            eps_dk = (max(self.uv_dark_radii_sq) - min(self.uv_dark_radii_sq)) / 2
            dark_circle_eps_str = f"{eps_dk.numerator}/{eps_dk.denominator}"

        eta_arr = np.asarray(self.eta_airy_5h_list, dtype=float)
        cert_summary = {
            "stage": "stage1_passive_no_front_back",
            "heydemann_mode": heyd_mode,
            "heydemann_primal_rows": len(self.M_heyd_rows),
            "heydemann_eps_q": heyd_eps_str,
            "heydemann_neg_c1": round(heyd_neg_c1_float, 6),
            "fidelity_ec_primal_rows": len(self.M_ec_rows),
            "fidelity_ec_eps_uVm_q": ec_eps_str,
            "dark_tail_circle_eps_q": dark_circle_eps_str,
            "farkas_solver_calls": farkas_solver_calls,
            "peak_eta_airy_5h": round(float(np.max(eta_arr)) if len(eta_arr) else 0.0, 6),
            "min_dyson_gap_mev": round(float(self.min_dyson_gap_mev), 4),
            "guards": {
                "cap_50t_ok": self.cap_50t_ok,
                "env_112t_ok": self.env_112t_ok,
                "dyson_pole_free": self.dyson_pole_free,
                "melt_safe": self.melt_safe,
                "kryo_back_meissner_safe": self.kryo_back_meissner_safe,
                "dark_oes_zero": self.dark_oes_zero,
            },
        }
        if self.strict_assert:
            assert all(cert_summary["guards"].values()), f"Step-Vertex-Guard verletzt: {cert_summary['guards']}"

        sigs_5h = {
            "n_eff_5H_sig": np.asarray(self.n_eff_5h_list, dtype=float),
            "theta_eff_5H_sig": np.asarray(self.theta_eff_5h_list, dtype=float),
            "eta_airy_5H_sig": eta_arr,
            "z_wave_5H_sig": np.asarray(self.z_wave_5h_list, dtype=float),
        }
        return cert_summary, sigs_5h


# Fundamentale Naturkonstanten
EPSILON_0 = 8.8541878128e-12                # Elektrische Feldkonstante [F/m]
MU_0 = 4.0 * math.pi * 1e-7                 # Magnetische Feldkonstante [H/m]
C_LIGHT = 1.0 / math.sqrt(EPSILON_0 * MU_0) # Vakuum-Lichtgeschwindigkeit [m/s]
KB_BOLTZMANN = 1.380649e-23                 # Boltzmann-Konstante [J/K]
E_CHARGE = 1.602176634e-19                  # Elementarladung [C]
HBAR = 1.054571817e-34                      # Reduziertes Plancksches Wirkungsquantum [Js]
M_ELEC = 9.1093837015e-31                   # Elektronenmasse [kg]
R_UNIVERSAL = 8.314462618                   # Universelle Gaskonstante [J/(mol*K)]
N_E_BODEN = 1.0e4                           # Fundamentaler Hintergrund-Ionisationspegel [1/m^3]
N_AVOGADRO = 6.02214076e23                  # Avogadro-Konstante [1/mol]
T_CRIT_KELVIN = 92.0       
LONDON_DEPTH_0 = 150e-9       
ATOMIC_LAYER_THICKNESS = 2.026e-10  
f_resonanz = 1.1364

# Wellenwiderstand & Druck-Umrechnungsfaktor
Z_VAKUUM = math.sqrt(MU_0 / EPSILON_0) # Vakuum-Wellenwiderstand (~376.73 Ohm)
TORR_IN_PA = 101325.0 / 760.0          # Umrechnungsfaktor Torr in Pascal

MATERIAL_PROPERTIES = {
    "S235-Stahl": {
        "density": 7870.0, "cp": 460.0, "alpha_v": 1.2e-5, 
        "t_melt": 1500.0, "t_boil": 2860.0, "enthalpy": 6.5e6, 
        "molar_mass": 0.055845, "nu_min": 5.0e11, 
        "emissivity": 0.35, "gamma_mech": 0.25, "eta_em": 0.80,
        "d_atomic": 2.026e-10,
        # CPASS-Erweiterung:
        "v_sound": 5100.0, "tau_ph": 2.5e-12, 
        "omega_ph": 6.5e13, "theta_sh": 0.04,
        "work_function_ev": 4.5,
        "lambda_sd": 8.5e-9
    },
    "Iridium": {
        "density": 22560.0, "cp": 130.0, "alpha_v": 6.8e-6, 
        "t_melt": 2446.0, "t_boil": 4130.0, "enthalpy": 1.1e7, 
        "molar_mass": 0.1922, "nu_min": 1.0e11, 
        "emissivity": 0.15, "gamma_mech": 0.03, "eta_em": 0.45,
        "d_atomic": 2.217e-10,
        # CPASS-Erweiterung:
        "v_sound": 4650.0, "tau_ph": 1.2e-12, 
        "omega_ph": 4.5e13, "theta_sh": 0.12,
        "work_function_ev": 5.6,
        "lambda_sd": 1.5e-9
    },
    "Supraleiter": {
        "density": 6300.0, "cp": 300.0, "alpha_v": 1.0e-5, 
        "t_melt": 1000.0, "t_boil": 2000.0, "enthalpy": 4.0e6, 
        "molar_mass": 0.089, "nu_min": 1.0e9,
        "emissivity": 0.25, "gamma_mech": 0.005, "eta_em": 0.15,
        "d_atomic": 3.890e-10, "gamma_v": 300.0,
        # CPASS-Erweiterung (Kondensat dämpft normale Streuung):
        "v_sound": 4200.0, "tau_ph": 5.0e-12, 
        "omega_ph": 8.0e13, "theta_sh": 0.01,
        "work_function_ev": 4.8,
        "lambda_sd": 20.0e-9
    },
    "Kobalt-Einkristall (hcp)": {
        "density": 8900.0, "cp": 420.0, "alpha_v": 3.6e-5, 
        "t_melt": 1495.0, "t_boil": 2927.0, "enthalpy": 7.0e6, 
        "molar_mass": 0.058933, "nu_min": 3.0e11, 
        "emissivity": 0.22, "gamma_mech": 0.15, "eta_em": 0.70,
        "d_atomic": 2.034e-10,  # Halbe Gitterkonstante c/2 entlang der leichten c-Achse
        # CPASS & Phononen-Transport:
        "v_sound": 4720.0, "tau_ph": 2.0e-12, 
        "omega_ph": 5.5e13, "theta_sh": 0.02,
        # Magnetische Kenngrößen (hcp [0001]):
        "Ku": 4.5e5,            # Uniaxiale Anisotropiekonstante K_u [J/m³]
        "Ms": 1.4e6,            # Sättigungsmagnetisierung M_s [A/m] (mu0*Ms ~ 1.76 T)
        "t_curie": 1115.0,      # Curie-Temperatur [°C]
        "work_function_ev": 5.0,
        "lambda_sd": 38.0e-9
    }
}

GAS_PROFILE = {
    "Vakuum": {
        "breakdown_V_m": float('inf'), "A": 0.0, "B": 0.0,
        "m_ion": 28.96 * 1.660539e-27, "ion_ev": 0.0,
        "r_grain": 0.0, "a_lattice": 0.0, "plasma_omega_ir": 0.0, "is_dust": False
    },
    "Argon": {
        "breakdown_V_m": 1.2e6, "A": 12.0, "B": 180.0,
        "m_ion": 39.95 * 1.660539e-27, "ion_ev": 15.8,
        "r_grain": 0.0, "a_lattice": 0.0, "plasma_omega_ir": 0.0, "is_dust": False
    },
    "Stickstoff (N2)": {
        "breakdown_V_m": 3.2e6, "A": 12.0, "B": 340.0,
        "m_ion": 28.02 * 1.660539e-27, "ion_ev": 15.6,
        "r_grain": 0.0, "a_lattice": 0.0, "plasma_omega_ir": 0.0, "is_dust": False
    },
    "Helium": {
        "breakdown_V_m": 1.0e6, "A": 5.0, "B": 115.0,
        "m_ion": 4.00 * 1.660539e-27, "ion_ev": 24.6,
        "r_grain": 0.0, "a_lattice": 0.0, "plasma_omega_ir": 0.0, "is_dust": False
    },
    "Iridium-Staub": {
        "breakdown_V_m": 0.75e6,                 # Schnelle Vorionisation durch Feldemission an Nanoclustern
        "A": 18.0, 
        "B": 240.0,
        "m_ion": 192.22 * 1.660539e-27,          # Atommasse (~3.19e-25 kg) für Ionengeschwindigkeit
        "ion_ev": 8.97,                          # Ionisationsenergie Iridium
        "work_function_ev": 5.6,                 # Austrittsarbeit metallischer Cluster
        "r_grain": 2.5e-9,                       # 2.5 nm Nanocluster (verhindert ballistische Zerstörung)
        "a_lattice": 0.3839e-9,                  # fcc-Gitterkonstante aus Iridiumringe.py (Debye-Scherrer/Bragg)
        "plasma_omega_ir": 1.4e16,               # Iridium-Plasmafrequenz aus Iridiumringe.py
        "is_dust": True
    }
}

# =============================================================================
# SELBSTBESCHREIBENDER SCHNITTSTELLEN-VERTRAG FÜR SATELLITEN- & SUBSLOT-MODULE
# Erlaubt die eigenständige Erweiterung einzelner Auswerteprogramme (OES, PDV,
# Talbot-Sheath, Dualpol, Membran-Moden, Magnon-Transistor, Flugdynamik 5A),
# ohne internen Simulationscode aus Spintronic.py duplizieren zu müssen.
# =============================================================================
IRIDIUM_OES_LINIENPAAR = {
    "L1": {
        "name": "Ir I 322.08 nm (obere UV-Linie)",
        "lambda_nm": 322.08,
        "delta_e_ev": 4.20,
        "A_ul": 5.20e7,
        "f_lu": 0.097,
        "g0": 10.0, "gu": 12.0, "gl": 10.0,
        "low_frac": 0.80,
    },
    "L2": {
        "name": "Ir I 459.25 nm (untere VIS-Linie)",
        "lambda_nm": 459.25,
        "delta_e_ev": 2.70,
        "A_ul": 2.10e7,
        "f_lu": 0.065,
        "g0": 10.0, "gu": 10.0, "gl": 10.0,
        "low_frac": 0.80,
    },
    "delta_E_boltzmann_eV": 1.50,
}

DEFAULT_REGLER = {
    "d1_val": 0.1,
    "diam_val": 0.3,
    "gas_pressure_pa": 2.0,
    "gas_distance": 0.1,
    "E0_val": 50.0,
    "lambda_val": 0.1,
    "theta_deg": 45.0,
    "theta_pol_deg": 45.0,
    "oam_ell": 1,
    "ambient_temp": 50.0,
    "sam_sigma": 1.0,
    "d_film_nm": 10.0,
    "d_ci_nm": 500.0,
    "material_typ": "Kobalt-Einkristall (hcp)",
    "gas_typ": "Iridium-Staub",
    "highz_active": False,
    "eemd_active": False,
    "platte_fest": True,
}

REFERENCE_SLOT_PROFILES = {
    "kobalt_50c": {
        "title": "Kobalt/Iridium-Bilayer (50 C)",
        "subslot_dir": "slots/oes_kobalt_50c",
        "config": {
            "d1_val": 0.1, "diam_val": 0.3, "gas_pressure_pa": 2.0, "gas_distance": 0.1,
            "E0_val": 50.0, "lambda_val": 0.1, "theta_deg": 45.0, "oam_ell": 1,
            "ambient_temp": 50.0, "sam_sigma": 1.0, "d_film_nm": 10.0, "d_ci_nm": 500.0,
            "material_typ": "Kobalt-Einkristall (hcp)", "gas_typ": "Iridium-Staub",
            "highz_active": False, "eemd_active": False, "platte_fest": True,
        },
    },
    "kryo_80K": {
        "title": "Kryo-Supraleiter-Bilayer (80 K < T_c = 92 K)",
        "subslot_dir": "slots/oes_kryo_80K",
        "config": {
            "d1_val": 0.04, "diam_val": 0.3, "gas_pressure_pa": 2.0, "gas_distance": 0.1,
            "E0_val": 50.0, "lambda_val": 0.1, "theta_deg": 45.0, "oam_ell": 1,
            "ambient_temp": -193.15, "sam_sigma": 1.0, "d_film_nm": 10.0, "d_ci_nm": 500.0,
            "material_typ": "Supraleiter", "gas_typ": "Iridium-Staub",
            "highz_active": False, "eemd_active": False, "platte_fest": True,
        },
    },
    "dunkelfenster": {
        "title": "Heydemann-Dunkelfenster (Nachlauf tau > 10.1 s bei E0 = 50)",
        "subslot_dir": "slots",
        "config": {
            "d1_val": 0.1, "diam_val": 0.3, "gas_pressure_pa": 2.0, "gas_distance": 0.1,
            "E0_val": 50.0, "lambda_val": 0.1, "theta_deg": 45.0, "oam_ell": 1,
            "ambient_temp": 50.0, "sam_sigma": 1.0, "d_film_nm": 10.0, "d_ci_nm": 500.0,
            "material_typ": "Kobalt-Einkristall (hcp)", "gas_typ": "Iridium-Staub",
            "highz_active": False, "eemd_active": False, "platte_fest": True,
        },
    },
    "oes_dunkelfenster": {
        "title": "Stromloses OES-Dunkelfenster (E0 = 0, Null-Emission)",
        "subslot_dir": "slots/oes_dunkelfenster",
        "config": {
            "d1_val": 0.1, "diam_val": 0.3, "gas_pressure_pa": 2.0, "gas_distance": 0.1,
            "E0_val": 0.0, "lambda_val": 0.1, "theta_deg": 45.0, "oam_ell": 1,
            "ambient_temp": 50.0, "sam_sigma": 1.0, "d_film_nm": 10.0, "d_ci_nm": 500.0,
            "material_typ": "Kobalt-Einkristall (hcp)", "gas_typ": "Iridium-Staub",
            "highz_active": False, "eemd_active": False, "platte_fest": True,
        },
    },
    "kobalt_monolith": {
        "title": "Monolithisches Kobalt-Referenzsubstrat (ohne Bilayer-Film)",
        "subslot_dir": "slots",
        "config": {
            "d1_val": 0.1, "diam_val": 0.3, "gas_pressure_pa": 2.0, "gas_distance": 0.1,
            "E0_val": 50.0, "lambda_val": 0.1, "theta_deg": 45.0, "oam_ell": 1,
            "ambient_temp": 50.0, "sam_sigma": 1.0, "d_film_nm": 0.0, "d_ci_nm": 0.0,
            "material_typ": "Kobalt-Einkristall (hcp)", "gas_typ": "Iridium-Staub",
            "highz_active": False, "eemd_active": False, "platte_fest": True,
        },
    },
}

_SLOT_ALIAS_MAP = {
    "kobalt_50c": "kobalt_50c",
    "kryo_80k": "kryo_80K",
    "kryo_80K": "kryo_80K",
    "dunkelfenster": "dunkelfenster",
    "oes_dunkelfenster": "oes_dunkelfenster",
    "kobalt_monolith": "kobalt_monolith",
}

SIGNAL_SCHEMA = {
    "zeit": ("s", "Zeitachse (dt = 0.01 s)"),
    "T_FRONT": ("s", "Eintreffzeitpunkt der Wellenfront (Skalar)"),
    "puls_envelope": ("1", "sin^2(pi * tau / 10 s) Puls-Einhuellende"),
    "E0_eff_gas_sig": ("V/m", "Effektives elektrisches Feld im Gasspalt inkl. Stehwelle"),
    "T_e_eV": ("eV", "Elektronentemperatur im Plasmaspalt (stufenfrei ab k_B*T_amb/e)"),
    "n_e_m3": ("1/m^3", "Elektronendichte im Plasmaspalt (ab N_E_BODEN = 1e4)"),
    "phi_sheath_sig": ("V", "Bohm-Randschichtpotenzial phi_sheath"),
    "d_sheath_sig": ("m", "Magnetozentrifugal gepinchte Debye-/Child-Langmuir-Schichtdicke"),
    "ion_flux_sig": ("1/(m^2*s)", "Bohm-Ionenfluss auf die Scheibenfront"),
    "p_cluster_sig": ("Pa", "Kinetischer Impulsdruck der Iridium-Nanocluster (Zone 1)"),
    "oes_raw": ("Photonen/(m^3*s)", "Ungeglaettete Emissionsrate Hauptlinie (Ir I 322.08 nm)"),
    "oes_raw_459": ("Photonen/(m^3*s)", "Ungeglaettete Emissionsrate Zweitlinie (Ir I 459.25 nm)"),
    "oes_k_atom_322": ("1", "Atomarer Boltzmann- & Mewe-Fluchtfaktor fuer Ir I 322.08 nm"),
    "oes_k_atom_459": ("1", "Atomarer Boltzmann- & Mewe-Fluchtfaktor fuer Ir I 459.25 nm"),
    "oes_emission": ("Photonen/(m^3*s)", "Geglaettete Emissionsrate im aktiven Pulsfenster"),
    "temperatur_sig": ("degC", "Scheibentemperatur im Zentrum [C]"),
    "temperatur_kelvin": ("K", "Scheibentemperatur im Zentrum [K]"),
    "temp_front_kelvin": ("K", "Lokale Vorderseitentemperatur der Scheibe [K]"),
    "temp_back_kelvin": ("K", "Lokale Rueckseitentemperatur der Scheibe [K]"),
    "dT_junction_sig": ("K", "Kapitza-Temperatursprung T_R - T_L an der aktiven Grenzflaeche"),
    "ed_shift_sig": ("meV", "Grenzflaechenpotenzial-Verschiebung epsilon_d"),
    "cluster_cov_sig": ("1", "Bedeckungsgrad abgeschiedener Iridium-Nanocluster [0..1]"),
    "j_L_sig": ("N/m", "Geglaettete chirale Drehimpulsstromdichte J_L"),
    "j_L_raw": ("N/m", "Ungeglaettete chirale Drehimpulsstromdichte J_L"),
    "e_cpass_sig": ("V/m", "Geglaettetes inverses Spin-Hall-Feld E_cpass"),
    "e_cpass_raw": ("V/m", "Ungeglaettetes inverses Spin-Hall-Feld E_cpass"),
    "u_cpass_sig": ("V", "Metrische Rand-Umfangsspannung U_cpass"),
    "spin_phase_sig": ("rad", "Chirale NEGF-Streuphase am chemischen Potenzial"),
    "zeta_sml_sig": ("1", "Iridium-Spin-Memory-Loss-Faktor zeta_sml in (0, 1]"),
    "wkb_iso_sig": ("1", "Elektrische WKB-Substratisolation eta_iso in [0, 1]"),
    "lissajous_I": ("V", "Heydemann-Cosinus-Kanal (sqrt(g_phiphi) + SMR-Modulation)"),
    "lissajous_Q": ("V", "Heydemann-Sinus-Kanal (sqrt(g_rr))"),
    "lissajous_ref": ("V", "Rechteck-Referenzpuls der 20-um-Encoder-Skala"),
    "d1_eff": ("m", "Effektive Schilddicke inkl. Ausdehnung und Erosion"),
    "b_tesla_sig": ("T", "Gesamte magnetische Flussdichte B_total"),
    "b_phi_sig": ("T", "Azimutales Biermann-Nernst-Magnetfeld B_phi"),
    "b_phonon_sig": ("T", "Chiral-phononisches Magnetfeld B_phonon"),
    "db_sig": ("dB", "Gesamte elektromagnetische Schirmdaempfung"),
    "p_treibend_sig": ("Pa", "Gesamter axialer Treibdruck auf die Scheibenfront"),
    "sigma_biegung": ("Pa", "Von-Mises-Vergleichsspannung aus Biegung und Torsion"),
    "auslastung_sig": ("1", "Mechanischer Auslastungsgrad sigma_v / Re(T)"),
    "beschleunigung_sig": ("m/s^2", "Axiale Scheibenbeschleunigung (aktiv bei platte_fest=False)"),
    "geschwindigkeit_sig": ("m/s", "Axiale Scheibengeschwindigkeit (aktiv bei platte_fest=False)"),
    "s_path_sig": ("m", "Zurueckgelegter axialer Flugweg s_path"),
    "doppler_axial_sig": ("1", "Relativistischer axialer Dopplerfaktor sqrt((1-beta)/(1+beta))"),
    "drehzahl_rpm": ("1/min", "Rotationsdrehzahl der Scheibe"),
    "drehmoment_sig": ("N*m", "Spontanes Gesamtdrehmoment (Lorentz + Biermann + Phonon)"),
    "Vx": ("A/m^2", "Geglaettete radiale Oberflaechenstrom-Komponente"),
    "Vy": ("A/m^2", "Geglaettete azimutale Oberflaechenstrom-Komponente"),
    "Vx_raw": ("A/m^2", "Ungeglaettete radiale Oberflaechenstrom-Komponente"),
    "Vy_raw": ("A/m^2", "Ungeglaettete azimutale Oberflaechenstrom-Komponente"),
    "V_filt": ("m/s", "Effektive gekoppelte Gitter-/Stromschnelle vf"),
    "joule": ("W/m^2", "Geglaettete Joulesche Verlustleistungsdichte"),
    "j_front": ("A/m^2", "Geglaettete Vorderseiten-Wirbelstromdichte"),
    "j_back": ("A/m^2", "Geglaettete Rueckseiten-Wirbelstromdichte"),
    "induktion": ("V/m^2", "Geglaetteter elektromagnetischer Induktionsterm"),
    "radial_strom": ("A/m^2", "Radialer Oszilloskop-Stromkanal"),
    "tangential_strom": ("A/m^2", "Tangentialer Oszilloskop-Stromkanal"),
    "radiale_spannung": ("V", "Thermoelektrische radiale Seebeck-Spannung"),
    "tangenzialer_spannung": ("V", "Gesamte azimutale Induktions- & CPASS-Umfangsspannung"),
    "rand_gegenstrom": ("A/m^2", "Rueckseitiger Abschirm-Gegenstrom"),
    "defekte_sig": ("1", "Thermodynamische Frenkel-/Schottky-Leerstellenkonzentration"),
    "max_temp": ("K", "Maximale Scheibentemperatur ueber das Radialgitter (Skalar)"),
    "gitter_coords": ("dict", "2D-Kreisscheibengitter (20 x 32 Stuetzpunkte)"),
    "gitter_jf": ("A/m^2", "2D-Peak-Snapshot der Vorderseiten-Stromdichte"),
    "gitter_ne": ("1/m^3", "2D-Peak-Snapshot der Plasma-Elektronendichte"),
    "gitter_temp_map": ("K", "2D-Peak-Snapshot der Scheibentemperatur"),
    "n_eff_5H_sig": ("1", "Effektiver E/B-Brechungsindex n_eff(E, B) >= 1 (Vorab-Uebergabe an Planck 5H)"),
    "theta_eff_5H_sig": ("deg", "Selbstkollimierter Einfallswinkel theta_eff(tau) [deg] (Planck 5H)"),
    "eta_airy_5H_sig": ("1", "Fraunhofer-Airy-Kopplung eta_airy(tau) aus Planck 5H"),
    "z_wave_5H_sig": ("Ohm", "Scheiben-Wellenimpedanz Z_wave(E/B, eta_airy) [Ohm] (Planck 5H)"),
}


def hole_slot_regler(slot_key, force_oes_dark=False):
    """Liefert eine frische Regler-Kopie fuer einen benannten Referenz-Betriebspunkt."""
    norm_key = _SLOT_ALIAS_MAP.get(str(slot_key), _SLOT_ALIAS_MAP.get(str(slot_key).lower(), ""))
    if norm_key == "dunkelfenster" and force_oes_dark:
        norm_key = "oes_dunkelfenster"
    if norm_key not in REFERENCE_SLOT_PROFILES:
        raise ValueError(
            f"Unbekannter Slot '{slot_key}'. Verfuegbar: {sorted(REFERENCE_SLOT_PROFILES.keys())}"
        )
    return dict(REFERENCE_SLOT_PROFILES[norm_key]["config"])


def get_material_profile(material_typ):
    if material_typ not in MATERIAL_PROPERTIES:
        raise ValueError(f"Unbekanntes Material: '{material_typ}'")
    return MATERIAL_PROPERTIES[material_typ]

def get_gas_profile(gas_typ):
    if gas_typ not in GAS_PROFILE:
        raise ValueError(f"Unbekanntes Gas: '{gas_typ}'")
    return GAS_PROFILE[gas_typ]

def get_atomic_layer_thickness(material_typ):
    return get_material_profile(material_typ)["d_atomic"]

def berechne_effektive_lichtgeschwindigkeit(material_typ, temp_celsius, b_field=0.0):
    mu_r = get_dynamic_permeability(material_typ, temp_celsius, b_field)
    epsilon_r = 1.0  # Standard-Permittivität (kann für Plasmen/Supraleiter erweitert werden)
    
    safe_mu = max(1e-6, mu_r)
    safe_eps = max(1e-6, epsilon_r)
    
    return C_LIGHT / math.sqrt(safe_mu * safe_eps)

def whittaker_m(kappa, mu, z):
    a = mu - kappa + 0.5
    b = 2.0 * mu + 1.0
    return np.exp(-0.5 * z) * (z**(mu + 0.5)) * hyp1f1(a, b, z)

def whittaker_w(kappa, mu, z):
    a = mu - kappa + 0.5
    b = 2.0 * mu + 1.0
    return np.exp(-0.5 * z) * (z**(mu + 0.5)) * hyperu(a, b, z)

def whittaker_wronskian_analytic(kappa, mu):
    return -gamma(1.0 + 2.0 * mu) / gamma(0.5 + mu - kappa)

def get_dynamic_emissivity(material_typ, temp_kelvin):
    props = get_material_profile(material_typ)
    eps_base = props["emissivity"]
    
    if material_typ == "Iridium":
        # Wächst von ca. 0.05 (kalt) bis ~0.30 bei Weißglut
        eps = eps_base + 1.05e-4 * max(0.0, temp_kelvin - 293.15)
    elif material_typ == "S235-Stahl":
        eps = eps_base + 1.5e-4 * max(0.0, temp_kelvin - 293.15)
    elif material_typ == "Supraleiter":
        eps = eps_base
    elif material_typ == "Kobalt-Einkristall (hcp)":
        eps = eps_base + 1.2e-4 * max(0.0, temp_kelvin - 293.15)
    else:
        raise ValueError(f"Unbekanntes Material: '{material_typ}'")
        
    return float(np.clip(eps, 0.03, 0.92))

def berechne_sommerfeld_bc0():
    # Fundamentale Herleitung über den Sommerfeld-Koeffizienten der Materialdatenbank: B_c0 = sqrt(mu_0 * gamma_v) * T_c
    gamma_v = MATERIAL_PROPERTIES["Supraleiter"].get("gamma_v", 300.0)
    return math.sqrt(MU_0 * gamma_v) * T_CRIT_KELVIN

def bcs_energy_gap_ratio(t_reduced):
    # Exakte BCS-Temperaturabhängigkeit der Energielücke delta(T) / delta(0)
    # nach der Mühlschlegel-Näherung (BCS-Theorie).
    if t_reduced >= 1.0:
        return 0.0
    if t_reduced <= 0.0:
        return 1.0
    return math.tanh(1.74 * math.sqrt(max(0.0, 1.0 - t_reduced)))

def berechne_suprastrom_dichte_ratio(temp_celsius, b_field=0.0):
    """
    Berechnet die normierte Suprastrom-Dichte ns(T, B) / n0 in [0, 1]
    über BCS-Thermodynamik, Sommerfeld-Bc0 und Gorter-Casimir-Quench.
    """
    temp_k = temp_celsius + 273.15
    if temp_k >= T_CRIT_KELVIN:
        return 0.0
    
    t_reduced = temp_k / T_CRIT_KELVIN
    delta_ratio = bcs_energy_gap_ratio(t_reduced)
    condensate_fraction = delta_ratio**2
    
    b_c0 = berechne_sommerfeld_bc0()
    b_c_dynamic = b_c0 * max(0.0, 1.0 - t_reduced**2)
    
    quench_factor = max(0.0, 1.0 - (b_field / max(1e-6, b_c_dynamic))**2)
    return max(0.0, condensate_fraction * quench_factor)

def get_london_penetration_depth_aus_ns(ns_ratio):
    if ns_ratio <= 1e-6:
        return 1e-3  # Normalleitend / Quench
    return LONDON_DEPTH_0 / math.sqrt(ns_ratio)

def get_superconductor_conductivity_aus_ns(ns_ratio):
    if ns_ratio <= 0.0:
        return 1e4
    superfluid_weight = 1.0 / (MU_0 * LONDON_DEPTH_0**2)
    return 1e4 + superfluid_weight * ns_ratio

def get_superconductor_permeability_aus_ns(ns_ratio):
    mu_normal = 1.0
    mu_meissner = 0.0001
    return mu_meissner + (mu_normal - mu_meissner) * (1.0 - ns_ratio)

def get_iridium_conductivity(temp_celsius):
    return 2.1e7 / (1.0 + 0.0038 * max(0.0, temp_celsius - 20.0))

def get_iridium_permeability(temp_celsius):
    chi_m_iridium = 3.7e-5
    return 1.0 + chi_m_iridium

def get_s235_conductivity(temp_celsius):
    sigma_0 = 7.0e6  
    alpha = 0.0045   
    if temp_celsius < 723.0:
        # Ferritischer Bereich (starker Widerstandsanstieg mit der Temperatur)
        return max(1e5, sigma_0 / (1.0 + alpha * (temp_celsius - 20.0)))
    elif temp_celsius < 770.0:
        # Perlit-Austenit-Phasenübergangszone (723 °C bis Curie 770 °C)
        t_trans = (temp_celsius - 723.0) / 47.0
        sigma_ferrit = sigma_0 / (1.0 + alpha * (723.0 - 20.0))
        return (1.0 - t_trans) * sigma_ferrit + t_trans * 8.5e5
    elif temp_celsius < 1500.0:
        # Austenitisches Plateau (Spin-Unordnung gesättigt)
        return max(1e5, 8.5e5 / (1.0 + 0.0005 * (temp_celsius - 770.0)))
    return 1e3

def get_s235_permeability(temp_celsius):
    return 1.0 if temp_celsius >= 770.0 else max(1.0, 100.0 * (1.0 - (temp_celsius / 770.0)**2))

def berechne_warmstreckgrenze_s235(temp_celsius):
    """
    Liefert die Warmstreckgrenze Re(T) in Pascal nach EN 1993-1-2 für S235.
    """
    re_raumtemp = 235e6  # 235 MPa Grundfestigkeit
    
    # Stützstellen nach Eurocode 3
    t_tab = [20.0, 400.0, 500.0, 600.0, 700.0, 800.0, 900.0, 1000.0, 1200.0]
    k_tab = [1.00,  1.00,  0.78,  0.47,  0.23,  0.11,  0.06,   0.04,   0.00]
    
    ky = float(np.interp(temp_celsius, t_tab, k_tab))
    return max(1e5, re_raumtemp * ky)

def berechne_warmstreckgrenze_material(material_typ, temp_celsius):
    """Materialspezifische Warmstreckgrenze Re(T) [Pa] fuer alle vier Referenzwerkstoffe."""
    if material_typ == "S235-Stahl":
        return berechne_warmstreckgrenze_s235(temp_celsius)
    if material_typ == "Kobalt-Einkristall (hcp)":
        t_tab = [-200.0, 20.0, 300.0, 422.0, 700.0, 1000.0, 1300.0, 1495.0]
        k_tab = [1.15,   1.00, 0.76,  0.58,  0.34,  0.14,   0.04,   0.00]
        return max(1e5, 450e6 * float(np.interp(temp_celsius, t_tab, k_tab)))
    if material_typ == "Iridium":
        t_tab = [-200.0, 20.0, 500.0, 1000.0, 1500.0, 2000.0, 2446.0]
        k_tab = [1.12,   1.00, 0.82,  0.58,   0.32,   0.12,   0.00]
        return max(1e5, 620e6 * float(np.interp(temp_celsius, t_tab, k_tab)))
    if material_typ == "Supraleiter":
        t_tab = [-270.0, -181.0, 20.0, 400.0, 700.0, 900.0, 1000.0]
        k_tab = [1.18,   1.12,   1.00, 0.85,  0.42,  0.10,  0.00]
        return max(1e5, 180e6 * float(np.interp(temp_celsius, t_tab, k_tab)))
    return 235e6

def get_dynamic_conductivity(material_typ, temp_celsius, b_field=0.0):
    if material_typ == "Supraleiter":
        ns_ratio = berechne_suprastrom_dichte_ratio(temp_celsius, b_field)
        return get_superconductor_conductivity_aus_ns(ns_ratio)
    elif material_typ == "Iridium":
        return get_iridium_conductivity(temp_celsius)
    elif material_typ == "S235-Stahl":
        return get_s235_conductivity(temp_celsius)
    elif material_typ == "Kobalt-Einkristall (hcp)":
        # Elektrische Leitfähigkeit von Kobalt: ~1.6e7 S/m bei 20°C
        sigma_0 = 1.6e7
        alpha_co = 0.0060
        t_curie = 1115.0
        if temp_celsius >= t_curie:
            return 8.0e5
        return max(1e5, sigma_0 / (1.0 + alpha_co * max(0.0, temp_celsius - 20.0)))
    raise ValueError(f"Unbekanntes Material: '{material_typ}'")

def get_normal_state_conductivity(material_typ, temp_celsius, b_field=0.0):
    """Liefert die reine Quasiteilchen-Normalleitfähigkeit ohne Cooper-Paar-Gewicht."""
    if material_typ == "Supraleiter":
        temp_k = max(4.0, temp_celsius + 273.15)
        return 1.0e4 * (T_CRIT_KELVIN / max(T_CRIT_KELVIN, temp_k))
    return get_dynamic_conductivity(material_typ, temp_celsius, b_field)

def get_specific_heat(material_typ, temp_kelvin):
    base_cp = get_material_profile(material_typ)["cp"]
    
    if material_typ == "Supraleiter":
        t_reduced = temp_kelvin / T_CRIT_KELVIN
        if temp_kelvin < T_CRIT_KELVIN:
            debye_factor = max(0.02, (temp_kelvin / T_CRIT_KELVIN)**3)
            return base_cp * (0.1 + 0.9 * debye_factor)
        else:
            return base_cp * (1.0 + 0.0015 * (temp_kelvin - T_CRIT_KELVIN))
            
    elif material_typ == "Iridium":
        return base_cp * (1.0 + 0.00045 * max(0.0, temp_kelvin - 293.15))
        
    elif material_typ == "S235-Stahl":
        temp_c = temp_kelvin - 273.15
        factor = 1.0 + 0.0009 * max(0.0, temp_c - 20.0)
        if 700.0 <= temp_c <= 900.0:
            factor += 0.55 * math.exp(-((temp_c - 800.0)**2) / 5000.0)
        return base_cp * factor
    elif material_typ == "Kobalt-Einkristall (hcp)":
        temp_c = temp_kelvin - 273.15
        # Lineare thermische Zunahme bis zum Curie-Punkt
        return base_cp * (1.0 + 0.0006 * max(0.0, temp_c - 20.0))
    else:
        raise ValueError(f"Unbekanntes Material: '{material_typ}'")

def berechne_spezifische_enthalpie(material_typ, temp_kelvin, ambient_kelvin):
    props = get_material_profile(material_typ)
    t_melt = props["t_melt"] + 273.15
    t_boil = props["t_boil"] + 273.15
    
    steps = 50
    if temp_kelvin <= ambient_kelvin:
        return 0.0
        
    dT = (temp_kelvin - ambient_kelvin) / steps
    h_integral = 0.0
    
    for i in range(steps):
        t_mid = ambient_kelvin + (i + 0.5) * dT
        h_integral += get_specific_heat(material_typ, t_mid) * dT

    latent_extra = 0.0
    if temp_kelvin >= t_melt:
        latent_extra += props.get("enthalpy", 5.0e5)  # Schmelzwärme
    if temp_kelvin >= t_boil:
        latent_extra += 2.5e6  # Verdampfungswärme (typisch für Metalle)
        
    return h_integral + latent_extra

def berechne_thermodynamische_defektrate(material_typ, temp_kelvin, akt_defektstand):
    """
    Berechnet die Defekterzeugung und -ausheilung streng über statistische 
    Thermodynamik (Frenkel/Schottky-Leerstellenbildung) ohne heuristische Schwellenwerte.
    """
    props = get_material_profile(material_typ)

    molar_mass = props.get("molar_mass", 0.1922)       # [kg/mol]
    enthalpy_sub = props.get("enthalpy", 1.1e7)        # [J/kg]
    t_melt_k = props.get("t_melt", 2446.0) + 273.15    # [K]
    
    if temp_kelvin <= 10.0:
        return 0.0

    # 1. Bildungsenthalpie H_f pro Atom aus der molaren Gitterenergie (Grimvall-Relation)
    h_molar = enthalpy_sub * molar_mass                # [J/mol]
    H_f = (1.0 / 3.0) * (h_molar / N_AVOGADRO)         # Bildungsenergie [J/Atom]
    H_m = (2.0 / 3.0) * H_f                            # Migrationsbarriere [J/Atom]

    # 2. Entropiefaktor der Gitterrelaxation (Zener-Modell)
    entropy_factor = math.exp(min(15.0, H_f / max(1.0, KB_BOLTZMANN * t_melt_k)))

    # 3. Thermodynamische Gleichgewichtskonzentration c_eq (Schottky-Frenkel)
    boltzmann_arg = -H_f / (KB_BOLTZMANN * temp_kelvin)
    if boltzmann_arg < -80.0:
        c_eq = 0.0
    else:
        c_eq = entropy_factor * math.exp(boltzmann_arg)

    # 4. Debye-Versuchsfrequenz des Gitters nu_0 = (k_B * T_Debye) / h
    t_debye = 420.0 if material_typ == "Iridium" else 300.0
    nu_0 = (KB_BOLTZMANN * t_debye) / (2.0 * math.pi * HBAR)

    # 5. Kinetische Relaxationsrate zur Einstellung des Gleichgewichts
    migration_arg = -H_m / (KB_BOLTZMANN * temp_kelvin)
    if migration_arg < -80.0:
        k_jump = 0.0
    else:
        k_jump = nu_0 * math.exp(migration_arg)

    return k_jump * (c_eq - akt_defektstand)

def get_seebeck_koeffizient(material_typ, temp_celsius):
    if material_typ == "Supraleiter":
        temp_k = temp_celsius + 273.15
        return 0.0 if temp_k < T_CRIT_KELVIN else 1.2e-6 
    elif material_typ == "Iridium":
        return 1.8e-6  
    elif material_typ == "S235-Stahl":
        return 2.5e-6
    elif material_typ == "Kobalt-Einkristall (hcp)":
        # Negativer Seebeck-Koeffizient infolge stark asymmetrischer d-Band-Dichte
        return -30.0e-6
    raise ValueError(f"Unbekanntes Material: '{material_typ}'")

def get_dynamic_permeability(material_typ, temp_celsius, b_field=0.0):
    if material_typ == "Supraleiter":
        ns_ratio = berechne_suprastrom_dichte_ratio(temp_celsius, b_field)
        return get_superconductor_permeability_aus_ns(ns_ratio)
    elif material_typ == "Iridium":
        return get_iridium_permeability(temp_celsius)
    elif material_typ == "S235-Stahl":
        return get_s235_permeability(temp_celsius)
    elif material_typ == "Kobalt-Einkristall (hcp)":
        t_curie = 1115.0
        if temp_celsius >= t_curie:
            return 1.0
        # Permeabilität sinkt mit Erwärmung gegen 1 ab
        mu_max = 70.0
        return max(1.0, 1.0 + (mu_max - 1.0) * (1.0 - (temp_celsius / t_curie)**2))
    raise ValueError(f"Unbekanntes Material: '{material_typ}'")

def get_dynamic_skin_depth(material_typ, temp_celsius, omega, b_field=0.0):
    temp_k = temp_celsius + 273.15
    
    # 1. Supraleiter unter Tc: London-Eindringtiefe (reiner Meissner-Effekt)
    if material_typ == "Supraleiter" and temp_k < T_CRIT_KELVIN:
        ns_ratio = berechne_suprastrom_dichte_ratio(temp_celsius, b_field)
        return get_london_penetration_depth_aus_ns(ns_ratio)
    
    # 2. Normalleiter: Grenzfall statisches Feld / Ruhezustand (DC-Limit)
    mu_r = get_dynamic_permeability(material_typ, temp_celsius, b_field)
    sigma = get_dynamic_conductivity(material_typ, temp_celsius, b_field)
    nenner = omega * mu_r * MU_0 * sigma

    # Reale Physik: Keine Frequenz oder keine Leitfähigkeit -> unendliche Eindringtiefe (volles Durchdringen)
    if nenner <= 0.0:
        return float('inf')
        
    return math.sqrt(2.0 / nenner)

def berechne_dynamischen_gaszustand(gas_pressure_pa, schild_temp_kelvin, ambient_temp_kelvin, m_ion_val):
    R_spezifisch = 287.05  
    effektive_gas_temp = max(50.0, 0.7 * ambient_temp_kelvin + 0.3 * schild_temp_kelvin)
    rho_gas_dynamisch = max(1e-6, gas_pressure_pa / (R_spezifisch * effektive_gas_temp))
    v_thermal = math.sqrt(max(1e-12, (8.0 * KB_BOLTZMANN * effektive_gas_temp) / (math.pi * m_ion_val)))
    lokaler_druck_pa = gas_pressure_pa * (effektive_gas_temp / ambient_temp_kelvin)
    return {
        "rho_gas": rho_gas_dynamisch,
        "v_thermal": v_thermal,
        "T_gas": effektive_gas_temp,
        "p_lokal": lokaler_druck_pa
    }

class ZylinderHelixMaterialKlasse:
    def __init__(self, ambient_temp, material_typ):
        self.material_typ = material_typ

    def berechne_zylinder_helix_metrik(
        self, d1_eff, tau, e0_eff, chi_val, temp_celsius, omega, delta_skin,
        v_s_rel, theta_deg, b_field=0.0, omega_rot=0.0, radius_ref=0.15, ell=1
    ):
        c_eff = berechne_effektive_lichtgeschwindigkeit(self.material_typ, temp_celsius, b_field)
        d_atom = get_atomic_layer_thickness(self.material_typ)

        # 1. Relativistische Axial-Kinematik & Einstein-Aberration auf der fliehenden Platte
        beta_z = float(np.clip(v_s_rel, 0.0, 0.99))
        gamma_z = 1.0 / math.sqrt(1.0 - beta_z ** 2)
        doppler_axial = math.sqrt((1.0 - beta_z) / (1.0 + beta_z))

        theta_rad = math.radians(theta_deg)
        cos_th = math.cos(theta_rad)
        sin_th = math.sin(theta_rad)
        nenner_aberr = max(1e-6, 1.0 - beta_z * cos_th)

        cos_theta_eff = (cos_th - beta_z) / nenner_aberr
        sin_theta_eff = (sin_th / gamma_z) / nenner_aberr
        theta_eff_rad = math.atan2(sin_theta_eff, cos_theta_eff)
        doppler_welle = gamma_z * nenner_aberr  # = doppler_axial fuer theta = 0

        # 2. Zylinder-Helix-Phase inkl. Sagnac-OAM-Rotationsverschiebung (omega - ell * omega_rot)
        omega_helix = max(0.0, omega - float(ell) * omega_rot)
        k_eff_welle = omega / max(1e6, c_eff)
        helix_pitch = k_eff_welle * d1_eff
        tau_eigen = tau if beta_z == 0.0 else (tau / gamma_z)
        phase_helix = omega_helix * tau_eigen + helix_pitch

        euler_scalar_prod = (
            cos_theta_eff * math.cos(phase_helix)
            + sin_theta_eff * math.sin(phase_helix)
        )
        z_metrik = d1_eff * euler_scalar_prod * (
            1.0 + 0.05 * min(10.0, d1_eff / max(1e-9, delta_skin))
        )

        # 3. Raeumlicher 3D-Metriktensor (g_rr, g_phiphi, g_zz) in Born-Langevin-Helix-Geometrie
        k_radial = k_eff_welle * abs(sin_theta_eff)
        g_rr = 1.0 + (k_radial * z_metrik) ** 2

        r_rms = max(d_atom, radius_ref / math.sqrt(2.0))
        beta_phi = min(0.95, abs(omega_rot * r_rms) / max(1e6, c_eff))
        g_phiphi = (1.0 / (1.0 - beta_phi ** 2)) + ((float(ell) * z_metrik) / r_rms) ** 2

        g_zz = gamma_z ** 2
        sqrt_g_rr = math.sqrt(g_rr)
        sqrt_g_phiphi = math.sqrt(g_phiphi)
        sqrt_g_zz = gamma_z

        return {
            "c_eff": c_eff,
            "z_metrik": z_metrik,
            "interferenz_mod": euler_scalar_prod,
            "cos_theta_eff": cos_theta_eff,
            "sin_theta_eff": sin_theta_eff,
            "theta_eff_rad": theta_eff_rad,
            "doppler_axial": doppler_axial,
            "doppler_welle": doppler_welle,
            "omega_helix": omega_helix,
            "g_rr": g_rr,
            "g_phiphi": g_phiphi,
            "g_zz": g_zz,
            "sqrt_g_rr": sqrt_g_rr,
            "sqrt_g_phiphi": sqrt_g_phiphi,
            "sqrt_g_zz": sqrt_g_zz,
            "sqrt_g_det": sqrt_g_rr * sqrt_g_phiphi * sqrt_g_zz,
        }

def berechne_elektrodynamische_kopplung(theta_deg, d1_eff, delta_skin, material_typ):
    d_atom = get_atomic_layer_thickness(material_typ)
    theta_rad = math.radians(min(89.9, max(0.0, theta_deg)))
    cos_theta = math.cos(theta_rad)

    anisotropie_faktor = cos_theta**2
    delta_skin_eff = delta_skin / max(0.1, cos_theta)
    skin_daempfung = math.exp(-d1_eff / max(d_atom, delta_skin_eff))
    
    return max(0.0, anisotropie_faktor * skin_daempfung)

def erzeuge_kreisscheiben_gitter(diam_val, n_radial=15, n_winkel=24):
    radius_max = diam_val / 2.0
    r_werte = np.linspace(0.0, radius_max, n_radial)  # Startet exakt im Zentrum r=0.0
    phi_werte = np.linspace(0, 2 * math.pi, n_winkel, endpoint=False)
    gitter = []
    for r in r_werte:
        for phi in phi_werte:
            is_outer = (r >= radius_max * 0.9)  # Rand-Sensor / äußerer Ring
            gitter.append({"r": r, "phi": phi, "x": r * math.cos(phi), "y": r * math.sin(phi), "is_outer": is_outer})
    return gitter


def berechne_onsager_koeffizienten(material_typ, sigma_dyn, temp_kelvin):
    L_11 = sigma_dyn
    temp_celsius = temp_kelvin - 273.15
    seebeck_coeff = get_seebeck_koeffizient(material_typ, temp_celsius)
    L_22 = sigma_dyn * temp_kelvin * 2.44e-8  
    L_12 = sigma_dyn * seebeck_coeff * temp_kelvin
    L_21 = L_12
    
    return L_11, L_12, L_21, L_22

def berechne_festkoerper_waermeleitfaehigkeit(material_typ, temp_kelvin, L_22_val, d1_eff=0.04):
    if material_typ == "Supraleiter":
        k_bp = 4.0 + 25.0 * max(0.0, float(d1_eff))
        if temp_kelvin < T_CRIT_KELVIN:
            return max(0.2, k_bp * ((max(0.0, temp_kelvin) / T_CRIT_KELVIN) ** 3))
        k_el_normal = 1.0e4 * max(0.0, temp_kelvin - T_CRIT_KELVIN) * 2.44e-8
        return max(1.5, k_bp + k_el_normal)
    return max(1.5, float(L_22_val))

def fast_emd_sift(signal, max_sift=3):
    """
    Führt ein schnelles kubisches Sifting für eine Intrinsic Mode Function (IMF) durch.
    """
    h = np.copy(signal)
    t = np.arange(len(signal))
    n = len(signal)
    
    for _ in range(max_sift):
        diff1 = np.diff(h)
        peaks = (np.diff(np.sign(diff1)) < 0).nonzero()[0] + 1
        troughs = (np.diff(np.sign(diff1)) > 0).nonzero()[0] + 1
        
        if len(peaks) < 2 or len(troughs) < 2:
            break
            
        t_peaks = np.concatenate(([0], peaks, [n - 1]))
        v_peaks = np.concatenate(([h[0]], h[peaks], [h[-1]]))
        t_troughs = np.concatenate(([0], troughs, [n - 1]))
        v_troughs = np.concatenate(([h[0]], h[troughs], [h[-1]]))
        
        try:
            cs_up = CubicSpline(t_peaks, v_peaks, bc_type='natural')
            cs_down = CubicSpline(t_troughs, v_troughs, bc_type='natural')
            mean_env = 0.5 * (cs_up(t) + cs_down(t))
            h = h - mean_env
        except Exception:
            break
            
    return h

def berechne_hht_analyse(
    signal_arr, dt, eemd_active=False, n_ensembles=6, noise_std=0.08, active_mask=None
):
    """
    Hilbert-Huang-Transformation (HHT) mit sauberer Ausblendung der Dunkelfenster:
    Verhindert DC-Stufensprünge und Phasensprung-Spikes an T_FRONT und T_FRONT + 10 s.
    """
    sig = np.array(signal_arr, dtype=float)
    if len(sig) < 10:
        return np.abs(sig), np.zeros_like(sig), 0.0

    use_mask = (active_mask is not None) and (int(np.sum(active_mask)) >= 10)
    mask = np.asarray(active_mask, dtype=bool) if use_mask else np.ones(len(sig), dtype=bool)
    sig_act = sig[mask]

    dc_offset = float(np.mean(sig_act))
    ac_act = sig_act - dc_offset
    std_sig = float(np.std(ac_act))

    envelope_full = np.zeros_like(sig)
    inst_freq_full = np.zeros_like(sig)

    if std_sig < 1e-12:
        envelope_full[mask] = abs(dc_offset)
        return envelope_full, inst_freq_full, 0.0

    if eemd_active:
        rng_eemd = np.random.default_rng(1916)
        imf_ensemble = []
        for _ in range(n_ensembles):
            noise = rng_eemd.normal(0.0, noise_std * std_sig, size=len(ac_act))
            imf1 = fast_emd_sift(ac_act + noise, max_sift=3)
            imf_ensemble.append(imf1)
        target_mode = np.mean(imf_ensemble, axis=0)
    else:
        target_mode = ac_act

    z = hilbert(target_mode)
    env_act = np.abs(z) + (abs(dc_offset) if not eemd_active else 0.0)
    phase_act = np.unwrap(np.angle(z))
    freq_act = np.abs(np.gradient(phase_act, dt) / (2.0 * math.pi))

    envelope_full[mask] = env_act
    inst_freq_full[mask] = freq_act

    # Rand-Samples an T_FRONT und Puls-Ende gegen Ableitungs-Spikes aussparen
    inner_slice = env_act[5:-5] if len(env_act) > 12 else env_act
    freq_slice = freq_act[5:-5] if len(freq_act) > 12 else freq_act
    schwelle = 0.15 * float(np.max(inner_slice))
    aktive_idx = np.where(inner_slice > schwelle)[0]
    mean_freq = (
        float(np.median(freq_slice[aktive_idx]))
        if len(aktive_idx) > 0
        else float(np.median(freq_slice))
    )

    return envelope_full, inst_freq_full, mean_freq

def compute_T_e_eV(E0_eff, tau, aktives_gas="Argon", ambient_temp_k=323.15):
    t_cold_ev = max(4.0e-4, (KB_BOLTZMANN * ambient_temp_k) / E_CHARGE)
    if E0_eff <= 1.0 or tau <= 0.0:
        return t_cold_ev
    gas_data = GAS_PROFILE.get(aktives_gas, GAS_PROFILE["Argon"])
    e_break = gas_data["breakdown_V_m"]
    ref_field = 1.2e6 if (math.isinf(e_break) or e_break <= 0.0) else e_break
    e_norm = E0_eff / ref_field
    heating_ev = 4.5 * (e_norm / (1.0 + 0.35 * e_norm)) * (1.0 - math.exp(-1.5 * tau))
    return t_cold_ev + 1.2 * (1.0 - math.exp(-5.0 * e_norm)) + heating_ev

def berechne_fowler_nordheim_seed(E0_eff, gas_data):
    """
    Berechnet die dynamische Saatelektronendichte n_seed über quantenmechanische
    Fowler-Nordheim-Tunnelemission an metallischen Nanoclustern (Iridium-Aerosol).
    """
    if not gas_data.get("is_dust", False) or E0_eff <= 1e5:
        return N_E_BODEN

    # Geometrische Feldüberhöhung an Nanoclustern (Spitzeneffekt beta ~ 18)
    beta = 18.0
    E_lokal = E0_eff * beta
    W_ev = gas_data.get("work_function_ev", 5.6)

    # Fowler-Nordheim Konstanten (a_fn in A/V^2, b_fn in V/m*(eV)^(-1.5))
    a_fn = 1.54e-6
    b_fn = 6.83e9

    # Tunnelstromdichte j_FN [A/m^2]
    exponent = -(b_fn * (W_ev**1.5)) / max(1.0, E_lokal)
    if exponent < -80.0:
        return N_E_BODEN

    j_fn = a_fn * ((E_lokal**2) / W_ev) * math.exp(exponent)
    
    # Freigesetzte Elektronendichte über thermische/Drift-Startgeschwindigkeit
    v_drift = 1.0e6  # m/s Startdrift im Starkfeld
    n_e_tunnel = j_fn / (E_CHARGE * v_drift)
    
    return max(N_E_BODEN, n_e_tunnel)

def compute_n_e_plasma(E0_eff, tau, gas_pressure_pa, aktives_gas):
    # 1. Exakte Neutralgas-Dichte über das ideale Gasgesetz
    T_amb = 293.15
    n_gas = max(10.0, gas_pressure_pa / (KB_BOLTZMANN * T_amb))
    
    # 2. Durchbruchsfeld & Gasdaten holen
    gas_data = get_gas_profile(aktives_gas)
    E_breakdown = gas_data["breakdown_V_m"]
    ion_ev = gas_data.get("ion_ev", 15.8)
    
    # 3. Saatelektronen über Fowler-Nordheim Tunnelung ermitteln
    n_seed = berechne_fowler_nordheim_seed(E0_eff, gas_data)
    
    # Im Hochvakuum existiert keine Stoßionisation, aber getunnelte Feldemission
    if gas_pressure_pa < 0.1 or E_breakdown == float('inf'):
        return n_seed
        
    field_ratio = E0_eff / max(1.0, E_breakdown)
    
    # 4. Townsend-Kaskade ausgehend vom Tunnel-Seed
    ion_effizienz = math.sqrt(15.8 / max(1.0, ion_ev)) if ion_ev > 0 else 1.0

    if field_ratio <= 0.0:
        townsend_faktor = 0.0
    else:
        eff_ratio = field_ratio * ion_effizienz
        townsend_faktor = (eff_ratio**2) / (1.0 + 5.0 * eff_ratio)
        
    ionization_rate = 5.0e6 * townsend_faktor * (gas_pressure_pa / 101325.0)
    n_e_max = n_gas * townsend_faktor
    n_e_aktuell = n_seed + n_e_max * (1.0 - math.exp(-ionization_rate * tau))
    return max(n_seed, n_e_aktuell)

def berechne_plasmapotenzial_und_ionenenergie(E0_eff, tau, m_ion_val, gas_pressure_pa, aktives_gas, ambient_temp_k=323.15):
    T_e_eV = compute_T_e_eV(E0_eff, tau, aktives_gas=aktives_gas, ambient_temp_k=ambient_temp_k)
    T_e_K = T_e_eV * (E_CHARGE / KB_BOLTZMANN)
    n_e_plasma = compute_n_e_plasma(E0_eff, tau, gas_pressure_pa, aktives_gas)

    v_Bohm = math.sqrt((KB_BOLTZMANN * T_e_K) / max(1e-30, m_ion_val))
    phi_sheath_volts = (KB_BOLTZMANN * T_e_K / (2.0 * E_CHARGE)) * math.log(max(1e-30, m_ion_val) / (2.0 * math.pi * M_ELEC))
    
    E_ion_total_eV = (0.5 * T_e_eV) + phi_sheath_volts + (2.0 * 0.1 * T_e_eV)
    ion_flux = 0.61 * n_e_plasma * v_Bohm
    power_density = ion_flux * (E_ion_total_eV * E_CHARGE)
    sputter_yield = 0.08 * (1.0 - (20.0 / E_ion_total_eV) ** (2.0 / 3.0)) * ((1.0 - (20.0 / E_ion_total_eV)) ** 2) if E_ion_total_eV > 20.0 else 0.0

    return {
        "phi_sheath_V": phi_sheath_volts, "v_Bohm_m_s": v_Bohm,
        "E_ion_eV": E_ion_total_eV, "ion_flux": ion_flux,
        "power_density_W_m2": power_density, "sputter_yield": sputter_yield,
        "T_e_eV": T_e_eV, "n_e_m3": n_e_plasma
    }

def berechne_biermann_nernst_bphi(n_e_plasma, T_e_eV, diam_val, L_spalt):
    """
    Berechnet die azimutale Vektorkomponente B_phi im quasistationären 
    Gleichgewicht zwischen Biermann-Quelle und Nernst-Flux-Limiter-Bremse
    nach den klassischen Braginskii-Transportgleichungen (1965).
    """
    if n_e_plasma <= N_E_BODEN or T_e_eV <= 0.1:
        return 0.0

    T_e_K = T_e_eV * (E_CHARGE / KB_BOLTZMANN)
    radius = diam_val / 2.0

    # 1. Gradienten: Radiale Temperatur & axialer Dichteabfall über L_spalt
    grad_Te_r = T_e_K / max(1e-3, radius)                      # [K/m]
    grad_ne_z = (n_e_plasma - N_E_BODEN) / max(1e-4, L_spalt)  # [1/m^4]

    # 2. Biermann-Quellrate S [Tesla / s]
    quelle_biermann = (KB_BOLTZMANN / (E_CHARGE * max(1e12, n_e_plasma))) * (grad_ne_z * grad_Te_r)

    # 3. Exakte Elektronen-Stoßzeit tau_e (Braginskii / Spitzer im SI-System mit EPSILON_0)
    ln_lambda = 10.0  # Coulomb-Logarithmus für Laborplasmen
    faktor_coulomb = (4.0 * math.pi * EPSILON_0)**2
    tau_e = (3.0 * math.sqrt(M_ELEC) * faktor_coulomb * (KB_BOLTZMANN * T_e_K)**1.5) / (
        4.0 * math.sqrt(2.0 * math.pi) * max(1e12, n_e_plasma) * (E_CHARGE**4) * ln_lambda
    )

    # 4. Vorab-Abschätzung des Magnetfelds für den Hall-Parameter chi = omega_ce * tau_e
    b_est = quelle_biermann / 1e5
    omega_ce = (E_CHARGE * abs(b_est)) / M_ELEC
    chi = omega_ce * tau_e

    # 5. Braginskii Nernst-Geschwindigkeit 
    v_nernst_braginskii = (1.5 * KB_BOLTZMANN * grad_Te_r * tau_e) / (M_ELEC * (1.0 + chi**2))

    # 6. Flux-Limiter als Obergrenze (max. 8 % v_thermal)
    v_th_e = math.sqrt(max(1.0, 2.0 * KB_BOLTZMANN * T_e_K / M_ELEC))
    f_limit = 0.08
    v_nernst = min(v_nernst_braginskii, f_limit * v_th_e)

    # 7. Quasistationäres Sättigungsfeld B_phi_sat
    bremse_rate = (v_nernst / max(1e-3, radius)) + 1e5
    b_phi_sat = quelle_biermann / max(1.0, bremse_rate)

    # 8. Hall-Selbstbegrenzung mit dem real berechneten chi
    daempfung = 1.0 / (1.0 + chi**2)

    return float(b_phi_sat * daempfung)

class ZirkulaererSchildSimuliert:
    def __init__(self, d1_base=0.12, diameter=10.0, ambient_temp=-196.0, material_typ="Supraleiter", lambda_val=0.1):
        self.d1_base = d1_base
        self.diameter = diameter
        self.ambient_temp = ambient_temp
        self.material_typ = material_typ
        self.lambda_val = lambda_val
        
        props = get_material_profile(material_typ)

        self.density, self.cp, self.alpha_v = props["density"], props["cp"], props["alpha_v"]
        self.t_melt, self.t_boil, self.enthalpy = props["t_melt"], props["t_boil"], props["enthalpy"]
        self.molar_mass = props.get("molar_mass", 0.055845)
        self.d_atomic = get_atomic_layer_thickness(material_typ)

        # Starttemperaturen definieren (zuerst temp_center initialisieren)
        self.temp_center = ambient_temp + 273.15
        self.temp_front = self.temp_center
        self.temp_back = self.temp_center

        self.r_unique = np.linspace(0.0, self.diameter / 2.0, 20)
        self.dr = self.r_unique[1] - self.r_unique[0] if len(self.r_unique) > 1 else 0.01
        self.T_radial = np.full(len(self.r_unique), self.temp_center)
        
        # Initiale Dicken- und Volumenänderung basierend auf der Start-Umgebungstemperatur 
        # (Bezugspunkt für Tabellendichte ist Standard-Raumtemperatur ~20°C / 293.15K)
        delta_t_init = ambient_temp - 20.0
        expansion_delta_init = self.d1_base * self.alpha_v * delta_t_init

        self.d1_eff = max(self.d_atomic, self.d1_base + expansion_delta_init)  
        self.erosion_loss = 0.0     
        self.defect_center = 0.0  
        self.ed_shift_mev = 0.0          # Grenzflächenpotenzial epsilon_d [meV] für Spinmodul
        self.cluster_coverage = 0.0      # Bedeckungsgrad abgeschiedener Ir-Nanocluster [0..1]  
        self.total_avalanches = 0
        self.current_theta = 45.0   
        self.helix_material = ZylinderHelixMaterialKlasse(ambient_temp, material_typ)
        self.gitter = erzeuge_kreisscheiben_gitter(diameter, n_radial=20, n_winkel=32)
        n_g = len(self.gitter)
        self.last_grid_data = {
            "spatial_jf": [0.0] * n_g,
            "spatial_jb": [0.0] * n_g,
            "spatial_ne": [N_E_BODEN] * n_g,
            "spatial_T": [self.temp_center] * n_g,
        }

    def berechne_aktuelle_masse(self, a_platte=None):
        delta_T = self.temp_center - (self.ambient_temp + 273.15)
        d1_rest = max(0.0, self.d1_base - self.erosion_loss)
        thermal_expansion = max(-0.5 * d1_rest, d1_rest * self.alpha_v * delta_T)
        d1_effektiv = max(self.d_atomic, d1_rest + thermal_expansion)
        
        volumen_faktor = max(0.1, 1.0 + (3.0 * self.alpha_v * delta_T))
        aktuelle_dichte = self.density / volumen_faktor

        base_area = a_platte if a_platte is not None else math.pi * ((self.diameter / 2.0) ** 2)
        a_platte_eff = base_area * ((1.0 + self.alpha_v * delta_T) ** 2)

        volumen = a_platte_eff * d1_effektiv
        masse = volumen * aktuelle_dichte
        return max(1e-12, masse)

    def update_schild(self, E0_eff_gas, theta_base, omega, tau, delta_skin, dt, sheath_data, v_s_rel, gas_pressure_pa, ell=1, cone_deg=None):
        current_temp_celsius = self.temp_center - 273.15
        current_temp_kelvin = self.temp_center         

        # --- 1. THERMISCHE AUSDEHNUNG & EFFEKTIVE DICHTE ---
        delta_T_exp = max(0.0, current_temp_celsius - self.ambient_temp)
        if self.material_typ == "S235-Stahl" and current_temp_celsius >= 723.0:
            # Eurocode 3: Gitter-Kontraktion um 0.3 % durch Austenit-Phasensprung
            expansion_factor = self.alpha_v * delta_T_exp - 0.003
        else:
            expansion_factor = self.alpha_v * delta_T_exp

        expansion_delta = self.d1_base * max(-0.1, expansion_factor)

        self.d1_eff = max(self.d_atomic, (self.d1_base - self.erosion_loss) + expansion_delta)
        
        effective_density = self.density * (self.d1_base / max(self.d_atomic, self.d1_eff))
        density_factor = max(1.0, self.density / max(1.0, effective_density))

        props = get_material_profile(self.material_typ)
        base_emissivity = props["emissivity"]
        emissivity = get_dynamic_emissivity(self.material_typ, current_temp_kelvin)

        # --- 2. PHYSIKALISCHE EROSION & SPUTTER-RATE (VEREINT & UNGEDOPPELT) ---
        ion_flux = sheath_data.get("ion_flux", 0.0)
        sputter_yield = sheath_data.get("sputter_yield", 0.0)
        
        # Echte atomare Materialbasis mit Avogadro-Konstante und Molmasse
        atom_volume = self.molar_mass / (max(100.0, self.density) * N_AVOGADRO)

        # --- MAGNETISCHER SPIEGEL: REFLEXION VOR DEM SUPRALEITER ---
        # B_total baut eine magnetische Barriere auf:
        b_eff_spiegel = getattr(self, '_last_b_total', 0.0)
        
        # Energieabnahme der Ionen durch Gegenkraft F_parallel = -mu * grad(B)
        delta_E_mag_eV = 15.0 * (b_eff_spiegel / 5.0)  # Bremsung skaliert mit Feldstärke
        E_ion_eff = max(0.0, sheath_data.get("E_ion_eV", 0.0) - delta_E_mag_eV)
        
        # Sputter-Yield bricht unterhalb von 20 eV Schwelle schlagartig auf 0 ein:
        if E_ion_eff > 20.0:
            eff_sputter_yield = 0.08 * (1.0 - (20.0 / E_ion_eff)**(2.0/3.0)) * ((1.0 - (20.0 / E_ion_eff))**2)
        else:
            eff_sputter_yield = 0.0  # Vollständige magnetische Abschirmung!

        # Sputter-Rate mit dem magnetisch gebremsten Yield berechnen:
        sputter_rate = ion_flux * eff_sputter_yield * atom_volume * density_factor
        sheath_data["eff_sputter_yield"] = eff_sputter_yield
        
        # evaporation_rate = 0.0
        # if current_temp_celsius >= self.t_boil * 0.85:
        # evaporation_rate = 5.0e-5 * max(0.0, (current_temp_celsius - self.t_boil * 0.85) / 100.0) * density_factor

        # NEU: Schwellenfreie physikalische Verdampfung & Sublimation (Clausius-Clapeyron & Hertz-Knudsen)
        t_boil_k = self.t_boil + 273.15
        h_molar = self.enthalpy * self.molar_mass  # Molare Enthalpie [J/mol]
        
        # 1. Thermischer Dampfdruck des Materials als Funktion der aktuellen Temperatur (Clausius-Clapeyron)
        if current_temp_kelvin > 0 and t_boil_k > 0:
            exponent = -(h_molar / R_UNIVERSAL) * ((1.0 / current_temp_kelvin) - (1.0 / t_boil_k))
            exponent = max(-50.0, min(50.0, exponent))  # Numerische Absicherung gegen Überläufe
            p_vap = 101325.0 * math.exp(exponent)        # Dampfdruck in Pascal
        else:
            p_vap = 0.0

        # 2. Kontinuierlicher Massen- und Dickenabtrag ins Vakuum (Hertz-Knudsen-Gleichung)
        m_atom = self.molar_mass / N_AVOGADRO  # Masse eines einzelnen Atoms/Moleküls [kg]
        
        if current_temp_kelvin > 0 and p_vap > 0:
            # Exakter Hertz-Knudsen-Massenfluss: m_dot = p_vap * sqrt(m_atom / (2 * pi * k_B * T))
            faktor_hk = math.sqrt(m_atom / max(1e-30, 2.0 * math.pi * KB_BOLTZMANN * current_temp_kelvin))
            m_dot = p_vap * faktor_hk  # [kg / (m^2 * s)]
            evaporation_rate = m_dot / max(100.0, effective_density)
        else:
            evaporation_rate = 0.0
            
        self.erosion_loss += (sputter_rate + evaporation_rate) * dt

        # --- EXAKTE MAGNETISCHE FELDSTÄRKE & GORTER-CASIMIR-QUENCH ---
        # Vorherigen Plasmastrom für Induktionsfeld nutzen (falls vorhanden)
        last_jf = getattr(self, '_last_jf', 0.0)
        
        # Basisauswahl für c_eff zur Feldberechnung
        c_eff_base = berechne_effektive_lichtgeschwindigkeit(self.material_typ, current_temp_celsius, 0.0)
        
        # Strenge Maxwell-Flächenmittelung über die gesamte Kreisscheibe (Faraday / Airy)
        theta_rad = math.radians(theta_base)
        k_medium = omega / max(1e6, c_eff_base)
        k_transversal = k_medium * math.sin(theta_rad)
        x_bessel = max(1e-9, k_transversal * (self.diameter / 2.0))
        eta_airy = abs(2.0 * j1(x_bessel) / x_bessel)

        b_wave = (abs(E0_eff_gas * math.sin(omega * tau)) / max(1e6, c_eff_base)) * eta_airy
        b_plasma = (MU_0 * abs(last_jf)) / max(1e-3, math.pi * self.diameter)
        b_total_tesla = sheath_data.get("b_total_tesla", b_wave + b_plasma)
        self._last_b_total = b_total_tesla

        # Für den Supraleiter entscheidet die Front- und Rückseitentemperatur über den Quench:
        t_quench_eval = self.temp_front - 273.15 if self.material_typ == "Supraleiter" else current_temp_celsius
        sigma_dyn = get_dynamic_conductivity(self.material_typ, t_quench_eval, b_total_tesla)
        mu_r_dyn = get_dynamic_permeability(self.material_typ, current_temp_celsius, b_total_tesla)

        delta_skin = get_dynamic_skin_depth(self.material_typ, t_quench_eval, omega, b_field=b_total_tesla)

        L_11, L_12, L_21, L_22 = berechne_onsager_koeffizienten(self.material_typ, sigma_dyn, current_temp_kelvin)

        chi_temp = math.log1p(self.d1_eff / max(1e-9, delta_skin)) * (2.0 + tau * 0.05)
        transmissions_last_faktor = berechne_elektrodynamische_kopplung(theta_base, self.d1_eff, delta_skin, self.material_typ)
        
        omega_rot_akt = sheath_data.get("omega_rot", 0.0)
        zylinder_metrik = self.helix_material.berechne_zylinder_helix_metrik(
            self.d1_eff, tau, E0_eff_gas, chi_temp, current_temp_celsius,
            omega, delta_skin, v_s_rel, theta_base,
            b_field=b_total_tesla, omega_rot=omega_rot_akt,
            radius_ref=self.diameter / 2.0, ell=ell
        )

        self.current_theta = theta_base

        n_e_plasma = sheath_data["n_e_m3"]

        # 1. Kollektive Plasmafrequenz (Drude-Oszillation)
        omega_p = math.sqrt(max(0.0, (n_e_plasma * (E_CHARGE ** 2)) / (EPSILON_0 * M_ELEC)))

        # 2. Reale Stoßfrequenz des Plasmas nu_c
        nu_min_base = props["nu_min"]
        nu_min_eff = nu_min_base * density_factor
        sigma_local = get_dynamic_conductivity(self.material_typ, current_temp_celsius)
        nu_c = nu_min_eff + ((n_e_plasma * (E_CHARGE ** 2)) / (M_ELEC * max(1.0, sigma_local)))

        # 3. Komplexer Drude-Brechungsindex: eps_p = 1 - omega_p^2 / (omega * (omega - i * nu_c))
        nenner = (omega ** 2) + (nu_c ** 2)
        eps_real = 1.0 - (omega_p ** 2) / max(1e-12, nenner)
        eps_imag = ((omega_p ** 2) * (nu_c / max(1e-6, omega))) / max(1e-12, nenner)
        eps_complex = complex(eps_real, eps_imag)
        n_complex = np.sqrt(eps_complex)

        # 4. Fresnel-Transmissionskoeffizient an der Grenzfläche
        t_fresnel = 2.0 / (1.0 + n_complex)
        t_plasma_faktor = abs(t_fresnel)

        # 5. Selbstkonsistente Feldüberhöhung
        polarisations_faktor = 1.0 / max(0.1, abs(eps_complex))
        plasma_amplification = 1.0 + (polarisations_faktor * t_plasma_faktor * (ion_flux * 1e-18))

        # B.2: Konsistenter relativistischer Wellenvektor & Einstein-Aberration aus zylinder_metrik
        k_wave = (2.0 * math.pi / max(1e-6, self.lambda_val)) * zylinder_metrik["doppler_welle"]
        cos_th_eff = zylinder_metrik["cos_theta_eff"]
        sin_th_eff = zylinder_metrik["sin_theta_eff"]
        omega_helix = zylinder_metrik["omega_helix"]

        is_dust = sheath_data.get("is_dust", False)
        hat_iridium_plasmonen = (self.material_typ == "Iridium") or is_dust

        if hat_iridium_plasmonen:
            omega_laser = 2.35e15
            omega_p_ir = sheath_data.get("plasma_omega_ir", 1.4e16)
            eps_metal = 1.0 - (omega_p_ir ** 2) / ((omega_laser ** 2) + 1e28)
            eps_diel = max(1.0, 1.0 + (sheath_data["n_e_m3"] / 1e20))
            k_spp = (omega_laser / C_LIGHT) * math.sqrt(abs((eps_metal * eps_diel) / (eps_metal + eps_diel)))
        else:
            k_spp = 0.0

        # Front-Kopplung mit relativistisch aberriertem Einfallswinkel
        kopplung_front = cos_th_eff ** 2
        d1_daempfung_back = math.exp(-self.d1_eff / max(self.d_atomic, delta_skin))

        spatial_jf, spatial_jb, ind_list, spannung_list = [], [], [], []
        spatial_ne = []

        if "aktives_gas" not in sheath_data:
            raise KeyError("Physik-Fehler: 'aktives_gas' fehlt im Sheath-Datensatz!")
        aktives_gas = sheath_data["aktives_gas"]
        if aktives_gas not in GAS_PROFILE:
            raise ValueError(f"Physik-Fehler: Unbekanntes Kammergas '{aktives_gas}'!")

        # Lorentz-invarianter Transversalvektor k_trans = k_wave * |sin(theta_eff)| = k_0 * |sin(theta)|
        if cone_deg is None or abs(float(cone_deg) - float(theta_base)) < 1e-12:
            sin_cone_eff = abs(sin_th_eff)
        else:
            cone_rad_s = math.radians(float(cone_deg))
            beta_z_s = float(np.clip(v_s_rel, 0.0, 0.99))
            gamma_z_s = 1.0 / math.sqrt(1.0 - beta_z_s ** 2)
            sin_cone_eff = abs((math.sin(cone_rad_s) / gamma_z_s) / max(1e-6, 1.0 - beta_z_s * math.cos(cone_rad_s)))
        k_transversal = k_wave * sin_cone_eff

        r_unique = np.unique([pt["r"] for pt in self.gitter])
        ne_radial_map = {}
        amp_radial_map = {}

        ell_abs = abs(ell)
        ell_bessel_sgn = (-1.0 if (ell < 0 and (ell_abs % 2 == 1)) else 1.0)

        for r_u in r_unique:
            e_lokal_r = E0_eff_gas * abs(float(jv(ell_abs, k_transversal * r_u)))
            ne_r = compute_n_e_plasma(e_lokal_r, tau, gas_pressure_pa, aktives_gas)
            ne_radial_map[r_u] = ne_r

            n_ref = max(1.0, sheath_data.get("n_e_m3", N_E_BODEN) - N_E_BODEN)
            ionisationsgrad = max(0.0, (ne_r - N_E_BODEN) / n_ref)
            amp_radial_map[r_u] = 1.0 + (plasma_amplification - 1.0) * ionisationsgrad

        n_winkel_ring = sum(1 for p in self.gitter if p["r"] == self.gitter[0]["r"])
        # B.3: Gitterschleife mit lokaler Born-Langevin-Dehnung sqrt_g_phi_lokal & Sagnac-omega_helix
        for idx_pt, pt in enumerate(self.gitter):
            r = pt["r"]
            if ell < 0 and n_winkel_ring > 0:
                r_idx, w_idx = divmod(idx_pt, n_winkel_ring)
                phi_eff = self.gitter[r_idx * n_winkel_ring + ((n_winkel_ring - w_idx) % n_winkel_ring)]["phi"]
            else:
                phi_eff = pt["phi"]

            spatial_phase = k_transversal * r * math.cos(phi_eff) + (ell_abs * phi_eff)
            lokale_zuendung = amp_radial_map[r]
            ne_lokal = ne_radial_map[r]
            spatial_ne.append(ne_lokal)

            if hat_iridium_plasmonen:
                plasmon_mode = ell_bessel_sgn * float(jv(ell_abs, k_spp * 1e-7 * r))
            else:
                plasmon_mode = 1.0

            bessel_rad_amp = abs(float(jv(ell_abs, max(0.0, k_transversal * r))))
            beta_phi_lokal = min(0.95, abs(omega_rot_akt * r) / max(1e6, zylinder_metrik["c_eff"]))
            sqrt_g_phi_lokal = 1.0 / math.sqrt(1.0 - (beta_phi_lokal ** 2))

            d_f_d_tau = omega_helix * (E0_eff_gas * bessel_rad_amp) * math.cos(omega_helix * tau + spatial_phase)
            induced_signal = -d_f_d_tau * kopplung_front * plasmon_mode * sqrt_g_phi_lokal

            spatial_jf.append(induced_signal * lokale_zuendung)
            spatial_jb.append(induced_signal * d1_daempfung_back)
            ind_list.append(induced_signal)
            spannung_list.append(
                ((E0_eff_gas * bessel_rad_amp) * math.sin(omega_helix * tau - spatial_phase))
                * (zylinder_metrik["sqrt_g_rr"] / max(1e-6, delta_skin))
            )

        if ell < 0 and n_winkel_ring > 0:
            n_ringe = len(self.gitter) // n_winkel_ring
            jf_sym = [
                spatial_jf[r_i * n_winkel_ring + ((n_winkel_ring - w_i) % n_winkel_ring)]
                for r_i in range(n_ringe)
                for w_i in range(n_winkel_ring)
            ]
            jb_sym = [
                spatial_jb[r_i * n_winkel_ring + ((n_winkel_ring - w_i) % n_winkel_ring)]
                for r_i in range(n_ringe)
                for w_i in range(n_winkel_ring)
            ]
            j_f, j_b = np.mean(jf_sym), np.mean(jb_sym)
        else:
            j_f, j_b = np.mean(spatial_jf), np.mean(spatial_jb)
        self._last_jf = j_f

        spatial_T = [
            float(np.interp(pt["r"], self.r_unique, self.T_radial))
            for pt in self.gitter
        ]

        self.last_grid_data = {
            "spatial_jf": spatial_jf,
            "spatial_jb": spatial_jb,
            "spatial_ne": spatial_ne,
            "spatial_T": spatial_T,
        }

        akt_betrag_jf = abs(j_f)
        if not hasattr(self, "_max_jf_peak") or akt_betrag_jf > self._max_jf_peak:
            self._max_jf_peak = akt_betrag_jf
            self.peak_grid_data = {
                "spatial_jf": list(spatial_jf),
                "spatial_jb": list(spatial_jb),
                "spatial_ne": list(spatial_ne),
                "spatial_T": list(spatial_T),
            }

        induktion_val = np.mean(ind_list)
        spannung_induziert = np.mean(spannung_list)

        # B.4: Metrisch getrennte Radial- (sqrt_g_rr) und Tangentialstroeme (sqrt_g_phiphi)
        vx_front = (
            (j_f - j_b) * zylinder_metrik["sqrt_g_rr"]
            * math.sin(omega_helix * tau) * zylinder_metrik["interferenz_mod"]
        )
        vy_tot = (
            (j_f - j_b) * zylinder_metrik["sqrt_g_phiphi"]
            * math.cos(omega_helix * tau) * zylinder_metrik["interferenz_mod"]
        )

        sheath_data["d_sheath_m"] = 0.0
        sheath_data["p_cluster_pa"] = 0.0
        if tau > 0 and self.d1_eff > 0:
            # --- SCHRITT 1: GEOMETRISCHE OBERFLÄCHE DER KREISSCHEIBE ---
            radius = self.diameter / 2.0
            a_ges = 2.0 * math.pi * (radius**2) + 2.0 * math.pi * radius * self.d1_eff

            # --- SCHRITT 2: MOLEKULARE KNUDSEN-RESTGASLEITUNG & KONVEKTION ---
            ambient_k = self.ambient_temp + 273.15
            m_gas = sheath_data.get("m_ion", 39.95 * 1.660539e-27)
            t_gas_k = max(20.0, 0.5 * (self.temp_center + ambient_k))
            
            # Adiabatenexponent: 1.67 für einatomige Gase (He, Ar), 1.40 für zweiatomige (N2)
            gamma_gas = 1.40 if "Stickstoff" in sheath_data.get("aktives_gas", "") else 1.667
            alpha_acc = 0.80  # Akkommodationskoeffizient an metallischen Oberflächen
            
            # 1. Molekularer Knudsen-Koeffizient (für Vakuum / Feinvakuum p < 100 Pa)
            gamma_faktor = (gamma_gas + 1.0) / (2.0 * (gamma_gas - 1.0))
            thermo_wurzel = math.sqrt(KB_BOLTZMANN / max(1e-30, 2.0 * math.pi * m_gas * t_gas_k))
            h_knudsen = alpha_acc * gamma_faktor * thermo_wurzel * max(0.0, gas_pressure_pa)

            # 2. Klassische Konvektion (für höhere Drücke nahe 1 bar)
            p_rel = max(0.0, gas_pressure_pa / 101325.0)
            h_kontinuum = 25.0 * math.sqrt(p_rel)

            # 3. Sherman-Interpolation: verbindet Knudsen und Konvektion glatt
            if gas_pressure_pa <= 1e-6 or sheath_data.get("aktives_gas") == "Vakuum":
                h_gas_gesamt = 0.0
            else:
                h_gas_gesamt = (h_knudsen * h_kontinuum) / max(1e-6, h_knudsen + h_kontinuum) if h_kontinuum > 0 else h_knudsen

            waerme_verlust_an_gas = h_gas_gesamt * a_ges * max(0.0, self.temp_center - ambient_k)

            # --- WÄRMESTRAHLUNG (STEFAN-BOLTZMANN) ---
            sigma_sb = 5.67037e-8
            waerme_abstrahlung = emissivity * sigma_sb * a_ges * ((self.temp_center**4) - (ambient_k**4))

            # --- THERMODYNAMISCHE GITTERDEFEKTE (FRENKEL / SCHOTTKY) ---
            rate_def = berechne_thermodynamische_defektrate(self.material_typ, self.temp_center, self.defect_center)
            self.defect_center = max(0.0, self.defect_center + rate_def * dt)

            # Kaskadierende Gitter-Avalanchen (Self-Organized Criticality / Frank-Read)
            if rate_def > 1e-6:
                avalanchen_zuwachs = int(rate_def * 1e4 * dt)
                self.total_avalanches += max(1, avalanchen_zuwachs)

            # --- BOLTZMANN-ENTROPIE, MIKROZUSTÄNDE & TRÄGHEITSFAKTOR ---
            cp_aktuell = get_specific_heat(self.material_typ, self.temp_center)
            h_aktuell = berechne_spezifische_enthalpie(self.material_typ, self.temp_center, ambient_k)

            omega_micro = 1.0 + (h_aktuell / max(1.0, KB_BOLTZMANN * ambient_k * 1e16)) + (self.defect_center * 1e3)
            entropy_S = KB_BOLTZMANN * math.log(max(1.0001, omega_micro))

            equilibrium_factor = max(0.05, 1.0 - min(0.9, entropy_S * 1e20))
            mass_inertia = max(0.02, (self.d1_eff / self.d1_base) * equilibrium_factor)
            
            # Nutze L_11 als exakten Leitfähigkeits-Tensor und L_12 für die thermoelektrische Kreuzkopplung
            sigma_effective = max(1e3, L_11)
            skin_faktor = min(10.0, self.d1_eff / max(1e-6, delta_skin))
            
            # Thermoelektrischer Zusatzterm (Peltier/Seebeck-Kreuzkopplung aus L_12)
            thermoelektrischer_eintrag = L_12 * abs(j_f)

            z_whittaker = max(0.05, min(10.0, zylinder_metrik["z_metrik"] / max(1e-9, delta_skin)))
            try:
                whittaker_mod = min(5.0, abs(whittaker_w(0.5, 0.25, z_whittaker))**2)
            except Exception:
                whittaker_mod = 1.0

            # Reines physikalisches Joulesches Gesetz (immer >= 0):
            induktions_waerme = ((j_f**2) / sigma_effective * skin_faktor) * whittaker_mod
            
            latent_cooling = evaporation_rate * self.enthalpy * 1e-3

            # --- ELEKTRONISCHE RANDSCHICHT (DEBYE-SHEATH & KNUDSEN-GRADIENT) ---
            T_e_eV = sheath_data.get("T_e_eV", 1.5)
            T_e_K = T_e_eV * (E_CHARGE / KB_BOLTZMANN)
            n_e_curr = max(N_E_BODEN, sheath_data.get("n_e_m3", N_E_BODEN))

            # 1. Elektronische Debye-Länge & Sheath-Dicke d_sheath (Child-Langmuir)
            lambda_debye = math.sqrt((EPSILON_0 * KB_BOLTZMANN * T_e_K) / (n_e_curr * (E_CHARGE**2)))
            phi_sheath = abs(sheath_data.get("phi_sheath_V", 5.0))
            faktor_child = max(1.0, (phi_sheath / max(0.1, T_e_eV))**0.75)

            # --- MAGNETOZENTRIFUGALER PINCH (HARTMANN & LONDON-ROTATION) ---
            omega_rot_val = sheath_data.get("omega_vortex", sheath_data.get("omega_rot", 0.0))
            b_tot_val = sheath_data.get("b_total_tesla", 0.0)

            # Hartmann-Pinch (Lorentz-Kompression) + Zentrifugalkompression der Iridium-Masse
            hartmann_kompression = (b_tot_val * 8.0)**2
            zentrifugal_kompression = (omega_rot_val / 300.0)**2
            pinch_faktor = math.sqrt(1.0 + hartmann_kompression + zentrifugal_kompression)

            # Rotation, Biermann-Feld und London-Moment drücken die Randschicht zusammen:
            d_sheath = max(1e-10, (3.5 * lambda_debye * faktor_child) / pinch_faktor)
            sheath_data["d_sheath_m"] = d_sheath

            # 2. Mittlere freie Weglänge lambda_mfp im Restgas
            d_mol = 3.6e-10
            lambda_mfp = (KB_BOLTZMANN * max(20.0, self.temp_center)) / (
                math.sqrt(2.0 * math.pi) * (d_mol**2) * max(1e-6, gas_pressure_pa)
            )

            # 3. Effektiver Sheath-Temperaturgradient grad_T_sheath
            t_wand = getattr(self, "temp_front", self.temp_center)
            delta_T_sheath = max(0.0, T_e_K - t_wand)
            grenzschicht_dicke = max(1e-10, d_sheath)
            grad_T_sheath = delta_T_sheath / max(1e-9, grenzschicht_dicke)

            # 4. Spitzer-Braginskii Elektronen-Wärmeleitfähigkeit (gedämpft durch Sheath-Transmission)
            v_th_e = math.sqrt(max(1.0, 2.0 * KB_BOLTZMANN * T_e_K / M_ELEC))
            tau_e_sheath = max(1e-13, (3.0 * d_sheath) / v_th_e)
            kappa_e_spitzer = (n_e_curr * (KB_BOLTZMANN**2) * T_e_K * tau_e_sheath) / M_ELEC
            
            # Harmonische Dämpfung: Im Vakuum begrenzt durch freie ballistische Elektronenankunft
            q_e_ballistisch = 0.25 * n_e_curr * v_th_e * KB_BOLTZMANN * delta_T_sheath * math.exp(-min(20.0, phi_sheath / max(0.1, T_e_eV)))
            q_e_diffus = kappa_e_spitzer * grad_T_sheath
            q_e_sheath = (q_e_diffus * q_e_ballistisch) / max(1e-6, q_e_diffus + q_e_ballistisch) if q_e_diffus > 0 else 0.0

            # --- ZONE 1: WALDMANN-THERMOPHORESE & THERMIONISCHE CLUSTER-AUFLADUNG ---
            p_cluster_druck = 0.0
            q_cluster_waerme = 0.0

            if sheath_data.get("is_dust", False) and grad_T_sheath > 0:
                akt_gas = sheath_data.get("aktives_gas", "Iridium-Staub")
                gas_profil = get_gas_profile(akt_gas)
                r_grain = gas_profil.get("r_grain", 2.5e-9)
                rho_ir = MATERIAL_PROPERTIES["Iridium"]["density"]
                m_cluster = (4.0 / 3.0) * math.pi * (r_grain**3) * rho_ir  # Masse eines Iridium-Clusters
                
                # 1. Wärmeleitfähigkeit des Trägergases k_gas (Knudsen / Eucken)
                k_gas = h_gas_gesamt * grenzschicht_dicke
                
                # 2. Thermophoretische Grundkraft nach Waldmann (Knudsen-Regime)
                v_th_gas = math.sqrt(max(1e-12, (8.0 * KB_BOLTZMANN * t_gas_k) / (math.pi * m_gas)))
                F_th = (32.0 / 15.0) * ((r_grain ** 2) * k_gas / max(10.0, v_th_gas)) * grad_T_sheath

                # 3. ZUERST: THERMIONISCHE EMISSION & AUFLADUNG (Richardson-Dushman mit W = 5.6 eV)
                w_work_ev = gas_profil.get("work_function_ev", 5.6)
                w_work_j = w_work_ev * E_CHARGE
                t_cluster = max(20.0, 0.5 * (t_gas_k + t_wand))  # Effektive Clustertemperatur in K
                
                # Richardson-Konstante A_R ~ 1.2e6 A/(m^2 * K^2)
                A_richardson = 1.20173e6
                exponent_rd = -w_work_j / max(1e-25, KB_BOLTZMANN * t_cluster)
                j_rd = A_richardson * (t_cluster**2) * math.exp(max(-60.0, min(0.0, exponent_rd)))
                a_grain = 4.0 * math.pi * (r_grain**2)
                I_th_emission = j_rd * a_grain  # Thermionischer Emissionsstrom in Ampere

                # Plasmaströme auf die Kugel (OML-Näherung)
                I_e_plasma = E_CHARGE * n_e_curr * (v_th_e / 4.0) * a_grain
                I_ion_plasma = E_CHARGE * sheath_data.get("ion_flux", 0.0) * a_grain
                
                # Schwebepotenzial phi_grain: Thermionische Emission neutralisiert negatives Potenzial
                verhaeltnis_th = I_th_emission / max(1e-20, I_e_plasma)
                phi_floating_base = -2.5 * max(0.1, T_e_eV)  # Standard-Floatingpotenzial in Volt
                phi_grain = phi_floating_base * max(0.0, 1.0 - verhaeltnis_th)

                # Cluster-Kapazität C = 4*pi*eps0*r und Netto-Ladung Q = C * phi
                c_grain = 4.0 * math.pi * EPSILON_0 * r_grain
                q_grain = c_grain * phi_grain  # Netto-Ladung in Coulomb (negativ bei Kälte)

                # 4. ELEKTROSTATISCHE RANDSCHICHT-KRAFT (Debye-Abstoßung vs. Anziehung)
                E_sheath_feld = phi_sheath / max(1e-9, d_sheath)
                # Feld zeigt zur Wand; negative Ladung erfährt abstoßende Gegenkraft (-z):
                F_electrostatic = q_grain * E_sheath_feld
                
                # Resultierende Gesamtkraft auf das Cluster:
                F_netto = max(0.0, F_th + F_electrostatic)

                # 5. DRIFTGESCHWINDIGKEIT AUS DEM EPSTEIN-GLEICHGEWICHT
                v_th_gas = math.sqrt(max(1e-12, (8.0 * KB_BOLTZMANN * t_gas_k) / (math.pi * m_gas)))
                rho_gas_lokal = max(1e-8, gas_pressure_pa / max(1.0, 287.05 * t_gas_k))
                epstein_reibung = (4.0 / 3.0) * math.pi * 1.39 * rho_gas_lokal * max(10.0, v_th_gas) * (r_grain**2)
                
                v_drift_grain = min(5.0e4, F_netto / max(1e-22, epstein_reibung))
                v_flux = v_drift_grain  # Das ist die finale Partikelfluss-Geschwindigkeit

                # 6. Kinetischer Impulsdruck und Einstromwärme der Nanopartikel
                n_grain = max(1e10, n_e_curr * 1e-4)  # Cluster-Dichte im Plasma
                p_cluster_druck = n_grain * m_cluster * (v_flux**2)
                sheath_data["p_cluster_pa"] = p_cluster_druck
                q_cluster_waerme = 0.5 * p_cluster_druck * v_flux

                # 7. GRENZFLÄCHENPOTENZIAL epsilon_d FÜR SPINMODUL (H_dot = 2t + ed_shift)
                # a) Thermophoretische Cluster-Abscheidung vs. Sputter-/Verdampfungs-Reinigung
                v_th_waldmann = min(5.0e4, F_th / max(1e-22, epstein_reibung))
                flux_adsorption = n_grain * max(v_flux, 0.05 * v_th_waldmann)
                querschnitt_cluster = math.pi * (r_grain ** 2)
                zuwachs_cov = flux_adsorption * querschnitt_cluster * (1.0 - self.cluster_coverage) * dt
                abtrag_cov = ((sputter_rate + evaporation_rate) * dt / max(1e-10, 2.0 * r_grain)) * self.cluster_coverage
                self.cluster_coverage = float(np.clip(self.cluster_coverage + zuwachs_cov - abtrag_cov, 0.0, 1.0))

                # b) Raumladungs-Barriere schwebender negativer Cluster in der gepinchten Sheath (ed > 0)
                z_grain_neg = max(0.0, -q_grain / E_CHARGE)
                ed_charge_mev = min(250.0, 45.0 * math.log1p(z_grain_neg * (n_grain / 1e12)) * pinch_faktor)

                # c) Kontaktpotenzial-Dipol abgeschiedener Iridium-Cluster auf dem Substrat (ed <= 0)
                w_substrat_ev = props.get("work_function_ev", 5.0)
                delta_w_mev = (w_work_ev - w_substrat_ev) * 1000.0
                ed_dipol_mev = -0.45 * delta_w_mev * self.cluster_coverage

                self.ed_shift_mev = float(np.clip(ed_charge_mev + ed_dipol_mev, -350.0, 350.0))
            elif not sheath_data.get("is_dust", False):
                self.cluster_coverage = 0.0
                self.ed_shift_mev = 0.0

            # --- GESAMTLEISTUNG INKLUSIVE ELEKTRONEN- & CLUSTERWÄRME ---
            front_flaeche = math.pi * (radius**2)
            p_sheath_total = sheath_data["power_density_W_m2"] + q_e_sheath + q_cluster_waerme
            gesamt_leistung_ein = (induktions_waerme * a_ges) + (p_sheath_total * front_flaeche)
            net_heat_input = gesamt_leistung_ein - waerme_verlust_an_gas - latent_cooling - waerme_abstrahlung

            k_solid = berechne_festkoerper_waermeleitfaehigkeit(
                self.material_typ, self.temp_center, L_22, d1_eff=self.d1_eff
            )

            cp_mat = get_specific_heat(self.material_typ, self.temp_center)
            rho_eff = max(100.0, effective_density)
            alpha_diff = k_solid / (rho_eff * cp_mat)
            d1_safe = max(1e-4, self.d1_eff)

            # 2. Lokale Induktions- & Plasma-Quelle mit radialem Bessel-Profil [W]
            induktions_waerme_rad = np.array([
                ((abs(amp_radial_map.get(r_u, 1.0) * j_f)**2) / sigma_effective * skin_faktor) * whittaker_mod
                for r_u in self.r_unique
            ])
            ne_ring_vals = [ne_radial_map[rk] for rk in r_unique]
            sheath_profil_rad = np.array([
                float(np.interp(r_u, r_unique, ne_ring_vals)) / max(N_E_BODEN, n_e_curr)
                for r_u in self.r_unique
            ])
            gesamt_leistung_ein_rad = (induktions_waerme_rad * a_ges) + (p_sheath_total * front_flaeche * sheath_profil_rad)

            # Verdampfungskühlung kann maximal die lokal zugeführte Heizleistung kompensieren
            latent_cooling_rad = np.minimum(latent_cooling, 0.90 * gesamt_leistung_ein_rad)

            # 3. Diskreter radialer Laplace-Operator (Konservativer Zylinderstern)
            def berechne_radial_laplace(T_vec):
                d2T = np.zeros_like(T_vec)
                N_pts = len(T_vec)
                d2T[0] = 4.0 * (T_vec[1] - T_vec[0]) / (self.dr**2)
                for i in range(1, N_pts - 1):
                    r_i = self.r_unique[i]
                    r_plus = r_i + 0.5 * self.dr
                    r_minus = r_i - 0.5 * self.dr
                    flux_plus = r_plus * (T_vec[i+1] - T_vec[i]) / self.dr
                    flux_minus = r_minus * (T_vec[i] - T_vec[i-1]) / self.dr
                    d2T[i] = (flux_plus - flux_minus) / (r_i * self.dr)
                d2T[-1] = 2.0 * (T_vec[-2] - T_vec[-1]) / (self.dr**2)
                return d2T

            # --- GEKOPPELTES 1D-CRANK-NICOLSON MIT STABILISIERTEM NEWTON-RAPHSON ---
            sigma_sb = 5.67037e-8
            T_old = self.T_radial.copy()
            T_ref = ambient_k
            masse_v = self.berechne_aktuelle_masse(front_flaeche)
            t_ceil = max(ambient_k + 10.0, t_boil_k * 1.15)

            def rate_dT(T_vec):
                T_safe = np.clip(T_vec, ambient_k, t_ceil)
                T_mean = float(np.mean(T_safe))
                t_c_vec = T_safe - 273.15

                eps_dyn = get_dynamic_emissivity(self.material_typ, T_mean)
                cp_v = get_specific_heat(self.material_typ, T_mean)

                w_verlust = h_gas_gesamt * a_ges * np.maximum(0.0, T_safe - ambient_k)
                w_abstrahl = eps_dyn * sigma_sb * a_ges * ((T_safe**4) - (ambient_k**4))
                h_rad_rand = eps_dyn * sigma_sb * (T_safe[-1] + ambient_k) * (T_safe[-1]**2 + ambient_k**2)
                rand_mantel_rate = ((h_gas_gesamt + h_rad_rand) / (self.dr * rho_eff * cp_v)) * max(0.0, T_safe[-1] - ambient_k)

                E_th_v = self.density * cp_v * np.maximum(0.0, t_c_vec - self.ambient_temp)
                omega_mic_v = 1.0 + (E_th_v / max(1.0, KB_BOLTZMANN * T_ref * 1e18)) + (self.defect_center * 1e3)
                ent_S_v = KB_BOLTZMANN * np.log(np.maximum(1.0001, omega_mic_v))
                eq_fact_v = np.maximum(0.05, 1.0 - np.minimum(0.9, ent_S_v * 1e20))
                m_inertia_v = np.maximum(0.02, (self.d1_eff / max(self.d_atomic, self.d1_base)) * eq_fact_v)

                net_in = gesamt_leistung_ein_rad - w_verlust - latent_cooling_rad - w_abstrahl
                waermekapazitaet_eff = np.maximum(1e-4, masse_v * cp_v * m_inertia_v)
                source_rate = net_in / waermekapazitaet_eff
                source_rate[-1] -= rand_mantel_rate / max(0.02, float(m_inertia_v[-1]))

                alpha_loc = k_solid / (rho_eff * cp_v)
                return source_rate + alpha_loc * berechne_radial_laplace(T_safe)

            f_old = rate_dT(T_old)
            T_new = np.clip(T_old + np.clip(f_old * dt, -500.0, 500.0), ambient_k, t_ceil)

            for _ in range(6):
                f_new = rate_dT(T_new)
                g = T_new - T_old - 0.5 * dt * (f_old + f_new)
                h_pert = 1e-3
                f_pert = rate_dT(np.minimum(t_ceil, T_new + h_pert))
                df_dT = (f_pert - f_new) / h_pert
                dg_dT = 1.0 - 0.5 * dt * df_dT
                dg_dT = np.where(np.abs(dg_dT) < 1e-12, 1.0, dg_dT)
                delta_T = np.clip(g / dg_dT, -400.0, 400.0)
                T_new = np.clip(T_new - delta_T, ambient_k, t_ceil)
                if float(np.max(np.abs(delta_T))) < 1e-5:
                    break

            self.T_radial = np.clip(T_new, ambient_k, t_ceil)
            self.temp_center = float(self.T_radial[0])

            # Eigenen Peak-Snapshot für den Temperaturkreis sichern (unabhängig vom j_f-Zeitpunkt)
            akt_max_t = float(np.max(self.T_radial))
            if not hasattr(self, "_max_temp_peak") or akt_max_t >= self._max_temp_peak:
                self._max_temp_peak = akt_max_t
                self.peak_temp_map = [
                    float(np.interp(pt["r"], self.r_unique, self.T_radial))
                    for pt in self.gitter
                ]

            # --- SCHRITT 3: EFFEKTIVER TEMPERATURGRADIENT ÜBER DICKE d1 ---
            # 1. Wärmestromdichte an der Front (Plasma-Ionen + Elektronen-Sheath + Joule-Verlust)
            q_front = p_sheath_total + (
                ((j_f**2) / max(1e3, sigma_effective)) * min(self.d1_eff, max(1e-9, delta_skin))
            )

            # 2. Festkörper-Wärmeleitfähigkeit k_solid(T):
            # Für normale Metalle gilt Wiedemann-Franz; für Supraleiter unter Tc friert die
            # elektronische Wärmeleitung ein (Cooper-Paare transportieren keine Entropie) -> reine Phononenleitung:
            L_22_akt = sigma_effective * self.temp_center * 2.44e-8
            k_waermeleitung = berechne_festkoerper_waermeleitfaehigkeit(
                self.material_typ, self.temp_center, L_22_akt, d1_eff=self.d1_eff
            )

            # 3. Stationärer axialer Temperaturabfall
            delta_T_axial = (q_front * self.d1_eff) / k_waermeleitung

            # 4. Thermische Diffusionszeit (Verzögerung bis zur Rückseite)
            cp_mat = get_specific_heat(self.material_typ, self.temp_center)
            tau_diff = (effective_density * cp_mat * (self.d1_eff**2)) / max(1e-3, (math.pi**2) * k_waermeleitung)
            diffusions_faktor = 1.0 - math.exp(-max(0.0, tau) / max(1e-4, tau_diff))

            # 5. Lokale Oberflächentemperaturen
            self.temp_front = self.temp_center + 0.5 * delta_T_axial
            self.temp_back = max(ambient_k, self.temp_center - 0.5 * delta_T_axial * diffusions_faktor)

        return vx_front, vy_tot, j_f, j_b, induktion_val, self.d1_eff, self.temp_center, zylinder_metrik["z_metrik"], zylinder_metrik, self.current_theta, 1.0, self.defect_center

def _berechne_simulation_ungecacht(regler):
    v_s_rel = 0.0 
    d_atom_min = get_atomic_layer_thickness(regler.get("material_typ", "Supraleiter"))
    d1_val = max(d_atom_min, regler["d1_val"])
    diam_val = regler["diam_val"]
    lambda_val = regler["lambda_val"]
    E0_val = regler["E0_val"]
    theta_deg = regler["theta_deg"]
    ambient_temp = regler.get("ambient_temp", -196.0)
    material_typ = regler.get("material_typ", "Supraleiter")
    highz_active = regler.get("highz_active", False)
    L_gas = regler.get("gas_distance", 0.05)
    gas_pressure_pa = regler.get("gas_pressure_pa", 1.0)
    aktives_gas = regler.get("gas_typ")
    gas_daten = get_gas_profile(aktives_gas)
    m_ion_val = gas_daten["m_ion"]
    props_mat = get_material_profile(material_typ)
    eta_em = props_mat.get("eta_em", 0.45)

    omega_base = 2.0 * math.pi * f_resonanz * (2.09 / max(1e-4, lambda_val))
    beta_rel = min(0.99, max(0.0, v_s_rel)) # Sicherheitsbegrenzung kurz vor c
    rel_doppler_faktor = math.sqrt(max(1e-6, (1.0 - beta_rel) / (1.0 + beta_rel)))
    omega = omega_base * rel_doppler_faktor
    
    theta_rad = math.radians(theta_deg)
    E0_si_base = E0_val * 1.444e5
    E0_si_eff = E0_si_base * abs(math.cos(theta_rad))

    alpha_townsend = 0.0
    if aktives_gas != "Vakuum":
        p_torr = gas_pressure_pa / TORR_IN_PA
        E_V_cm = E0_si_eff / 100.0
        A_coeff = gas_daten["A"]
        B_coeff = gas_daten["B"]
        if E_V_cm > 0 and B_coeff > 0:
            alpha_townsend_cm = A_coeff * p_torr * math.exp(- (B_coeff * p_torr) / max(1.0, E_V_cm))
        else:
            alpha_townsend_cm = 0.0
        alpha_townsend = alpha_townsend_cm * 100.0

    alpha_plasma = 0.0
    if aktives_gas != "Vakuum" and alpha_townsend > 1e-3:
        n_e_dynamic = compute_n_e_plasma(E0_si_eff, 0.0, gas_pressure_pa, aktives_gas)
        
        if n_e_dynamic > N_E_BODEN:
            omega_p = math.sqrt(max(0.0, (n_e_dynamic * E_CHARGE**2) / (EPSILON_0 * M_ELEC)))
            lambda_p = (2.0 * math.pi * C_LIGHT) / max(1e-6, omega_p)
            term = (lambda_val / lambda_p)**2 - 1.0
            alpha_plasma = (2.0 * math.pi / max(1e-9, lambda_val)) * math.sqrt(max(0.0, term))

    alpha_total = alpha_plasma + alpha_townsend
    E0_eff_gas = E0_si_eff * math.exp(-alpha_total * L_gas)

    T_FRONT = max(0.3, 0.4 + (d1_val / 0.6) * 0.4 + (v_s_rel * 1.0))
    T_MAX_DYN = T_FRONT + 12.0

    t = 0.0
    s_path = 0.0
    schild = ZirkulaererSchildSimuliert(d1_base=d1_val, diameter=diam_val, ambient_temp=ambient_temp, material_typ=material_typ, lambda_val=lambda_val)
    max_v_s_rel = v_s_rel
    max_accel_val = 0.0 
    t_list, vx_list, vy_list, vf_list, d1_list, joule_list, jf_list, jb_list, ind_list = [], [], [], [], [], [], [], [], []
    temp_list, db_list, trans_list, def_list = [], [], [], []
    accel_list, v_s_history = [], []
    b_tesla_list = []
    b_phi_list = []
    b_phonon_list = []
    j_L_list = []       # <-- Phonon-Drehimpulsstrom
    e_cpass_list = []   # <-- Induziertes E-Feld
    u_tangential_list = []
    sigma_bieg_list = []
    auslastung_list = []
    re_warm_list = []
    oes_list = []

    # Rotationsvariablen für spontanes Drehmoment
    omega_rot = 0.0
    max_omega_rot = 0.0
    max_tau_val = 0.0
    drehzahl_rpm_list = []
    drehmoment_list = []

    # =========================================================================
    # FORMANISOTROPIE & ENTMAGNETISIERUNGS-CHECK (d/D) FÜR HCP-KOBALT
    # =========================================================================
    aspect_ratio = d1_val / max(1e-4, diam_val)  # d/D
    
    # Entmagnetisierungsfaktor Nz für Kreiszylinder nach Chen / Joseph
    Nz = 1.0 / (1.0 + 2.7 * aspect_ratio)

    is_cobalt = (material_typ == "Kobalt-Einkristall (hcp)")
    ku_val = props_mat.get("Ku", 0.0)
    ms_val = props_mat.get("Ms", 0.0)

    # Entmagnetisierungsenergie-Dichte Kd = 0.5 * mu0 * Nz * Ms^2
    e_demag_vol = 0.5 * MU_0 * Nz * (ms_val**2) if is_cobalt else 0.0
    k_eff = (ku_val - e_demag_vol) if is_cobalt else 0.0

    # Stabilitätsprüfung: Bleibt M stabil Out-of-Plane?
    if is_cobalt:
        out_of_plane_stabil = (k_eff > 0.0)
        # Wenn K_eff <= 0, kippt die Magnetisierung in-plane oder bildet Streifendomänen
        m_z_projektion = 1.0 if out_of_plane_stabil else max(0.1, 1.0 + k_eff / max(1e3, e_demag_vol))
    else:
        out_of_plane_stabil = True
        m_z_projektion = 1.0

    d_film_nm = float(regler.get("d_film_nm", 10.0))
    d_ci_nm = float(regler.get("d_ci_nm", 500.0))
    d_film_m = (d_film_nm * 1e-9) if d_film_nm > 0.0 else None
    d_ci_m = max(0.0, d_ci_nm) * 1e-9
    d_cluster_ir = 2.0 * float(GAS_PROFILE["Iridium-Staub"].get("r_grain", 2.5e-9))
    lambda_sd_ir_val = float(MATERIAL_PROPERTIES["Iridium"].get("lambda_sd", 1.5e-9))
    aspect_ratio_negf = (d_film_m if d_film_m is not None else d1_val) / max(1e-4, diam_val)

    # NEGF-Solver einmalig vor der Zeitschleife für das gewählte Material aufbauen
    alpha_negf_init = berechne_effektives_alpha_aus_reglern(regler, props_mat)
    negf_solver = CPASS_NEGF_Solver(
        material_prop=props_mat,
        alpha_kopplung=alpha_negf_init,
        temp_celsius=ambient_temp,
        aspect_ratio=aspect_ratio_negf,
        n_grid=201,
        d_film_m=d_film_m,
        d_ci_m=d_ci_m,
    )
    step_collector = StepVertexCollector(
        regler=regler, props_mat=props_mat, t_front=T_FRONT, t_hop_mev=negf_solver.t_mev
    )
    last_negf_state = (0.0, 0.0, 0.0, alpha_negf_init, negf_solver.zeeman_mev)  # (T_R, T_L, ed_shift, alpha, zeeman_mev)
    max_scba_clip_res = 0.0
    max_conservation_res = 0.0
    max_grid_cons_res = 0.0
    max_fixed_point_diff = 0.0
    cached_J_L = 0.0
    cached_spin_phase = 0.0
    alpha_plasma_smooth = 0.0
    dt_junc_list, ed_shift_list, cov_ir_list = [], [], []
    u_cpass_list, zeta_sml_list, wkb_iso_list = [], [], []
    liss_I_list, liss_Q_list, liss_ref_list = [], [], []

    # Neue erstklassige Diagnose- & Subslot-Zeitreihen (OES-Linienpaar, Randschicht, Kinematik)
    t_cold_ev_amb = compute_T_e_eV(0.0, 0.0, aktives_gas=aktives_gas, ambient_temp_k=ambient_temp + 273.15)
    te_ev_list, ne_m3_list = [], []
    phi_sheath_list, d_sheath_list, ion_flux_list, p_cluster_list = [], [], [], []
    env_list, e0_gas_list, p_treib_list = [], [], []
    oes_459_list, oes_k322_list, oes_k459_list = [], [], []
    temp_front_list, temp_back_list, spin_phase_list = [], [], []
    s_path_list, doppler_ax_list = [], []

    b_total_tesla = 0.0
    vf = 0.0
    sheath = {
        "ion_flux": 0.0, "sputter_yield": 0.0, "eff_sputter_yield": 0.0,
        "n_e_m3": N_E_BODEN, "T_e_eV": t_cold_ev_amb,
        "phi_sheath_V": 0.0, "E_ion_eV": 0.0,
        "v_Bohm_m_s": 0.0, "power_density_W_m2": 0.0,
        "d_sheath_m": 0.0, "p_cluster_pa": 0.0,
        "aktives_gas": aktives_gas,
    }

    while t <= T_MAX_DYN:
        beta_rel = min(0.99, max(0.0, v_s_rel))
        rel_doppler_faktor = math.sqrt(max(1e-6, (1.0 - beta_rel) / (1.0 + beta_rel)))
        omega = omega_base * rel_doppler_faktor

        current_t_c = schild.temp_center - 273.15
        b_feld_aktuell = b_total_tesla
        delta_skin = get_dynamic_skin_depth(material_typ, current_t_c, omega, b_field=b_feld_aktuell)

        L_aktuell = max(1e-4, L_gas + s_path)

        if t < T_FRONT:
            envelope = 0.0
        else:
            tau_val = t - T_FRONT
            pulse_duration = 10.0
            if 0.0 <= tau_val <= pulse_duration:
                envelope = math.sin(math.pi * tau_val / pulse_duration) ** 2
            else:
                envelope = 0.0

        F_source = E0_si_eff * envelope

        # 1. Gedämpfte Plasma-Abschirmung im Schleifenkopf (verhindert Periode-2-Ping-Pong)
        n_e_spalt = sheath.get("n_e_m3", N_E_BODEN)
        if aktives_gas != "Vakuum" and n_e_spalt > N_E_BODEN * 1.05:
            omega_p_spalt = math.sqrt((n_e_spalt * (E_CHARGE ** 2)) / (EPSILON_0 * M_ELEC))
            lambda_p_spalt = (2.0 * math.pi * C_LIGHT) / max(1e-6, omega_p_spalt)
            term_p = ((lambda_val / lambda_p_spalt) ** 2) - 1.0
            alpha_pl_raw = (2.0 * math.pi / max(1e-9, lambda_val)) * math.sqrt(max(0.0, term_p))
        else:
            alpha_pl_raw = 0.0
        alpha_plasma_smooth = 0.85 * alpha_plasma_smooth + 0.15 * alpha_pl_raw
        L_shield_eff = min(L_aktuell, 5.0e-3)
        opt_depth_spalt = alpha_townsend * L_aktuell + alpha_plasma_smooth * L_shield_eff
        F_spalt = F_source * math.exp(-opt_depth_spalt)

        if material_typ == "Supraleiter":
            r_coeff = 0.85 if schild.temp_center < T_CRIT_KELVIN else 0.20
        elif material_typ == "Iridium":
            r_coeff = 0.75
        elif material_typ == "S235-Stahl":
            r_coeff = 0.40
        elif material_typ == "Kobalt-Einkristall (hcp)":
            r_coeff = 0.65
        else:
            raise ValueError(f"Unbekanntes Material: '{material_typ}'")

        k_wave_val = 2.0 * math.pi / max(1e-6, lambda_val)
        standing_wave_factor = 1.0 + r_coeff * abs(math.cos(k_wave_val * L_aktuell))
        E0_eff_gas = F_spalt * standing_wave_factor

        if t < T_FRONT:
            dt = 0.01
            vx, vy, vf, j_f, j_b, ind_val = 0.0, 0.0, 0.0, 0.0, 0.0, 0.0
            d1_eff, mean_t, p_joule, def_val = d1_val, schild.temp_center, 0.0, 0.0
            aktuelles_dB = 0.0
            aktuelles_T = 1.0
            acceleration = 0.0
            b_total_tesla = 0.0
            b_phonon = 0.0
            tau_netto = 0.0
            b_tesla_list.append(0.0)
            b_phi_list.append(0.0)
            b_phonon_list.append(0.0)
            j_L_list.append(0.0)
            e_cpass_list.append(0.0)
            eta_airy = 1.0 
            p_treibend_gesamt = 0.0
            drehzahl_rpm_list.append(0.0)
            drehmoment_list.append(0.0)
    
            tau = 0.0
            sheath = {
                "ion_flux": 0.0, "sputter_yield": 0.0, "eff_sputter_yield": 0.0,
                "n_e_m3": N_E_BODEN, "T_e_eV": t_cold_ev_amb,
                "phi_sheath_V": 0.0, "E_ion_eV": 0.0,
                "v_Bohm_m_s": 0.0, "power_density_W_m2": 0.0,
                "d_sheath_m": 0.0, "p_cluster_pa": 0.0,
                "aktives_gas": aktives_gas,
            }

        else:
            tau = t - T_FRONT
            dt = 0.01
            
            sheath = berechne_plasmapotenzial_und_ionenenergie(E0_eff_gas, tau, m_ion_val, gas_pressure_pa, aktives_gas, ambient_temp_k=ambient_temp + 273.15)
            sheath["is_dust"] = gas_daten.get("is_dust", False)
            sheath["a_lattice"] = gas_daten.get("a_lattice", 0.3839e-9)
            sheath["plasma_omega_ir"] = gas_daten.get("plasma_omega_ir", 1.4e16)
            sheath["ion_ev"] = gas_daten.get("ion_ev", 8.97)
            sheath["aktives_gas"] = aktives_gas
            
            # --- 1. THERMODYNAMISCHER GASZUSTAND ---
            current_temp_k = schild.temp_center
            ambient_k = ambient_temp + 273.15
            gas_zustand = berechne_dynamischen_gaszustand(gas_pressure_pa, current_temp_k, ambient_k, m_ion_val)
            current_temp_celsius = current_temp_k - 273.15

           # --- 2. ZENTRALE WELLEN- UND FLÄCHENKOPPLUNG (AIRY/BESSEL) ---
            if "Iridium" in aktives_gas:
                # Magnetische Suszeptibilität des Iridium-Aerosols im Vorraum:
                chi_m_iridium = 3.7e-5
                mu_r_medium = 1.0 + chi_m_iridium
                epsilon_r = 1.0
                c_eff_base = C_LIGHT / math.sqrt(mu_r_medium * epsilon_r)
            elif aktives_gas == "Vakuum" or gas_pressure_pa <= 0.001:
                c_eff_base = C_LIGHT
            else:
                c_eff_base = berechne_effektive_lichtgeschwindigkeit(material_typ, current_temp_celsius, 0.0)

            k_medium = omega / max(1e6, c_eff_base)
            k_transversal = k_medium * math.sin(theta_rad)
            x_bessel = max(1e-9, k_transversal * (diam_val / 2.0))
            eta_airy = abs(2.0 * j1(x_bessel) / x_bessel)
            b_wave = (abs(E0_eff_gas * math.sin(omega * tau)) / max(1e6, c_eff_base)) * eta_airy

            # =================================================================
            # 3. SÄULE: PHONON-INDUZIERTES MAGNETFELD B_phonon (Song, Zhang & Yang)
            # =================================================================
            ell_ph = float(regler.get("oam_ell", 1))
            sam_ph = float(np.clip(float(regler.get("sam_sigma", 1.0)), -1.0, 1.0))
            theta_pol_ph = float(regler.get("theta_pol_deg", 45.0))
            chiral_pol_abs = abs(math.sin(2.0 * math.radians(theta_pol_ph)))

            if "ermittle_effektiven_kegelwinkel_deg" in globals():
                cone_deg_ph = ermittle_effektiven_kegelwinkel_deg(regler)
            else:
                raw_cone_ph = regler.get("cone_deg", None)
                cone_deg_ph = (
                    abs(float(raw_cone_ph))
                    if raw_cone_ph is not None
                    else (
                        abs(float(theta_deg))
                        if abs(float(theta_deg)) > 1e-6
                        else (0.0 if abs(ell_ph) < 1e-6 else 45.0)
                    )
                )

            radius_scheibe_ph = max(1e-4, diam_val / 2.0)
            k_trans_opt_ph = k_wave_val * abs(math.sin(math.radians(cone_deg_ph)))
            if abs(ell_ph) < 1e-6:
                r_vortex_peak_ph = 0.0
            else:
                r_vortex_peak_ph = (abs(ell_ph) + 0.8) / max(1e-4, k_trans_opt_ph)

            if r_vortex_peak_ph > radius_scheibe_ph:
                overlap_ph = math.exp(
                    -((r_vortex_peak_ph - radius_scheibe_ph) ** 2)
                    / (2.0 * (0.25 * radius_scheibe_ph) ** 2)
                )
            else:
                overlap_ph = 1.0

            # Normierter chiraler Gesamtdrehimpuls |J_z / (2*hbar)| (exakt 0 am Beth-Nullpunkt, 1 bei kobalt_50c)
            chiral_beth_abs = chiral_pol_abs * (0.5 * abs(ell_ph + sam_ph)) * overlap_ph

            gamma_m = props_mat.get("gamma_mech", 0.03)
            molar_m = props_mat.get("molar_mass", 0.055845)
            m_ion_kg = molar_m / N_AVOGADRO
            z_eff = 2.0  # Effektive Born-Ladung der schwingenden Ionenrümpfe

            # Gyromagnetisches Verhältnis des optischen Phonons
            gamma_ion = (z_eff * E_CHARGE) / (2.0 * max(1e-27, m_ion_kg))
            l_char_phonon = max(1e-9, lambda_val / (2.0 * math.pi))

            # Magnetisierung M_phonon aus chiraler Gitter-Oszillation (vf-Schnelle)
            m_phonon_vol = (
                gamma_ion
                * (gamma_m * schild.density * abs(vf) * l_char_phonon)
                * chiral_beth_abs
            )
            b_phonon_cap = 50.0 * min(1.0, chiral_beth_abs)
            b_phonon = float(np.clip(MU_0 * m_phonon_vol * eta_em, 0.0, b_phonon_cap))
            b_phonon_list.append(b_phonon)

            A_platte = math.pi * (diam_val / 2.0) ** 2
            schild_masse = schild.berechne_aktuelle_masse(A_platte)

            # --- 3. VERZWEIGUNG VAKUUM VS. GAS ---
            if aktives_gas == "Vakuum" or gas_pressure_pa <= 0.001:
                rho_gas = 0.0
                force_drag = 0.0
                force_back = 0.0
                
                # B_total nimmt das Phonon-Feld auf:
                b_total_tesla = math.sqrt(b_wave**2 + b_phonon**2)
                b_tesla_list.append(b_total_tesla)
                b_phi_list.append(0.0)
                p_mag_vakuum = eta_em * ((b_total_tesla ** 2) / (2.0 * MU_0)) * (math.cos(theta_rad) ** 2)
                p_treibend_gesamt = p_mag_vakuum
                force_drive = p_treibend_gesamt * A_platte
                force_netto = force_drive
                acceleration = force_netto / max(1.0, schild_masse)
            else:
                last_jf = getattr(schild, '_last_jf', 0.0)
                b_plasma = (MU_0 * abs(last_jf)) / max(1e-3, math.pi * diam_val)
                b_trans = b_wave + b_plasma

                # Azimutales Biermann-Nernst-Feld B_phi
                n_e_curr = sheath.get("n_e_m3", N_E_BODEN)
                t_e_curr = sheath.get("T_e_eV", 1.5)
                b_phi = berechne_biermann_nernst_bphi(n_e_curr, t_e_curr, diam_val, L_aktuell)

                # B_total aus Transversal-, Biermann- und Phonon-Feld:
                b_total_tesla = math.sqrt(b_trans**2 + b_phi**2 + b_phonon**2)
                b_tesla_list.append(b_total_tesla)
                b_phi_list.append(b_phi)

                # Hall-gesicherte E x B-Plasmarotation im Vorraum (aktiv auch bei starrer Platte)
                e_perp_vortex = (abs(sheath.get("phi_sheath_V", 0.0)) / max(1e-4, L_aktuell)) * abs(math.sin(theta_rad))
                b_ax_vortex = b_total_tesla * abs(math.cos(theta_rad)) + b_phonon
                chi_hall = (E_CHARGE * b_ax_vortex) / (M_ELEC * max(1e7, gas_pressure_pa * 2.5e7))
                v_exb = ((chi_hall ** 2) / (1.0 + chi_hall ** 2)) * (e_perp_vortex / max(1e-6, b_ax_vortex))
                sheath["omega_exb"] = v_exb / max(1e-3, diam_val / 2.0)

                # Treibende Kraft: Plasma-Impuls + Gasdruck + Staudruck + Maxwell-Druck
                ion_flux = sheath.get("ion_flux", 0.0)
                v_Bohm = sheath.get("v_Bohm_m_s", 0.0)
                p_plasma_phys = ion_flux * m_ion_val * v_Bohm
                
                v_current_ms = v_s_rel * C_LIGHT
                rho_gas = gas_zustand["rho_gas"]
                p_staudruck = rho_gas * (v_current_ms ** 2)

                # Gas mit Kopplungswirkungsgrad:
                p_mag = eta_em * ((b_total_tesla ** 2) / (2.0 * MU_0)) * (math.cos(theta_rad) ** 2)
                
                p_treibend_gesamt = p_plasma_phys + gas_zustand["p_lokal"] + p_staudruck + p_mag
                force_drive = p_treibend_gesamt * A_platte

                c_w_widerstand = 1.15  
                force_drag = 0.5 * c_w_widerstand * A_platte * rho_gas * (v_current_ms ** 2)

                # Rückseiten-Druck / Knudsen-Sog
                delta_T_thermal = max(0.0, current_temp_k - ambient_k)
                d_mol = 3.6e-10
                lambda_mfp = (KB_BOLTZMANN * current_temp_k) / (math.sqrt(2.0 * math.pi) * (d_mol**2) * max(1e-6, gas_pressure_pa))
                # 1. Aerodynamische Skala (Makro-Umströmung um den Schildrand)
                d_atom = get_atomic_layer_thickness(material_typ)

                # 1. Aerodynamische Skala (Makro-Umströmung um den Schildrand)
                l_char_aero = max(d_atom, diam_val)
                kn_aero = lambda_mfp / l_char_aero

                # 2. Material- und Abtragsskala (Mikro-Dicke an der Front)
                kn_dicke = lambda_mfp / max(d_atom, d1_eff)

                # --- RÜCKSEITIGE FORMEN DER PLASMABILDUNG ---

                # 1. Mechanismus A: Feld-Transmission inkl. Schelkunoff-Mehrfachreflexion & Tinkham-G0-Film
                sigma_back_akt = max(1e3, get_dynamic_conductivity(material_typ, current_temp_celsius, b_total_tesla))
                sigma_tink_back = max(1e3, get_normal_state_conductivity(material_typ, current_temp_celsius, b_total_tesla))
                _, m_mult_back = berechne_schelkunoff_mehrfachreflexion_db(d1_eff, delta_skin, sigma_back_akt)
                tink_back = berechne_fuchs_sondheimer_tinkham_schirmung(d_film_m, sigma_tink_back)
                transmissions_faktor = min(
                    1.0,
                    (math.exp(-d1_eff / max(d_atom, delta_skin)) / max(1e-3, m_mult_back))
                    * math.sqrt(tink_back["T_tinkham"])
                )
                E_back = E0_eff_gas * transmissions_faktor

                # Townsend-Zündprüfung auf der Rückseite mit dem transmittierten Feld
                ne_back = compute_n_e_plasma(E_back, tau, gas_pressure_pa, aktives_gas)
                if ne_back > N_E_BODEN * 2.0:
                    sheath_back = berechne_plasmapotenzial_und_ionenenergie(E_back, tau, m_ion_val, gas_pressure_pa, aktives_gas, ambient_temp_k=ambient_temp + 273.15)
                    p_plasma_durchtritt = sheath_back["ion_flux"] * m_ion_val * sheath_back["v_Bohm_m_s"]
                else:
                    p_plasma_durchtritt = 0.0

                # 2. Mechanismus B: Aerodynamische Kanten-Umströmung um den Scheibenrand (Radius R)
                # Im ballistischen Vakuum (kn_aero >> 1) gibt es Schattierung; bei Stößen Umströmung
                kanten_umstroemung = 0.5 / (1.0 + max(0.1, kn_aero * 5.0))
                p_plasma_kante = p_plasma_phys * kanten_umstroemung

                # Gesamter Plasmaüberdruck auf der Rückseite
                p_plasma_back = p_plasma_durchtritt + p_plasma_kante

                # 3. Aerodynamischer Basisdruck / Sog im Totwassergebiet
                vakuum_sog_faktor = 1.0 / (1.0 + (0.1 / max(1e-6, kn_aero)))
                if gas_pressure_pa < 10.0 or kn_aero > 1.0:
                    p_basis = gas_zustand["p_lokal"] * (1.0 - vakuum_sog_faktor)
                else:
                    p_basis = gas_zustand["p_lokal"] * (1.0 + (delta_T_thermal / 300.0) * 0.1)

                p_rückseite = p_basis + p_plasma_back
                force_back = p_rückseite * A_platte
                force_netto = force_drive - force_drag - force_back
                acceleration = force_netto / max(1.0, schild_masse)

            # =========================================================
            # SPONTANES DREHMOMENT & ROTATIONS-DYNAMIK
            # =========================================================
            radius_scheibe = diam_val / 2.0

            # 1. Homopolare Lorentzkraft: Radialer Strom kreuzt axiales Gesamtfeld
            j_radial = abs(getattr(schild, '_last_jf', 0.0)) * abs(math.sin(theta_rad))
            # m_z_projektion dämpft die axiale Kopplung, falls M in-plane wegklappt:
            b_axial = ((b_total_tesla * abs(math.cos(theta_rad))) + b_phonon) * m_z_projektion
            volumen_scheibe = A_platte * max(1e-4, schild.d1_eff)
            tau_lorentz = (2.0 / 3.0) * radius_scheibe * volumen_scheibe * (j_radial * b_axial) * eta_em

            # 2. Biermann-Scherung aus Schrägwinkel (Theta != 0)
            t_e_k = sheath.get("T_e_eV", 1.5) * (E_CHARGE / KB_BOLTZMANN)
            grad_asym = (KB_BOLTZMANN * t_e_k) / (E_CHARGE * max(1e-3, radius_scheibe))
            tau_biermann = 0.5 * schild_masse * (radius_scheibe**2) * (grad_asym / 1e4) * math.sin(theta_rad)

            # 3. Vorzeichenrichtiger chiraler Phononen-Drehimpuls (tau_phonon -> Beth-Vortex)
            ell_rot = float(regler.get("oam_ell", 1))
            sigma_sam_rot = float(np.clip(float(regler.get("sam_sigma", 1.0)), -1.0, 1.0))
            theta_pol_rot = float(regler.get("theta_pol_deg", 45.0))
            s2th_pol_rot = math.sin(2.0 * math.radians(theta_pol_rot))

            if "overlap_ph" in locals():
                overlap_faktor = overlap_ph
            else:
                cone_rot = (
                    ermittle_effektiven_kegelwinkel_deg(regler)
                    if "ermittle_effektiven_kegelwinkel_deg" in globals()
                    else (abs(float(theta_deg)) if abs(float(theta_deg)) > 1e-6 else (0.0 if abs(ell_rot) < 1e-6 else 45.0))
                )
                k_trans_rot = k_wave_val * abs(math.sin(math.radians(cone_rot)))
                r_vortex_peak = 0.0 if abs(ell_rot) < 1e-6 else ((abs(ell_rot) + 0.8) / max(1e-4, k_trans_rot))
                overlap_faktor = (
                    math.exp(-((r_vortex_peak - radius_scheibe) ** 2) / (2.0 * (0.25 * radius_scheibe) ** 2))
                    if r_vortex_peak > radius_scheibe
                    else 1.0
                )

            beth_signed = 0.5 * (ell_rot + sigma_sam_rot) * overlap_faktor
            chiral_beth_signed = s2th_pol_rot * beth_signed

            gamma_m = props_mat.get("gamma_mech", 0.03)
            v_sound_sub = float(props_mat.get("v_sound", 4720.0))
            z_akust_sub = max(1e5, schild.density * v_sound_sub)
            v_akust_ms = p_treibend_gesamt / z_akust_sub
            e_kin_vibration = 0.5 * schild.density * (v_akust_ms ** 2) * volumen_scheibe
            tau_phonon = (gamma_m * e_kin_vibration * chiral_beth_signed) + (cached_J_L * A_platte)

            tau_netto = tau_lorentz + tau_biermann + tau_phonon
            if abs(tau_netto) > abs(max_tau_val):
                max_tau_val = tau_netto

            # 4. Vorzeichenfähige Rotations-Dynamik (omega_rot in rad/s, + und - stabil)
            I_disk = max(1e-6, 0.5 * schild_masse * (radius_scheibe ** 2))
            rho_gas_d = gas_zustand.get("rho_gas", 1e-4)
            c_aero_quad = 0.005 * rho_gas_d * (radius_scheibe ** 5)

            if material_typ == "Supraleiter" and schild.temp_center < T_CRIT_KELVIN:
                c_eddy_lin = 0.0
            else:
                sigma_disk = max(1e3, get_dynamic_conductivity(material_typ, current_t_c, b_total_tesla))
                k_geom = 0.25
                c_eddy_lin = (
                    k_geom * (math.pi / 8.0) * sigma_disk
                    * max(1e-4, schild.d1_eff) * (radius_scheibe ** 4) * (b_axial ** 2)
                )

            # Semi-implizite Integration: verhindert Euler-Überschwingen bei 50T-Wirbelstrombremse
            c_drag_eff = c_eddy_lin + 1e-6 + (c_aero_quad * abs(omega_rot))
            omega_rot = (I_disk * omega_rot + tau_netto * dt) / (I_disk + c_drag_eff * dt)
            if abs(omega_rot) > abs(max_omega_rot):
                max_omega_rot = omega_rot

            rpm_aktuell = omega_rot * (60.0 / (2.0 * math.pi))
            drehzahl_rpm_list.append(rpm_aktuell)
            drehmoment_list.append(tau_netto)

        # --- MODUS: FEST EINGESPANNTE SCHEIBE ---
        platte_fest = bool(regler.get("platte_fest", True))
        if platte_fest:
            v_s_rel = 0.0
            acceleration = 0.0
            s_path = 0.0
            omega_rot = 0.0
            max_omega_rot = 0.0
            if drehzahl_rpm_list:
                drehzahl_rpm_list[-1] = 0.0

        sheath["omega_rot"] = omega_rot
        sheath["omega_vortex"] = max(abs(omega_rot), abs(sheath.get("omega_exb", 0.0)))
        sheath["b_total_tesla"] = b_total_tesla
        sheath["b_london"] = 1.137e-11 * omega_rot

        ell_val = int(regler.get("oam_ell", 1))

        # Stufe 1: Passive Vorab-Übergabe des aktuellen Zeitschritts an Planck.py (5H / Talbot-Wächter)
        _p5h_vorab = step_collector.vorab_uebergabe_5h(
            t_akt=t, tau_akt=tau, e0_eff_gas=E0_eff_gas,
            b_total_tesla=b_total_tesla, b_phonon=b_phonon,
        )

        vx, vy, j_f, j_b, ind_val, d1_eff, mean_t, z_metrik_val, zylinder_metrik, current_theta_dyn, aktuelles_T, def_val = schild.update_schild(
        E0_eff_gas, theta_deg, omega, tau, delta_skin, dt, sheath_data=sheath,
        v_s_rel=v_s_rel, gas_pressure_pa=gas_pressure_pa, ell=ell_val,
        cone_deg=ermittle_effektiven_kegelwinkel_deg(regler),
        )

        # Synchronen Zone-1-Clusterdruck auf Gesamtdruck & relativistische 5A-Freiflugkinematik addieren
        p_cluster_akt = float(sheath.get("p_cluster_pa", 0.0)) if t >= T_FRONT else 0.0
        p_treibend_gesamt += p_cluster_akt

        if not platte_fest:
            if t >= T_FRONT and p_cluster_akt > 0.0:
                a_pl_akt = math.pi * ((diam_val / 2.0) ** 2)
                acceleration += (p_cluster_akt * a_pl_akt) / max(1.0, schild.berechne_aktuelle_masse(a_pl_akt))
            gamma_z_akt = 1.0 / math.sqrt(max(1e-6, 1.0 - (min(0.99, max(0.0, v_s_rel)) ** 2)))
            acceleration = acceleration / (gamma_z_akt ** 3)
            v_s_rel = min(0.95, max(0.0, v_s_rel + (acceleration / C_LIGHT) * dt))
            s_path += v_s_rel * C_LIGHT * dt

        max_accel_val = max(max_accel_val, acceleration)
        max_v_s_rel = max(max_v_s_rel, v_s_rel)
        accel_list.append(acceleration)
        v_s_history.append(v_s_rel * C_LIGHT)

        # --- MECHANISCHE SPANNUNG: FEST EINGESPANNTER RAND ---
        radius_scheibe = diam_val / 2.0
        sigma_b = 0.75 * p_treibend_gesamt * ((radius_scheibe / max(1e-4, d1_eff)) ** 2)
        mantelflaeche = 2.0 * math.pi * radius_scheibe * max(1e-4, d1_eff)
        tau_torsion = abs(tau_netto) / max(1e-6, mantelflaeche * radius_scheibe)
        sigma_vergleich = math.sqrt(sigma_b**2 + 3.0 * (tau_torsion**2))

        current_temp_c = mean_t - 273.15
        re_warm = berechne_warmstreckgrenze_material(material_typ, current_temp_c)

        auslastung = sigma_vergleich / re_warm
        sigma_bieg_list.append(sigma_vergleich)
        auslastung_list.append(auslastung)
        re_warm_list.append(re_warm)

        vf = 0.35 * math.sqrt(vx**2 + vy**2)
        sigma_dyn_curr = get_dynamic_conductivity(material_typ, current_temp_c, b_total_tesla)
        sigma_tink_curr = max(1e3, get_normal_state_conductivity(material_typ, current_temp_c, b_total_tesla))
        skin_faktor = min(10.0, d1_eff / max(1e-6, delta_skin))
        p_joule = ((j_f**2) / max(1e3, sigma_dyn_curr)) * skin_faktor
        b_mult_db, _ = berechne_schelkunoff_mehrfachreflexion_db(d1_eff, delta_skin, sigma_dyn_curr)
        tinkham_akt = berechne_fuchs_sondheimer_tinkham_schirmung(d_film_m, sigma_tink_curr)
        absorption_db = (
            8.686 * (d1_eff / max(1e-6, delta_skin))
            + b_mult_db
            + tinkham_akt["se_tinkham_db"]
            + (opt_depth_spalt * 8.686)
        )
        aktuelles_dB = max(0.0, absorption_db)
    
        # =================================================================
        # CPASS: CHIRAL-PHONON-ACTIVATED SPIN-SEEBECK (BILAYER + SML + SMR)
        # =================================================================
        theta_sh = props_mat.get("theta_sh", 0.02)
        sigma_normal = max(1e3, get_normal_state_conductivity(material_typ, mean_t - 273.15, b_total_tesla))
        sigma_ref_20c = max(1e3, get_normal_state_conductivity(material_typ, 20.0, 0.0))
        ist_ir_staub = (aktives_gas == "Iridium-Staub")
        cov_ir_akt = getattr(schild, "cluster_coverage", 0.0) if (t >= T_FRONT and ist_ir_staub) else 0.0

        eta_spin_d1, lambda_sd_akt = berechne_spin_diffusions_skalierung(
            props_mat, d1_eff,
            sigma_aktuell=sigma_normal, sigma_ref=sigma_ref_20c,
            d_film=d_film_m, cluster_coverage=cov_ir_akt,
            d_cluster=d_cluster_ir, lambda_sd_ir=lambda_sd_ir_val
        )
        zeta_sml_akt = berechne_iridium_spin_memory_loss(cov_ir_akt)
        eta_iso_wkb_akt, _ = berechne_wkb_ci_isolation(d_ci_m, d_film_m=d_film_m, d1_sub=d1_eff)

        if t < T_FRONT:
            J_L = 0.0
            T_L_negf, T_R_negf = schild.temp_back, schild.temp_front
        else:
            omega_vortex_akt = max(abs(omega_rot), abs(sheath.get("omega_exb", 0.0)))
            alpha_dyn = berechne_effektives_alpha_aus_reglern(
                {**regler, "omega_rot": omega_vortex_akt}, props_mat
            )
            k_sub_akt = berechne_festkoerper_waermeleitfaehigkeit(
                material_typ, mean_t, sigma_normal * mean_t * 2.44e-8, d1_eff=d1_eff
            )

            T_L_negf, T_R_negf, ell_k_akt = berechne_kapitza_grenzflaechen_temperaturen(
                schild.temp_front, schild.temp_back, d1_eff, lambda_sd_akt,
                props_mat, ist_iridium_staub=ist_ir_staub, cluster_coverage=cov_ir_akt,
                d_ci=d_ci_m, k_sub_solid=k_sub_akt
            )

            dT_junction = T_R_negf - T_L_negf
            dT_last = last_negf_state[0] - last_negf_state[1]
            akt_ed_mev = getattr(schild, "ed_shift_mev", 0.0)
            temp_junc_c = 0.5 * (T_L_negf + T_R_negf) - 273.15
            akt_zeeman_mev = _SPINMODUL.berechne_native_negf_parameter(
                props_mat, b_total_tesla, temp_junc_c, aspect_ratio_negf, d_film_m=d_film_m, d_ci_m=d_ci_m, cluster_coverage=cov_ir_akt, diam_m=diam_val
            )["zeeman_split_mev"]
            negf_schwelle = max(1e-5, 0.01 * abs(dT_junction))
            alpha_schwelle = max(1e-4, 0.02 * alpha_dyn)
            zeeman_schwelle = max(0.05, 0.05 * negf_solver.cutoff_mev)

            if abs(dT_junction) <= 1e-9 or alpha_dyn <= 1e-12:
                cached_J_L = 0.0
                cached_spin_phase = 0.0
                last_negf_state = (T_R_negf, T_L_negf, akt_ed_mev, alpha_dyn, akt_zeeman_mev)
            elif (
                abs(dT_junction - dT_last) > negf_schwelle
                or abs(T_L_negf - last_negf_state[1]) > 0.5
                or abs(akt_ed_mev - last_negf_state[2]) > 0.15
                or abs(alpha_dyn - last_negf_state[3]) > alpha_schwelle
                or abs(akt_zeeman_mev - last_negf_state[4]) > zeeman_schwelle
            ):
                negf_solver.aktualisiere_betriebspunkt(
                    b_field_tesla=b_total_tesla,
                    temp_celsius=temp_junc_c,
                    alpha_neu=alpha_dyn,
                    cluster_coverage=cov_ir_akt,
                )
                seebeck_akt = get_seebeck_koeffizient(material_typ, temp_junc_c)
                mu_L_dyn = float(np.clip(15.0 - seebeck_akt * dT_junction * 1000.0, 1.0, 60.0))

                # Innerhalb des NEGF-Updates (Zeilen 1179-1195):
                negf_out = negf_solver.loese_selbstkonsistentes_system(
                    T_L=T_L_negf,
                    T_R=T_R_negf,
                    mu_L=mu_L_dyn,
                    ed_shift=akt_ed_mev,
                    max_iter=40,
                    tol=1e-6,
                )
                max_scba_clip_res = max(max_scba_clip_res, float(negf_out.get("scba_clip_res", 0.0)))
                max_conservation_res = max(max_conservation_res, float(negf_out.get("conservation_res", 0.0)))
                max_grid_cons_res = max(max_grid_cons_res, float(negf_out.get("grid_conservation_res", 0.0)))
                max_fixed_point_diff = max(max_fixed_point_diff, float(negf_out.get("fixed_point_diff", 0.0)))

                ell_cpass = float(regler.get("oam_ell", 1))
                sam_cpass = float(np.clip(float(regler.get("sam_sigma", 1.0)), -1.0, 1.0))
                theta_pol_rad = math.radians(float(regler.get("theta_pol_deg", 45.0)))
                s2th = math.sin(2.0 * theta_pol_rad)
                chiral_sign = math.copysign(1.0, s2th) if abs(s2th) > 1e-9 else 0.0
                helicity_sign = math.copysign(1.0, ell_cpass + sam_cpass) if abs(ell_cpass + sam_cpass) > 1e-9 else 0.0

                i_s_joule = (-negf_out["I_s_mev"]) * 1e-3 * E_CHARGE * chiral_sign * helicity_sign
                geom_hex = (3.0 * math.sqrt(3.0) / 4.0) if is_cobalt else 1.0
                cached_J_L = i_s_joule / (geom_hex * (negf_solver.d_atomic ** 2))
                cached_spin_phase = (
                    negf_out.get("spin_scatter_phase_rad", 0.0) * chiral_sign * helicity_sign
                )
                last_negf_state = (T_R_negf, T_L_negf, akt_ed_mev, alpha_dyn, negf_solver.zeeman_mev)

            J_L = cached_J_L

        t_back_kelvin = getattr(schild, "temp_back", mean_t)
        if material_typ == "Supraleiter":
            psi_sq = berechne_suprastrom_dichte_ratio(t_back_kelvin - 273.15, b_field=b_total_tesla)
        else:
            psi_sq = 0.0

        sigma_quasiparticles = max(1e3, sigma_normal)

        if ist_ir_staub:
            theta_sh_eff = (1.0 - cov_ir_akt) * theta_sh + cov_ir_akt * MATERIAL_PROPERTIES["Iridium"]["theta_sh"]
        else:
            theta_sh_eff = theta_sh

        j_spin_eq = (J_L / HBAR) * E_CHARGE
        E_cpass_raw = (theta_sh_eff / sigma_quasiparticles) * j_spin_eq
        london_screening = max(0.01, 1.0 - psi_sq)
        E_cpass = E_cpass_raw * eta_spin_d1 * zeta_sml_akt * eta_iso_wkb_akt * london_screening

        c_eff_rand = berechne_effektive_lichtgeschwindigkeit(material_typ, mean_t - 273.15, b_total_tesla)
        beta_phi_rand = min(0.95, abs(omega_rot * (diam_val / 2.0)) / max(1e6, c_eff_rand))
        umfang_metrisch = (math.pi * diam_val) / math.sqrt(1.0 - (beta_phi_rand ** 2))
        U_cpass = E_cpass * umfang_metrisch

        if t >= T_FRONT:
            j_L_list.append(J_L)
            e_cpass_list.append(E_cpass)
        u_cpass_list.append(U_cpass)
        zeta_sml_list.append(zeta_sml_akt)
        wkb_iso_list.append(eta_iso_wkb_akt)

        # Säkulare Metrik-Einhüllende & parameterfreies SMR-Heydemann-Quadraturpaar
        if t < T_FRONT:
            dT_junc_akt, ed_akt, cov_akt, spin_ph_akt = 0.0, 0.0, 0.0, 0.0
            t_ref_smr = mean_t
        else:
            dT_junc_akt = dT_junction
            ed_akt = akt_ed_mev
            cov_akt = cov_ir_akt
            spin_ph_akt = cached_spin_phase
            t_ref_smr = 0.5 * (T_L_negf + T_R_negf)

        dt_junc_list.append(dT_junc_akt)
        ed_shift_list.append(ed_akt)
        cov_ir_list.append(cov_akt)

        skin_enh = 1.0 + 0.05 * min(10.0, d1_eff / max(1e-9, delta_skin))
        z_env_rms = (d1_eff * envelope * skin_enh) / math.sqrt(2.0)
        k_rad_env = (omega / max(1e6, zylinder_metrik["c_eff"])) * abs(zylinder_metrik["sin_theta_eff"])
        r_rms_disk = max(schild.d_atomic, (diam_val / 2.0) / math.sqrt(2.0))

        sqrt_g_rr_env = math.sqrt(1.0 + (k_rad_env * z_env_rms) ** 2)
        sqrt_g_phi_env = math.sqrt(
            (1.0 / (1.0 - (beta_phi_rand ** 2))) + ((float(ell_val) * z_env_rms) / r_rms_disk) ** 2
        )

        x_disp_um = ((d1_val - d1_eff) + (s_path * 1e-4)) * 1e6
        omega_liss_ref = 2.0 * math.pi * 0.30
        phi_enc = (omega_liss_ref * tau) + (2.0 * math.pi * (x_disp_um / 20.0))
        phi_mod = phi_enc % (2.0 * math.pi)

        cpass_mod = berechne_smr_cpass_mod(
            theta_sh_eff, eta_spin_d1, zeta_sml_akt, U_cpass, t_ref_smr
        )
        amp_cos = 0.5 * sqrt_g_phi_env + cpass_mod
        amp_sin = 0.5 * sqrt_g_rr_env

        liss_I_list.append(amp_cos * math.cos(phi_enc - 0.5 * spin_ph_akt))
        liss_Q_list.append(amp_sin * math.sin(phi_enc + 0.5 * spin_ph_akt))
        liss_ref_list.append(0.6 if (0.5 * math.pi <= phi_mod < 1.1 * math.pi) else -0.6)

        # Konsistent rotverschobene Phasenretardierung k'(beta) * d1_eff
        k_wave_prop = (2.0 * math.pi / max(1e-6, lambda_val)) * rel_doppler_faktor
        phasen_versatz = k_wave_prop * d1_eff

        dB_dt = omega * b_total_tesla * math.cos(omega * tau - phasen_versatz)
        E_tangential_ind = abs(0.5 * (diam_val / 2.0) * dB_dt)

        t_kern_kelvin = getattr(schild, "temp_back", mean_t)
        if material_typ == "Supraleiter" and (t_kern_kelvin < T_CRIT_KELVIN):
            ns_local = berechne_suprastrom_dichte_ratio(t_kern_kelvin - 273.15, b_field=b_total_tesla)
            verdr_faktor = max(
                0.1,
                1.0 - (2.0 * LONDON_DEPTH_0 / max(1e-9, d1_eff)) * math.tanh(d1_eff / (2.0 * LONDON_DEPTH_0))
            )
            u_tangential_dynamisch = (
                E_tangential_ind * umfang_metrisch * (1.0 + ns_local * verdr_faktor * eta_airy)
            ) + U_cpass
        else:
            u_tangential_dynamisch = (E_tangential_ind * umfang_metrisch) + U_cpass

        u_tangential_list.append(u_tangential_dynamisch)

        # =================================================================
        # PHYSIKALISCH ABSOLUTE OES-PHOTONENEMISSIONSRATE & ZWEI-LINIEN-PAAR
        # =================================================================
        ist_iridium_oes = ("Iridium" in aktives_gas) or (material_typ == "Iridium")
        N_photons_459_eff = 0.0
        k_atom_322_akt = 1.0
        k_atom_459_akt = 1.0

        if t < T_FRONT or envelope <= 0.0 or E0_eff_gas <= 0.0:
            N_photons_eff = 0.0
            plte_aktiv = False
        else:
            t_e_ev = max(0.05, sheath.get("T_e_eV", 1.5))
            ne_curr = max(N_E_BODEN, sheath.get("n_e_m3", N_E_BODEN))
            ambient_k = ambient_temp + 273.15

            # 1. Alle atomaren & spektralen Parameter in EINEM gemeinsamen Block (inkl. Punkt E: Iridium):
            if ist_iridium_oes:
                # Ir I UV-Resonanzlinie bei 322.08 nm (5d8 6s 4F_9/2 <- angeregtes 4.20 eV Niveau)
                l1_spec = IRIDIUM_OES_LINIENPAAR["L1"]
                lambda_m = l1_spec["lambda_nm"] * 1e-9
                delta_e_ev = l1_spec["delta_e_ev"]
                A_ul = l1_spec["A_ul"]
                f_lu = l1_spec["f_lu"]
                g0, gu, gl = l1_spec["g0"], l1_spec["gu"], l1_spec["gl"]
                m_atom_kg = 0.1922 / N_AVOGADRO

                sputter_flux = sheath.get("ion_flux", 0.0) * sheath.get(
                    "eff_sputter_yield", sheath.get("sputter_yield", 0.0)
                )
                ir_oberflaechen_anteil = 1.0 if material_typ == "Iridium" else getattr(schild, "cluster_coverage", 0.0)
                n_sputter_ir = (sputter_flux * ir_oberflaechen_anteil) / max(100.0, sheath.get("v_Bohm_m_s", 1.0))
                n_aerosol_ir = (0.05 * gas_pressure_pa / (KB_BOLTZMANN * ambient_k)) if ("Iridium" in aktives_gas) else 0.0

                n_emit = max(1e12, n_sputter_ir + n_aerosol_ir)
                n_lower = n_emit * l1_spec["low_frac"]  # Stark besetztes 5d-Grund-/Metastabilniveau

            elif is_cobalt:
                # Co I bei 345.35 nm (Sputter-Dampf)
                lambda_m = 345.35e-9
                delta_e_ev = 3.59
                A_ul = 1.25e7
                f_lu = 0.15
                g0, gu, gl = 10.0, 8.0, 10.0
                m_atom_kg = 0.058933 / N_AVOGADRO
                sputter_flux = sheath.get("ion_flux", 0.0) * sheath.get(
                    "eff_sputter_yield", sheath.get("sputter_yield", 0.0)
                )
                n_emit = max(1e12, sputter_flux / max(100.0, sheath.get("v_Bohm_m_s", 1.0)))
                n_lower = n_emit * 0.85  # Hohe Grundzustandsdichte im Metalldampf

            elif "Argon" in aktives_gas:
                # Ar I bei 750.39 nm (Paschen 2p1 -> 1s2)
                lambda_m = 750.39e-9
                delta_e_ev = 13.48
                A_ul = 4.45e7
                f_lu = 0.04
                g0, gu, gl = 1.0, 1.0, 3.0  # gl=3 für metastabiles 1s-Niveau
                m_atom_kg = 39.95 * 1.660539e-27
                n_emit = max(1e15, gas_pressure_pa / (KB_BOLTZMANN * ambient_k))
                n_lower = max(1e13, n_emit * 0.005)  # Angestaute 1s-Population

            elif "Helium" in aktives_gas:
                # He I bei 587.56 nm (Triplett 3d -> 2p)
                lambda_m = 587.56e-9
                delta_e_ev = 23.07
                A_ul = 7.07e7
                f_lu = 0.07
                g0, gu, gl = 1.0, 15.0, 9.0  # gl=9 für 2^3P-Niveau
                m_atom_kg = 4.00 * 1.660539e-27
                n_emit = max(1e15, gas_pressure_pa / (KB_BOLTZMANN * ambient_k))
                n_lower = max(1e11, n_emit * 0.0001)

            else:
                # Standard-Fallback (z. B. Stickstoff N2)
                lambda_m = 500.0e-9
                delta_e_ev = 10.0
                A_ul = 2.0e7
                f_lu = 0.10
                g0, gu, gl = 1.0, 1.0, 1.0
                m_atom_kg = 28.0e-3 / N_AVOGADRO
                n_emit = max(1e14, gas_pressure_pa / (KB_BOLTZMANN * ambient_k))
                n_lower = max(1e12, n_emit * 0.001)

            # 2. McWhirter-Kriterium prüfen (pLTE vs. Corona)
            ne_crit = 1.72e20 * math.sqrt(t_e_ev) * (delta_e_ev ** 3)
            plte_aktiv = (ne_curr >= ne_crit)
            exp_term = math.exp(-min(50.0, delta_e_ev / t_e_ev))
            gaunt_P = 0.15

            if plte_aktiv:
                n_u = n_emit * (gu / g0) * exp_term
                N_photons_vol = n_u * A_ul
                k_base_1 = (gu / g0) * A_ul
            else:
                sigma_v = 3.2e-13 * f_lu * (math.sqrt(t_e_ev) / delta_e_ev) * exp_term * gaunt_P
                N_photons_vol = ne_curr * n_emit * sigma_v
                k_base_1 = f_lu / delta_e_ev

            # 3. Selbstabsorption & Fluchtfaktor theta_ul (Mewe / Holstein)
            t_gas_k = max(ambient_k, float(np.mean(schild.T_radial)))
            k_ul_nenner = 8.0 * (math.pi ** 1.5)
            thermo_term = math.sqrt(m_atom_kg / max(1e-30, 2.0 * KB_BOLTZMANN * t_gas_k))
            k_ul = (lambda_m ** 3 / k_ul_nenner) * (gu / gl) * n_lower * A_ul * thermo_term

            r_char = max(1e-4, min(diam_val / 2.0, L_aktuell))
            tau_optisch = max(0.0, k_ul * r_char)
            theta_ul = (2.0 - math.exp(-min(50.0, tau_optisch / 1000.0))) / (1.0 + tau_optisch)

            # Reale, aus dem Plasma austretende Photonenrate [Photonen / (m^3 * s)]
            N_photons_eff = N_photons_vol * theta_ul
            k_atom_322_akt = k_base_1 * theta_ul

            # 4. Parallele zweite Iridium-Linie (Ir I 459.25 nm, E_u2 = 2.70 eV) fuer Live-Boltzmann-OES
            if ist_iridium_oes:
                l2_spec = IRIDIUM_OES_LINIENPAAR["L2"]
                lam2_m = l2_spec["lambda_nm"] * 1e-9
                de2_ev = l2_spec["delta_e_ev"]
                exp_term_2 = math.exp(-min(50.0, de2_ev / t_e_ev))
                if plte_aktiv:
                    N_phot_vol_2 = n_emit * (l2_spec["gu"] / l2_spec["g0"]) * exp_term_2 * l2_spec["A_ul"]
                    k_base_2 = (l2_spec["gu"] / l2_spec["g0"]) * l2_spec["A_ul"]
                else:
                    sigma_v2 = 3.2e-13 * l2_spec["f_lu"] * (math.sqrt(t_e_ev) / de2_ev) * exp_term_2 * gaunt_P
                    N_phot_vol_2 = ne_curr * n_emit * sigma_v2
                    k_base_2 = l2_spec["f_lu"] / de2_ev
                n_lower_2 = n_emit * l2_spec["low_frac"]
                k_ul_2 = (
                    ((lam2_m ** 3) / k_ul_nenner)
                    * (l2_spec["gu"] / l2_spec["gl"])
                    * n_lower_2
                    * l2_spec["A_ul"]
                    * thermo_term
                )
                tau_opt_2 = max(0.0, k_ul_2 * r_char)
                theta_ul_2 = (2.0 - math.exp(-min(50.0, tau_opt_2 / 1000.0))) / (1.0 + tau_opt_2)
                N_photons_459_eff = N_phot_vol_2 * theta_ul_2
                k_atom_459_akt = k_base_2 * theta_ul_2

        oes_list.append(N_photons_eff)
        oes_459_list.append(N_photons_459_eff)
        oes_k322_list.append(k_atom_322_akt)
        oes_k459_list.append(k_atom_459_akt)

        te_ev_list.append(float(sheath.get("T_e_eV", t_cold_ev_amb)))
        ne_m3_list.append(float(max(N_E_BODEN, sheath.get("n_e_m3", N_E_BODEN))))
        phi_sheath_list.append(float(sheath.get("phi_sheath_V", 0.0)))
        d_sheath_list.append(float(sheath.get("d_sheath_m", 0.0)))
        ion_flux_list.append(float(sheath.get("ion_flux", 0.0)))
        p_cluster_list.append(float(sheath.get("p_cluster_pa", 0.0)))
        env_list.append(float(envelope))
        e0_gas_list.append(float(E0_eff_gas))
        p_treib_list.append(float(p_treibend_gesamt))
        temp_front_list.append(float(schild.temp_front))
        temp_back_list.append(float(schild.temp_back))
        spin_phase_list.append(float(spin_ph_akt))
        s_path_list.append(float(s_path))
        doppler_ax_list.append(float(rel_doppler_faktor))

        step_collector.registriere_zeitschritt_zeilen(
            frame_idx=len(t_list),
            t_akt=t,
            tau_akt=tau,
            mean_t_k=mean_t,
            t_back_k=schild.temp_back,
            ed_mev=ed_akt,
            zeeman_mev=(0.0 if t < T_FRONT else akt_zeeman_mev),
            e_cpass_raw=E_cpass,
            liss_i=liss_I_list[-1],
            liss_q=liss_Q_list[-1],
            oes_322=N_photons_eff,
            oes_459=N_photons_459_eff,
        )

        t_list.append(t)
        vx_list.append(vx); vy_list.append(vy); vf_list.append(vf)
        d1_list.append(d1_eff); joule_list.append(p_joule)
        jf_list.append(j_f); jb_list.append(j_b); ind_list.append(ind_val)
        temp_list.append(mean_t); db_list.append(aktuelles_dB)
        trans_list.append(aktuelles_T); def_list.append(def_val)
        t += dt

    vx_arr = np.array(vx_list)
    vy_arr = np.array(vy_list)
    vf_arr = np.array(vf_list)
    joule_arr = np.array(joule_list)
    jf_arr = np.array(jf_list)
    jb_arr = np.array(jb_list)

    R_in = 0.0
    if highz_active:
        current_temp_c = schild.temp_center - 273.15
        R_in = 1.0e6 * (1.0 + 0.01 * max(0.0, current_temp_c))        
        C_para = 50.0e-9    
        tau_rc = R_in * C_para
        alpha_rc = dt / (tau_rc + dt)
        def apply_rc_filter(arr):
            filtered = np.zeros_like(arr)
            val = arr[0]
            for idx, item in enumerate(arr):
                val = val + alpha_rc * (item - val)
                filtered[idx] = val
            return filtered
        
        vx_arr = apply_rc_filter(vx_arr)
        vy_arr = apply_rc_filter(vy_arr)
        vf_arr = apply_rc_filter(vf_arr)
        joule_arr = apply_rc_filter(joule_arr)
        jf_arr = apply_rc_filter(jf_arr)
        jb_arr = apply_rc_filter(jb_arr)

    def envelope_smooth(arr):
        if len(arr) < 10: return arr
        return np.convolve(arr, np.ones(9)/9.0, mode='same')

    # Scharfe Pulsfenster-Maske (verhindert Verschmieren durch envelope_smooth in die Dunkelfenster)
    t_arr_sim = np.array(t_list)
    puls_aktiv_mask = (t_arr_sim >= T_FRONT) & (t_arr_sim <= T_FRONT + 10.0)
    hht_puls_mask = (t_arr_sim > T_FRONT) & (t_arr_sim < T_FRONT + 10.0)

    eemd_active = regler.get("eemd_active", False)
    hht_envelope, f_momentan_arr, f_hht_peak = berechne_hht_analyse(
        vf_arr, dt, eemd_active=eemd_active, active_mask=hht_puls_mask
    )
    oes_emission_clean = np.where(
        puls_aktiv_mask, envelope_smooth(np.array(oes_list)), 0.0
    )

    sigma_end_1 = get_dynamic_conductivity(material_typ, temp_list[-1] - 273.15)
    ambient_k = ambient_temp + 273.15
    seebeck_s_arr = np.array([get_seebeck_koeffizient(material_typ, t_val - 273.15) for t_val in temp_list])
    delta_t_arr = np.maximum(0.0, np.array(temp_list) - ambient_k)
    reale_spannung_thermal = seebeck_s_arr * delta_t_arr
    grid_source = getattr(schild, "peak_grid_data", schild.last_grid_data)

    step_vertex_cert, step_5h_sigs = step_collector.finalisiere_zertifikat()

    signals_dict = {
        "zeit": np.array(t_list), 
        "Vx": envelope_smooth(vx_arr), 
        "Vy": envelope_smooth(vy_arr),
        "V_filt": envelope_smooth(vf_arr), 
        "d1_eff": np.array(d1_list), 
        "joule": envelope_smooth(joule_arr),
        "j_back": envelope_smooth(jb_arr), 
        "j_front": envelope_smooth(jf_arr), 
        "induktion": envelope_smooth(np.array(ind_list)),
        "b_tesla_sig": envelope_smooth(np.array(b_tesla_list)),
        "b_phi_sig": envelope_smooth(np.array(b_phi_list)),
        "b_phonon_sig": envelope_smooth(np.array(b_phonon_list)),
        "j_L_sig": envelope_smooth(np.array(j_L_list)), 
        "e_cpass_sig": envelope_smooth(np.array(e_cpass_list)),
        "radial_strom": envelope_smooth(vx_arr), 
        "tangential_strom": envelope_smooth(vy_arr),
        "radiale_spannung": envelope_smooth(reale_spannung_thermal),
        "tangenzialer_spannung": envelope_smooth(np.array(u_tangential_list)),     
        "rand_gegenstrom": envelope_smooth(jb_arr),
        "temperatur_sig": np.array(temp_list) - 273.15,  # In Celsius für Oszilloskop-Kanal 4
        "temperatur_kelvin": np.array(temp_list),        # In Kelvin für PINN / Thermodynamik
        "defekte_sig": np.array(def_list), 
        "db_sig": np.array(db_list),
        "beschleunigung_sig": envelope_smooth(np.array(accel_list)),  
        "geschwindigkeit_sig": envelope_smooth(np.array(v_s_history)),
        "drehzahl_rpm": envelope_smooth(np.array(drehzahl_rpm_list)),
        "drehmoment_sig": envelope_smooth(np.array(drehmoment_list)),
        "T_FRONT": T_FRONT,
        "gitter_coords": schild.gitter,
        "gitter_jf": grid_source["spatial_jf"],
        "gitter_ne": grid_source.get("spatial_ne", [1.0e4] * len(schild.gitter)),
        "max_temp": float(np.max(getattr(schild, "peak_temp_map", temp_list))),
        "gitter_temp_map": getattr(schild, "peak_temp_map", grid_source.get("spatial_T", [ambient_k] * len(schild.gitter))),
        "sigma_biegung": envelope_smooth(np.array(sigma_bieg_list)),
        "auslastung_sig": envelope_smooth(np.array(auslastung_list)),
        "oes_emission": oes_emission_clean,
        "Vx_raw": vx_arr,
        "Vy_raw": vy_arr,
        "lissajous_I": np.array(liss_I_list),
        "lissajous_Q": np.array(liss_Q_list),
        "lissajous_ref": np.array(liss_ref_list),
        "dT_junction_sig": np.array(dt_junc_list),
        "ed_shift_sig": np.array(ed_shift_list),
        "cluster_cov_sig": np.array(cov_ir_list),
        "u_cpass_sig": np.array(u_cpass_list),
        "zeta_sml_sig": np.array(zeta_sml_list),
        "wkb_iso_sig": np.array(wkb_iso_list),
        "oes_raw": np.where(puls_aktiv_mask, np.array(oes_list), 0.0),
        "oes_raw_459": np.where(puls_aktiv_mask, np.array(oes_459_list), 0.0),
        "oes_k_atom_322": np.where(puls_aktiv_mask, np.array(oes_k322_list), 1.0),
        "oes_k_atom_459": np.where(puls_aktiv_mask, np.array(oes_k459_list), 1.0),
        "T_e_eV": np.array(te_ev_list),
        "n_e_m3": np.array(ne_m3_list),
        "puls_envelope": np.array(env_list),
        "E0_eff_gas_sig": np.array(e0_gas_list),
        "phi_sheath_sig": np.array(phi_sheath_list),
        "d_sheath_sig": np.array(d_sheath_list),
        "ion_flux_sig": np.array(ion_flux_list),
        "p_cluster_sig": np.array(p_cluster_list),
        "p_treibend_sig": np.array(p_treib_list),
        "temp_front_kelvin": np.array(temp_front_list),
        "temp_back_kelvin": np.array(temp_back_list),
        "j_L_raw": np.array(j_L_list),
        "e_cpass_raw": np.array(e_cpass_list),
        "spin_phase_sig": np.array(spin_phase_list),
        "s_path_sig": np.array(s_path_list),
        "doppler_axial_sig": np.array(doppler_ax_list),
        **step_5h_sigs,
    }


    effective_attenuation_dB = np.mean(db_list)
    # Dynamische Transmission aus der echten Dämpfung (dB) berechnen
    mean_transmission_pct = max(0.0, min(100.0, 100.0 * (10.0 ** (-effective_attenuation_dB / 10.0))))
    A_platte = math.pi * (diam_val / 2.0) ** 2
    E0_si = E0_val * 1.444e5
    p_in_peak = (0.5 * EPSILON_0 * (E0_si**2)) * C_LIGHT * A_platte
    max_rpm_val = max_omega_rot * (60.0 / (2.0 * math.pi))

    return {
        "d1_mikrometer": np.min(d1_list) * 1e6,
        "z_final": schild.helix_material.berechne_zylinder_helix_metrik(
            d1_list[-1], T_MAX_DYN, E0_eff_gas, 1.0, temp_list[-1] - 273.15,
            omega, delta_skin, v_s_rel, theta_deg,
            b_field=b_tesla_list[-1], omega_rot=omega_rot,
            radius_ref=diam_val / 2.0, ell=int(regler.get("oam_ell", 1))
        )["z_metrik"] * 1e6,
        "eff_dB": effective_attenuation_dB,
        "eps_final": get_dynamic_emissivity(material_typ, max(temp_list)),
        "transmission_pct": mean_transmission_pct,
        "p_in": p_in_peak,
        "joule": max(joule_list),
        "defekte": max(def_list),
        "avalanchen": schild.total_avalanches,
        "temperatur": max(temp_list) - 273.15,
        "max_rpm": max_rpm_val,
        "max_tau": max_tau_val,
        "v_s_ms": v_s_rel * C_LIGHT, 
        "max_v_s_ms": max_v_s_rel * C_LIGHT, 
        "max_accel": max_accel_val,            
        "signals": signals_dict,
        "R_in": R_in,
        "max_auslastung": max(auslastung_list) * 100.0,
        "max_sigma_mpa": max(sigma_bieg_list) / 1e6,
        "min_re_warm_mpa": min(re_warm_list) / 1e6 if re_warm_list else 235.0,
        "f_hht_peak": f_hht_peak,
        "hht_peak_amp": float(np.max(hht_envelope)) if len(hht_envelope) > 0 else 0.0,
        "eemd_active": eemd_active,
        "max_b_phonon": float(np.max(b_phonon_list)) if len(b_phonon_list) > 0 else 0.0,
        "max_e_cpass": float(np.max(np.abs(e_cpass_list))) if len(e_cpass_list) > 0 else 0.0,
        "max_u_cpass": float(np.max(np.abs(u_cpass_list))) if len(u_cpass_list) > 0 else 0.0,
        "max_J_L": float(np.max(np.abs(j_L_list))) if len(j_L_list) > 0 else 0.0,
        "k_eff": k_eff,
        "m_status": "Out-of-Plane stabil" if out_of_plane_stabil else "In-Plane / Streifendomänen",
        "aspect_ratio": aspect_ratio,
        "max_oes": float(np.max(oes_list)) if len(oes_list) > 0 else 0.0,
        "max_scba_clip_res": float(max_scba_clip_res),
        "max_conservation_res": float(max_conservation_res),
        "max_grid_cons_res": float(max_grid_cons_res),
        "max_fixed_point_diff": float(max_fixed_point_diff),
        "step_vertex_cert": step_vertex_cert,
    }


# =============================================================================
# 4A. HASH-GESICHERTER SIMULATIONS-ZWISCHENSPEICHER (TERMINAL, CI & GUI)
# Speichert Zeitreihen pickle-frei (.npz + .json) unter .cache_spintronic/
# mit automatischer SHA-256-Invalidierung ueber Spintronic.py + Spinmodul.py + regler.
# =============================================================================
_SIM_CACHE_FORMAT = "spintronic_sim_cache_v5_2"
_GRID_LIST_KEYS = ("gitter_jf", "gitter_ne", "gitter_temp_map")
_SCALAR_SIGNAL_KEYS = ("T_FRONT", "max_temp")


def _ermittle_cache_verzeichnis(cache_dir=None):
    if cache_dir:
        return os.path.abspath(cache_dir)
    env_dir = os.environ.get("SPINTRONIC_CACHE_DIR", "").strip()
    if env_dir:
        return os.path.abspath(env_dir)
    basis = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    return os.path.join(basis, ".cache_spintronic")


def _datei_sha256(pfad):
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


def kanonisiere_regler(regler):
    """Bringt ein beliebiges Regler-Woerterbuch in eine eindeutige, typstabile Normalform."""
    theta_deg_val = float(regler["theta_deg"])
    kanon = {
        "d1_val": repr(float(regler["d1_val"])),
        "diam_val": repr(float(regler["diam_val"])),
        "gas_pressure_pa": repr(float(regler.get("gas_pressure_pa", 1.0))),
        "gas_distance": repr(float(regler.get("gas_distance", 0.05))),
        "E0_val": repr(float(regler["E0_val"])),
        "lambda_val": repr(float(regler["lambda_val"])),
        "theta_deg": repr(theta_deg_val),
        "theta_pol_deg": repr(float(regler.get("theta_pol_deg", 45.0))),
        "cone_deg": repr(float(ermittle_effektiven_kegelwinkel_deg(regler))),
        "oam_ell": int(regler.get("oam_ell", 1)),
        "ambient_temp": repr(float(regler.get("ambient_temp", -196.0))),
        "sam_sigma": repr(float(np.clip(float(regler.get("sam_sigma", 1.0)), -1.0, 1.0))),
        "d_film_nm": repr(float(regler.get("d_film_nm", 10.0))),
        "d_ci_nm": repr(float(regler.get("d_ci_nm", 500.0))),
        "material_typ": str(regler.get("material_typ", "Supraleiter")),
        "gas_typ": str(regler.get("gas_typ", "")),
        "highz_active": bool(regler.get("highz_active", False)),
        "eemd_active": bool(regler.get("eemd_active", False)),
        "platte_fest": bool(regler.get("platte_fest", True)),
        "is_dust": bool(regler.get("is_dust", False)),
    }
    # In kanonisiere_regler(regler):
    ignoriere = set(kanon.keys()) | {"use_cache", "omega_rot", "strict_vertex_assert"}
    for zusatz_k in sorted(k for k in regler.keys() if k not in ignoriere):
        val = regler[zusatz_k]
        kanon[str(zusatz_k)] = repr(float(val)) if isinstance(val, float) else val
    return kanon


def berechne_simulations_cache_key(regler):
    eigen_pfad = os.path.abspath(__file__) if "__file__" in globals() else ""
    payload = {
        "format": _SIM_CACHE_FORMAT,
        "spintronic_sha256": _datei_sha256(eigen_pfad),
        "spinmodul_sha256": _datei_sha256(SPINMODUL_PFAD),
        "regler": kanonisiere_regler(regler),
    }
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()[:24]


def _speichere_simulation_im_cache(res, regler, cache_key, cache_dir=None):
    ziel_dir = _ermittle_cache_verzeichnis(cache_dir)
    os.makedirs(ziel_dir, exist_ok=True)
    sig = res["signals"]

    arrays_to_save = {}
    for k, v in sig.items():
        if k == "gitter_coords" or k in _SCALAR_SIGNAL_KEYS:
            continue
        if k in _GRID_LIST_KEYS:
            arrays_to_save[k] = np.asarray(v, dtype=np.float64)
        elif isinstance(v, np.ndarray):
            arrays_to_save[k] = np.asarray(v, dtype=np.float64)

    top_scalars = {
        k: (v.item() if isinstance(v, np.generic) else v)
        for k, v in res.items()
        if k != "signals"
    }
    meta_doc = {
        "format": _SIM_CACHE_FORMAT,
        "cache_key": cache_key,
        "regler_input": {
            str(k): (float(v) if isinstance(v, (int, float)) and not isinstance(v, bool) else v)
            for k, v in regler.items()
            if k not in ("use_cache", "strict_vertex_assert")
        },
        "regler_kanon": kanonisiere_regler(regler),
        "diam_val": float(regler["diam_val"]),
        "n_radial": 20,
        "n_winkel": 32,
        "scalar_signals": {k: float(sig[k]) for k in _SCALAR_SIGNAL_KEYS if k in sig},
        "top_level": top_scalars,
    }

    npz_final = os.path.join(ziel_dir, f"sim_{cache_key}.npz")
    json_final = os.path.join(ziel_dir, f"sim_{cache_key}.json")
    latest_final = os.path.join(ziel_dir, "latest_run.json")

    fd_npz, tmp_npz = tempfile.mkstemp(prefix=f"sim_{cache_key}_", suffix=".npz", dir=ziel_dir)
    os.close(fd_npz)
    try:
        np.savez_compressed(tmp_npz, **arrays_to_save)
        os.replace(tmp_npz, npz_final)
    finally:
        if os.path.exists(tmp_npz):
            os.remove(tmp_npz)

    fd_js, tmp_js = tempfile.mkstemp(prefix=f"sim_{cache_key}_", suffix=".json", dir=ziel_dir)
    os.close(fd_js)
    try:
        with open(tmp_js, "w", encoding="utf-8") as fh:
            json.dump(meta_doc, fh, indent=2, ensure_ascii=False)
        os.replace(tmp_js, json_final)
    finally:
        if os.path.exists(tmp_js):
            os.remove(tmp_js)

    fd_lt, tmp_lt = tempfile.mkstemp(prefix="latest_", suffix=".json", dir=ziel_dir)
    os.close(fd_lt)
    try:
        with open(tmp_lt, "w", encoding="utf-8") as fh:
            json.dump({"cache_key": cache_key, "regler": meta_doc["regler_input"]}, fh, indent=2, ensure_ascii=False)
        os.replace(tmp_lt, latest_final)
    finally:
        if os.path.exists(tmp_lt):
            os.remove(tmp_lt)


def _lade_simulation_aus_cache(cache_key, cache_dir=None):
    ziel_dir = _ermittle_cache_verzeichnis(cache_dir)
    npz_pfad = os.path.join(ziel_dir, f"sim_{cache_key}.npz")
    json_pfad = os.path.join(ziel_dir, f"sim_{cache_key}.json")
    if not (os.path.isfile(npz_pfad) and os.path.isfile(json_pfad)):
        return None

    with open(json_pfad, "r", encoding="utf-8") as fh:
        meta_doc = json.load(fh)
    if meta_doc.get("format") != _SIM_CACHE_FORMAT:
        return None

    signals_rebuilt = {}
    with np.load(npz_pfad, allow_pickle=False) as dat_npz:
        for k in dat_npz.files:
            arr = np.array(dat_npz[k], dtype=np.float64, copy=True)
            if k in _GRID_LIST_KEYS:
                signals_rebuilt[k] = arr.tolist()
            else:
                signals_rebuilt[k] = arr

    for sk, sv in meta_doc.get("scalar_signals", {}).items():
        signals_rebuilt[sk] = float(sv)

    signals_rebuilt["gitter_coords"] = erzeuge_kreisscheiben_gitter(
        float(meta_doc["diam_val"]),
        n_radial=int(meta_doc.get("n_radial", 20)),
        n_winkel=int(meta_doc.get("n_winkel", 32)),
    )

    out = dict(meta_doc["top_level"])
    out["signals"] = signals_rebuilt
    return out


def lade_oder_berechne_simulation(regler, use_cache=True, cache_dir=None):
    """
    Zentraler Einstiegspunkt fuer Terminal-Pruefskripte, Subslots und GUI:
    Nutzt bei unveraendertem Code & Regler-Satz den schnellen .npz-Zwischenspeicher.
    """
    env_no_cache = os.environ.get("SPINTRONIC_NO_CACHE", "").strip() in ("1", "true", "TRUE", "yes")
    cache_aktiv = bool(use_cache) and bool(regler.get("use_cache", True)) and (not env_no_cache)
    if not cache_aktiv:
        return _berechne_simulation_ungecacht(regler)

    cache_key = berechne_simulations_cache_key(regler)
    try:
        treffer = _lade_simulation_aus_cache(cache_key, cache_dir=cache_dir)
        if treffer is not None:
            return treffer
    except (OSError, ValueError, KeyError):
        pass

    res_frisch = _berechne_simulation_ungecacht(regler)
    try:
        _speichere_simulation_im_cache(res_frisch, regler, cache_key, cache_dir=cache_dir)
    except OSError:
        pass
    return res_frisch


def lade_letzte_simulation(cache_dir=None):
    """Laedt den zuletzt ausgefuehrten Simulationslauf samt zugehoerigem Regler-Satz aus dem Cache."""
    ziel_dir = _ermittle_cache_verzeichnis(cache_dir)
    latest_pfad = os.path.join(ziel_dir, "latest_run.json")
    if not os.path.isfile(latest_pfad):
        return None, None
    with open(latest_pfad, "r", encoding="utf-8") as fh:
        info = json.load(fh)
    ck = info.get("cache_key", "")
    regler_last = info.get("regler", {})
    if not ck or berechne_simulations_cache_key(regler_last) != ck:
        return None, None
    res = _lade_simulation_aus_cache(ck, cache_dir=cache_dir)
    return res, regler_last


def leere_simulations_cache(cache_dir=None):
    """Entfernt alle zwischengespeicherten .npz/.json-Eintraege im Simulations-Cache."""
    ziel_dir = _ermittle_cache_verzeichnis(cache_dir)
    entfernt = 0
    if os.path.isdir(ziel_dir):
        for fn in os.listdir(ziel_dir):
            if fn.endswith((".npz", ".json")):
                os.remove(os.path.join(ziel_dir, fn))
                entfernt += 1
    return entfernt


def fuehre_simulation_mit_option(regler, use_cache=None):
    if use_cache is None:
        use_cache = bool(regler.get("use_cache", True))
    return lade_oder_berechne_simulation(regler, use_cache=use_cache)


def berechne_vollstaendiges_system_dynamisch(regler):
    res_mit = fuehre_simulation_mit_option(regler)
    highz_active = regler.get("highz_active", False)
    eemd_active = regler.get("eemd_active", False)
    r_in_val = res_mit.get("R_in", 0.0)
    return {
        "metrics": {
            "Berechnete Frames": f"{len(res_mit['signals']['zeit'])} Frames",
            "Max. Drehzahl (RPM)": f"{res_mit['max_rpm']:.1f} U/min",
            "Spontanes Drehmoment": f"{res_mit['max_tau']:.4e} Nm",
            "Maximale Beschleunigung": f"{res_mit['max_accel']:.2f} m/s²",      
            "Signal-Dämpfung (dB)": f"{res_mit['eff_dB']:.2f} dB",
            "Reflexions-Faktor (T)": f"{res_mit['transmission_pct']:.2f} %",
            "Strahlungsleistung": f"{res_mit['p_in']/1e6:.2f} MW",
            "Maximale Joulesche Wärme": f"{res_mit['joule']:.4f} W",
            "Widerstand": f"ε={res_mit['eps_final']:.3f}" if not highz_active else f"{r_in_val/1e6:.2f} MΩ",
            "Dicke": (
              f"{res_mit['d1_mikrometer'] * 1000.0:.1f} nm"
              if res_mit['d1_mikrometer'] < 1.0
              else f"{res_mit['d1_mikrometer']:.2f} µm"
            ),
            "Z-Rückkopplung": f"{res_mit['z_final']:.4f} µm",
            "Gitter-Avalanchen": f"{res_mit['avalanchen']} Stk",
            "Plastische Auslastung": f"{res_mit['max_auslastung']:.1f} %",
            "Max. Biegespannung": f"{res_mit['max_sigma_mpa']:.2f} MPa",
            "Warmstreckgrenze Re(T)": f"{res_mit['min_re_warm_mpa']:.1f} MPa",
            "HHT Resonanz (f0)": f"{res_mit['f_hht_peak']:.3f} Hz",
            "HHT Analyse-Modus": "EEMD + Hilbert" if eemd_active else "Hilbert direkt",
            "HHT Peak Amplitude": f"{res_mit['hht_peak_amp']:.3e}",
            "Max. Phonon-Feld": f"{res_mit.get('max_b_phonon', 0.0):.3e} T",
            "CPASS E-Feld (Peak)": f"{res_mit.get('max_e_cpass', 0.0):.3e} V/m",
            "Phonon Drehimpuls J_L": f"{res_mit.get('max_J_L', 0.0):.3e} N/m",
            "Aspektverhältnis (d/D)": (
              f"{res_mit['aspect_ratio']:.2e}"
              if res_mit['aspect_ratio'] < 1e-3
              else f"{res_mit['aspect_ratio']:.3f}"
            ),
            "K_eff Magnetisierung": f"{res_mit.get('k_eff', 0.0)/1e3:.1f} kJ/m³ ({res_mit.get('m_status', 'N/A')})",
            "OES Linien-Peak": f"{res_mit.get('max_oes', 0.0):.2e} a.u.",
            "CPASS Randspannung U": (
                f"{res_mit.get('max_u_cpass', 0.0) * 1e6:.2f} µV"
                if res_mit.get("max_u_cpass", 0.0) < 1e-3
                else f"{res_mit.get('max_u_cpass', 0.0) * 1e3:.3f} mV"
            ),
        },
        "signals": res_mit["signals"]
    }


# =============================================================================
# 4B. HEYDEMANN-ELLIPSENEICHUNG & 4-PANEL-DIAGNOSE-FIGUR (FÜR GUI & EXPORT)
# =============================================================================
def kalibriere_heydemann_ellipse(u_arr, v_arr):
    """
    Algebraischer 5-Parameter-Heydemann-Quadratur-Fit auf (u = lissajous_I, v = lissajous_Q):
        u^2 = c0 + c1 * v^2 + c2 * u * v + c3 * u + c4 * v + r
    Invertiert geschlossen nach cpass_helix_heydemann_bridge (Spintronic_Sammeltheorie.thy).
    """
    u = np.asarray(u_arr, dtype=float)
    v = np.asarray(v_arr, dtype=float)
    if len(u) < 6 or float(np.std(u)) < 1e-12 or float(np.std(v)) < 1e-12:
        return {
            "coeffs": (0.25, -1.0, 0.0, 0.0, 0.0),
            "a_semi": 0.5, "b_semi": 0.5, "gain_ratio": 1.0,
            "phase_skew_deg": 0.0, "offset_u0": 0.0, "offset_v0": 0.0, "eps_inf": 0.0,
        }

    design = np.column_stack([np.ones_like(u), v ** 2, u * v, u, v])
    target = u ** 2
    coeffs, _, _, _ = np.linalg.lstsq(design, target, rcond=None)
    c0, c1, c2, c3, c4 = [float(x) for x in coeffs]
    eps_inf = float(np.max(np.abs(target - (design @ coeffs))))

    C_val = max(1e-9, -c1)
    gain_ratio = math.sqrt(C_val)
    sin_skew = float(np.clip(c2 / (2.0 * math.sqrt(C_val)), -0.99, 0.99))
    phase_skew_deg = math.degrees(math.asin(sin_skew))

    det_center = 4.0 * C_val - (c2 ** 2)
    if abs(det_center) > 1e-12:
        u0 = (2.0 * C_val * c3 + c2 * c4) / det_center
        v0 = (2.0 * c4 + c2 * c3) / det_center
    else:
        u0, v0 = 0.0, 0.0

    r_eff_sq = max(1e-12, c0 + (u0 ** 2) + C_val * (v0 ** 2) - c2 * u0 * v0)
    cos_sq_skew = max(1e-12, 1.0 - (sin_skew ** 2))
    a_semi = math.sqrt(r_eff_sq / cos_sq_skew)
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


def baue_lissajous_dioden_dashboard_fig(res, regler_werte):
    """
    Erzeugt eine vollständig objektorientierte Matplotlib-Figure (ohne globales plt.show)
    mit den 4 gekoppelten Diagnose-Panels für beliebige Regler-Einstellungen der GUI.
    """
    from matplotlib.figure import Figure
    from matplotlib.collections import LineCollection

    def _farbige_spur(ax, x, y, c, cmap="viridis", lw=2.1):
        pts = np.array([x, y], dtype=float).T.reshape(-1, 1, 2)
        segs = np.concatenate([pts[:-1], pts[1:]], axis=1)
        lc = LineCollection(segs, cmap=cmap)
        lc.set_array(np.asarray(c[:-1], dtype=float))
        lc.set_linewidth(lw)
        return ax.add_collection(lc)

    sig = res["signals"]
    material_typ = str(regler_werte.get("material_typ", "Kobalt-Einkristall (hcp)"))
    gas_typ = str(regler_werte.get("gas_typ", "Iridium-Staub"))
    d_film_nm = float(regler_werte.get("d_film_nm", 10.0))
    d_ci_nm = float(regler_werte.get("d_ci_nm", 500.0))
    d1_val = float(regler_werte.get("d1_val", 0.1))
    diam_val = float(regler_werte.get("diam_val", 0.3))
    ambient_temp = float(regler_werte.get("ambient_temp", 50.0))

    t_arr = np.asarray(sig["zeit"], dtype=float)
    t_front = float(sig.get("T_FRONT", 0.5))
    tau_arr = t_arr - t_front

    u_all = np.asarray(sig["lissajous_I"], dtype=float)
    v_all = np.asarray(sig["lissajous_Q"], dtype=float)
    ref_all = np.asarray(sig["lissajous_ref"], dtype=float)

    peak_liss_mask = (tau_arr >= 3.5) & (tau_arr <= 6.5)
    dark_liss_mask = tau_arr > 10.05
    heyd_peak = kalibriere_heydemann_ellipse(u_all[peak_liss_mask], v_all[peak_liss_mask])
    heyd_dark = kalibriere_heydemann_ellipse(u_all[dark_liss_mask], v_all[dark_liss_mask])

    puls_mask = (tau_arr >= 0.0) & (tau_arr <= 10.0)
    dt_raw = np.asarray(sig["dT_junction_sig"], dtype=float)[puls_mask]
    ec_raw = np.asarray(sig["e_cpass_sig"], dtype=float)[puls_mask]
    jl_raw = np.asarray(sig["j_L_sig"], dtype=float)[puls_mask]
    ed_mv = np.asarray(sig["ed_shift_sig"], dtype=float)[puls_mask]
    cov_p = np.asarray(sig["cluster_cov_sig"], dtype=float)[puls_mask]
    zeta_p = np.asarray(sig.get("zeta_sml_sig", np.ones_like(t_arr)), dtype=float)[puls_mask]
    u_cpass_all = np.asarray(sig.get("u_cpass_sig", np.zeros_like(t_arr)), dtype=float)
    u_max_uv = float(np.max(np.abs(u_cpass_all))) * 1e6

    idx_pk = int(np.argmax(np.abs(dt_raw))) if len(dt_raw) > 0 else 0
    hat_puls_gradient = (len(dt_raw) > 10) and (float(np.max(np.abs(dt_raw))) > 1e-12) and (2 < idx_pk < len(dt_raw) - 3)
    if hat_puls_gradient:
        dt_half = 0.5 * float(dt_raw[idx_pk])
        i_up = int(np.argmin(np.abs(dt_raw[:idx_pk] - dt_half)))
        i_dn = idx_pk + int(np.argmin(np.abs(dt_raw[idx_pk:] - dt_half)))
        gain_ec = float(abs(ec_raw[i_dn]) / max(1e-30, abs(ec_raw[i_up]))) if abs(ec_raw[i_up]) > 1e-30 else 1.0
        gain_jl = float(abs(jl_raw[i_dn]) / max(1e-30, abs(jl_raw[i_up]))) if abs(jl_raw[i_up]) > 1e-30 else 1.0
    else:
        i_up, i_dn = 0, max(0, len(dt_raw) - 1)
        gain_ec, gain_jl = 1.0, 1.0

    # Mikroskopische Spin-Dioden-Kennlinie vorzeichen- & nullpunkttreu zum aktuellen Regler-Satz
    props_mat = get_material_profile(material_typ)
    alpha_akt = berechne_effektives_alpha_aus_reglern(regler_werte, props_mat)
    theta_pol_d = float(regler_werte.get("theta_pol_deg", regler_werte.get("theta_deg", 45.0)))
    s2th_d = math.sin(2.0 * math.radians(theta_pol_d))
    jz_d = float(regler_werte.get("oam_ell", 1)) + float(regler_werte.get("sam_sigma", 1.0))
    chiral_sgn_d = math.copysign(1.0, s2th_d) if abs(s2th_d) > 1e-9 else 0.0
    helicity_sgn_d = math.copysign(1.0, jz_d) if abs(jz_d) > 1e-9 else 0.0
    diode_sgn = chiral_sgn_d * helicity_sgn_d

    d_film_m = (d_film_nm * 1e-9) if d_film_nm > 0.0 else None
    aspect_negf = (d_film_m if d_film_m is not None else d1_val) / max(1e-4, diam_val)
    solver = CPASS_NEGF_Solver(
        material_prop=props_mat, alpha_kopplung=max(0.0, alpha_akt),
        temp_celsius=ambient_temp, aspect_ratio=aspect_negf, n_grid=201
    )
    t0_k = max(25.0, ambient_temp + 273.15)
    dt_span = min(180.0, max(30.0, 0.75 * (t0_k - 10.0)))
    dt_grid = np.linspace(-dt_span, dt_span, 17)
    ed_vergleich = (
        -135.0
        if ("Iridium" in gas_typ or len(ed_mv) == 0 or abs(float(np.min(ed_mv))) < 1.0)
        else float(np.min(ed_mv))
    )
    diode_clean = solver.berechne_dioden_kennlinie(
        T_0=t0_k, delta_T_array=dt_grid, mu_L=15.0, ed_shift=0.0, chiral_helicity_sign=diode_sgn
    )
    diode_ir = solver.berechne_dioden_kennlinie(
        T_0=t0_k, delta_T_array=dt_grid, mu_L=15.0, ed_shift=ed_vergleich, chiral_helicity_sign=diode_sgn
    )

    fig = Figure(figsize=(14.6, 9.6), dpi=115, facecolor="#0B132B")
    modus_txt = f"Bilayer ({d_film_nm:.0f} nm Film / {d_ci_nm:.0f} nm CI)" if d_film_nm > 0 else f"Monolith (d1 = {d1_val:.3f} m)"
    fig.suptitle(
        f"CPASS-NEGF {modus_txt} [{material_typ} | {gas_typ}] — Lissajous-Quadratur & Spin-Diode",
        fontsize=12.5, fontweight="bold", color="#90E0EF", y=0.978
    )

    axes = fig.subplots(2, 2)
    for ax in axes.flat:
        ax.set_facecolor("#050A14")
        for sp_edge in ax.spines.values():
            sp_edge.set_color("#2B3A67")
        ax.tick_params(colors="#A5A5A5", labelsize=8.5)
        ax.xaxis.label.set_color("#E0E1DD")
        ax.yaxis.label.set_color("#E0E1DD")

    # PANEL A: Quadratur- & Referenzkanaele
    ax_a = axes[0, 0]
    vis_mask = tau_arr >= -0.35
    tau_vis = tau_arr[vis_mask]
    ax_a.axvspan(tau_vis[0], 0.0, color="#1C2541", alpha=0.45, label="Dunkelfenster")
    ax_a.axvspan(10.0, tau_vis[-1], color="#1C2541", alpha=0.45)
    ax_a.plot(tau_vis, u_all[vis_mask], color="#4CC9F0", lw=1.7, label="Cosine-Kanal I (metrisch + SMR)")
    ax_a.plot(tau_vis, v_all[vis_mask], color="#F72585", lw=1.6, label="Sine-Kanal Q (radial)")
    ax_a.step(tau_vis, ref_all[vis_mask], where="post", color="#70E000", lw=1.3, alpha=0.9, label="Reference-Rechteckpuls")
    ax_a.axvline(0.0, color="#FFD166", ls="--", lw=1.0)
    ax_a.axvline(10.0, color="#FFD166", ls="--", lw=1.0)
    ax_a.set_title("A. Quadratur- & Referenzkanäle (x / 20 µm = φ / 2π)", fontsize=10.5, fontweight="bold", color="#00F5D4")
    ax_a.set_xlabel("Pulszeit τ = t - T_FRONT [s]")
    ax_a.set_ylabel("Normierte Signalamplitude [V]")
    y_lim_a = max(0.85, float(np.max(np.abs(u_all))) * 1.15)
    ax_a.set_ylim(-y_lim_a, y_lim_a)
    ax_a.grid(True, color="#1C2541", ls=":", alpha=0.8)
    ax_a.legend(loc="upper right", fontsize=7.5, facecolor="#1C2541", edgecolor="#2B3A67", labelcolor="#E0E1DD")

    # PANEL B: Lissajous-Ellipse & Heydemann-Eichung
    ax_b = axes[0, 1]
    act_mask = tau_arr >= 0.0
    phi_grid = np.linspace(0.0, 2.0 * math.pi, 360)
    ax_b.plot(0.5 * np.cos(phi_grid), 0.5 * np.sin(phi_grid), color="#FFFFFF", ls="--", lw=1.2, alpha=0.8, label="Referenzkreis Dunkelfenster (R = 0.50)")
    lc_b = _farbige_spur(ax_b, u_all[act_mask], v_all[act_mask], tau_arr[act_mask], cmap="cool", lw=1.8)
    cbar_b = fig.colorbar(lc_b, ax=ax_b, pad=0.02, fraction=0.046)
    cbar_b.set_label("Pulszeit τ [s]", color="#E0E1DD", fontsize=8.5)
    cbar_b.ax.yaxis.set_tick_params(color="#A5A5A5", labelcolor="#A5A5A5", labelsize=8)

    a_fit, b_fit = heyd_peak["a_semi"], heyd_peak["b_semi"]
    skew_rad = math.radians(heyd_peak["phase_skew_deg"])
    ax_b.plot(
        heyd_peak["offset_u0"] + a_fit * np.cos(phi_grid - 0.5 * skew_rad),
        heyd_peak["offset_v0"] + b_fit * np.sin(phi_grid + 0.5 * skew_rad),
        color="#FFD166", ls="-.", lw=1.8,
        label=f"Heydemann-Fit (a/b = {heyd_peak['gain_ratio']:.3f}, δ = {heyd_peak['phase_skew_deg']:+.2e}°)"
    )
    ax_b.axhline(0.0, color="#2B3A67", lw=0.8)
    ax_b.axvline(0.0, color="#2B3A67", lw=0.8)
    ax_b.set_aspect("equal", adjustable="box")
    max_uv = max(0.68, float(np.max(np.abs(u_all))) * 1.12, float(np.max(np.abs(v_all))) * 1.12)
    ax_b.set_xlim(-max_uv, max_uv)
    ax_b.set_ylim(-max(0.62, float(np.max(np.abs(v_all))) * 1.18), max(0.62, float(np.max(np.abs(v_all))) * 1.18))
    ax_b.set_title("B. Lissajous-Phasenporträt & Heydemann-Ellipseneichung", fontsize=10.5, fontweight="bold", color="#00F5D4")
    ax_b.set_xlabel("Cosine-Kanal lissajous_I (√g_φφ + SMR-CPASS)")
    ax_b.set_ylabel("Sine-Kanal lissajous_Q (√g_rr)")
    ax_b.grid(True, color="#1C2541", ls=":", alpha=0.8)
    ax_b.legend(loc="lower left", fontsize=7.5, facecolor="#1C2541", edgecolor="#2B3A67", labelcolor="#E0E1DD")

    # PANEL C: Dynamische Bilayer-Hystereseschleife E_cpass(dT_junction)
    ax_c = axes[1, 0]
    ec_abs_max = float(np.max(np.abs(ec_raw))) if len(ec_raw) > 0 else 0.0
    dt_abs_max = float(np.max(np.abs(dt_raw))) if len(dt_raw) > 0 else 0.0
    if dt_abs_max >= 1.0:
        dt_plot, dt_unit = dt_raw, "K"
    elif dt_abs_max >= 1e-4:
        dt_plot, dt_unit = dt_raw * 1e3, "mK"
    else:
        dt_plot, dt_unit = dt_raw * 1e6, "µK"

    if ec_abs_max >= 1.0:
        ec_plot, ec_unit = ec_raw, "V/m"
    elif ec_abs_max >= 1e-3:
        ec_plot, ec_unit = ec_raw * 1e3, "mV/m"
    elif ec_abs_max >= 1e-9:
        ec_plot, ec_unit = ec_raw * 1e6, "µV/m"
    else:
        ec_plot, ec_unit = ec_raw * 1e15, "10⁻¹⁵ V/m"

    farb_kanal = ed_mv if float(np.std(ed_mv)) > 1e-6 else tau_arr[puls_mask]
    farb_label = "Grenzflächenpotenzial ε_d [meV]" if float(np.std(ed_mv)) > 1e-6 else "Pulszeit τ [s]"
    lc_c = _farbige_spur(ax_c, dt_plot, ec_plot, farb_kanal, cmap="viridis", lw=2.3)
    cbar_c = fig.colorbar(lc_c, ax=ax_c, pad=0.02, fraction=0.046)
    cbar_c.set_label(farb_label, color="#E0E1DD", fontsize=8.5)
    cbar_c.ax.yaxis.set_tick_params(color="#A5A5A5", labelcolor="#A5A5A5", labelsize=8)

    x_min_c, x_max_c = float(np.min(dt_plot)), float(np.max(dt_plot))
    y_min_c, y_max_c = float(np.min(ec_plot)), float(np.max(ec_plot))
    x_span = max(1e-6, x_max_c - x_min_c)
    y_span = max(1e-6, y_max_c - y_min_c)
    ax_c.set_xlim(x_min_c - 0.05 * x_span, x_max_c + 0.14 * x_span)
    ax_c.set_ylim(y_min_c - 0.06 * y_span, y_max_c + 0.22 * y_span)

    if hat_puls_gradient and ec_abs_max > 1e-25:
        step_up = min(len(dt_plot) - 1, i_up + 28)
        step_dn = min(len(dt_plot) - 1, i_dn + 28)
        ax_c.annotate("", xy=(dt_plot[step_up], ec_plot[step_up]), xytext=(dt_plot[i_up], ec_plot[i_up]),
                      arrowprops=dict(arrowstyle="->", color="#4CC9F0", lw=2.0))
        ax_c.scatter([dt_plot[i_up]], [ec_plot[i_up]], color="#4CC9F0", s=36, zorder=5)
        ax_c.annotate("", xy=(dt_plot[step_dn], ec_plot[step_dn]), xytext=(dt_plot[i_dn], ec_plot[i_dn]),
                      arrowprops=dict(arrowstyle="->", color="#FFD166", lw=2.0))
        ax_c.scatter([dt_plot[i_dn]], [ec_plot[i_dn]], color="#FFD166", s=36, zorder=5)

    ax_c.text(
        0.03, 0.77,
        f"Phasenraum-Diagnose (50 % Peak-ΔT):\n"
        f"• J_L-Gain : {gain_jl:.2f}× | E_cpass-Gain : {gain_ec:.2f}×\n"
        f"• Peak U_cpass : {(u_max_uv/1e6 if u_max_uv >= 1e6 else (u_max_uv/1e3 if u_max_uv >= 1e3 else u_max_uv)):.2f} {('V' if u_max_uv >= 1e6 else ('mV' if u_max_uv >= 1e3 else 'µV'))} (ζ_min = {float(np.min(zeta_p)):.3f})",
        transform=ax_c.transAxes, fontsize=8.0, color="#E0E1DD",
        bbox=dict(boxstyle="round,pad=0.38", facecolor="#1C2541", edgecolor="#00F5D4", alpha=0.92)
    )
    ax_c.set_title("C. Dynamische CPASS-Trajektorie E_cpass(ΔT_junction)", fontsize=10.5, fontweight="bold", color="#FFD166")
    ax_c.set_xlabel(f"Kapitza-Grenzflächengradient ΔT_junction = T_R - T_L [{dt_unit}]")
    ax_c.set_ylabel(f"Induziertes ISHE-Feld E_cpass [{ec_unit}]")
    ax_c.grid(True, color="#1C2541", ls=":", alpha=0.8)

    # PANEL D: Thermische NEGF-Spin-Diode & Gleichrichtung eta(Delta_T)
    ax_d = axes[1, 1]
    dt_k = diode_ir["delta_T"]
    ax_d.plot(dt_k, -diode_clean["I_s_mev"] * 1e3, color="#4CC9F0", ls="--", lw=1.8, label=f"{material_typ} (ε_d = 0 meV)")
    ax_d.plot(dt_k, -diode_ir["I_s_mev"] * 1e3, color="#F72585", lw=2.2, label=f"Mit Grenzflächen-Dipol (ε_d = {ed_vergleich:+.0f} meV)")
    ax_d.axhline(0.0, color="#2B3A67", lw=0.9)
    ax_d.axvline(0.0, color="#2B3A67", lw=0.9)
    if float(np.max(np.abs(diode_ir["I_s_mev"]))) <= 1e-15: 
        ax_d.set_ylim(-1.0, 1.0)

    ax_d2 = ax_d.twinx()
    for sp_edge in ax_d2.spines.values():
        sp_edge.set_color("#2B3A67")
    eta_x = sorted(diode_ir["rectification_eta"].keys())
    eta_y_cl = [diode_clean["rectification_eta"][k] for k in eta_x]
    eta_y_ir = [diode_ir["rectification_eta"][k] for k in eta_x]
    ax_d2.plot(eta_x, eta_y_cl, "o:", color="#90E0EF", lw=1.2, ms=3.8, label="Gleichrichtung η (ε_d = 0)")
    ax_d2.plot(eta_x, eta_y_ir, "s-", color="#70E000", lw=1.6, ms=4.5, label=f"Gleichrichtung η (ε_d = {ed_vergleich:+.0f} meV)")
    ax_d2.set_ylabel("Dioden-Gleichrichtung η(|ΔT|)", color="#70E000")
    ax_d2.tick_params(axis="y", colors="#70E000", labelsize=8.5)

    l1, lb1 = ax_d.get_legend_handles_labels()
    l2, lb2 = ax_d2.get_legend_handles_labels()
    ax_d.legend(l1 + l2, lb1 + lb2, loc="upper right", fontsize=7.4, facecolor="#1C2541", edgecolor="#2B3A67", labelcolor="#E0E1DD")
    ax_d.set_title(f"D. Thermische NEGF-Spin-Diode (T_0 = {t0_k:.1f} K) [Gl. 15]", fontsize=10.5, fontweight="bold", color="#FFD166")
    ax_d.set_xlabel("Reservoir-Differenz ΔT = T_L - T_R [K]  (links: Front heißer T_R > T_L)")
    ax_d.set_ylabel("Gepumpter Spinstrom -I_s [µeV]")
    ax_d.grid(True, color="#1C2541", ls=":", alpha=0.8)

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.955])
    meta = {
        "heyd_peak": heyd_peak,
        "heyd_dark": heyd_dark,
        "gain_ec": gain_ec,
        "gain_jl": gain_jl,
        "u_max_uv": u_max_uv,
    }
    return fig, meta

# =============================================================================
# 5. CONTROLER
# =============================================================================
class Controler:
    def __init__(self, root):
        self.root = root
        self.root.title("Analyse")
        try:
            self.root.state('zoomed')
        except Exception:
            self.root.attributes('-fullscreen', True)
        self.root.configure(bg="#0B132B")

        regler_frame = tk.LabelFrame(
            root, 
            text=" Physikalische System-, Gas-, Druck- & Entfernungs-Regler ", 
            font=("Consolas", 10, "bold"), 
            fg="#90E0EF", 
            bg="#1C2541", 
            bd=2
        )
        regler_frame.pack(padx=20, pady=4, fill="x")

        self.entries = {}
        defaults = [
            ("Schilddicke d1 (m)", "d1_val", "0.1"),
            ("Plattendurchmesser (m)", "diam_val", "0.3"),
            ("Gasdruck (Pa)", "gas_pressure_pa", "2"),
            ("Gas-Abstand zur Platte L (m)", "gas_distance", "0.1"),
            ("Signal-Amplitude (E0)", "E0_val", "50"),
            ("Wellenlänge λ (m)", "lambda_val", "0.1"),
            ("Basis-Polarisation θ (°)", "theta_deg", "45.0"),
            ("Topologische Ladung ℓ (OAM)", "oam_ell", "1"),
            ("Umgebungstemperatur T_amb (°C)", "ambient_temp", "50"),
            ("SAM Helizität σ [-1..1]", "sam_sigma", "1.0"),
            ("Aktiver Sensorfilm d_film (nm)", "d_film_nm", "10.0"),
            ("Chiral-Puffer d_ci (nm)", "d_ci_nm", "500.0"),
        ]

        # 1. Zahlen-Eingabefelder (2 Spalten-Paare links, Zeilen 0 bis 5)
        for i, (lbl_txt, key, val) in enumerate(defaults):
            r = i // 2
            c = (i % 2) * 2
            tk.Label(regler_frame, text=lbl_txt+":", font=("Consolas", 9), fg="#E0E1DD", bg="#1C2541").grid(row=r, column=c, padx=8, pady=3, sticky="w")
            ent = tk.Entry(regler_frame, font=("Consolas", 9, "bold"), width=10, bg="#0B132B", fg="#00F5D4", insertbackground="white")
            ent.insert(0, val)
            ent.grid(row=r, column=c+1, padx=8, pady=3, sticky="w")
            self.entries[key] = ent

        # 2. Material & Gas nebeneinander in Zeile 6
        tk.Label(regler_frame, text="Schild-Material:", font=("Consolas", 9, "bold"), fg="#FFD166", bg="#1C2541").grid(row=6, column=0, padx=8, pady=3, sticky="w")
        self.material_var = tk.StringVar(value="Supraleiter")
        self.material_combo = ttk.Combobox(regler_frame, textvariable=self.material_var, values=list(MATERIAL_PROPERTIES.keys()), width=14, state="readonly")
        self.material_combo.grid(row=6, column=1, padx=8, pady=3, sticky="w")

        tk.Label(regler_frame, text="Umgebungs-Medium:", font=("Consolas", 9, "bold"), fg="#FFD166", bg="#1C2541").grid(row=6, column=2, padx=8, pady=3, sticky="w")
        self.gas_var = tk.StringVar(value="Argon")
        self.gas_combo = ttk.Combobox(regler_frame, textvariable=self.gas_var, values=list(GAS_PROFILE.keys()), width=14, state="readonly")
        self.gas_combo.grid(row=6, column=3, padx=8, pady=3, sticky="w")

        # 3. Checkboxen in Zeile 7 (inkl. 5A-Flugdynamik-Freigabe platte_fest)
        chk_bar = tk.Frame(regler_frame, bg="#1C2541")
        chk_bar.grid(row=7, column=0, columnspan=4, padx=6, pady=4, sticky="w")

        self.highz_var = tk.BooleanVar(value=False)
        ttk.Checkbutton(chk_bar, text="High-Z (R_in/C)", variable=self.highz_var).pack(side="left", padx=(2, 12))

        self.eemd_var = tk.BooleanVar(value=False)
        ttk.Checkbutton(chk_bar, text="EEMD + Hilbert", variable=self.eemd_var).pack(side="left", padx=(0, 12))

        self.platte_fest_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(chk_bar, text="Platte fest (5A)", variable=self.platte_fest_var).pack(side="left")

        # 4. Die drei Kreis-Displays rechts neben den Reglern
        disk_frame = tk.Frame(regler_frame, bg="#1C2541")
        disk_frame.grid(row=0, column=4, rowspan=8, padx=15, pady=5, sticky="nsew")

        # Kreis 1: Elektrodynamik (j_f / j_b Wirbelströme)
        f1 = tk.Frame(disk_frame, bg="#1C2541")
        f1.pack(side="left", padx=6)
        tk.Label(f1, text="Elektrodynamik j(r, φ)", font=("Consolas", 8, "bold"), fg="#00F5D4", bg="#1C2541").pack()
        self.canvas_disk_em = tk.Canvas(f1, width=160, height=160, bg="#050A14", highlightthickness=1, highlightbackground="#00F5D4")
        self.canvas_disk_em.pack(pady=4)

        # Kreis 2: Thermodynamik & Joulesche Dissipation
        f2 = tk.Frame(disk_frame, bg="#1C2541")
        f2.pack(side="left", padx=6)
        tk.Label(f2, text="Temperatur & Wärme", font=("Consolas", 8, "bold"), fg="#FFD166", bg="#1C2541").pack()
        self.canvas_disk_th = tk.Canvas(f2, width=160, height=160, bg="#050A14", highlightthickness=1, highlightbackground="#FFD166")
        self.canvas_disk_th.pack(pady=4)

        # Kreis 3: Optische Iridiumstaub- & SPP-Ringe (Vorraum vor dem Schild)
        f3 = tk.Frame(disk_frame, bg="#1C2541")
        f3.pack(side="left", padx=6)
        self.lbl_disk_opt = tk.Label(f3, text="Iridiumstaub & SPP", font=("Consolas", 8, "bold"), fg="#F72585", bg="#1C2541")
        self.lbl_disk_opt.pack()
        self.canvas_disk_opt = tk.Canvas(f3, width=160, height=160, bg="#050A14", highlightthickness=1, highlightbackground="#F72585")
        self.canvas_disk_opt.pack(pady=4)

        self.last_sim_result = None
        self.last_regler_werte = None
        self._lissajous_win = None

        # Button-Leiste: Hauptsimulation + Live-Lissajous- & Spin-Dioden-Dashboard
        btn_bar = tk.Frame(root, bg="#0B132B")
        btn_bar.pack(pady=4)
        tk.Button(
            btn_bar, text="► SIMULATION STARTEN", font=("Consolas", 11, "bold"),
            bg="#0077B6", fg="white", padx=12, command=self.run_analysis
        ).pack(side="left", padx=8)
        tk.Button(
            btn_bar, text="◈ LISSAJOUS & DIODEN-ANALYSE", font=("Consolas", 11, "bold"),
            bg="#5A189A", fg="#FFD166", padx=12, command=self.open_lissajous_dashboard
        ).pack(side="left", padx=8)

        scope_frame = tk.LabelFrame(root, text=" 5-Kanal Oszilloskop-Array ", font=("Consolas", 9, "bold"), fg="#90E0EF", bg="#1C2541", bd=2)
        scope_frame.pack(padx=20, pady=2, fill="x")

        self.c1 = tk.Canvas(scope_frame, height=50, bg="#050A14", highlightthickness=0); self.c1.pack(padx=10, pady=2, fill="x", expand=True)
        self.c2 = tk.Canvas(scope_frame, height=50, bg="#050A14", highlightthickness=0); self.c2.pack(padx=10, pady=2, fill="x", expand=True)
        self.c3 = tk.Canvas(scope_frame, height=50, bg="#050A14", highlightthickness=0); self.c3.pack(padx=10, pady=2, fill="x", expand=True)
        self.c4 = tk.Canvas(scope_frame, height=50, bg="#050A14", highlightthickness=0); self.c4.pack(padx=10, pady=2, fill="x", expand=True)
        self.c5 = tk.Canvas(scope_frame, height=50, bg="#050A14", highlightthickness=0); self.c5.pack(padx=10, pady=2, fill="x", expand=True)

        out_frame = tk.LabelFrame(root, text=" Telemetrie & Diagnoseergebnisse ", font=("Consolas", 10, "bold"), fg="#90E0EF", bg="#1C2541", bd=2)
        out_frame.pack(padx=20, pady=4, fill="both", expand=True)

        self.result_labels = {}
        keys = [
            "Berechnete Frames", 
            "Max. Drehzahl (RPM)", 
            "Spontanes Drehmoment",
            "Maximale Beschleunigung", 
            "Signal-Dämpfung (dB)",
            "Reflexions-Faktor (T)",
            "Strahlungsleistung", 
            "Maximale Joulesche Wärme",
            "Widerstand",
            "Dicke", 
            "Z-Rückkopplung",
            "Gitter-Avalanchen",
            "Plastische Auslastung",
            "Max. Biegespannung", 
            "Warmstreckgrenze Re(T)",
            "HHT Resonanz (f0)",
            "HHT Analyse-Modus",
            "HHT Peak Amplitude",
            "Max. Phonon-Feld",
            "CPASS E-Feld (Peak)",
            "Phonon Drehimpuls J_L",
            "Aspektverhältnis (d/D)",
            "K_eff Magnetisierung",
            "OES Linien-Peak",
            "CPASS Randspannung U"
        ]

        for i, k in enumerate(keys):
            row, col = i % 5, (i // 5) * 2
            tk.Label(out_frame, text=k+":", font=("Consolas", 8, "bold"), fg="#A5A5A5", bg="#1C2541").grid(row=row, column=col, padx=5, pady=1, sticky="w")
            lbl = tk.Label(out_frame, text="---", font=("Consolas", 8, "bold"), fg="#FFD166", bg="#1C2541")
            lbl.grid(row=row, column=col+1, padx=10, pady=1, sticky="w")
            self.result_labels[k] = lbl

    def zeichne_kreisdiagramme(self, res):
        sig = res["signals"]
        # Reales Spannungsmaximum und Phasenverzögerung aus den Telemetriedaten holen
        u_tang_arr = sig.get("tangenzialer_spannung", [0.0])
        max_u_tang = float(np.max(np.abs(u_tang_arr))) if len(u_tang_arr) > 0 else 0.0
        
        d1_initial = float(sig.get("d1_eff", [0.1])[0])
        lambda_val = float(self.entries["lambda_val"].get())
        k_wave_base = (2.0 * math.pi) / max(1e-6, lambda_val)
        
        # Exakte Phasenverzögerung phi(d1, lambda)
        phi_delay = k_wave_base * d1_initial

        gitter = sig.get("gitter_coords", [])
        jf_vals = sig.get("gitter_jf", [])
        if not gitter or not jf_vals:
            return

        cx, cy, max_pix_r = 80, 80, 70
        self.canvas_disk_em.delete("all")
        self.canvas_disk_th.delete("all")
        if hasattr(self, 'canvas_disk_opt'):
            self.canvas_disk_opt.delete("all")

        jf_arr = np.array(jf_vals, dtype=float)
        max_j = max(1e-12, float(np.max(np.abs(jf_vals))))
        max_r_phys = max([pt["r"] for pt in gitter])

        material_typ = self.material_var.get()
        gas_typ = self.gas_var.get()
        hat_iridium = (material_typ == "Iridium") or ("Iridium" in gas_typ)

        # -------------------------------------------------------------
        # 1. KREIS 2 DATEN (Thermischer Peak während/nach Puls)
        # -------------------------------------------------------------
        t_max_kelvin = float(sig.get("max_temp", 300.0))
        t_celsius_max = t_max_kelvin - 273.15
        b_peak_tesla = float(np.max(sig.get("b_tesla_sig", [0.0]))) if len(sig.get("b_tesla_sig", [])) > 0 else 0.0
        sigma_dyn_peak = max(1e3, get_dynamic_conductivity(material_typ, t_celsius_max, b_peak_tesla))
        p_lokal = (jf_arr**2) / sigma_dyn_peak
        norm_p = p_lokal / max(1e-12, float(np.max(p_lokal)))

        gas_profil = get_gas_profile(gas_typ)
        a_lat = gas_profil.get("a_lattice", 0.3839e-9) if "Iridium" in gas_typ else 0.3839e-9
        d_hkl = np.array([a_lat / math.sqrt(3), a_lat / 2.0, a_lat / math.sqrt(8), a_lat / math.sqrt(11)])
        bragg_peaks = np.clip((d_hkl / np.max(d_hkl)) * 0.85 + 0.10, 0.05, 0.95)
        defekt_stand = float(np.max(sig.get("defekte_sig", [0.0])))
        sigma_bragg = 0.025 * (1.0 + 3.0 * defekt_stand)

        # -------------------------------------------------------------
        # 2. AUTOMATISCHE FORMEL-ERKENNUNG FÜR KREIS 3 (VORAB-MESSUNG)
        # -------------------------------------------------------------
        t_kalt_celsius = float(self.entries["ambient_temp"].get())
        t_kalt_kelvin = t_kalt_celsius + 273.15
        
        # Automatische Umschalt-Bedingung: Supraleiter + T < 92 K (Bc0 / BCS)
        ist_supraleitend_kalt = (material_typ == "Supraleiter") and (t_kalt_kelvin < T_CRIT_KELVIN)
        ns_kalt = berechne_suprastrom_dichte_ratio(t_kalt_celsius, b_field=0.0) if ist_supraleitend_kalt else 0.0

        # Visuelle Umschaltung von Kreis 3 (Titel & Rahmenfarbe)
        if hasattr(self, 'lbl_disk_opt') and hasattr(self, 'canvas_disk_opt'):
            if ist_supraleitend_kalt and hat_iridium and ns_kalt > 0.05:
                # Modus A: Kryo-Supraleiter-Verdrängung aktiv
                self.lbl_disk_opt.config(text="⚡ SL-Verdrängung (T < Tc)", fg="#00F5D4")
                self.canvas_disk_opt.config(highlightbackground="#00F5D4")
            elif hat_iridium:
                # Modus B: Reines optisches Vorraum-Feld
                self.lbl_disk_opt.config(text="⚛ Iridium-Ringe (Optik)", fg="#F72585")
                self.canvas_disk_opt.config(highlightbackground="#F72585")
            else:
                # Modus C: Kein Iridium im System
                self.lbl_disk_opt.config(text="⚪ Kreis 3: Inaktiv", fg="#6C757D")
                self.canvas_disk_opt.config(highlightbackground="#1F325C")

        # Kreis 1 & Kreis 2 bleiben flache Draufsichten (2D-Scheibe):
        for canvas in [self.canvas_disk_em, self.canvas_disk_th]:
            canvas.create_oval(cx - max_pix_r, cy - max_pix_r, cx + max_pix_r, cy + max_pix_r, outline="#1F325C", width=2)

        # Kreis 3: Isometrische Zylinder-Umrandung
        cy_3d = 95       # Basis nach unten versetzen für Säulenhöhe
        y_tilt = 0.45    # Neigungswinkel der Scheibenellipse
        h_zyl = 40.0     # Zylinderhöhe in Pixeln
        
        if hasattr(self, 'canvas_disk_opt'):
            # Grundfläche auf der Scheibenoberfläche (gestrichelt):
            self.canvas_disk_opt.create_oval(cx - max_pix_r, cy_3d - max_pix_r * y_tilt, 
                                             cx + max_pix_r, cy_3d + max_pix_r * y_tilt, 
                                             outline="#1F325C", width=1, dash=(2, 4))
            # Obere Begrenzung des Plasmazylinders (Pink):
            self.canvas_disk_opt.create_oval(cx - max_pix_r, (cy_3d - h_zyl) - max_pix_r * y_tilt, 
                                             cx + max_pix_r, (cy_3d - h_zyl) + max_pix_r * y_tilt, 
                                             outline="#F72585", width=1)
            # Linke & rechte Mantellinie:
            self.canvas_disk_opt.create_line(cx - max_pix_r, cy_3d, cx - max_pix_r, cy_3d - h_zyl, fill="#F72585", dash=(2, 2))
            self.canvas_disk_opt.create_line(cx + max_pix_r, cy_3d, cx + max_pix_r, cy_3d - h_zyl, fill="#F72585", dash=(2, 2))

        # -------------------------------------------------------------
        # 3. GITTER-SCHLEIFE: RENDERN DER DREI KREISE
        # -------------------------------------------------------------
        for idx, (pt, val) in enumerate(zip(gitter, jf_vals)):
            pix_r = (pt["r"] / max_r_phys) * max_pix_r
            px = cx + pix_r * math.cos(pt["phi"])
            py = cy + pix_r * math.sin(pt["phi"])
            r_rel = pt["r"] / max_r_phys

            # KREIS 1: Elektrodynamik (Cyan / Pink Wirbelströme)
            norm_val = np.clip(val / max_j, -1.0, 1.0)
            if norm_val >= 0:
                color_em = f"#{0:02x}{int(245 * norm_val):02x}{int(212 * norm_val):02x}"
            else:
                color_em = f"#{int(255 * abs(norm_val)):02x}{0:02x}{int(255 * abs(norm_val)):02x}"
            self.canvas_disk_em.create_rectangle(px - 1.5, py - 1.5, px + 1.5, py + 1.5, fill=color_em, outline="")

            # Lokale Temperatur aus dem Fourierschen Diffusionslöser abrufen
            t_map = sig.get("gitter_temp_map", [])
            t_lokal_k = t_map[idx] if len(t_map) > idx else sig.get("temperatur_kelvin", [300.0])[-1]
            t_amb_k = float(self.entries["ambient_temp"].get()) + 273.15
            t_max_k = float(sig.get("max_temp", t_amb_k))
            delta_t_span = t_max_k - t_amb_k

            # Bragg-Beitrag als lokaler Schmelz-/Spannungs-Indikator (auch für Kreis 3 nötig)
            diffs = (r_rel - bragg_peaks)
            asym = np.where(diffs > 0, 1.8, 1.0)
            bragg_val = min(1.0, float(np.sum(np.exp(- (diffs**2) / (2.0 * (sigma_bragg * asym)**2)))))

            if delta_t_span <= 1e-4:
                t_rel = 0.0
                comb_th = 0.0
            else:
                t_rel = float(np.clip((t_lokal_k - t_amb_k) / delta_t_span, 0.0, 1.0))
                comb_th = min(1.0, 0.70 * t_rel + 0.15 * float(norm_p[idx]) + 0.15 * bragg_val * t_rel)

            if comb_th < 0.25:
                t_sub = comb_th / 0.25
                r_th, g_th, b_th = int(200 * t_sub), 0, 0
            elif comb_th < 0.60:
                t_sub = (comb_th - 0.25) / 0.35
                r_th, g_th, b_th = int(200 + 55 * t_sub), int(140 * t_sub), 0
            elif comb_th < 0.85:
                t_sub = (comb_th - 0.60) / 0.25
                r_th, g_th, b_th = 255, int(140 + 100 * t_sub), int(30 * t_sub)
            else:
                t_sub = (comb_th - 0.85) / 0.15
                r_th, g_th, b_th = 255, int(240 + 15 * t_sub), int(30 + 225 * t_sub)
            self.canvas_disk_th.create_rectangle(px - 1.5, py - 1.5, px + 1.5, py + 1.5, fill=f"#{r_th:02x}{g_th:02x}{b_th:02x}", outline="")

            # KREIS 3: Physikalisch gekoppelte Darstellung als 3D-Plasmazylinder
            if hasattr(self, 'canvas_disk_opt'):
                # 1. Echte lokale Elektronendichte des Gitterpunkts abrufen
                ne_vals = sig.get("gitter_ne", [])
                ne_max_chamber = max(N_E_BODEN * 10.0, float(np.max(ne_vals))) if len(ne_vals) > 0 else 1.0
                ne_punkt = ne_vals[idx] if len(ne_vals) > idx else N_E_BODEN

                # Relativer physikalischer Ionisationsgrad (0.0 = Neutralgas, 1.0 = Vollionisation)
                zuend_grad = float(np.clip((ne_punkt - N_E_BODEN) / (ne_max_chamber - N_E_BODEN), 0.0, 1.0))

                # 2. Raumphase & Bessel-Interferenz inkl. OAM-Vortex-Windung
                k_eff = (2.0 * math.pi / max(1e-4, float(self.entries["lambda_val"].get())))
                theta_rad = math.radians(float(self.entries["theta_deg"].get()))
                phi_pt = pt["phi"]
                ell_vis = int(float(self.entries["oam_ell"].get())) if "oam_ell" in self.entries else 1
                euler_interferenz = math.cos(k_eff * pt["r"] * math.sin(theta_rad) * math.cos(phi_pt) + (ell_vis * phi_pt) - phi_delay)

                whittaker_faktor = max(0.2, min(1.0, 1.0 - 0.3 * defekt_stand))
                ist_aerosol = "Iridium" in gas_typ
                ist_iridium_platte = (material_typ == "Iridium")

                # 3. Bestimmung der physikalischen Modi (C, A oder B)
                if zuend_grad <= 1e-4 or gas_typ == "Vakuum":
                    # --- MODUS C: INAKTIV / VAKUUM / UNTERHALB PASCHEN-SCHWELLE ---
                    # Kein Plasma vorhanden: Scheibe bleibt flach und dunkel
                    signal_final = 0.0
                    r_op, g_op, b_op = 20, 30, 45

                elif ist_supraleitend_kalt and ns_kalt > 0.05:
                    # --- MODUS A: KRYO-SUPRALEITER (Meissner-Verdrängung an die Ränder) ---
                    if hat_iridium:
                        plasmon_mode = float(math.cos(r_rel * 7.5 * math.pi + euler_interferenz)**2) * math.exp(-0.8 * r_rel)
                        opt_signal = 0.50 * bragg_val + 0.50 * plasmon_mode
                    else:
                        opt_signal = abs(euler_interferenz)

                    u_skalierung = min(2.5, 1.0 + (max_u_tang / 50.0))
                    psi_quadrat = max(0.05, ns_kalt * (1.0 - 0.70 * opt_signal))
                    verdraengung = (1.0 - psi_quadrat) * abs(val / max_j) * 2.8 * u_skalierung
                    signal_final = zuend_grad * (0.25 * opt_signal + 0.75 * verdraengung)
                    
                    # Türkis-Weißer Meissner-Glow
                    sig_sl = min(1.0, signal_final)
                    r_op = int(30 + 190 * sig_sl)
                    g_op = int(220 + 35 * sig_sl)
                    b_op = int(210 + 45 * sig_sl)

                else:
                    # --- MODUS B: ZÜNDENDER PLASMAZYLINDER (Argon, N2, Helium oder Iridium) ---
                    if hat_iridium:
                        plasmon_mode = float(math.cos(r_rel * 7.5 * math.pi + euler_interferenz)**2) * math.exp(-0.8 * r_rel)
                        if ist_aerosol and not ist_iridium_platte:
                            opt_signal = plasmon_mode
                        elif ist_iridium_platte and not ist_aerosol:
                            opt_signal = (0.50 * bragg_val + 0.50 * plasmon_mode) * whittaker_faktor
                        else:
                            opt_signal = (0.40 * bragg_val + 0.60 * plasmon_mode)
                    else:
                        # Reines Bessel-Plasma für Standardgase
                        opt_signal = abs(euler_interferenz)

                    signal_final = zuend_grad * opt_signal

                    # Thermischer Farbverlauf (Violett -> Rotorange -> Weißglut im Fokus)
                    if signal_final < 0.35:
                        s_n = signal_final / 0.35
                        r_op, g_op, b_op = int(120 * s_n), int(20 * s_n), int(200 * s_n)
                    elif signal_final < 0.70:
                        s_n = (signal_final - 0.35) / 0.35
                        r_op, g_op, b_op = int(120 + 135 * s_n), int(20 + 130 * s_n), int(200 - 160 * s_n)
                    else:
                        s_n = (signal_final - 0.70) / 0.30
                        r_op, g_op, b_op = 255, int(150 + 105 * s_n), int(40 + 215 * s_n)

                # 4. Isometrische 3D-Zylinderhöhe (Wächst rein mit der Ionisation)
                px_3d = cx + pix_r * math.cos(pt["phi"])
                py_base = cy_3d + (pix_r * math.sin(pt["phi"])) * y_tilt
                z_hoehe = signal_final * h_zyl
                py_3d = py_base - z_hoehe

                self.canvas_disk_opt.create_rectangle(
                    px_3d - 1.5, py_3d - 1.5, px_3d + 1.5, py_3d + 1.5,
                    fill=f"#{r_op:02x}{g_op:02x}{b_op:02x}", outline=""
                )

    def _lese_aktuelle_regler(self):
        regler_werte = {k: float(v.get()) for k, v in self.entries.items()}
        if "oam_ell" in regler_werte:
            regler_werte["oam_ell"] = int(regler_werte["oam_ell"])
        regler_werte["material_typ"] = self.material_var.get()
        regler_werte["gas_typ"] = self.gas_var.get()
        regler_werte["highz_active"] = self.highz_var.get()
        regler_werte["eemd_active"] = self.eemd_var.get()
        regler_werte["platte_fest"] = self.platte_fest_var.get()
        return regler_werte

    def run_analysis(self):
        try:
            regler_werte = self._lese_aktuelle_regler()
            res = berechne_vollstaendiges_system_dynamisch(regler_werte)
            self.last_regler_werte = dict(regler_werte)
            self.last_sim_result = res
            
            for k, v in res["metrics"].items():
                if k in self.result_labels: 
                    self.result_labels[k].config(text=v)
            
            sig = res["signals"]
            n = len(sig["zeit"])
            step = max(1, n // 900)
            
            t_arr = sig["zeit"]
            t_min, t_max = t_arr[0], t_arr[-1]
            t_front = sig.get("T_FRONT", 0.5)

            # 1. Das neue Mapping: c1 enthält jetzt eine Liste mit BEIDEN Kurven (Joule & Induktion)
            channel_mapping = [
                (self.c1, [("joule", "#FF00FF"), ("induktion", "#00F5D4")]), # Pink = Joule, Cyan = Induktion
                (self.c2, [("radial_strom", "#00F5D4"), ("auslastung_sig", "#FF3366")]), # Pinke Kurve = Plastische Auslastung
                # Tangentialer Strom (Blau) UND Verdrängungsspannung (Gold/Gelb)
                (self.c3, [("tangential_strom", "#0077B6"), ("tangenzialer_spannung", "#FFD166"), ("e_cpass_sig", "#70E000")]),
                # Kanal 4: Temperatur (Gold), B_total (Blau), B_phi (Pink) und B_phonon (Neongrün)
                (self.c4, [
                    ("temperatur_sig", "#FFD166"), 
                    ("b_tesla_sig", "#4CC9F0"), 
                    ("b_phi_sig", "#F72585"), 
                    ("b_phonon_sig", "#70E000"),
                    ("oes_emission", "#E0AAFF")  # <--- Helles Violett für OES-Intensitätspeak
                ]),
                # Kanal 5: Drehzahl in U/min (Cyan) & Spontanes Drehmoment in Nm (Pink)
                (self.c5, [("drehzahl_rpm", "#00F5D4"), ("drehmoment_sig", "#FF00FF")])
            ]
            
            # 2. Zeichenschleife: Feste, ungequetschte Zeitachse t (Sekunden) + vertikales Autorange
            for idx, (canvas, curves) in enumerate(channel_mapping):
                canvas.update_idletasks()
                w = max(canvas.winfo_width(), 900)
                h = max(canvas.winfo_height(), 50)
                canvas.delete("all")
                
                # Waagerechte Null-Linie
                canvas.create_line(0, h/2, w, h/2, fill="#1F325C", dash=(2, 4))
                
                # Statt der gesamten Simulationszeit t_max nur das aktive Intervall plotten:
                # Zeigt ab kurz vor T_FRONT bis zum Abklingen des Hauptimpulses
                t_plot_min = max(0.0, t_front - 0.1)
                t_plot_max = min(t_arr[-1], t_front + 1.5)  # Konzentriert sich auf das dynamische Fenster
                delta_t_ges = max(1e-6, t_plot_max - t_plot_min)
                
                # Gestrichelte vertikale Doppler-Front-Linie (T_FRONT) an exakter Zeitposition
                if t_plot_min <= t_front <= t_plot_max:
                    x_front = ((t_front - t_plot_min) / delta_t_ges) * (w - 30) + 15
                    canvas.create_line(x_front, 0, x_front, h, fill="#FFD166", dash=(4, 4), width=1)
                    if idx == 0:
                        canvas.create_text(x_front + 4, 3, text=f"T_FRONT ({t_front:.2f}s)", anchor="nw", fill="#FFD166", font=("Consolas", 7))

                y_text_offset = 2
                for data_key, color in curves:
                    vals = np.array(sig[data_key], dtype=float)
                    vals = np.nan_to_num(vals, nan=0.0, posinf=0.0, neginf=0.0)
                    
                    local_n = len(vals)
                    if local_n == 0:
                        continue
                        
                    min_v, max_v = float(np.min(vals)), float(np.max(vals))
                    span = max_v - min_v

                    # Echte Min/Max-Werte oben rechts im Kanal anzeigen
                    info_text = f"{data_key}: [{min_v:.2e} .. {max_v:.2e}]"
                    canvas.create_text(w - 15, y_text_offset, text=info_text, anchor="ne", fill=color, font=("Consolas", 7, "bold"))
                    y_text_offset += 9

                    if span < 1e-12:
                        pts = [15, h / 2.0, w - 15, h / 2.0]
                    else:
                        mean_v = (min_v + max_v) / 2.0
                        pts = []
                        # Feste Schrittweite im Array, aber X-Position strikt nach t_arr[i]
                        step = max(1, local_n // 1200)
                        for i in range(0, local_n, step):
                            t_akt = t_arr[i]
                            # Punkte außerhalb des relevanten Fensters überspringen
                            if t_akt < t_plot_min or t_akt > t_plot_max:
                                continue
                            
                            x = ((t_akt - t_plot_min) / delta_t_ges) * (w - 30) + 15
                            y = (h / 2.0) - ((vals[i] - mean_v) / (span / 2.0)) * ((h - 12) / 2.0)
                            
                            if not math.isfinite(y):
                                y = h / 2.0
                            pts.extend([x, y])

                    if len(pts) >= 4:
                        canvas.create_line(pts, fill=color, width=2)

            self.zeichne_kreisdiagramme(res)

        except Exception as e:
            import traceback
            traceback.print_exc()
            messagebox.showerror("Fehler", f"Ein Fehler ist aufgetreten:\n{str(e)}")

    def open_lissajous_dashboard(self):
        try:
            from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg, NavigationToolbar2Tk

            akt_regler = self._lese_aktuelle_regler()
            if self.last_sim_result is None or self.last_regler_werte != akt_regler:
                self.run_analysis()
            if self.last_sim_result is None:
                return

            fig, meta = baue_lissajous_dioden_dashboard_fig(self.last_sim_result, self.last_regler_werte)

            if self._lissajous_win is not None and self._lissajous_win.winfo_exists():
                self._lissajous_win.destroy()

            win = tk.Toplevel(self.root)
            win.title("CPASS-NEGF Bilayer — Lissajous-Quadratur & Spin-Dioden-Analyse")
            win.configure(bg="#0B132B")
            win.geometry("1380x900")
            self._lissajous_win = win

            top_bar = tk.Frame(win, bg="#1C2541", bd=1, relief="ridge")
            top_bar.pack(fill="x", padx=10, pady=6)

            hp = meta["heyd_peak"]
            hd = meta["heyd_dark"]
            status_txt = (
                f"Heydemann Pulsmitte: a={hp['a_semi']:.4f}, b={hp['b_semi']:.4f}, a/b={hp['gain_ratio']:.4f}, "
                f"Skew={hp['phase_skew_deg']:+.3e}°, u0={hp['offset_u0']:+.4f}, eps_inf={hp['eps_inf']:.2e}   |   "
                f"Nachlauf-Kreis: eps_inf={hd['eps_inf']:.2e}   |   "
                f"Peak U_cpass={(meta['u_max_uv']/1e6 if meta['u_max_uv']>=1e6 else (meta['u_max_uv']/1e3 if meta['u_max_uv']>=1e3 else meta['u_max_uv'])):.2f} "f"{('V' if meta['u_max_uv']>=1e6 else ('mV' if meta['u_max_uv']>=1e3 else 'µV'))} (Hysterese {meta['gain_ec']:.2f}×)"
            )
            tk.Label(
                top_bar, text=status_txt, font=("Consolas", 9, "bold"),
                fg="#00F5D4", bg="#1C2541"
            ).pack(side="left", padx=10, pady=5)

            def _speichere_png():
                pfad = filedialog.asksaveasfilename(
                    parent=win,
                    title="Lissajous- & Dioden-Dashboard speichern",
                    defaultextension=".png",
                    initialfile="CPASS_Lissajous_Hysterese_Dashboard.png",
                    filetypes=[("PNG-Grafik", "*.png"), ("PDF-Vektorgrafik", "*.pdf")],
                )
                if pfad:
                    fig.savefig(pfad, dpi=160, facecolor=fig.get_facecolor())
                    messagebox.showinfo("Export erfolgreich", f"Dashboard gespeichert unter:\n{pfad}", parent=win)

            tk.Button(
                top_bar, text="💾 PNG / PDF SPEICHERN", font=("Consolas", 9, "bold"),
                bg="#0077B6", fg="white", padx=10, command=_speichere_png
            ).pack(side="right", padx=10, pady=4)

            canvas_mpl = FigureCanvasTkAgg(fig, master=win)
            canvas_mpl.draw()
            toolbar = NavigationToolbar2Tk(canvas_mpl, win, pack_toolbar=False)
            toolbar.update()
            toolbar.pack(side="bottom", fill="x", padx=10, pady=2)
            canvas_mpl.get_tk_widget().pack(fill="both", expand=True, padx=10, pady=4)

        except Exception as e:
            import traceback
            traceback.print_exc()
            messagebox.showerror("Fehler im Lissajous-Dashboard", f"Analysefenster konnte nicht geöffnet werden:\n{str(e)}")

def fuehre_gesamt_vertex_gate_aus(use_cache=True, json_out=""):
    """
    Startet das vereinigte Gesamt-Vertex-Gate (Planck 5H/Talbot/Band 1 + Tensor-Gate +
    alle 11 ROOT-Slots inkl. front_back_daempfung) direkt aus Spintronic.py OHNE PNG-Plot.
    """
    basis_dir = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    lhp_pfad = os.path.join(basis_dir, "Lissajous_Hysterese_Pruefung.py")
    if not os.path.isfile(lhp_pfad):
        raise FileNotFoundError(f"Lissajous_Hysterese_Pruefung.py nicht gefunden: {lhp_pfad}")

    if "Lissajous_Hysterese_Pruefung" in sys.modules:
        lhp_mod = sys.modules["Lissajous_Hysterese_Pruefung"]
    else:
        spec = importlib.util.spec_from_file_location("Lissajous_Hysterese_Pruefung", lhp_pfad)
        lhp_mod = importlib.util.module_from_spec(spec)
        sys.modules["Lissajous_Hysterese_Pruefung"] = lhp_mod
        spec.loader.exec_module(lhp_mod)

    rep = lhp_mod.execute_unified_vertex_gate(use_cache=use_cache)
    if json_out:
        os.makedirs(os.path.dirname(os.path.abspath(json_out)) or ".", exist_ok=True)
        with open(json_out, "w", encoding="utf-8") as fh:
            json.dump(rep, fh, indent=2, ensure_ascii=False)
    return rep


def _starte_cli():
    parser = argparse.ArgumentParser(
        description="Spintronic.py — Physik-Hauptkern, Step-Vertex-Collector & Gesamt-Vertex-Gate"
    )
    parser.add_argument(
        "--slot",
        default="",
        help="Headless-Lauf fuer Referenz-Profil (kobalt_50c | kryo_80K | dunkelfenster | oes_dunkelfenster | kobalt_monolith)",
    )
    parser.add_argument("--all-slots", action="store_true", help="Alle Referenz-Slots vorab berechnen und im Cache ablegen")
    parser.add_argument("--verify-vertex", action="store_true", help="Startet das gesamte Python-Vertex-Gate OHNE PNG-Erzeugung")
    parser.add_argument("--vertex-json", default="", help="Optionaler JSON-Ausgabepfad fuer --verify-vertex")
    parser.add_argument("--no-cache", action="store_true", help="Erzwingt Neuberechnung ohne Simulations-Cache")
    parser.add_argument("--clear-cache", action="store_true", help="Leert den lokalen Simulations-Cache (.cache_spintronic)")
    parser.add_argument("--list-signals", action="store_true", help="Gibt das vollstaendige SIGNAL_SCHEMA im Terminal aus")
    args = parser.parse_args()

    if args.list_signals:
        for k, (unit, desc) in SIGNAL_SCHEMA.items():
            print(f"  {k:22s} [{unit:16s}] : {desc}")
        return

    if args.clear_cache:
        n_del = leere_simulations_cache()
        print(f"[Cache geleert] {n_del} Dateien entfernt.")
        if not args.slot and not args.all_slots and not args.verify_vertex:
            return

    ziel_slots = list(REFERENCE_SLOT_PROFILES.keys()) if args.all_slots else ([args.slot] if args.slot else [])
    for sk in ziel_slots:
        cfg = {**hole_slot_regler(sk), "strict_vertex_assert": True}
        res = lade_oder_berechne_simulation(cfg, use_cache=(not args.no_cache))
        sig = res["signals"]
        sv = res.get("step_vertex_cert", {})
        print(
            f"[SPINTRONIC OK] {sk:18s} | Frames={len(sig['zeit']):4d} | "
            f"Peak U_cpass={res['max_u_cpass'] * 1e6:.2f} uV | "
            f"StepCert={sv.get('heydemann_mode', 'n/a')} (SolverCalls={sv.get('farkas_solver_calls', 0)}, "
            f"eta_5H={sv.get('peak_eta_airy_5h', 0.0):.4f})"
        )

    if args.verify_vertex:
        rep = fuehre_gesamt_vertex_gate_aus(use_cache=(not args.no_cache), json_out=args.vertex_json)
        sg = rep["sha256_guard"]
        print(
            f"[{rep['status']}] Spinmodul={sg['spinmodul_sha256'][:12]} | "
            f"Spintronic={sg['spintronic_sha256'][:12]} | Alle 11 ROOT-Slot-Bloecke ohne PNG verifiziert."
        )

if __name__ == "__main__":
    if len(sys.argv) > 1:
        _starte_cli()
    else:
        if not HAS_TKINTER:
            raise RuntimeError("Tkinter ist in dieser Umgebung nicht verfuegbar. Nutze --slot oder --all-slots fuer Headless-Betrieb.")
        root = tk.Tk()
        app = Controler(root)
        root.mainloop()
