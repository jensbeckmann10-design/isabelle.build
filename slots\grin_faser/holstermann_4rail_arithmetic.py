#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
SCHRITT 3 VON 4 — ANALOGER 4-SCHIENEN-RECHEN- & HOLSTERMANN-ReLU-COMPILER
Datei: holstermann_4rail_arithmetic.py

Setzt ausschliesslich auf dem AC-gekoppelten 4-Schienen-Lock-in-Bus
(FourRailLockinBus + CoIrQuartzStripNode aus co_ir_strip_node_standalone.py) sowie dem
rationalen Farkas-Zertifikatsloeser aus Planck.py auf — kalibriert auf
denselben realen Duennschicht-Streifentyp (Standard: magnetfreies 1.0-nm- bzw.
0.95-nm-Sputter-Co / 4.0-nm-Ir auf Z-Cut-D-Quarz mit +-1 % Dickenstreuung,
ohne heimlichen Rueckgriff auf 10-nm-Epitaxiekurven).

Trennt strikt zwischen:
  A. EIN-TAKT-OPERATIONEN (clock_cycles = 1 auf 4 physischen Streifen S_1..S_4):
     1. Diodenkruemmung sigma_h(x) ~ x^2 (Holstermann Lemma 6.2) aus der
        2. Harmonischen inkl. rationalem Farkas-Zertifikat ueber Q.
     2. 4-Quadranten-Multiplikation x * y = [(x+y)^2 - (x-y)^2] / 4 (Lemma 6.3)
        auf Streifen 0 (m_z=+1 -> S_1) und Streifen 1 (m_z=-1 -> S_2) mit
        Beth-Null-Kontrolle (S_3) und OES-Boltzmann-/g_cal-Normierung (S_4).
     3. Einer einzelnen (3+1)-Kachel auf Holstermanns Abb.-1-Zielkurve h(x)
        inkl. Farkas-Beweis Breite 3 (eps_W3 < 0.008) vs. Breite 2 (eps_W2 = 6/13).
     4. Ein-Takt-Schwellen- & Reinheitsabgriff (ein_takt_4schienen_schwellen_abgriff)
        als direkte Hardware-Schnittstelle fuer Schritt 4 (tensor_mbob_4rail_analyzer.py).

  B. ZEITMULTIPLEXTEN MEHR-TAKT-OPERATIONEN (clock_cycles > 1 mit Bus-Puffer):
     5. Holstermanns 4-Schienen-Additiv-Summierer (Theorem 1.12): Direkte
        Knick-Akkumulation auf Halteschiene S_3 (2 Knicke/Takt ueber S_1, S_2
        + S_4-g_cal-Driftkorrektur) ohne Funktionsverschachtelung.
     6. Konstruktiver Breite-3-Kompositions-Compiler (Theorem 1.11, Fall 1.1,
        1.2 & Fall 2): Faltet beliebige 1D-PWA-Funktionen in L seriell
        getaktete (3+1)-Kacheln.
     7. Gepuffertes Newman-Rational-ReLU R_n(x) (Lemma 6.4/6.5 & Theorem 1.18)
        auf der realen Sputter-Spin-Diode inkl. 2.-Harmonische-Kruemmungstrim
        und exakter Taktbilanz (R_9: 45 Breite-8-Schichten / 87 Lock-in-Takte).

Arbeitet strikt lesend (SHA-256-ueberwacht) auf Spinmodul.py, Planck.py und
co_ir_strip_node_standalone.py.
=============================================================================
"""

import argparse
import datetime
from fractions import Fraction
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
    if isinstance(kandidaten, str):
        kandidaten = (kandidaten,)
    basis = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    p1 = os.path.dirname(basis)
    p2 = os.path.dirname(p1)
    for d in (basis, os.getcwd(), p1, p2):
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


BELL_CODE_TO_STATE = {
    (0, 1, 0): "Psi_plus_Beth",
    (0, 0, 1): "Psi_minus_Beth",
    (0, 0, 0): "Beth_Gemisch",
    (1, 1, 0): "Phi_plus_Hel",
    (1, 0, 1): "Phi_minus_Hel",
    (1, 0, 0): "Hel_Gemisch",
}

SUPERDENCE_BITS_BY_BELL = {
    "Phi_plus_Hel":   (0, 0),
    "Psi_plus_Beth":  (0, 1),
    "Phi_minus_Hel":  (1, 0),
    "Psi_minus_Beth": (1, 1),
}


# =============================================================================
# 1. STUECKWEISE AFFINE 1D-FUNKTIONEN: THEOREM 1.12 (4-RAIL) VS. THEOREM 1.11 (W=3)
# =============================================================================
def eval_pwa_1d(pwa: dict, x):
    """Exakte Auswertung einer stueckweise affinen 1D-Zielfunktion f(x)."""
    x_arr = np.asarray(x, dtype=float)
    scalar = x_arr.ndim == 0
    x_1d = np.atleast_1d(x_arr)
    xs, ys = list(pwa["xs"]), list(pwa["ys"])
    a_l, a_r = float(pwa["a_left"]), float(pwa["a_right"])
    if len(xs) == 0:
        out = float(pwa["y0"]) + a_l * (x_1d - float(pwa["x0"]))
        return float(out[0]) if scalar else out.reshape(x_arr.shape)

    out = np.empty_like(x_1d)
    m_l = x_1d < xs[0]
    out[m_l] = ys[0] + a_l * (x_1d[m_l] - xs[0])
    for idx in range(len(xs) - 1):
        m_m = (x_1d >= xs[idx]) & (x_1d < xs[idx + 1])
        sl = (ys[idx + 1] - ys[idx]) / (xs[idx + 1] - xs[idx])
        out[m_m] = ys[idx] + sl * (x_1d[m_m] - xs[idx])
    m_r = x_1d >= xs[-1]
    out[m_r] = ys[-1] + a_r * (x_1d[m_r] - xs[-1])
    return float(out[0]) if scalar else out.reshape(x_arr.shape)


def _pwa_slopes(pwa: dict) -> list[float]:
    xs, ys = pwa["xs"], pwa["ys"]
    return (
        [float(pwa["a_left"])]
        + [float((ys[i + 1] - ys[i]) / (xs[i + 1] - xs[i])) for i in range(len(xs) - 1)]
        + [float(pwa["a_right"])]
    )


def zerlege_pwa_in_4schienen_knicksumme_thm1_12(pwa: dict) -> dict:
    """
    Holstermann Theorem 1.12 (Breite >= 4 / 4-Schienen-Akkumulator S_3):
    Zerlegt f(x) ohne Funktionsverschachtelung in gerichtete ReLU-Knicke auf S_1 (+) und S_2 (-).
    """
    xs, ys = list(pwa["xs"]), list(pwa["ys"])
    slopes = _pwa_slopes(pwa)
    if len(xs) == 0:
        return {"x0": float(pwa["x0"]), "y0": float(pwa["y0"]), "a_left": slopes[0], "pos_knots": [], "neg_knots": []}

    pos_knots, neg_knots = [], []
    for j, xi in enumerate(xs):
        da = slopes[j + 1] - slopes[j]
        if da > 1e-14:
            pos_knots.append((float(xi), float(da)))
        elif da < -1e-14:
            neg_knots.append((float(xi), float(abs(da))))
    return {"x0": float(xs[0]), "y0": float(ys[0]), "a_left": slopes[0], "pos_knots": pos_knots, "neg_knots": neg_knots}


def _baue_breite3_einzelschicht(pwa: dict) -> dict:
    """Basisfall L = 1 aus Holstermann Theorem 1.11 (<= 3 Regionen -> 1 Kachel der Breite 3)."""
    xs, ys = list(pwa["xs"]), list(pwa["ys"])
    sl = _pwa_slopes(pwa)
    if len(xs) == 0:
        x1, y1, x2, a1, a2, a3 = pwa["x0"], pwa["y0"], pwa["x0"] + 1.0, sl[0], sl[0], sl[0]
    elif len(xs) == 1:
        x1, y1, x2, a1, a2, a3 = xs[0], ys[0], xs[0] + 1.0, sl[0], sl[1], sl[1]
    else:
        x1, y1, x2, a1, a2, a3 = xs[0], ys[0], xs[1], sl[0], sl[1], sl[2]
    sgn = lambda v: 0.0 if abs(v) < 1e-15 else (1.0 if v > 0.0 else -1.0)
    return {
        "bias": float(y1),
        "neurons": [
            (-sgn(a1) * abs(a1), -1.0, float(x1)),
            (sgn(a2) * abs(a2), 1.0, -float(x1)),
            (sgn(a3 - a2) * abs(a3 - a2), 1.0, -float(x2)),
        ],
    }


def _reduziere_pwa_schritt_thm1_11(f_pwa: dict):
    """Induktionsschritt f = g o h aus Holstermann Theorem 1.11 (Fall 1.1, 1.2 & Fall 2)."""
    xs, ys = list(f_pwa["xs"]), list(f_pwa["ys"])
    m_bp = len(xs)
    k_reg = m_bp + 1
    a = [None] + _pwa_slopes(f_pwa)
    x = [None] + xs
    y0 = math.inf if a[1] < -1e-14 else (-math.inf if a[1] > 1e-14 else ys[0])
    yk = -math.inf if a[k_reg] < -1e-14 else (math.inf if a[k_reg] > 1e-14 else ys[-1])
    y = [y0] + ys + [yk]

    if abs(a[1]) <= 1e-14:
        return (
            {"xs": xs[1:], "ys": ys[1:], "a_left": a[2], "a_right": a[k_reg], "x0": xs[0], "y0": ys[0]},
            {"xs": [x[1]], "ys": [x[1]], "a_left": 0.0, "a_right": 1.0},
            "Case_1.2_left_flat",
        )
    if abs(a[k_reg]) <= 1e-14:
        return (
            {"xs": xs[:-1], "ys": ys[:-1], "a_left": a[1], "a_right": a[k_reg - 1], "x0": xs[-1], "y0": ys[-1]},
            {"xs": [x[m_bp]], "ys": [x[m_bp]], "a_left": 1.0, "a_right": 0.0},
            "Case_1.2_right_flat",
        )
    for i in range(1, m_bp):
        if abs(a[i + 1]) <= 1e-14:
            dx = x[i + 1] - x[i]
            return (
                {"xs": xs[:i] + [xv - dx for xv in xs[i + 1:]], "ys": ys[:i] + ys[i + 1:], "a_left": a[1], "a_right": a[k_reg]},
                {"xs": [x[i], x[i + 1]], "ys": [x[i], x[i]], "a_left": 1.0, "a_right": 1.0},
                "Case_1.2_interior_flat",
            )

    if a[1] * a[2] > 0:
        return (
            {"xs": xs[1:], "ys": ys[1:], "a_left": a[2], "a_right": a[k_reg]},
            {"xs": [x[1]], "ys": [x[1]], "a_left": a[1] / a[2], "a_right": 1.0},
            "Case_1.1_left_monotone",
        )
    if a[k_reg - 1] * a[k_reg] > 0:
        return (
            {"xs": xs[:-1], "ys": ys[:-1], "a_left": a[1], "a_right": a[k_reg - 1]},
            {"xs": [x[m_bp]], "ys": [x[m_bp]], "a_left": 1.0, "a_right": a[k_reg] / a[k_reg - 1]},
            "Case_1.1_right_monotone",
        )
    for i in range(2, m_bp):
        if a[i] * a[i + 1] > 0:
            x_hat = x[i - 1] + (y[i + 1] - y[i - 1]) / a[i + 1]
            sh = x_hat - x[i + 1]
            return (
                {"xs": xs[:i - 1] + [xv + sh for xv in xs[i:]], "ys": ys[:i - 1] + ys[i:], "a_left": a[1], "a_right": a[k_reg]},
                {"xs": [x[i - 1], x[i]], "ys": [x[i - 1], x[i - 1] + (a[i] / a[i + 1]) * (x[i] - x[i - 1])], "a_left": 1.0, "a_right": 1.0},
                "Case_1.1_interior_monotone",
            )

    for i in range(1, m_bp):
        if (y[i - 1] <= y[i + 1] <= y[i] <= y[i + 2]) or (y[i - 1] >= y[i + 1] >= y[i] >= y[i + 2]):
            if i + 2 <= m_bp:
                sc = a[i + 2] / a[i]
                x_hat = x[i] + (a[i + 1] / a[i]) * (x[i + 1] - x[i]) + sc * (x[i + 2] - x[i + 1])
                g_pwa = {
                    "xs": xs[:i - 1] + [x_hat + sc * (xv - x[i + 2]) for xv in xs[i + 1:]],
                    "ys": ys[:i - 1] + ys[i + 1:],
                    "a_left": a[1],
                    "a_right": a[k_reg] * (a[i] / a[i + 2]),
                }
                h_pwa = {
                    "xs": [x[i], x[i + 1]],
                    "ys": [x[i], x[i] + (a[i + 1] / a[i]) * (x[i + 1] - x[i])],
                    "a_left": 1.0,
                    "a_right": sc,
                }
                return g_pwa, h_pwa, "Case_2_zigzag_fold_2regions"
            sc = a[k_reg] / a[i]
            g_pwa = {"xs": xs[:i - 1], "ys": ys[:i - 1], "a_left": a[1], "a_right": a[i], "x0": x[i], "y0": y[i]}
            h_pwa = {
                "xs": [x[i], x[i + 1]],
                "ys": [x[i], x[i] + (a[i + 1] / a[i]) * (x[i + 1] - x[i])],
                "a_left": 1.0,
                "a_right": sc,
            }
            return g_pwa, h_pwa, "Case_2_tail_fold_2regions"

    raise RuntimeError("Theorem 1.11 Verzweigung nicht erreicht.")


def kompiliere_pwa_in_breite3_kaskade(f_pwa: dict):
    """Kompiliert eine 1D-PWA-Funktion in L Breite-3-Kacheln (Theorem 1.11)."""
    h_layers, cases_used = [], []
    curr = f_pwa
    while len(curr["xs"]) + 1 > 3:
        curr, h_step, c_tag = _reduziere_pwa_schritt_thm1_11(curr)
        h_layers.append(h_step)
        cases_used.append(c_tag)
    chain = h_layers + [curr]
    return [_baue_breite3_einzelschicht(p) for p in chain], cases_used


# =============================================================================
# 2. HARDWARE-RECHENEINHEIT AUF DEM 4-SCHIENEN-LOCK-IN-BUS (SCHRITT 3)
# =============================================================================
class FourRailArithmeticUnit:
    """
    Analoge 4-Schienen-Arithmetik- & ReLU-Einheit auf Basis einer echten
    FourRailLockinBus-Instanz (4 physische Co/Ir-Streifen auf Z-Cut-Quarz):
      - Streifen 0 (m_z = +1) -> Schiene S_1 (Vorwaerts / + Zweig)
      - Streifen 1 (m_z = -1) -> Schiene S_2 (Gegenpol  / - Zweig)
      - Streifen 2 (m_z = +1) -> Schiene S_3 (3. Kachel-Neuron / Beth- & Summenhalteschiene)
      - Streifen 3 (m_z = +1) -> Schiene S_4 (OES-Boltzmann-Spotwaechter & g_cal-Referenz)
    """

    def __init__(
        self,
        bus,
        csn_mod,
        pl_mod,
        alpha_dT_K: float = 14.0,
        h_quad_K: float = 2.0,
        h_newman_K: float = 0.01,
    ):
        if len(bus.strips) != 4:
            raise ValueError("FourRailArithmeticUnit erwartet genau 4 physische Streifen am Bus.")
        if bus.strips[0].m_z != +1 or bus.strips[1].m_z != -1:
            raise ValueError("Streifen 0 muss m_z=+1 (S_1) und Streifen 1 m_z=-1 (S_2) besitzen.")
        self.bus = bus
        self.csn = csn_mod
        self.pl = pl_mod
        self.sm = bus.sm

        self.alpha_dT_K = float(alpha_dT_K)
        self.h_quad_K = float(h_quad_K)
        self.h_newman_K = float(h_newman_K)
        self.mu_L_op_mev = float(bus.strips[0].dc_arbeitspunkt(bus.i_dc_mA)["mu_L_mev"])
        self.t_wait_ms = float(bus.bus_cfg["t_wait_ms"])
        self.min_cycle_settling_ms = 3.0 * self.t_wait_ms  # 3 Phasen (Beth, 45 deg, 135 deg)
        self.lockin_cycle_s = 1.0 / max(1e-6, float(bus.bus_cfg["lockin_bw_hz"]))

        # Parameterfreie elektronisch-phononische Schwellenschaerfe des aktiven Streifens
        st0 = bus.strips[0]
        self.beta_phys_threshold = float(st0.solver.t_mev / st0.solver.cutoff_mev)

        # Einmalige 2.-Harmonische-Werkskalibrierung auf genau DIESER Streifenbank (kein 10-nm-Fallback!)
        ref0 = self.bus.messe_dioden_kruemmung_2harm_uV(
            0, 1.0, alpha_dT_K=self.alpha_dT_K, h_dT_K=self.h_quad_K, mu_L_mev=self.mu_L_op_mev
        )
        ref1 = self.bus.messe_dioden_kruemmung_2harm_uV(
            1, 1.0, alpha_dT_K=self.alpha_dT_K, h_dT_K=self.h_quad_K, mu_L_mev=self.mu_L_op_mev
        )
        self.ref_curv_s0_uV = float(ref0["diff2_quad_uV"])  # < 0 fuer m_z=+1
        self.ref_curv_s1_uV = float(ref1["diff2_quad_uV"])  # > 0 fuer m_z=-1
        assert abs(self.ref_curv_s0_uV) > 1e-3 and (self.ref_curv_s0_uV * self.ref_curv_s1_uV) < 0.0

        # Chebyshev-AC-Surrogat auf den realen Streifen 0 (+1) und 1 (-1) + 2.-Harmonische-Trim
        self._poly_s0, self.rho0_s0_uV, self.d1_s0_uV_K, self.d2_s0_uV_K2, self.surr_err_s0_uV = (
            self._baue_streifen_chebyshev_surrogat(0)
        )
        self._poly_s1, self.rho0_s1_uV, self.d1_s1_uV_K, self.d2_s1_uV_K2, self.surr_err_s1_uV = (
            self._baue_streifen_chebyshev_surrogat(1)
        )
        self.g_trim_2harm_s1_surr = abs(self.d2_s0_uV_K2) / max(1e-18, abs(self.d2_s1_uV_K2))
        assert max(self.surr_err_s0_uV, self.surr_err_s1_uV) < 1e-10

    def _baue_streifen_chebyshev_surrogat(self, strip_idx: int, span_K: float = 2.0):
        st = self.bus.strips[strip_idx]
        t0_k = float(st.cfg["t_sink_K"]) + 8.0
        l_act = float(st.cfg["spot_diam_m"]) * 6.0
        st.solver.alpha = 5.0
        ac_gain = self.bus.ac_gain_per_strip[strip_idx]
        g_trim = self.bus.g_trim_per_strip[strip_idx]
        mu_l = float(st.dc_arbeitspunkt(self.bus.i_dc_mA)["mu_L_mev"])

        def _eval_ac_uV(dT_val: float) -> float:
            t_l = max(20.0, t0_k - 0.5 * dT_val)
            t_r = max(20.0, t0_k + 0.5 * dT_val)
            res = st.solver.loese_selbstkonsistentes_system(
                T_L=t_l, T_R=t_r, mu_L=mu_l, ed_shift=st.eps_d_mev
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

        c_center = _eval_ac_uV(self.alpha_dT_K)
        cheb_u = np.cos(np.pi * np.arange(17) / 16.0)
        d_nodes = span_K * cheb_u
        drho = np.array([_eval_ac_uV(self.alpha_dT_K + float(d)) - c_center for d in d_nodes])
        poly = np.polyfit(d_nodes, drho, 10)
        poly[-1] = 0.0
        chk_err = max(
            abs(float(np.polyval(poly, d)) - (_eval_ac_uV(self.alpha_dT_K + float(d)) - c_center))
            for d in np.linspace(-span_K, span_K, 7)
        )
        return poly, c_center, float(poly[-2]), 2.0 * float(poly[-3]), chk_err

    def _takt_telemetrie(self, mode_tag: str, clock_cycles: int, active_strips: int) -> dict:
        return {
            "execution_mode": mode_tag,
            "clock_cycles": int(clock_cycles),
            "active_strips_per_cycle": int(active_strips),
            "min_settling_latency_ms": round(int(clock_cycles) * self.min_cycle_settling_ms, 3),
            "lockin_1Hz_latency_s": round(int(clock_cycles) * self.lockin_cycle_s, 3),
        }

    def _messe_schiene4_pilot(
        self, gamma_env: float = 1.0, seebeck_extra_uV: float = 0.0, rng: np.random.Generator | None = None
    ) -> dict:
        """Misst Schiene S_4 (Streifen 3) zur OES-Spot-Ueberwachung und multiplikativen g_cal-Normierung."""
        p_s4 = self.bus.messe_streifen_3phasen_lockin(
            3, ell=+1, sam_s3=+1.0, mult_drift_factor=float(gamma_env),
            seebeck_extra_uV=seebeck_extra_uV, rng=rng,
        )
        s4_abs_uV = abs(p_s4["v_dualpol_uV"])
        guard_uV = float(self.bus.bus_cfg["mz_collapse_guard_min"]) * self.bus.u_hel_ref_uV
        g_cal = self.csn.millikan_g_cal(self.bus.u_hel_ref_uV, s4_abs_uV, guard_min=guard_uV)
        oes = self.csn.messe_quarz_spot_stokes_antistokes(
            self.sm,
            t_spot_true_K=p_s4["t_spot_true_K"],
            gamma_opt_drift=max(1e-9, s4_abs_uV / max(1e-12, self.bus.u_hel_ref_uV)),
            dE_phonon_mev=float(self.bus.bus_cfg["quartz_raman_mode_mev"]),
            verify_sputter_oes_anchor=False,
        )
        return {
            "g_cal": g_cal,
            "s4_abs_uV": s4_abs_uV,
            "t_spot_oes_K": oes["t_spot_oes_K"],
            "oes_err_K": oes["abs_err_K"],
        }

    # -------------------------------------------------------------------------
    # A. EIN-TAKT-OPERATIONEN (clock_cycles == 1 AUF 4 PHYSISCHEN STREIFEN)
    # -------------------------------------------------------------------------
    def ein_takt_dioden_quadrierer(
        self,
        x: float,
        gamma_env: float = 1.0,
        seebeck_extra_uV: float = 0.0,
        rng: np.random.Generator | None = None,
    ) -> dict:
        """Ein-Takt-Diodenkruemmung sigma_h(x) ~ x^2 (Lemma 6.2) auf Streifen 0 (S_1) + S_4."""
        s4 = self._messe_schiene4_pilot(gamma_env=gamma_env, seebeck_extra_uV=seebeck_extra_uV, rng=rng)
        curv = self.bus.messe_dioden_kruemmung_2harm_uV(
            0, float(x), alpha_dT_K=self.alpha_dT_K, h_dT_K=self.h_quad_K, mu_L_mev=self.mu_L_op_mev
        )
        noise_2h_uV = 0.0
        if rng is not None:
            sig_n = math.hypot(self.bus.strips[0].v_noise_trans_rms_V * 1e6, self.bus.amp_noise_uV_rms) * 0.05
            noise_2h_uV = float(rng.normal(0.0, sig_n))

        raw_d2_uV = float(gamma_env) * float(curv["diff2_quad_uV"]) + noise_2h_uV
        cal_d2_uV = self.csn.pass1_i_red_true(s4["g_cal"], 1.0, raw_d2_uV, 1.0)
        sq_est = cal_d2_uV / self.ref_curv_s0_uV
        return {
            **self._takt_telemetrie("SINGLE_CLOCK_4RAIL", clock_cycles=1, active_strips=2),
            "x_in": float(x),
            "sigma_h_square": float(sq_est),
            "exact_square": float(x) ** 2,
            "abs_err": abs(float(sq_est) - (float(x) ** 2)),
            "quad_signal_nV": round(abs(cal_d2_uV) * 1e3, 4),
            "t_spot_oes_K": round(s4["t_spot_oes_K"], 4),
        }

    def zertifiziere_ein_takt_dioden_quadrierer_farkas(self) -> dict:
        """Rationales Farkas-Zertifikat ueber Q fuer sigma_h(u) ~ c0 + c2 * u^2 auf [-1, 1]."""
        us = np.linspace(-1.0, 1.0, 17)
        ys = np.array([self.ein_takt_dioden_quadrierer(float(u))["sigma_h_square"] for u in us])
        scale = 10_000_000
        M_rows, rhs = [], []
        for uv, yv in zip(us, ys):
            uq = Fraction(int(round(float(uv) * 1000)), 1000)
            yq = Fraction(int(round(float(yv) * scale)), scale)
            row = [Fraction(1), uq * uq]
            M_rows.extend([row, [-v for v in row]])
            rhs.extend([yq, -yq])
        c_opt, eps_q, wit = self.pl.loese_exaktes_farkas_zertifikat(M_rows, rhs)
        assert float(eps_q) < 1e-5
        return {
            "c0_offset_float": float(c_opt[0]),
            "c2_quad_slope_float": float(c_opt[1]),
            "eps_sq_q": f"{eps_q.numerator}/{eps_q.denominator}",
            "eps_sq_float": float(eps_q),
            "farkas_witness_count": len(wit),
        }

    def ein_takt_4quadranten_multiplizierer(
        self,
        x: float,
        y: float,
        gamma_env: float = 1.0,
        seebeck_extra_uV: float = 0.0,
        rng: np.random.Generator | None = None,
    ) -> dict:
        """
        Ein-Takt-4-Quadranten-Multiplikation x * y (Lemma 6.3) auf allen 4 Schienen:
        S_1 (+m_z, u_+), S_2 (-m_z, u_- mit +-1% realer Dicke), S_3 (Beth-Null), S_4 (OES/g_cal).
        """
        u_sum = 0.5 * (float(x) + float(y))
        u_dif = 0.5 * (float(x) - float(y))

        s4 = self._messe_schiene4_pilot(gamma_env=gamma_env, seebeck_extra_uV=seebeck_extra_uV, rng=rng)
        s3_beth = self.bus.messe_streifen_3phasen_lockin(
            2, ell=+1, sam_s3=-1.0, mult_drift_factor=float(gamma_env),
            seebeck_extra_uV=seebeck_extra_uV, rng=rng,
        )
        c0 = self.bus.messe_dioden_kruemmung_2harm_uV(
            0, u_sum, alpha_dT_K=self.alpha_dT_K, h_dT_K=self.h_quad_K, mu_L_mev=self.mu_L_op_mev
        )
        c1 = self.bus.messe_dioden_kruemmung_2harm_uV(
            1, u_dif, alpha_dT_K=self.alpha_dT_K, h_dT_K=self.h_quad_K, mu_L_mev=self.mu_L_op_mev
        )

        n0_uV, n1_uV = 0.0, 0.0
        if rng is not None:
            sig_n = math.hypot(self.bus.strips[0].v_noise_trans_rms_V * 1e6, self.bus.amp_noise_uV_rms) * 0.05
            n0_uV = float(rng.normal(0.0, sig_n))
            n1_uV = float(rng.normal(0.0, sig_n))

        s1_quad_uV = float(gamma_env) * float(c0["diff2_quad_uV"]) + n0_uV
        s2_quad_uV = float(gamma_env) * float(c1["diff2_quad_uV"]) + n1_uV
        sum_cal_uV = self.csn.pass1_i_red_true(s4["g_cal"], 1.0, s1_quad_uV + s2_quad_uV, 1.0)
        xy_est = sum_cal_uV / self.ref_curv_s0_uV
        xy_true = float(x) * float(y)

        return {
            **self._takt_telemetrie("SINGLE_CLOCK_4RAIL", clock_cycles=1, active_strips=4),
            "x_in": float(x),
            "y_in": float(y),
            "xy_est": float(xy_est),
            "xy_true": xy_true,
            "abs_err": abs(float(xy_est) - xy_true),
            "s3_beth_null_residual_uV": float(s3_beth["v_dualpol_uV"]),
            "t_spot_oes_K": round(s4["t_spot_oes_K"], 4),
        }

    def _ein_takt_weiche_schwelle(self, z):
        b = self.beta_phys_threshold
        z_arr = np.asarray(z, dtype=float)
        out = np.where(b * z_arr > 40.0, z_arr, np.log1p(np.exp(np.clip(b * z_arr, -40.0, 40.0))) / b)
        return float(out) if np.ndim(z) == 0 else out

    def zertifiziere_ein_takt_breite3_vs_breite2_farkas(self) -> dict:
        """
        Zertifiziert in 1 Takt (ohne 45-schichtiges R_9!) Holstermanns Abb.-1-Zielkurve h(x)
        auf 3 aktiven Co/Ir-Streifen (+ S_4-Pilot) gegen den Breite-2-Flaschenhals (I_DC,3 = 0).
        """
        xs = np.linspace(0.0, 1.0, 21)
        h_target = (
            1.0
            - np.maximum(0.0, 1.0 - 3.0 * xs)
            - np.maximum(0.0, 3.0 * xs - 1.0)
            + np.maximum(0.0, 6.0 * xs - 4.0)
        )
        b1 = self._ein_takt_weiche_schwelle(1.0 - 3.0 * xs)
        b2 = self._ein_takt_weiche_schwelle(3.0 * xs - 1.0)
        b3 = self._ein_takt_weiche_schwelle(6.0 * xs - 4.0)

        scale = 100_000
        M_w3, M_w2, rhs = [], [], []
        for k in range(len(xs)):
            f1 = Fraction(int(round(float(b1[k]) * scale)), scale)
            f2 = Fraction(int(round(float(b2[k]) * scale)), scale)
            f3 = Fraction(int(round(float(b3[k]) * scale)), scale)
            yq = Fraction(int(round(float(h_target[k]) * scale)), scale)
            r3 = [Fraction(1), f1, f2, f3]
            r2 = [Fraction(1), f1, f2]
            M_w3.extend([r3, [-v for v in r3]])
            M_w2.extend([r2, [-v for v in r2]])
            rhs.extend([yq, -yq])

        c_w3, eps_w3, wit_w3 = self.pl.loese_exaktes_farkas_zertifikat(M_w3, rhs)
        c_w2, eps_w2, wit_w2 = self.pl.loese_exaktes_farkas_zertifikat(M_w2, rhs)
        cw3_f = [float(c) for c in c_w3]
        cw2_f = [float(c) for c in c_w2]
        y_fit_w3_math = cw3_f[0] + cw3_f[1] * b1 + cw3_f[2] * b2 + cw3_f[3] * b3
        y_fit_w2_math = cw2_f[0] + cw2_f[1] * b1 + cw2_f[2] * b2

        W_tile = np.array(
            [[cw3_f[1],  0.0,       cw3_f[3], 0.0],
             [0.0,      -cw3_f[2],  0.0,      0.0],
             [0.0,       0.0,       0.0,      0.0],
             [0.0,       0.0,       0.0,      1.0]],
            dtype=float,
        )
        y_bus_1takt = []
        for k in range(len(xs)):
            s_in = [
                {"ell": +1, "s3": +1.0, "scale": float(b1[k])} if b1[k] > 1e-12 else {"ell": +1, "s3": -1.0, "scale": 1.0},
                {"ell": +1, "s3": +1.0, "scale": float(b2[k])} if b2[k] > 1e-12 else {"ell": +1, "s3": -1.0, "scale": 1.0},
                {"ell": +1, "s3": +1.0, "scale": float(b3[k])} if b3[k] > 1e-12 else {"ell": +1, "s3": -1.0, "scale": 1.0},
                {"ell": +1, "s3": +1.0, "scale": 1.0},
            ]
            bo = self.bus.messe_4schienen_zyklus(s_in, routing_W_4xN=W_tile, gamma_env=0.68, seebeck_extra_uV=75.0)
            y_bus_1takt.append(cw3_f[0] + bo["s1_plus_s2"])

        y_bus_arr = np.array(y_bus_1takt, dtype=float)
        bus_vs_farkas_diff = float(np.max(np.abs(y_bus_arr - y_fit_w3_math)))
        bus_max_target_err = float(np.max(np.abs(y_bus_arr - h_target)))
        assert float(eps_w3) < 0.01 and float(eps_w2) > 0.40 and bus_vs_farkas_diff < 1e-4

        return {
            **self._takt_telemetrie("SINGLE_CLOCK_4RAIL", clock_cycles=1, active_strips=4),
            "beta_phys_t_over_hw0": round(self.beta_phys_threshold, 6),
            "weights_w3_float": [round(v, 6) for v in cw3_f],
            "eps_w3_q": f"{eps_w3.numerator}/{eps_w3.denominator}",
            "eps_w3_float": round(float(eps_w3), 6),
            "farkas_witness_count_w3": len(wit_w3),
            "eps_w2_bottleneck_q": f"{eps_w2.numerator}/{eps_w2.denominator}",
            "eps_w2_bottleneck_float": round(float(eps_w2), 6),
            "farkas_witness_count_w2": len(wit_w2),
            "improvement_factor_w3_over_w2": round(float(eps_w2 / eps_w3), 2),
            "live_4rail_bus_vs_farkas_diff": bus_vs_farkas_diff,
            "live_4rail_bus_max_target_err": round(bus_max_target_err, 6),
            "_curves": {"xs": xs, "h_target": h_target, "y_bus_w3": y_bus_arr, "y_fit_w2": y_fit_w2_math},
        }

    def ein_takt_4schienen_schwellen_abgriff(self, rails_or_cycle, rails_raw_uV=None) -> dict:
        """
        Oeffentlicher Ein-Takt-Schwellen- & Reinheitsabgriff fuer Schritt 4
        (tensor_mbob_4rail_analyzer.py) — komplett ohne 45-schichtiges Software-R_9!
        """
        if isinstance(rails_or_cycle, dict):
            r_norm = [float(v) for v in rails_or_cycle["rails_norm"]]
            r_raw = [float(v) for v in rails_or_cycle.get("rails_raw_uV", r_norm)]
        else:
            r_norm = [float(v) for v in rails_or_cycle]
            r_raw = [float(v) for v in (r_norm if rails_raw_uV is None else rails_raw_uV)]

        s1, s2, s3, s4 = r_norm
        w_so = s1 + s2      # Pullback vor M_bob: <sigma_x (x) sigma_x> = <W_SO>
        z_par = s1 - s2     # Pullback vor M_bob: <sigma_z (x) sigma_z>
        y_neg = s3          # Pullback vor M_bob: <-sigma_y (x) sigma_y>

        clip01 = lambda u: float(np.clip(u, 0.0, 1.0))
        a1_hel = clip01(0.5 * (1.0 + z_par))
        a2_wp = clip01(+w_so)
        a3_wm = clip01(-w_so)

        code_3bit = (1 if a1_hel >= 0.5 else 0, 1 if a2_wp >= 0.5 else 0, 1 if a3_wm >= 0.5 else 0)
        decoded_state = BELL_CODE_TO_STATE.get(code_3bit, "UNBEKANNT")
        superdence_bits = SUPERDENCE_BITS_BY_BELL.get(decoded_state, None)

        concurrence_cal = clip01(a2_wp + a3_wm)
        denom_raw = abs(r_raw[0] - r_raw[1])
        single_shot_ratio = clip01(abs(r_raw[0] + r_raw[1]) / denom_raw) if denom_raw > 1e-12 else 0.0

        sigma_h_conc = self.ein_takt_dioden_quadrierer(concurrence_cal)["sigma_h_square"]
        purity_subspace = 0.5 * (1.0 + clip01(sigma_h_conc))

        p_basis = np.clip(self.bus.rekonstruiere_4basis_gewichte(r_norm), 0.0, 1.0)
        purity_rank4 = float(
            np.clip(sum(self.ein_takt_dioden_quadrierer(float(pk))["sigma_h_square"] for pk in p_basis), 0.25, 1.0)
        )

        return {
            **self._takt_telemetrie("SINGLE_CLOCK_4RAIL", clock_cycles=1, active_strips=4),
            "w_so_expect": round(w_so, 6),
            "z_parity_expect": round(z_par, 6),
            "neg_yy_expect": round(y_neg, 6),
            "s4_norm_check": round(s4, 6),
            "threshold_gates_1clock": [round(a1_hel, 6), round(a2_wp, 6), round(a3_wm, 6)],
            "code_3bit": list(code_3bit),
            "decoded_state": decoded_state,
            "superdence_bits": list(superdence_bits) if superdence_bits is not None else None,
            "concurrence_1clock": round(concurrence_cal, 6),
            "concurrence_single_shot_ratio": round(single_shot_ratio, 6),
            "purity_1clock_diode": round(purity_subspace, 6),
            "purity_rank4_bell_diag": round(purity_rank4, 6),
            "basis_weights_p00_p11": [round(float(p), 6) for p in p_basis],
        }

    # -------------------------------------------------------------------------
    # B. ZEITMULTIPLEXTE MEHR-TAKT-OPERATIONEN (GEPUFFERT UEBER MEHRERE TAKTE)
    # -------------------------------------------------------------------------
    @staticmethod
    def holstermann_euler_steps(n_deg: int) -> int:
        """Exakte Stufenzahl m(n) = O(n^{3/2}) aus Holstermann Lemma 6.4/6.5 (fuer n=9: m=34)."""
        t1 = 0.5 * math.sqrt(n_deg) * (n_deg + 1)
        t2 = math.log(math.sqrt(n_deg) + t1 + (n_deg - 1) * math.log(2.0))
        return int(math.ceil(n_deg - 2 + (t1 + t2) / math.log(2.0)))

    @classmethod
    def newman_hardware_budget(cls, n_deg: int) -> dict:
        """Reales Hardware-Budget von R_n(x) nach Lemma 6.5 (n=9 -> 45 Breite-8-Schichten / 87 Takte)."""
        m_steps = cls.holstermann_euler_steps(n_deg)
        layers_w8 = (n_deg - 1) + m_steps + 3
        cycles_4rail = 1 + 2 * (n_deg - 1) + 2 * m_steps + 2
        return {
            "n_degree": int(n_deg),
            "euler_inv_steps_m": m_steps,
            "parallel_width8_layers_lemma65": layers_w8,
            "parallel_strips_if_unrolled": 8 * layers_w8,
            "buffered_4rail_clock_cycles": cycles_4rail,
        }

    def _surr_id_op(self, x_arr: np.ndarray) -> np.ndarray:
        s = float(np.max(np.abs(x_arr)))
        if s <= 1e-30:
            return np.zeros_like(x_arr)
        u = x_arr / s
        lin = (
            np.polyval(self._poly_s0, self.h_newman_K * u)
            - np.polyval(self._poly_s0, -self.h_newman_K * u)
        ) / (2.0 * self.h_newman_K * self.d1_s0_uV_K)
        return s * lin

    def _surr_sq_op(self, x_arr: np.ndarray) -> np.ndarray:
        s = float(np.max(np.abs(x_arr)))
        if s <= 1e-30:
            return np.zeros_like(x_arr)
        u = x_arr / s
        diff2 = (
            np.polyval(self._poly_s0, self.h_newman_K * u)
            + np.polyval(self._poly_s0, -self.h_newman_K * u)
        )
        return (s ** 2) * (diff2 / ((self.h_newman_K ** 2) * self.d2_s0_uV_K2))

    def _surr_mul_op_4rail_pair(self, x_arr: np.ndarray, y_arr: np.ndarray) -> np.ndarray:
        """
        Streifenpaar S_1 (Streifen 0, m_z=+1) + S_2 (Streifen 1, m_z=-1, +1% Dicke) inkl.
        2.-Harmonische-Kruemmungstrim g_trim_2harm_s1_surr gegen den 2.08e7-Euler-Gleichtakthub.
        """
        xa, ya = np.broadcast_arrays(np.asarray(x_arr, dtype=float), np.asarray(y_arr, dtype=float))
        sx, sy = float(np.max(np.abs(xa))), float(np.max(np.abs(ya)))
        if sx <= 1e-30 or sy <= 1e-30:
            return np.zeros_like(xa)
        ux, uy = xa / sx, ya / sy
        up, um = 0.5 * (ux + uy), 0.5 * (ux - uy)
        s1_d2 = np.polyval(self._poly_s0, self.h_newman_K * up) + np.polyval(self._poly_s0, -self.h_newman_K * up)
        s2_d2 = np.polyval(self._poly_s1, self.h_newman_K * um) + np.polyval(self._poly_s1, -self.h_newman_K * um)
        return (sx * sy) * ((s1_d2 + self.g_trim_2harm_s1_surr * s2_d2) / ((self.h_newman_K ** 2) * self.d2_s0_uV_K2))

    def evaluiere_newman_relu_zeitmultiplex(self, x, n_deg: int = 9) -> dict:
        """Zeitmultiplextes Newman-Rational-ReLU R_n(x) auf den realen Sputterstreifen 0 & 1."""
        x_in = np.asarray(x, dtype=float)
        scalar = x_in.ndim == 0
        x_a = np.atleast_1d(x_in)
        b_scale = max(1.0, float(np.max(np.abs(x_a))))

        cycles = 0
        u = self._surr_id_op(x_a / b_scale)
        cycles += 1

        xi = math.exp(-1.0 / math.sqrt(n_deg))
        p_pos = 0.5 * (u + 1.0)
        p_neg = 0.5 * (-u + 1.0)
        for k in range(1, n_deg):
            p_pos = self._surr_mul_op_4rail_pair(p_pos, 0.5 * (u + (xi ** k)))
            p_neg = self._surr_mul_op_4rail_pair(p_neg, 0.5 * (-u + (xi ** k)))
            cycles += 2

        m_steps = self.holstermann_euler_steps(n_deg)
        z = 1.0 - (p_pos + p_neg)
        acc = 1.0 + z
        z_pow = z
        for _ in range(1, m_steps + 1):
            z_pow = self._surr_sq_op(z_pow)
            acc = acc + self._surr_mul_op_4rail_pair(acc, z_pow)
            cycles += 2

        xp = self._surr_mul_op_4rail_pair(u, p_pos)
        out = b_scale * self._surr_mul_op_4rail_pair(xp, acc)
        cycles += 2

        budget = self.newman_hardware_budget(n_deg)
        assert cycles == budget["buffered_4rail_clock_cycles"]
        y_out = float(out[0]) if scalar else out.reshape(x_in.shape)
        return {
            **self._takt_telemetrie("TIME_MULTIPLEXED_4RAIL", clock_cycles=cycles, active_strips=4),
            **budget,
            "values": y_out,
        }

    def evaluiere_thm1_12_4schienen_summierer(
        self,
        pwa_spec: dict,
        x_grid,
        gamma_env: float = 0.72,
        seebeck_extra_uV: float = 65.0,
    ) -> dict:
        """Holstermann Theorem 1.12: Paarweise Knick-Summation ueber S_1 (+) & S_2 (-) auf Halteschiene S_3."""
        decomp = zerlege_pwa_in_4schienen_knicksumme_thm1_12(pwa_spec)
        xg = np.atleast_1d(np.asarray(x_grid, dtype=float))
        pos_k, neg_k = decomp["pos_knots"], decomp["neg_knots"]
        n_knot_cycles = max(len(pos_k), len(neg_k))
        total_cycles_per_point = 1 + n_knot_cycles

        y_acc_out = np.empty_like(xg)
        for idx_pt, xv in enumerate(xg):
            lin_term = decomp["a_left"] * (xv - decomp["x0"])
            if abs(lin_term) > 1e-12:
                if lin_term > 0:
                    s_in0 = [
                        {"ell": +1, "s3": +1.0, "scale": abs(lin_term)},
                        {"ell": +1, "s3": -1.0, "scale": 1.0},
                        {"ell": +1, "s3": -1.0, "scale": 1.0},
                        {"ell": +1, "s3": +1.0, "scale": 1.0},
                    ]
                else:
                    s_in0 = [
                        {"ell": +1, "s3": -1.0, "scale": 1.0},
                        {"ell": +1, "s3": +1.0, "scale": abs(lin_term)},
                        {"ell": +1, "s3": -1.0, "scale": 1.0},
                        {"ell": +1, "s3": +1.0, "scale": 1.0},
                    ]
                bo0 = self.bus.messe_4schienen_zyklus(s_in0, gamma_env=gamma_env, seebeck_extra_uV=seebeck_extra_uV)
                s3_acc = decomp["y0"] + bo0["s1_plus_s2"]
            else:
                s3_acc = decomp["y0"]

            for c_i in range(n_knot_cycles):
                val_pos = (pos_k[c_i][1] * max(0.0, xv - pos_k[c_i][0])) if c_i < len(pos_k) else 0.0
                val_neg = (neg_k[c_i][1] * max(0.0, xv - neg_k[c_i][0])) if c_i < len(neg_k) else 0.0
                if val_pos <= 1e-12 and val_neg <= 1e-12:
                    continue
                s_in_k = [
                    {"ell": +1, "s3": +1.0, "scale": val_pos} if val_pos > 1e-12 else {"ell": +1, "s3": -1.0, "scale": 1.0},
                    {"ell": +1, "s3": +1.0, "scale": val_neg} if val_neg > 1e-12 else {"ell": +1, "s3": -1.0, "scale": 1.0},
                    {"ell": +1, "s3": -1.0, "scale": 1.0},
                    {"ell": +1, "s3": +1.0, "scale": 1.0},
                ]
                bok = self.bus.messe_4schienen_zyklus(s_in_k, gamma_env=gamma_env, seebeck_extra_uV=seebeck_extra_uV)
                s3_acc += bok["s1_plus_s2"]

            y_acc_out[idx_pt] = s3_acc

        y_true = eval_pwa_1d(pwa_spec, xg)
        return {
            **self._takt_telemetrie("TIME_MULTIPLEXED_4RAIL", clock_cycles=total_cycles_per_point, active_strips=4),
            "pos_knots_S1": len(pos_k),
            "neg_knots_S2": len(neg_k),
            "max_abs_err_vs_target": float(np.max(np.abs(y_acc_out - y_true))),
            "values": y_acc_out,
        }

    def evaluiere_thm1_11_breite3_kaskade_zeitmultiplex(
        self,
        layers: list[dict],
        x_grid,
        activation_mode: str = "1clock_threshold",
        gamma_env: float = 0.72,
        seebeck_extra_uV: float = 65.0,
    ) -> dict:
        """Holstermann Theorem 1.11: Seriell getaktete Breite-3-Kaskade ueber den 4-Schienen-Bus."""
        val = np.atleast_1d(np.asarray(x_grid, dtype=float)).copy()
        cycles_per_point = 0

        if activation_mode == "1clock_threshold":
            for lyr in layers:
                cycles_per_point += 1
                nxt = np.empty_like(val)
                w0, a0, b0 = lyr["neurons"][0]
                w1, a1, b1 = lyr["neurons"][1]
                w2, a2, b2 = lyr["neurons"][2]
                W_lyr = np.array(
                    [[w0,   0.0, w2,  0.0],
                     [0.0, -w1,  0.0, 0.0],
                     [0.0,  0.0, 0.0, 0.0],
                     [0.0,  0.0, 0.0, 1.0]],
                    dtype=float,
                )
                for idx_pt, xv in enumerate(val):
                    u0 = max(0.0, a0 * float(xv) + b0)
                    u1 = max(0.0, a1 * float(xv) + b1)
                    u2 = max(0.0, a2 * float(xv) + b2)
                    s_in = [
                        {"ell": +1, "s3": +1.0, "scale": u0} if (u0 > 1e-12 and abs(w0) > 1e-15) else {"ell": +1, "s3": -1.0, "scale": 1.0},
                        {"ell": +1, "s3": +1.0, "scale": u1} if (u1 > 1e-12 and abs(w1) > 1e-15) else {"ell": +1, "s3": -1.0, "scale": 1.0},
                        {"ell": +1, "s3": +1.0, "scale": u2} if (u2 > 1e-12 and abs(w2) > 1e-15) else {"ell": +1, "s3": -1.0, "scale": 1.0},
                        {"ell": +1, "s3": +1.0, "scale": 1.0},
                    ]
                    bo = self.bus.messe_4schienen_zyklus(
                        s_in, routing_W_4xN=W_lyr, gamma_env=gamma_env, seebeck_extra_uV=seebeck_extra_uV
                    )
                    nxt[idx_pt] = float(lyr["bias"]) + bo["s1_plus_s2"]
                val = nxt
        elif activation_mode == "buffered_newman_r9":
            for lyr in layers:
                acc = np.full_like(val, float(lyr["bias"]), dtype=float)
                for w_out, w_in, b_in in lyr["neurons"]:
                    if abs(w_out) > 1e-15:
                        r9_res = self.evaluiere_newman_relu_zeitmultiplex(w_in * val + b_in, n_deg=9)
                        acc = acc + w_out * r9_res["values"]
                        cycles_per_point += r9_res["clock_cycles"]
                val = acc
        else:
            raise ValueError(f"Unbekannter activation_mode: {activation_mode}")

        return {
            **self._takt_telemetrie("TIME_MULTIPLEXED_4RAIL", clock_cycles=cycles_per_point, active_strips=4),
            "compiled_width3_tiles": len(layers),
            "activation_mode": activation_mode,
            "values": val,
        }


# =============================================================================
# 3. GESAMTPRUEFUNG & 4-PANEL-DASHBOARD FUER SCHRITT 3
# =============================================================================
def baue_standard_4schienen_rechenbank(cfg: dict | None = None):
    sm, sm_pfad = _lade_modul("Spinmodul", ("Spinmodul.py",))
    pl, pl_pfad = _lade_modul("Planck", ("Planck.py",))
    csn, csn_pfad = _lade_modul(
        "co_ir_strip_node_standalone",
        ("co_ir_strip_node_standalone.py",),
    )
    shas = (_sha256(sm_pfad), _sha256(pl_pfad), _sha256(csn_pfad))
    pfade = (sm_pfad, pl_pfad, csn_pfad)

    cfg_use = dict(csn.DEFAULT_STRIP_CFG if cfg is None else cfg)
    kobalt = dict(
        getattr(pl, "KOBALT_BILAYER_REFERENZ", getattr(csn, "KOBALT_BILAYER_REFERENZ", getattr(pl, "KOBALT_REFERENZ", {})))
    )
    tol_scales = (1.000, 1.010, 0.990, 1.004)
    polarities = (+1, -1, +1, +1)

    strips = [
        csn.CoIrQuartzStripNode(
            k, m_z=polarities[k], eps_d_mev=-135.0, cfg=cfg_use,
            sm_mod=sm, kobalt_prop=kobalt, thickness_scale=tol_scales[k],
        )
        for k in range(4)
    ]
    bus = csn.FourRailLockinBus(strips, i_dc_mA=float(cfg_use["i_dc_default_mA"]))
    alu = FourRailArithmeticUnit(bus, csn, pl)
    return alu, pfade, shas


def fuehre_schritt3_holstermann_4rail_pruefung_aus(cfg: dict | None = None) -> dict:
    alu, pfade, shas0 = baue_standard_4schienen_rechenbank(cfg)
    bus = alu.bus

    # A1. Ein-Takt-Diodenkruemmung sigma_h(x) ~ x^2 + Farkas-Zertifikat
    sq_farkas = alu.zertifiziere_ein_takt_dioden_quadrierer_farkas()
    u_sq_grid = np.linspace(-1.0, 1.0, 17)
    sq_vals = np.array(
        [alu.ein_takt_dioden_quadrierer(float(u), gamma_env=0.68, seebeck_extra_uV=70.0)["sigma_h_square"] for u in u_sq_grid]
    )
    max_sq_drift_err = float(np.max(np.abs(sq_vals - (u_sq_grid ** 2))))
    assert max_sq_drift_err < 1e-5

    # A2. Ein-Takt-4-Quadranten-Multiplikation x * y (inkl. +-1% Dicke & -32% Drift)
    grid_xy = np.linspace(-1.0, 1.0, 9)
    prod_est = np.zeros((len(grid_xy), len(grid_xy)))
    prod_true = np.zeros_like(prod_est)
    err_xy = np.zeros_like(prod_est)
    max_s3_beth_res = 0.0
    for ix, xv in enumerate(grid_xy):
        for iy, yv in enumerate(grid_xy):
            rm = alu.ein_takt_4quadranten_multiplizierer(float(xv), float(yv), gamma_env=0.68, seebeck_extra_uV=70.0)
            assert rm["clock_cycles"] == 1
            prod_est[ix, iy] = rm["xy_est"]
            prod_true[ix, iy] = rm["xy_true"]
            err_xy[ix, iy] = rm["abs_err"]
            max_s3_beth_res = max(max_s3_beth_res, abs(rm["s3_beth_null_residual_uV"]))
    max_xy_err = float(np.max(err_xy))
    assert max_xy_err < 5e-4 and max_s3_beth_res < 1e-9

    # A3. Ein-Takt-(3+1)-Kachel & Breite-3-vs.-Breite-2-Farkas-Zertifikat
    w3_cert = alu.zertifiziere_ein_takt_breite3_vs_breite2_farkas()
    assert w3_cert["clock_cycles"] == 1

    # A4. Ein-Takt-Schwellen- & Reinheitsabgriff (Brueckentest fuer Schritt 4)
    bell_vectors = {
        "Phi_plus_Hel":   ([+1.0,  0.0, +1.0, 1.0], (1, 1, 0), [0, 0], 1.0, 1.0),
        "Psi_plus_Beth":  ([ 0.0, +1.0, -1.0, 1.0], (0, 1, 0), [0, 1], 1.0, 1.0),
        "Phi_minus_Hel":  ([ 0.0, -1.0, -1.0, 1.0], (1, 0, 1), [1, 0], 1.0, 1.0),
        "Psi_minus_Beth": ([-1.0,  0.0, +1.0, 1.0], (0, 0, 1), [1, 1], 1.0, 1.0),
        "Hel_Gemisch":    ([+0.5, -0.5,  0.0, 1.0], (1, 0, 0), None,   0.0, 0.5),
        "Beth_Gemisch":   ([-0.5, +0.5,  0.0, 1.0], (0, 0, 0), None,   0.0, 0.5),
    }
    tap_check_max_pur_err = 0.0
    for st_name, (r_vec, exp_code, exp_sd, exp_c, exp_p) in bell_vectors.items():
        tap = alu.ein_takt_4schienen_schwellen_abgriff(r_vec)
        assert tap["clock_cycles"] == 1
        assert tuple(tap["code_3bit"]) == exp_code and tap["decoded_state"] == st_name
        assert tap["superdence_bits"] == exp_sd
        assert abs(tap["concurrence_1clock"] - exp_c) < 1e-12
        tap_check_max_pur_err = max(tap_check_max_pur_err, abs(tap["purity_1clock_diode"] - exp_p))
    assert tap_check_max_pur_err < 1e-6

    # B1 & B2. Mehr-Takt-PWA-Compiler: Theorem 1.12 (4-Schienen-Additiv) vs. Theorem 1.11 (Breite 3)
    target_pwa6 = {
        "xs": [0.12, 0.30, 0.52, 0.74, 0.88],
        "ys": [0.85, -0.20, 0.95, 0.10, 0.65],
        "a_left": 2.5,
        "a_right": -1.8,
    }
    xg_pwa = np.linspace(-0.10, 1.10, 61)
    y_pwa_true = eval_pwa_1d(target_pwa6, xg_pwa)

    res_112 = alu.evaluiere_thm1_12_4schienen_summierer(target_pwa6, xg_pwa, gamma_env=0.72, seebeck_extra_uV=65.0)
    w3_layers, w3_cases = kompiliere_pwa_in_breite3_kaskade(target_pwa6)
    res_111_1clk = alu.evaluiere_thm1_11_breite3_kaskade_zeitmultiplex(
        w3_layers, xg_pwa, activation_mode="1clock_threshold", gamma_env=0.72, seebeck_extra_uV=65.0
    )
    res_111_r9 = alu.evaluiere_thm1_11_breite3_kaskade_zeitmultiplex(
        w3_layers, xg_pwa, activation_mode="buffered_newman_r9"
    )
    err_111_1clk = float(np.max(np.abs(res_111_1clk["values"] - y_pwa_true)))
    err_111_r9 = float(np.max(np.abs(res_111_r9["values"] - y_pwa_true)))
    assert res_112["max_abs_err_vs_target"] < 1e-4
    assert err_111_1clk < 1e-4 and err_111_r9 < 0.08

    # B3. Zeitmultiplextes Newman-Rational-ReLU R_n(x) (Lemma 6.4/6.5)
    xs_relu = np.linspace(-1.0, 1.0, 201)
    relu_exact = np.maximum(0.0, xs_relu)
    newman_ladder = []
    newman_curves = {}
    for nd in (3, 5, 7, 9):
        rn = alu.evaluiere_newman_relu_zeitmultiplex(xs_relu, n_deg=nd)
        newman_curves[nd] = rn["values"]
        err_n = float(np.max(np.abs(rn["values"] - relu_exact)))
        bd_newman = 1.5 * math.exp(-math.sqrt(nd))
        assert err_n <= bd_newman
        newman_ladder.append({
            "n_degree": nd,
            "euler_inv_steps_m": rn["euler_inv_steps_m"],
            "parallel_width8_layers_lemma65": rn["parallel_width8_layers_lemma65"],
            "buffered_4rail_clock_cycles": rn["buffered_4rail_clock_cycles"],
            "min_settling_latency_ms": rn["min_settling_latency_ms"],
            "lockin_1Hz_latency_s": rn["lockin_1Hz_latency_s"],
            "max_abs_err_on_unit": round(err_n, 6),
            "newman_bound_1p5_exp_sqrtn": round(bd_newman, 6),
        })
    assert newman_ladder[-1]["parallel_width8_layers_lemma65"] == 45
    assert newman_ladder[-1]["buffered_4rail_clock_cycles"] == 87

    assert tuple(_sha256(p) for p in pfade) == shas0

    st0 = bus.strips[0]
    return {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "status": "SCHRITT_3_HOLSTERMANN_4RAIL_ARITHMETIC_OK",
        "sha256_guard": {
            "spinmodul_sha256": shas0[0],
            "planck_sha256": shas0[1],
            "co_ir_strip_node_standalone_sha256": shas0[2],
        },
        "active_4rail_hardware_calibration": {
            "fabrication_mode": st0.fab_mode,
            "d_co_nominal_nm": round(float(st0.cfg["d_co_m"]) * 1e9, 3),
            "d_ir_nominal_nm": round(float(st0.cfg["d_ir_m"]) * 1e9, 3),
            "strip_polarities_m_z": [s.m_z for s in bus.strips],
            "strip_thickness_scales": [s.thickness_scale for s in bus.strips],
            "bank_i_dc_safe_max_mA": round(bus.bank_i_dc_safe_max_mA, 4),
            "active_bus_i_dc_mA": bus.i_dc_mA,
            "mu_L_op_mev": round(alu.mu_L_op_mev, 4),
            "u_hel_1st_order_uV": round(bus.u_hel_ref_uV, 4),
            "ref_2nd_harm_curv_s0_nV": round(abs(alu.ref_curv_s0_uV) * 1e3, 3),
            "g_trim_2harm_s1_surr": round(alu.g_trim_2harm_s1_surr, 9),
            "chebyshev_sputter_surrogate_err_uV": max(alu.surr_err_s0_uV, alu.surr_err_s1_uV),
            "uses_10nm_epitaxial_fallback": False,
        },
        "single_clock_4rail_operations_1takt": {
            "diode_squarer_lemma62": {
                "clock_cycles": 1,
                "max_drift_compensated_sq_err": max_sq_drift_err,
                "farkas_certificate": sq_farkas,
            },
            "four_quadrant_multiplier_lemma63": {
                "clock_cycles": 1,
                "max_xy_abs_err_with_1pct_strip_spread": max_xy_err,
                "max_s3_beth_null_leak_uV": max_s3_beth_res,
            },
            "width3_vs_width2_single_tile_farkas": {k: v for k, v in w3_cert.items() if not k.startswith("_")},
            "step4_threshold_and_purity_tap_bridge": {
                "clock_cycles": 1,
                "six_bell_and_mixture_states_exact": True,
                "max_diode_purity_err": tap_check_max_pur_err,
            },
        },
        "time_multiplexed_multiclock_operations": {
            "thm1_12_4rail_additive_accumulator_S3": {
                "target_linear_regions": len(target_pwa6["xs"]) + 1,
                "clock_cycles": res_112["clock_cycles"],
                "min_settling_latency_ms": res_112["min_settling_latency_ms"],
                "pos_knots_S1": res_112["pos_knots_S1"],
                "neg_knots_S2": res_112["neg_knots_S2"],
                "max_abs_err_on_4rail_bus": res_112["max_abs_err_vs_target"],
            },
            "thm1_11_width3_inductive_composition": {
                "compiled_width3_tiles": len(w3_layers),
                "inductive_cases_applied": w3_cases,
                "clock_cycles_1clock_threshold": res_111_1clk["clock_cycles"],
                "max_err_1clock_threshold_bus": err_111_1clk,
                "clock_cycles_buffered_newman_r9": res_111_r9["clock_cycles"],
                "max_err_buffered_newman_r9": round(err_111_r9, 6),
            },
            "newman_rational_relu_lemma65_budget": newman_ladder,
        },
        "_plot3": {
            "grid_xy": grid_xy,
            "prod_est": prod_est,
            "prod_true": prod_true,
            "w3_curves": w3_cert["_curves"],
            "w3_cert": w3_cert,
            "xg_pwa": xg_pwa,
            "y_pwa_true": y_pwa_true,
            "y_112_bus": res_112["values"],
            "y_111_r9": res_111_r9["values"],
            "cycles_112": res_112["clock_cycles"],
            "cycles_111_1clk": res_111_1clk["clock_cycles"],
            "cycles_111_r9": res_111_r9["clock_cycles"],
            "xs_relu": xs_relu,
            "relu_exact": relu_exact,
            "newman_curves": newman_curves,
            "newman_ladder": newman_ladder,
        },
    }


def erstelle_schritt3_dashboard(rep: dict, out_png: str):
    p = rep["_plot3"]
    hw = rep["active_4rail_hardware_calibration"]
    s1 = rep["single_clock_4rail_operations_1takt"]
    tm = rep["time_multiplexed_multiclock_operations"]
    w3c = p["w3_cert"]

    fig, axes = plt.subplots(2, 2, figsize=(14.8, 9.7), dpi=150)
    fig.patch.set_facecolor("#0B132B")
    fig.suptitle(
        f"Schritt 3/4 (`holstermann_4rail_arithmetic.py`): Ein-Takt-4-Schienen-Arithmetik vs. Mehr-Takt-Zeitmultiplex "
        f"[{hw['fabrication_mode']} {hw['d_co_nominal_nm']:.2f} nm Co, I_DC={hw['active_bus_i_dc_mA']:.3f} mA]",
        color="#00F5D4", fontsize=10.6, fontweight="bold", y=0.978,
    )
    for ax in axes.flat:
        ax.set_facecolor("#050A14")
        ax.tick_params(colors="#E0E1DD", labelsize=8.4)
        ax.grid(True, ls=":", alpha=0.65, color="#1C2541")
        for sp_e in ax.spines.values():
            sp_e.set_color("#2B3A67")

    gxy = p["grid_xy"]
    for y_fix, col_c, mk_c in ((-1.0, "#F72585", "v-"), (-0.5, "#FFD166", "s--"), (+0.5, "#4CC9F0", "o--"), (+1.0, "#00F5D4", "^-")):
        iy = int(np.argmin(np.abs(gxy - y_fix)))
        axes[0, 0].plot(gxy, p["prod_true"][:, iy], ls=":", color=col_c, lw=1.2)
        axes[0, 0].plot(gxy, p["prod_est"][:, iy], mk_c, color=col_c, lw=1.7, ms=4.3, label=f"1-Takt Bus x·({y_fix:+.1f})")
    axes[0, 0].axhline(0.0, color="#2B3A67", lw=0.9)
    axes[0, 0].axvline(0.0, color="#2B3A67", lw=0.9)
    axes[0, 0].set_title(
        f"A. [EIN-TAKT = 1 Zyklus] 4-Quadranten x·y (±1% Dicke & -32% Drift: max |Δ|={s1['four_quadrant_multiplier_lemma63']['max_xy_abs_err_with_1pct_strip_spread']:.2e})",
        color="#90E0EF", fontsize=9.6,
    )
    axes[0, 0].set_xlabel("Eingang x ∈ [-1, +1] (S₁: m_z=+1, S₂: m_z=-1, S₄: OES/g_cal)", color="#E0E1DD")
    axes[0, 0].set_ylabel("Bus-Ausgang x · y", color="#E0E1DD")
    axes[0, 0].legend(loc="upper left", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.2, ncol=2)

    wc = p["w3_curves"]
    axes[0, 1].plot(wc["xs"], wc["h_target"], "o", color="#FFD166", ms=5.0, label="Zielkurve h(x) [Holstermann Abb. 1]")
    axes[0, 1].plot(
        wc["xs"], wc["y_bus_w3"], "-", color="#00F5D4", lw=2.1,
        label=f"1-Takt 4-Schienen-Bus (3+1 Streifen, Farkas ε={w3c['eps_w3_float']:.4f})",
    )
    axes[0, 1].plot(
        wc["xs"], wc["y_fit_w2"], "--", color="#F72585", lw=1.8,
        label=f"Breite-2-Flaschenhals I_DC,3=0 (ε={w3c['eps_w2_bottleneck_float']:.3f} = {w3c['eps_w2_bottleneck_q']})",
    )
    axes[0, 1].set_title(
        f"B. [EIN-TAKT = 1 Zyklus] (3+1)-Kachel vs. Breite 2 ({w3c['improvement_factor_w3_over_w2']:.1f}× genauer, β=t/ħω₀={w3c['beta_phys_t_over_hw0']:.1f})",
        color="#90E0EF", fontsize=9.6,
    )
    axes[0, 1].set_xlabel("Normierter Eingang x ∈ [0, 1] (-32% Drift & +75 µV Seebeck kompensiert)", color="#E0E1DD")
    axes[0, 1].set_ylabel("Demodulierter Schienenausgang S₁+S₂", color="#E0E1DD")
    axes[0, 1].legend(loc="upper left", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.1)

    axes[1, 0].plot(p["xg_pwa"], p["y_pwa_true"], ":", color="#FFFFFF", lw=1.8, label="6-Regionen-Zielkurve f(x) (5 Knicke)")
    axes[1, 0].plot(
        p["xg_pwa"], p["y_112_bus"], "-", color="#00F5D4", lw=2.0,
        label=f"Thm. 1.12 Additiv auf S₃ ({p['cycles_112']} Bus-Takte, |Δ|={tm['thm1_12_4rail_additive_accumulator_S3']['max_abs_err_on_4rail_bus']:.1e})",
    )
    axes[1, 0].plot(
        p["xg_pwa"], p["y_111_r9"], "--", color="#FFD166", lw=1.6,
        label=f"Thm. 1.11 mit gepuffertem R₉ ({p['cycles_111_r9']} Bus-Takte, |Δ|={tm['thm1_11_width3_inductive_composition']['max_err_buffered_newman_r9']:.4f})",
    )
    axes[1, 0].scatter(
        [0.12, 0.30, 0.52, 0.74, 0.88], [0.85, -0.20, 0.95, 0.10, 0.65],
        color="#F72585", s=34, zorder=5, label=f"Thm. 1.11 (1-Takt-Schwelle): {p['cycles_111_1clk']} Takte",
    )
    axes[1, 0].set_title("C. [ZEITMULTIPLEX] 4-Schienen-Summierer (Thm. 1.12 auf S₃) vs. Breite-3-Faltung (Thm. 1.11)", color="#90E0EF", fontsize=9.5)
    axes[1, 0].set_xlabel("Eingang x", color="#E0E1DD")
    axes[1, 0].set_ylabel("Kompilierter Ausgang f(x)", color="#E0E1DD")
    axes[1, 0].legend(loc="lower left", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=6.9)

    xr = p["xs_relu"]
    axes[1, 1].plot(xr, p["relu_exact"], ":", color="#FFFFFF", lw=1.5, label="Ein-Takt-Schwelle max(0, x) [1 Takt = 45 ms]")
    for nd, col, ls in ((3, "#F72585", "--"), (5, "#FFD166", "-."), (9, "#00F5D4", "-")):
        it = next(row for row in p["newman_ladder"] if row["n_degree"] == nd)
        axes[1, 1].plot(
            xr, p["newman_curves"][nd], ls=ls, color=col, lw=1.9 if nd == 9 else 1.4,
            label=f"Sputter-R_{nd}: {it['buffered_4rail_clock_cycles']} Takte ({it['parallel_width8_layers_lemma65']}×8 Schichten), |Δ|={it['max_abs_err_on_unit']:.4f}",
        )
    axes[1, 1].text(
        0.04, 0.44,
        "Strikte Taktgrenze auf 4 Streifen:\n"
        "• 1 Takt (45 ms Settle): σ_h(x²), x·y,\n"
        "  (3+1)-Kachel & M_bob-Bell-Schwelle\n"
        "• 4 Takte (180 ms): Thm.-1.12-Summierer\n"
        "• 87 Takte (3.92 s Settle / 87 s @ 1 Hz):\n"
        "  Gepuffertes Newman-R₉ (45×8 Lemma 6.5)",
        transform=axes[1, 1].transAxes, fontsize=7.4, color="#E0E1DD",
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#1C2541", edgecolor="#FFD166", alpha=0.92),
    )
    axes[1, 1].set_title("D. [ZEITMULTIPLEX] Sputter-Newman-ReLU R_n (Lemma 6.5) & reales Taktbudget", color="#90E0EF", fontsize=9.6)
    axes[1, 1].set_xlabel("Normierter Eingang x ∈ [-1, 1] (0 % Rückgriff auf 10-nm-Epitaxie)", color="#E0E1DD")
    axes[1, 1].set_ylabel("ReLU-Ausgang", color="#E0E1DD")
    axes[1, 1].legend(loc="upper left", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=6.9)

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.955])
    fig.savefig(out_png, dpi=150)
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(
        description="Schritt 3 von 4: Analoger 4-Schienen-Rechen- & Holstermann-ReLU-Compiler (holstermann_4rail_arithmetic.py)"
    )
    parser.add_argument("--mode", choices=("sputtered_poly", "epitaxial_hcp"), default="sputtered_poly")
    parser.add_argument("--d-co-nm", type=float, default=1.0, help="Kobalt-Schichtdicke in nm (z.B. 1.0 oder 0.95)")
    parser.add_argument("--d-ir-nm", type=float, default=4.0)
    parser.add_argument("--b-ext-T", type=float, default=0.0)
    parser.add_argument("--i-dc-mA", type=float, default=3.5)
    parser.add_argument("--gate-only", action="store_true")
    parser.add_argument("--out", default="holstermann_4rail_arithmetic_step3.png")
    parser.add_argument("--json-out", default="holstermann_4rail_arithmetic_report.json")
    args = parser.parse_args()

    csn, _ = _lade_modul(
        "co_ir_strip_node_standalone",
        ("co_ir_strip_node_standalone.py",),
    )
    cfg = dict(csn.DEFAULT_STRIP_CFG)
    cfg["fabrication_mode"] = args.mode
    cfg["d_co_m"] = float(args.d_co_nm) * 1e-9
    cfg["d_ir_m"] = float(args.d_ir_nm) * 1e-9
    cfg["b_ext_tesla"] = float(args.b_ext_T)
    cfg["i_dc_default_mA"] = float(args.i_dc_mA)

    rep = fuehre_schritt3_holstermann_4rail_pruefung_aus(cfg)
    if not args.gate_only and args.out:
        erstelle_schritt3_dashboard(rep, args.out)

    clean = {k: v for k, v in rep.items() if not k.startswith("_")}
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(clean, fh, indent=2, ensure_ascii=False)

    hw = clean["active_4rail_hardware_calibration"]
    s1 = clean["single_clock_4rail_operations_1takt"]
    tm = clean["time_multiplexed_multiclock_operations"]
    r9_info = tm["newman_rational_relu_lemma65_budget"][-1]
    print(
        f"[{clean['status']}] {hw['fabrication_mode']} ({hw['d_co_nominal_nm']:.2f}nm Co, I_active={hw['active_bus_i_dc_mA']:.4f} mA, "
        f"2harm={hw['ref_2nd_harm_curv_s0_nV']:.1f} nV) | "
        f"1-Takt: x*y_err={s1['four_quadrant_multiplier_lemma63']['max_xy_abs_err_with_1pct_strip_spread']:.2e}, "
        f"Farkas_W3={s1['width3_vs_width2_single_tile_farkas']['eps_w3_float']:.4f} vs W2={s1['width3_vs_width2_single_tile_farkas']['eps_w2_bottleneck_float']:.3f} | "
        f"Thm1.12({tm['thm1_12_4rail_additive_accumulator_S3']['clock_cycles']} Takte)={tm['thm1_12_4rail_additive_accumulator_S3']['max_abs_err_on_4rail_bus']:.1e} | "
        f"Sputter-R9({r9_info['buffered_4rail_clock_cycles']} Takte / {r9_info['parallel_width8_layers_lemma65']}x8)={r9_info['max_abs_err_on_unit']:.4f}"
    )
    if not args.gate_only and args.out:
        print(f"[Schritt-3-Dashboard gespeichert] {args.out}")
    if args.json_out:
        print(f"[JSON-Report gespeichert] {args.json_out}")


if __name__ == "__main__":
    main()
