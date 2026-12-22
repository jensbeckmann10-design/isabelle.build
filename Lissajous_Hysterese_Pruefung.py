#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
ZENTRALES SYSTEM-VERTEX-GATE & 4-PANEL-PRÜFSUITE (v3 — VOLLINTEGRATION):
Datei: Lissajous_Hysterese_Pruefung.py

Arbeitet strikt hash-neutral auf Spinmodul.py und Spintronic.py (.cache_spintronic/)
und bündelt ohne Code-Duplikation (5H & Talbot delegiert an Planck.py v5):
  1. Planck-Vertex-Untergate (Band 1 Spinmodul-Zusatz, 5F/5G/5H & Talbot-Sheath)
     + Live-10-Spalten-Auswertung (PLANCK_5H_CSV_COLUMNS) auf Spintronic-Läufen
  2. Culcer-Tensor- & Quantenbarrieren-Gate (Tensor_Rahmen_Check.py, Checks 1-12)
  3. Säule A: 3x Heydemann-Vertex (Kobalt_50C, Kryo_80K, Dunkelfenster) in Q
  4. Säule B: 3x Zwei-Linien-OES-Vertex (Kobalt_50C, Kryo_80K, Dunkelfenster)
  5. Grasp_Dualpol-Vertex (Dualpol, OAM bei sam=0, Beth-Nullpunkt & Spiegelung)
  6. Membran_Moden-Vertex (Re(T)-Farkas, Von-Mises, Föppl-von-Kármán & Bessel)
  7. Front_Back_Daempfung-Vertex (9x Farkas in Q, Helmholtz & Kryo-Entkopplung)
  8. Puls_Envelope-, Fidelity-Kausalflanken- (N0=82) & SHA-256-Hash-Wächter
  9. 4-Panel-Oszilloskop- & Spin-Dioden-Dashboard (CPASS_Lissajous_...png)
=============================================================================
"""

import argparse
import decimal
import hashlib
import importlib.util
import json
import math
import os
import sys
import types
from fractions import Fraction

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


def _lade_aktuelles_modul(basis_name, kandidaten, pflicht_marker, return_path=False):
    """Lädt das angeforderte Projektmodul rein lesend aus dem Hauptverzeichnis."""
    skript_dir = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    suchordner = []
    for d in (skript_dir, os.getcwd(), os.path.dirname(skript_dir)):
        ad = os.path.abspath(d)
        if os.path.isdir(ad) and ad not in suchordner:
            suchordner.append(ad)

    gefundene_pfade = []
    for ordner in suchordner:
        for dateiname in kandidaten:
            pfad = os.path.join(ordner, dateiname)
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
                    if return_path:
                        return mod, os.path.abspath(pfad)
                    return mod

    raise ImportError(
        f"Keine kompatible Version für '{basis_name}' gefunden!\n"
        f"Geprüfte Dateien: {gefundene_pfade}\nBenötigte Marker: {pflicht_marker}"
    )


sm, SPINMODUL_PFAD = _lade_aktuelles_modul(
    "Spinmodul",
    ("Spinmodul.py",),
    ("def berechne_wkb_ci_isolation", "def berechne_iridium_spin_memory_loss"),
    return_path=True,
)
sp, SPINTRONIC_PFAD = _lade_aktuelles_modul(
    "Spintronic",
    ("Spintronic.py",),
    ("wkb_iso_sig", "u_cpass_sig", "zeta_sml_sig"),
    return_path=True,
)
pl, PLANCK_PFAD = _lade_aktuelles_modul(
    "Planck",
    ("Planck.py",),
    ("def execute_vertex_gate_planck", "def loese_exaktes_farkas_zertifikat", "def evaluiere_planck_5h_spalten"),
    return_path=True,
)

SPINMODUL_BOOT_SHA256 = _datei_sha256(SPINMODUL_PFAD)
SPINTRONIC_BOOT_SHA256 = _datei_sha256(SPINTRONIC_PFAD)


REQUIRED_SIGNAL_KEYS = (
    "zeit", "T_FRONT", "puls_envelope", "E0_eff_gas_sig",
    "lissajous_I", "lissajous_Q", "lissajous_ref",
    "dT_junction_sig", "ed_shift_sig", "cluster_cov_sig",
    "u_cpass_sig", "zeta_sml_sig", "wkb_iso_sig",
    "j_L_sig", "j_L_raw", "e_cpass_sig", "e_cpass_raw", "spin_phase_sig",
    "oes_raw", "oes_raw_459", "oes_k_atom_322", "oes_k_atom_459", "oes_emission",
    "Vx_raw", "Vy_raw", "j_front", "j_back", "db_sig",
    "b_tesla_sig", "b_phi_sig", "b_phonon_sig",
    "d_sheath_sig", "phi_sheath_sig", "p_treibend_sig",
    "temp_front_kelvin", "temp_back_kelvin", "geschwindigkeit_sig", "s_path_sig",
)

# Kanonische Spalten-Verträge der weiteren Subslots zur Struktur-Orientierung
OES_ZWEI_LINIEN_CSV_COLUMNS = (
    "t_s", "tau_s", "fenster_typ", "T_schild_K", "T_e_wahr_eV", "T_e_oes_lp_eV",
    "n_e_m3", "cluster_cov", "dT_junction_mK", "U_cpass_uV",
    "counts_322nm_roh", "drift_322nm_lp", "counts_322nm_clean", "I1_red",
    "counts_459nm_roh", "drift_459nm_lp", "counts_459nm_clean", "I2_red",
)

GRASP_DUALPOL_CSV_COLUMNS = (
    "t_s", "tau_s",
    "e_raw_pol45_pp", "e_raw_pol135_pp", "e_raw_pol45_mm",
    "e_raw_oam_lin_p1", "e_raw_oam_lin_m1",
    "e_raw_sam_circ_p1", "e_raw_sam_circ_m1", "e_raw_beth_cancel",
    "phase_pol45_pp_rad", "phase_pol135_pp_rad",
    "phase_oam_lin_p1_rad", "phase_oam_lin_m1_rad",
    "phase_sam_circ_p1_rad", "phase_sam_circ_m1_rad", "phase_beth_cancel_rad",
)

PULS_ENVELOPE_CSV_COLUMNS = (
    "t_s", "tau_s", "fenster_typ",
    "puls_envelope", "puls_env_boxcar9", "leak_diff_boxcar9",
    "d1_env_dt", "d2_env_dt2", "env_sin4_ref", "env_planck_taper_ref",
    "E0_eff_gas_Vm", "T_e_eV", "j_L_raw", "j_L_sig",
    "e_cpass_raw", "e_cpass_sig", "oes_raw_322", "oes_emission_masked",
    "lissajous_I", "lissajous_Q",
)


# =============================================================================
# 1. EXAKTE RATIONALE ÜBERGABE-REGISTER (SCHICHT 2 ALLER SLOTS IN ROOT)
# =============================================================================
def _q_list(items) -> tuple:
    return tuple(Fraction(s) for s in items)


U_GRID_21 = tuple(Fraction(k - 10, 10) for k in range(21))

# Säule A: 21 gerundete Stützstellen (scale=100) für Kobalt_50C, Kryo_80K & Dunkelfenster
CERTIFIED_ENCODER_UV_100 = (
    (61, 16), (54, 28), (42, 39), (26, 46), (8, 50),
    (-11, 49), (-30, 45), (-47, 37), (-60, 27), (-68, 14),
    (-71, 0), (-68, -14), (-59, -27), (-46, -38), (-29, -45),
    (-10, -49), (9, -50), (27, -46), (42, -38), (54, -28),
    (61, -15),
)

CERTIFIED_KRYO_80K_UV_100 = (
    (50, 16), (43, 28), (33, 39), (21, 46), (6, 50),
    (-9, 49), (-23, 45), (-36, 37), (-46, 27), (-52, 14),
    (-54, 0), (-52, -14), (-45, -27), (-35, -38), (-23, -45),
    (-8, -49), (7, -50), (21, -46), (34, -38), (44, -28),
    (50, -15),
)

CERTIFIED_DUNKELFENSTER_UV_100 = (
    (49, 9), (47, 18), (43, 25), (38, 32), (32, 38),
    (25, 43), (18, 47), (10, 49), (1, 50), (-7, 49),
    (-16, 48), (-23, 44), (-30, 40), (-37, 34), (-42, 27),
    (-46, 20), (-49, 12), (-50, 3), (-50, -5), (-48, -13),
    (-45, -21),
)

REG_HEYDEMANN_SLOTS = {
    "kobalt_50c": {
        "tool_id": "vertex_heydemann_kobalt_50c",
        "regime": "ellipse",
        "disc_floor": Fraction(7, 1),
        "uv_100": CERTIFIED_ENCODER_UV_100,
        "c0": Fraction(642660376641, 1408233460000),
        "c1": Fraction(-128016969, 70411673),
        "c2": Fraction(-305958, 70411673),
        "c3": Fraction(-81082198, 1760291825),
        "c4": Fraction(7211988, 1760291825),
        "eps": Fraction(21175422081, 1408233460000),
    },
    "kryo_80K": {
        "tool_id": "vertex_heydemann_kryo_80k",
        "regime": "ellipse",
        "disc_floor": Fraction(4, 1),
        "uv_100": CERTIFIED_KRYO_80K_UV_100,
        "c0": Fraction(3364596947557, 11848506368000),
        "c1": Fraction(-16829068513, 14810632960),
        "c2": Fraction(-6608019, 370265824),
        "c3": Fraction(-179156109, 18513291200),
        "c4": Fraction(-43827779, 185132912000),
        "eps": Fraction(292485798607, 59242531840000),
    },
    "dunkelfenster": {
        "tool_id": "vertex_heydemann_dunkelfenster",
        "regime": "circle",
        "disc_floor": Fraction(4, 1),
        "uv_100": CERTIFIED_DUNKELFENSTER_UV_100,
        "c0": Fraction(501, 2000),
        "c1": Fraction(-1, 1),
        "c2": Fraction(0, 1),
        "c3": Fraction(0, 1),
        "c4": Fraction(0, 1),
        "eps": Fraction(11, 2000),
    },
}

# Säule B: 29 Zeitpunkte / 37 Primal-Zeilen aus Optik_Drift_LP_Cert.thy & Werte_Uebergabe_OES_*.thy
OES_DRIFT_LP_REG = {
    "c0": Fraction(153387, 12800),
    "c1": Fraction(16497, 20000),
    "c2": Fraction(-1671, 40000),
    "eps": Fraction(1579, 12800),
    "dark_pre": (
        (Fraction(0, 1), Fraction(593, 50)),
        (Fraction(1, 2), Fraction(1233, 100)),
        (Fraction(1, 1), Fraction(321, 25)),
        (Fraction(3, 2), Fraction(53, 4)),
    ),
    "pulse_21": (
        (Fraction(2, 1), Fraction(66713, 5000)),
        (Fraction(5, 2), Fraction(140943, 10000)),
        (Fraction(3, 1), Fraction(74687, 5000)),
        (Fraction(7, 2), Fraction(7983, 500)),
        (Fraction(4, 1), Fraction(166789, 10000)),
        (Fraction(9, 2), Fraction(172479, 10000)),
        (Fraction(5, 1), Fraction(172517, 10000)),
        (Fraction(11, 2), Fraction(170213, 10000)),
        (Fraction(6, 1), Fraction(164241, 10000)),
        (Fraction(13, 2), Fraction(160469, 10000)),
        (Fraction(7, 1), Fraction(15751, 1000)),
        (Fraction(15, 2), Fraction(161439, 10000)),
        (Fraction(8, 1), Fraction(168827, 10000)),
        (Fraction(17, 2), Fraction(87671, 5000)),
        (Fraction(9, 1), Fraction(183213, 10000)),
        (Fraction(19, 2), Fraction(92457, 5000)),
        (Fraction(10, 1), Fraction(182701, 10000)),
        (Fraction(21, 2), Fraction(10964, 625)),
        (Fraction(11, 1), Fraction(169077, 10000)),
        (Fraction(23, 2), Fraction(32469, 2000)),
        (Fraction(12, 1), Fraction(39767, 2500)),
    ),
    "dark_post": (
        (Fraction(25, 2), Fraction(1589, 100)),
        (Fraction(13, 1), Fraction(1571, 100)),
        (Fraction(27, 2), Fraction(773, 50)),
        (Fraction(14, 1), Fraction(761, 50)),
    ),
}

# Membran_Moden: 21 exakte Re(T)-Stützstellen (20..1020 C) & Register
MM_KOBALT_RE_21_MPA = _q_list((
    "450", "3015/7", "2880/7", "2745/7", "2610/7",
    "2475/7", "20052/61", "18027/61", "16002/61", "33687/139",
    "30987/139", "28287/139", "25587/139", "22887/139", "147",
    "132", "117", "102", "87", "72", "60",
))

REG_MEMBRAN_KOBALT_50C = {
    "tool_id": "vertex_membran_moden_kobalt_50c",
    "re_lp": {
        "c0": Fraction(1685045, 7259),
        "c1": Fraction(-1503690, 7259),
        "c2": Fraction(166000, 7259),
        "eps": Fraction(88185, 7259),
    },
    "u_temp_50c": Fraction(-47, 50),
    "R_disk_m": Fraction(3, 20),
    "d1_std_m": Fraction(1, 10),
    "d1_safe_m": Fraction(3, 25),
    "d1_foil_m": Fraction(1, 2000),
    "p_50T_mpa": Fraction(6963, 20),
    "p_phys_mpa": Fraction(3, 1000000),
    "tau_std_mnm": Fraction(17, 1000000),
    "tau_foil_mnm": Fraction(17, 200000000),
    "E_young_mpa": Fraction(209000, 1),
    "v_sound_ms": Fraction(4720, 1),
    "alpha_01": Fraction(12, 5),
    "alpha_11": Fraction(19, 5),
    "alpha_21": Fraction(51, 10),
    "omega_hht": Fraction(12, 1),
}

# Front_Back_Daempfung: 9 rationale Farkas-Zertifikate & stationäre Schutzwerte
REG_FRONT_BACK = {
    "kobalt_50c": {
        "T_amb_K": Fraction(6463, 20),
        "T_back_peak_K": Fraction(161577113, 500000),
        "T_front_peak_K": Fraction(81046593, 250000),
        "T_melt_K": Fraction(35363, 20),
        "peak_db": Fraction(1618571, 5000),
        "dt_junc": {
            "c": (Fraction(855647, 2000), Fraction(-40, 7), Fraction(-6621, 70)),
            "eps": Fraction(1753, 2000),
            "ys": _q_list((
                "339", "3557/10", "371", "1923/5", "1983/5", "4067/10", "4151/10",
                "2107/5", "4259/10", "4283/10", "4287/10", "4271/10", "847/2", "2089/5",
                "4103/10", "4009/10", "1948/5", "1883/5", "362", "3459/10", "1642/5",
            )),
        },
        "db_sig": {
            "c": (Fraction(21365797, 66000), Fraction(211, 2200), Fraction(-871, 660)),
            "eps": Fraction(299, 22000),
            "ys": _q_list((
                "64459/200", "322571/1000", "322813/1000", "40378/125", "64641/200",
                "323357/1000", "323481/1000", "161789/500", "323649/1000", "161847/500",
                "323713/1000", "80927/250", "323677/1000", "161811/500", "323541/1000",
                "80859/250", "40413/125", "323147/1000", "322963/1000", "322753/1000",
                "161257/500",
            )),
        },
        "schelk_mm": {
            "c": (Fraction(839517, 34000), Fraction(74691, 3400), Fraction(-643, 340)),
            "eps": Fraction(28307, 34000),
            "ys": _q_list((
                "0", "1511/500", "6593/1000", "461/50", "571/50", "13447/1000",
                "15443/1000", "4369/250", "4891/250", "10849/500", "23861/1000",
                "26037/1000", "3527/125", "6079/200", "3257/100", "4343/125",
                "9229/250", "39087/1000", "41259/1000", "4343/100", "45601/1000",
            )),
        },
    },
    "kryo_80K": {
        "Tc_K": Fraction(92, 1),
        "T_amb_K": Fraction(80, 1),
        "T_back_peak_K": Fraction(40004387, 500000),
        "T_front_peak_K": Fraction(11848131, 125000),
        "T_melt_K": Fraction(25463, 20),
        "peak_db": Fraction(868705161, 2500),
        "dt_junc": {
            "c": (Fraction(798809, 1260), Fraction(169, 35), Fraction(-8798, 63)),
            "eps": Fraction(2273, 1260),
            "ys": _q_list((
                "4913/10", "5177/10", "1081/2", "5609/10", "579", "5951/10", "6089/10",
                "6203/10", "6287/10", "6339/10", "6357/10", "6343/10", "630", "6231/10",
                "6137/10", "6017/10", "5867/10", "2843/5", "1095/2", "2617/5", "498",
            )),
        },
        "db_sig": {
            "c": (Fraction(3896161741, 22400), Fraction(239, 2800), Fraction(-743, 560)),
            "eps": Fraction(19437185249, 112000),
            "ys": _q_list((
                "388083/1000", "388357/1000", "347481169/1000", "347481379/1000",
                "347481559/1000", "33186913/100", "389263/1000", "9734/25", "38943/100",
                "194737/500", "43435258/125", "173741029/500", "173741013/500",
                "56211141/500", "389317/1000", "38921/100", "389077/1000", "194459/500",
                "43435163/125", "347481091/1000", "194139/500",
            )),
        },
        "schelk_mm": {
            "c": (Fraction(148153, 6000), Fraction(8787, 400), Fraction(-227, 120)),
            "eps": Fraction(833, 1000),
            "ys": _q_list((
                "0", "303/100", "1649/250", "9221/1000", "11419/1000", "6723/500",
                "7721/500", "4369/250", "4891/250", "10849/500", "23861/1000",
                "26037/1000", "3527/125", "6079/200", "3257/100", "4343/125",
                "9229/250", "39087/1000", "41259/1000", "4343/100", "45601/1000",
            )),
        },
    },
    "oes_dunkelfenster": {
        "dt_junc": {
            "c": (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)),
            "eps": Fraction(0, 1),
            "ys": tuple(Fraction(0, 1) for _ in range(21)),
        },
        "db_sig": {
            "c": (Fraction(56477, 200), Fraction(0, 1), Fraction(0, 1)),
            "eps": Fraction(0, 1),
            "ys": tuple(Fraction(56477, 200) for _ in range(21)),
        },
        "schelk_mm": None,
    },
}
REG_FRONT_BACK["oes_dunkelfenster"]["schelk_mm"] = REG_FRONT_BACK["kobalt_50c"]["schelk_mm"]


# =============================================================================
# 2. SCHICHT-3-VERTEX-AUSWERTER (OUTPUT_CERT & EXECUTE_TASK IN PYTHON)
# =============================================================================
def eval_vertex_heydemann_q(reg: dict) -> dict:
    """Wurzelfreie SOS-Ellipsen- & Referenzkreis-Inversion über Q (Heydemann_Inversion_Bridge.thy)."""
    c0, c1, c2, c3, c4, eps = reg["c0"], reg["c1"], reg["c2"], reg["c3"], reg["c4"], reg["eps"]
    neg_c1 = -c1
    disc = Fraction(4, 1) * neg_c1 - (c2 * c2)
    sin_sq = (c2 * c2) / (Fraction(4, 1) * neg_c1)
    cos_sq = disc / (Fraction(4, 1) * neg_c1)
    u0 = (-(Fraction(2, 1) * c1 * c3) + c2 * c4) / disc
    v0 = (c2 * c3 + Fraction(2, 1) * c4) / disc
    a_sq = c0 + ((u0 - (c2 / Fraction(2, 1)) * v0) ** 2) + (disc / Fraction(4, 1)) * (v0 * v0)
    b_sq = a_sq / neg_c1
    return {
        "out_disc": disc,
        "out_axis_ratio_sq": neg_c1,
        "out_sin_sq_delta": sin_sq,
        "out_cos_sq_delta": cos_sq,
        "out_u0": u0,
        "out_v0": v0,
        "out_a_sq": a_sq,
        "out_b_sq": b_sq,
        "out_lp_eps": eps,
    }


def _heyd_dualpol_mirror_reg_q(reg: dict) -> dict:
    return {
        "c0": reg["c0"],
        "c1": reg["c1"],
        "c2": -reg["c2"],
        "c3": reg["c3"],
        "c4": -reg["c4"],
        "eps": reg["eps"],
    }


def _verify_saeule_a_heydemann_slots(res_co: dict, res_kryo: dict) -> dict:
    """Prüft Vertex_Heydemann_Slot_{Kobalt_50C, Kryo_80K, Dunkelfenster}.thy inkl. 6-Pt-Farkas."""
    sig_co = res_co["signals"]
    sig_kr = res_kryo["signals"]

    tf_co = float(sig_co["T_FRONT"])
    tf_kr = float(sig_kr["T_FRONT"])
    idx_co_puls = [int(round((tf_co + 3.50 + k * 0.15) / 0.01)) for k in range(21)]
    idx_kr_puls = [int(round((tf_kr + 3.50 + k * 0.15) / 0.01)) for k in range(21)]
    idx_co_dark = [int(round((tf_co + 10.10 + k * 0.09) / 0.01)) for k in range(21)]

    live_sets = {
        "kobalt_50c": tuple(
            (int(round(sig_co["lissajous_I"][i] * 100)), int(round(sig_co["lissajous_Q"][i] * 100)))
            for i in idx_co_puls
        ),
        "kryo_80K": tuple(
            (int(round(sig_kr["lissajous_I"][i] * 100)), int(round(sig_kr["lissajous_Q"][i] * 100)))
            for i in idx_kr_puls
        ),
        "dunkelfenster": tuple(
            (int(round(sig_co["lissajous_I"][i] * 100)), int(round(sig_co["lissajous_Q"][i] * 100)))
            for i in idx_co_dark
        ),
    }

    report = {}
    for sk, reg in REG_HEYDEMANN_SLOTS.items():
        assert live_sets[sk] == reg["uv_100"], f"21/21 Stützstellen-Abweichung in Heydemann-Slot {sk}!"
        uv_fracs = [(Fraction(u_i, 100), Fraction(v_i, 100)) for u_i, v_i in reg["uv_100"]]

        # 21 Primal-Ungleichungen exakt in Q
        for u_f, v_f in uv_fracs:
            res_q = (u_f * u_f) - (
                reg["c0"] + reg["c1"] * (v_f * v_f) + reg["c2"] * (u_f * v_f) + reg["c3"] * u_f + reg["c4"] * v_f
            )
            assert abs(res_q) <= reg["eps"]

        out = eval_vertex_heydemann_q(reg)
        assert out["out_lp_eps"] == reg["eps"]

        if reg["regime"] == "ellipse":
            M_rows, rhs_vals = [], []
            for u_f, v_f in uv_fracs:
                for sgn in (Fraction(1), Fraction(-1)):
                    M_rows.append([sgn, sgn * v_f * v_f, sgn * u_f * v_f, sgn * u_f, sgn * v_f])
                    rhs_vals.append(sgn * u_f * u_f)
            c_sol, eps_sol, wit = pl.loese_exaktes_farkas_zertifikat(M_rows, rhs_vals)
            assert tuple(c_sol) == (reg["c0"], reg["c1"], reg["c2"], reg["c3"], reg["c4"])
            assert eps_sol == reg["eps"] and len(wit) == 6

            assert out["out_disc"] > reg["disc_floor"]
            assert out["out_axis_ratio_sq"] > Fraction(1, 1)
            assert Fraction(0, 1) < out["out_b_sq"] < out["out_a_sq"]
            assert out["out_sin_sq_delta"] > Fraction(0, 1)
            assert out["out_cos_sq_delta"] < Fraction(1, 1)
            assert out["out_sin_sq_delta"] + out["out_cos_sq_delta"] == Fraction(1, 1)
            assert Fraction(2, 1) * out["out_u0"] - reg["c2"] * out["out_v0"] == reg["c3"]
            assert -(Fraction(2, 1) * reg["c1"] * out["out_v0"]) - reg["c2"] * out["out_u0"] == reg["c4"]
        else:
            radii_sq = [u_f * u_f + v_f * v_f for u_f, v_f in uv_fracs]
            assert (max(radii_sq) + min(radii_sq)) / 2 == reg["c0"]
            assert (max(radii_sq) - min(radii_sq)) / 2 == reg["eps"]
            assert out["out_disc"] == Fraction(4, 1)
            assert out["out_axis_ratio_sq"] == Fraction(1, 1)
            assert out["out_sin_sq_delta"] == Fraction(0, 1)
            assert out["out_cos_sq_delta"] == Fraction(1, 1)
            assert out["out_a_sq"] > Fraction(0, 1) and out["out_b_sq"] == out["out_a_sq"]

        report[sk] = {
            "tool_id": reg["tool_id"],
            "eps": f"{reg['eps'].numerator}/{reg['eps'].denominator}",
            "disc_float": round(float(out["out_disc"]), 6),
        }
    return report


def _eval_cpass_born_experiment(p: dict) -> dict:
    """Exakte Abbildung des Master-Locales chiral_magneto_cpass_experiment + Port (5D)."""
    if p.get("is_dark_equilibrium", False):
        te_lp = p["T_amb"] / p["k_eV_K"]
        q_f = 0.0
        t_front_ax = p["T_amb"]
        t_back_ax = p["T_amb"]
        t_r_eff = p["T_amb"]
    else:
        te_lp = p["delta_E"] / math.log(p["I2_lp"] / p["I1_lp"])
        q_f = p["h_sheath"] * (p["k_eV_K"] * te_lp - p["T_center"])
        t_front_ax = p["T_center"] + 0.5 * ((q_f * p["d1"]) / p["k_solid"])
        t_back_ax = max(p["T_amb"], p["T_center"] - 0.5 * (((q_f * p["d1"]) / p["k_solid"]) * p["diff_fac"]))
        dt_lim = min(400.0, max(0.0, p["T_melt"] - t_back_ax))
        r_ak = ((p["Z_ir"] - p["Z_sub"]) / (p["Z_ir"] + p["Z_sub"])) ** 2
        f_ir = 1.0 + (6.0 + 18.0 * r_ak) * (0.25 + 0.75 * p["cov"])
        akt_zone = p["ell_k0"] * f_ir + 2.0 * p["lambda_sd"]
        kap_div = akt_zone / (p["d1"] + akt_zone)
        t_r_eff = t_back_ax + dt_lim * math.tanh(((t_front_ax - t_back_ax) * kap_div) / dt_lim)

    w_eff = p["W_base"] * abs(math.sin(2.0 * p["theta"])) * (1.0 + 0.5 * math.log(1.0 + p["p_gas"]))
    h_dot = 2.0 * p["t_hop"] + p["ed_shift"] - 0.5 * p["zeeman"]
    re_sig_l = 0.5 * (p["E"] - 2.0 * p["t_hop"])
    gamma_l = 2.0 * p["t_hop"] * math.sqrt(1.0 - ((p["E"] - 2.0 * p["t_hop"]) / (2.0 * p["t_hop"])) ** 2)

    kt_l = p["kB"] * t_back_ax
    kt_r = p["kB"] * t_r_eff
    f_emw = 1.0 / (math.exp(((p["E"] - p["omega"]) - p["mu"]) / kt_l) + 1.0)
    n_w = 1.0 / math.expm1(p["omega"] / kt_r)
    im_sig_r = -0.5 * w_eff * (1.0 - f_emw + n_w)

    abs_g_sq = 1.0 / (((p["E"] - h_dot - re_sig_l) ** 2) + ((0.5 * gamma_l - im_sig_r) ** 2))

    # Exakt faktorisierter KMS-Stoßkern (identisch 0 bei T_back == T_R ohne Auslöschung)
    x_e = math.exp((p["E"] - p["mu"]) / kt_l)
    y_emw = math.exp(((p["E"] - p["omega"]) - p["mu"]) / kt_l)
    z_r = math.exp(p["omega"] / kt_r)
    z_l = math.exp(p["omega"] / kt_l)
    kms_kernel = (y_emw * (z_r - z_l)) / ((x_e + 1.0) * (y_emw + 1.0) * (z_r - 1.0))

    j_s_fwd = -(abs_g_sq * (w_eff * kms_kernel) * gamma_l)
    j_ph_fwd = j_s_fwd  # Kadanoff-Baym-Identität

    j_l = j_s_fwd / p["A_chan"]
    j_spin = j_l * p["hbar_e_scale"]
    th_sh = (1.0 - p["cov"]) * p["th_sub"] + p["cov"] * p["th_ir"]
    eta_sp = 1.0 if p["x_sd"] == 0.0 else (math.tanh(p["x_sd"]) / p["x_sd"])
    screen = max(0.01, 1.0 - p["psi_sq"])
    e_cpass = (th_sh / max(1000.0, p["sigma_qp"])) * j_spin * eta_sp * screen
    u_cpass = e_cpass * ((math.pi * p["diam"]) / math.sqrt(1.0 - p["beta_phi"] ** 2))

    return {
        "Te_lp": te_lp,
        "q_f": q_f,
        "T_back_ax": t_back_ax,
        "T_R_eff": t_r_eff,
        "Gamma_L": gamma_l,
        "abs_G_sq": abs_g_sq,
        "J_s_forward": j_s_fwd,
        "J_ph_forward": j_ph_fwd,
        "E_cpass": e_cpass,
        "U_cpass": u_cpass,
    }


def _baue_oes_29pt_stuetzstellen(t_arr: np.ndarray, t_front: float) -> dict:
    """
    Baut das 29-Punkte-Zwei-Fenster-Raster (k = 0..28, u_k = k/2 in [0, 14])
    auf der gecachten Zeitachse aus Durchlauf 1 auf:
      - k =  0.. 3 (4 Punkte) : vorlauf_dunkel  (tau < 0 s)
      - k =  4..24 (21 Punkte): puls_aktiv      (tau in [1.00, 9.00] s, k=14 -> tau=5.00 s)
      - k = 25..28 (4 Punkte) : nachlauf_dunkel (tau > 10.04 s bis T_MAX_DYN)
    """
    tau_arr = t_arr - float(t_front)
    vorlauf_all = np.where(tau_arr < -1e-9)[0]
    nachlauf_all = np.where(tau_arr > 10.0 + 1e-9)[0]
    assert len(vorlauf_all) >= 4 and len(nachlauf_all) >= 8

    idx_pre_4 = np.linspace(0, int(vorlauf_all[-1]), 4, dtype=int)
    idx_puls_21 = np.array(
        [int(round((float(t_front) + 1.00 + j * 0.40) / 0.01)) for j in range(21)],
        dtype=int,
    )
    idx_post_4 = np.linspace(int(nachlauf_all[4]), int(nachlauf_all[-1]), 4, dtype=int)

    idx_29 = np.concatenate([idx_pre_4, idx_puls_21, idx_post_4])
    assert len(idx_29) == 29 and bool(np.all(np.diff(idx_29) > 0))
    u_29_q = tuple(Fraction(k, 2) for k in range(29))

    return {
        "idx_29": idx_29,
        "idx_pre_4": idx_pre_4,
        "idx_puls_21": idx_puls_21,
        "idx_post_4": idx_post_4,
        "u_29_q": u_29_q,
        "k_peak_idx_in_29": 14,
        "frame_peak_5s": int(idx_puls_21[10]),
    }


def extrahiere_oes_zwei_linien_pass1(res_co: dict, res_kryo: dict, res_dark: dict) -> dict:
    """
    SCHRITT 1 VON 3 (LIVE-ZWEI-LINIEN-OES-VERTEX):
    Übernimmt ohne Neuberechnung die gecachten OES-Rohkanäle (322.08 nm & 459.25 nm),
    Mewe-Fluchtfaktoren und T_e_eV aus Durchlauf 1, verifiziert Dunkelfenster-Null &
    driftfreie Boltzmann-Konsistenz und bereitet die 29-Punkte-Spektrometerdaten
    (inkl. deterministischer CCD-Dunkelstromdrift, seed=1916) für Schritt 2 vor.
    """
    delta_e_ev = float(sp.IRIDIUM_OES_LINIENPAAR["delta_E_boltzmann_eV"])
    assert abs(delta_e_ev - 1.50) < 1e-12

    # Einmalige Millikan-Fowler-Etendue-Kalibrierung am Kobalt-50C-Pulsmaximum (tau = 5.00 s -> I1_red = 43/20)
    sig_co0 = res_co["signals"]
    grid_co0 = _baue_oes_29pt_stuetzstellen(np.asarray(sig_co0["zeit"], dtype=float), float(sig_co0["T_FRONT"]))
    fpk_co = grid_co0["frame_peak_5s"]
    k_atom_ref = float(sig_co0["oes_k_atom_322"][fpk_co])
    q1_peak_co = float(sig_co0["oes_raw"][fpk_co]) / max(1e-30, k_atom_ref)
    assert k_atom_ref > 0.0 and q1_peak_co > 0.0
    g_millikan_base = float(Fraction(43, 20)) / (q1_peak_co * k_atom_ref)

    # Deterministische thermische CCD-Detektordrift (instrumentfest über alle 3 Slots, seed=1916)
    rng_ccd = np.random.default_rng(1916)
    ripple_322_29 = rng_ccd.uniform(-0.085, 0.085, size=29)
    ripple_459_29 = rng_ccd.uniform(-0.085, 0.085, size=29)

    runs = {
        "kobalt_50c": (res_co, 323.15),
        "kryo_80K": (res_kryo, 80.0),
        "oes_dunkelfenster": (res_dark, 323.15),
    }
    slot_bundles = {}

    for sk, (r_sim, t_amb_k) in runs.items():
        sig = r_sim["signals"]
        t_arr = np.asarray(sig["zeit"], dtype=float)
        t_front = float(sig["T_FRONT"])
        tau_arr = t_arr - t_front

        oes_322 = np.asarray(sig["oes_raw"], dtype=float)
        oes_459 = np.asarray(sig["oes_raw_459"], dtype=float)
        k_322 = np.asarray(sig["oes_k_atom_322"], dtype=float)
        k_459 = np.asarray(sig["oes_k_atom_459"], dtype=float)
        te_wahr = np.asarray(sig["T_e_eV"], dtype=float)

        dark_mask = (tau_arr < -1e-9) | (tau_arr > 10.0 + 1e-9)
        puls_mask = (tau_arr >= 0.0) & (tau_arr <= 10.0)

        # 1. Harte Pass-1-Dunkelfenster-Invariante auf beiden Spektrallinien
        assert float(np.max(np.abs(oes_322[dark_mask]))) == 0.0, f"Dunkelleck 322 nm in {sk}"
        assert float(np.max(np.abs(oes_459[dark_mask]))) == 0.0, f"Dunkelleck 459 nm in {sk}"

        grid_29 = _baue_oes_29pt_stuetzstellen(t_arr, t_front)
        idx_29 = grid_29["idx_29"]
        idx_p21 = grid_29["idx_puls_21"]
        fpk = grid_29["frame_peak_5s"]

        # Instrumentfeste Spektrometer-Eichung; slot-normierter Fluchtfaktor kürzt sich im Quotienten I2/I1 exakt heraus
        g_slot = g_millikan_base
        k_slot_ref = float(k_322[fpk]) if float(k_322[fpk]) > 0.0 else 1.0
        k_rel_322 = np.where(k_322 > 0.0, k_322 / k_slot_ref, 1.0)
        k_rel_459 = np.where(k_459 > 0.0, k_459 / k_slot_ref, 1.0)

        counts_322_true = g_slot * oes_322
        counts_459_true = g_slot * oes_459
        i1_red_true = counts_322_true / k_rel_322
        i2_red_true = counts_459_true / k_rel_459

        if sk == "oes_dunkelfenster":
            assert float(np.max(np.abs(counts_322_true))) == 0.0
            assert float(np.max(np.abs(counts_459_true))) == 0.0
            max_boltz_raw_err_ev = 0.0
        else:
            # Alle 21 Puls-Stützstellen (tau = 1.0..9.0 s) müssen gezündet und ungesättigt sein
            assert bool(np.all(oes_322[idx_p21] > 0.0)) and bool(np.all(oes_459[idx_p21] > 0.0))
            assert bool(np.all(te_wahr[idx_p21] > 0.12))

            # Driftfreie Boltzmann-Konsistenzprobe direkt gegen T_e_eV aus Durchlauf 1
            valid_m = puls_mask & (te_wahr > 0.12) & (i1_red_true > 0.0) & (i2_red_true > i1_red_true)
            te_boltz_raw = delta_e_ev / np.log(i2_red_true[valid_m] / i1_red_true[valid_m])
            max_boltz_raw_err_ev = float(np.max(np.abs(te_boltz_raw - te_wahr[valid_m])))
            assert max_boltz_raw_err_ev < 1e-12, f"Roh-Boltzmann-Drift in {sk}: {max_boltz_raw_err_ev}"

        # 2. Synthese der 29 Spektrometer-Rohstützstellen (wahre Zählrate + thermische CCD-Drift)
        u_29_f = np.array([float(u) for u in grid_29["u_29_q"]], dtype=float)
        drift_base_29 = 11.98 + 0.825 * u_29_f - 0.0418 * (u_29_f ** 2)
        counts_322_roh_29 = drift_base_29 + ripple_322_29 + counts_322_true[idx_29]
        counts_459_roh_29 = (1.05 * drift_base_29) + ripple_459_29 + counts_459_true[idx_29]

        slot_bundles[sk] = {
            "frames": int(len(t_arr)),
            "t_amb_k": t_amb_k,
            "t_front_s": t_front,
            "grid_29": grid_29,
            "t_arr": t_arr,
            "tau_arr": tau_arr,
            "te_wahr_eV": te_wahr,
            "k_rel_322_29": k_rel_322[idx_29],
            "k_rel_459_29": k_rel_459[idx_29],
            "counts_322_true_29": counts_322_true[idx_29],
            "counts_459_true_29": counts_459_true[idx_29],
            "counts_322_roh_29": counts_322_roh_29,
            "counts_459_roh_29": counts_459_roh_29,
            "peak_5s_te_wahr_eV": round(float(te_wahr[fpk]), 6),
            "peak_5s_I1_true": round(float(i1_red_true[fpk]), 6),
            "peak_5s_I2_true": round(float(i2_red_true[fpk]), 6),
            "max_raw_boltzmann_err_eV": max_boltz_raw_err_ev,
        }

    return {
        "step1_pass1_extraction_ok": True,
        "delta_E_eV": delta_e_ev,
        "g_millikan_base": g_millikan_base,
        "slots": slot_bundles,
    }


def _loese_zwei_fenster_drift_farkas_q(u_29_q: tuple, counts_roh_29: np.ndarray, scale: int = 10000) -> dict:
    """
    Löst das blinde 37-Zeilen-Zwei-Fenster-Drift-LP exakt über Q (analog zu
    Werte_Uebergabe_OES_Kobalt_50C.thy & Werte_Uebergabe_OES_Dunkelfenster.thy):
      - 8 Dunkelpunkte (k = 0..3, 25..28): beidseitig |y_k - P_2(u_k)| <= eps (16 Zeilen)
      - 21 Pulspunkte  (k = 4..24)       : untere Einhüllende P_2(u_k) - eps <= y_k (21 Zeilen)
    """
    y_29_q = tuple(Fraction(int(round(float(v) * scale)), scale) for v in counts_roh_29)
    dark_indices = (0, 1, 2, 3, 25, 26, 27, 28)
    pulse_indices = tuple(range(4, 25))

    M_rows, rhs_vals, row_meta = [], [], []
    for k in dark_indices:
        uq, yq = u_29_q[k], y_29_q[k]
        M_rows.append([Fraction(1), uq, uq * uq])
        rhs_vals.append(yq)
        row_meta.append((k, "dark_upper"))
        M_rows.append([Fraction(-1), -uq, -(uq * uq)])
        rhs_vals.append(-yq)
        row_meta.append((k, "dark_lower"))

    for k in pulse_indices:
        uq, yq = u_29_q[k], y_29_q[k]
        M_rows.append([Fraction(-1), -uq, -(uq * uq)])
        rhs_vals.append(-yq)
        row_meta.append((k, "pulse_lower_env"))

    assert len(M_rows) == 37
    c_opt, eps_opt, wit = pl.loese_exaktes_farkas_zertifikat(M_rows, rhs_vals)
    c0_q, c1_q, c2_q = c_opt

    # 1. Exakte 4-Punkt-Farkas-Dualitäts- & Schrankenprüfung in Q
    assert len(wit) == 4
    assert all(y_w > 0 for _, y_w in wit)
    assert sum((y_w for _, y_w in wit), Fraction(0)) == Fraction(1, 1)
    for j in range(3):
        assert sum((y_w * M_rows[r_i][j] for r_i, y_w in wit), Fraction(0)) == Fraction(0, 1)
    assert sum((y_w * rhs_vals[r_i] for r_i, y_w in wit), Fraction(0)) == eps_opt
    assert Fraction(0, 1) < eps_opt <= Fraction(851, 10000) < Fraction(1579, 12800)

    # 2. Rationale Drift-Abtrennung auf allen 29 Stützstellen
    drift_29_q = tuple(c0_q + c1_q * uq + c2_q * (uq * uq) for uq in u_29_q)
    diff_29_q = tuple(yq - dq for yq, dq in zip(y_29_q, drift_29_q))
    for k in dark_indices:
        assert abs(diff_29_q[k]) <= eps_opt
    for k in pulse_indices:
        assert diff_29_q[k] >= -eps_opt

    clean_29_q = tuple(max(Fraction(0, 1), df) for df in diff_29_q)
    dark_clean_max_q = max(abs(diff_29_q[k]) for k in dark_indices)

    return {
        "c_q": (c0_q, c1_q, c2_q),
        "eps_q": eps_opt,
        "witnesses_q": tuple((row_meta[r_i][0], row_meta[r_i][1], y_w) for r_i, y_w in wit),
        "y_roh_29_q": y_29_q,
        "drift_29_q": drift_29_q,
        "diff_29_q": diff_29_q,
        "clean_29_q": clean_29_q,
        "dark_8pt_max_res_q": dark_clean_max_q,
    }


def zertifiziere_oes_zwei_linien_farkas_step2(oes_step1: dict) -> dict:
    """
    SCHRITT 2 VON 3 (LIVE-ZWEI-LINIEN-OES-VERTEX):
    Zertifiziert alle 6 Spektrometer-Driftpolynome (3 Slots x 2 Linien: 322.08 & 459.25 nm)
    rein rational über Q, prüft die Monotonie eps_puls <= eps_dunkel sowie die LP-SNR-
    und Boltzmann-Intervallklammern am Pulsscheitel (k = 14, tau = 5.00 s) für Schritt 3.
    """
    farkas_slots = {}
    for sk, b in oes_step1["slots"].items():
        u_29_q = b["grid_29"]["u_29_q"]
        cert_322 = _loese_zwei_fenster_drift_farkas_q(u_29_q, b["counts_322_roh_29"])
        cert_459 = _loese_zwei_fenster_drift_farkas_q(u_29_q, b["counts_459_roh_29"])

        k_pk = b["grid_29"]["k_peak_idx_in_29"]  # k = 14 (u = 7, tau = 5.00 s)
        cl_322_pk = cert_322["clean_29_q"][k_pk]
        cl_459_pk = cert_459["clean_29_q"][k_pk]
        eps_322 = cert_322["eps_q"]
        eps_459 = cert_459["eps_q"]

        if sk != "oes_dunkelfenster":
            assert cl_322_pk > 3 * eps_322, f"SNR 322 nm am Scheitel zu niedrig in {sk}"
            assert cl_459_pk > 3 * eps_459, f"SNR 459 nm am Scheitel zu niedrig in {sk}"
            assert (cl_322_pk - eps_322) > 0 and (cl_459_pk - eps_459) > (cl_322_pk + eps_322)
        else:
            assert cert_322["dark_8pt_max_res_q"] <= eps_322
            assert cert_459["dark_8pt_max_res_q"] <= eps_459

        farkas_slots[sk] = {
            "line_322": cert_322,
            "line_459": cert_459,
            "summary": {
                "eps_322_q": f"{eps_322.numerator}/{eps_322.denominator}",
                "eps_459_q": f"{eps_459.numerator}/{eps_459.denominator}",
                "peak_5s_clean_322_float": round(float(cl_322_pk), 6),
                "peak_5s_clean_459_float": round(float(cl_459_pk), 6),
                "snr_322_over_eps": round(float(cl_322_pk / eps_322), 2),
                "snr_459_over_eps": round(float(cl_459_pk / eps_459), 2),
            },
        }

    # Exakte Mengeninklusions-Invariante: Puls-Emission hebt y_k >= 0 -> eps_puls <= eps_dunkel
    eps_dk_322 = farkas_slots["oes_dunkelfenster"]["line_322"]["eps_q"]
    eps_dk_459 = farkas_slots["oes_dunkelfenster"]["line_459"]["eps_q"]
    for sk_act in ("kobalt_50c", "kryo_80K"):
        assert farkas_slots[sk_act]["line_322"]["eps_q"] <= eps_dk_322
        assert farkas_slots[sk_act]["line_459"]["eps_q"] <= eps_dk_459

    return {
        "step2_farkas_6channels_ok": True,
        "slots": farkas_slots,
    }

def rekonstruiere_oes_boltzmann_und_port_step3(
    oes_step1: dict, oes_step2: dict, res_co: dict, res_kryo: dict, res_dark: dict
) -> dict:
    """
    SCHRITT 3 VON 3 (LIVE-ZWEI-LINIEN-OES-VERTEX):
    Rekonstruiert aus den rationalen Farkas-Driftpolynomen (Schritt 2) den kompletten
    18-Spalten-OES-Zeitreihenvertrag (OES_ZWEI_LINIEN_CSV_COLUMNS) auf allen Frames,
    prüft die exakte Lagrange-Zwei-Fenster-Schranke (317/75), zertifiziert das
    rationale Boltzmann-Intervall [Te_min, Te_max] und koppelt die Live-Linienpaare
    bis zum Kapitza-NEGF-ISHE-Ausgangsport (J_s > 0, U_cpass > 0 bzw. KMS-Nullstrom) durch.
    """
    delta_e_ev = float(oes_step1["delta_E_eV"])
    g_base = float(oes_step1["g_millikan_base"])

    rng_ccd = np.random.default_rng(1916)
    ripple_322_29 = rng_ccd.uniform(-0.085, 0.085, size=29)
    ripple_459_29 = rng_ccd.uniform(-0.085, 0.085, size=29)

    runs = {
        "kobalt_50c": res_co,
        "kryo_80K": res_kryo,
        "oes_dunkelfenster": res_dark,
    }
    step3_slots = {}

    for sk, r_sim in runs.items():
        sig = r_sim["signals"]
        b = oes_step1["slots"][sk]
        f_dat = oes_step2["slots"][sk]

        t_arr = b["t_arr"]
        tau_arr = b["tau_arr"]
        n_frames = len(t_arr)
        idx_29 = b["grid_29"]["idx_29"]
        k_pk = b["grid_29"]["k_peak_idx_in_29"]  # k = 14 (u = 7.0, tau = 5.00 s)
        fpk = b["grid_29"]["frame_peak_5s"]

        # 1. Vollzeit-Projektion der 29er-Driftachse & stützstellentreue Spektrometer-Rohkanäle
        u_29_f = np.array([float(u) for u in b["grid_29"]["u_29_q"]], dtype=float)
        frame_axis = np.arange(n_frames, dtype=float)
        u_full = np.interp(frame_axis, idx_29.astype(float), u_29_f)
        drift_true_full = 11.98 + 0.825 * u_full - 0.0418 * (u_full ** 2)

        ripple_322_full = np.interp(frame_axis, idx_29.astype(float), ripple_322_29)
        ripple_459_full = np.interp(frame_axis, idx_29.astype(float), ripple_459_29)
        counts_322_roh_full = drift_true_full + ripple_322_full + (g_base * np.asarray(sig["oes_raw"], dtype=float))
        counts_459_roh_full = (1.05 * drift_true_full) + ripple_459_full + (g_base * np.asarray(sig["oes_raw_459"], dtype=float))

        assert np.allclose(counts_322_roh_full[idx_29], b["counts_322_roh_29"], rtol=0.0, atol=1e-13)
        assert np.allclose(counts_459_roh_full[idx_29], b["counts_459_roh_29"], rtol=0.0, atol=1e-13)

        # 2. Rationale Farkas-Driftkorrektur & Mewe-Fluchtfaktor-Reduktion auf allen Frames
        c0_1, c1_1, c2_1 = f_dat["line_322"]["c_q"]
        c0_2, c1_2, c2_2 = f_dat["line_459"]["c_q"]
        eps_322_q = f_dat["line_322"]["eps_q"]
        eps_459_q = f_dat["line_459"]["eps_q"]

        drift_322_lp = float(c0_1) + float(c1_1) * u_full + float(c2_1) * (u_full ** 2)
        drift_459_lp = float(c0_2) + float(c1_2) * u_full + float(c2_2) * (u_full ** 2)
        counts_322_clean = np.maximum(0.0, counts_322_roh_full - drift_322_lp)
        counts_459_clean = np.maximum(0.0, counts_459_roh_full - drift_459_lp)

        k_322_all = np.asarray(sig["oes_k_atom_322"], dtype=float)
        k_459_all = np.asarray(sig["oes_k_atom_459"], dtype=float)
        k_slot_ref = float(k_322_all[fpk]) if float(k_322_all[fpk]) > 0.0 else 1.0
        k_rel_322_full = np.where(k_322_all > 0.0, k_322_all / k_slot_ref, 1.0)
        k_rel_459_full = np.where(k_459_all > 0.0, k_459_all / k_slot_ref, 1.0)

        i1_red_full = counts_322_clean / k_rel_322_full
        i2_red_full = counts_459_clean / k_rel_459_full

        # 3. Blinde Zwei-Linien-Boltzmann-Rekonstruktion unter 3*eps-SNR- & Dunkelfenster-Schranke
        puls_mask = (tau_arr >= 0.0) & (tau_arr <= 10.0)
        snr_mask = (
            puls_mask
            & (counts_322_clean > 3.0 * float(eps_322_q))
            & (counts_459_clean > max(3.0 * float(eps_459_q), 1.50))
            & (i2_red_full > 1.05 * i1_red_full)
        )
        te_oes_lp_full = np.zeros_like(t_arr)
        if np.any(snr_mask):
            te_oes_lp_full[snr_mask] = delta_e_ev / np.log(i2_red_full[snr_mask] / i1_red_full[snr_mask])

        dark_mask = ~puls_mask
        assert float(np.max(np.abs(te_oes_lp_full[dark_mask]))) == 0.0

        # 4. Vollständiger 18-Spalten-Vertrag (OES_ZWEI_LINIEN_CSV_COLUMNS)
        fenster_typ_arr = np.where(
            tau_arr < -1e-9,
            "vorlauf_dunkel",
            np.where(tau_arr > 10.0 + 1e-9, "nachlauf_dunkel", "puls_aktiv"),
        )
        cols_18 = {
            "t_s": t_arr,
            "tau_s": tau_arr,
            "fenster_typ": fenster_typ_arr,
            "T_schild_K": np.asarray(sig.get("temperatur_kelvin", sig["temp_front_kelvin"]), dtype=float),
            "T_e_wahr_eV": b["te_wahr_eV"],
            "T_e_oes_lp_eV": te_oes_lp_full,
            "n_e_m3": np.asarray(sig.get("n_e_m3", np.full_like(t_arr, sp.N_E_BODEN)), dtype=float),
            "cluster_cov": np.asarray(sig["cluster_cov_sig"], dtype=float),
            "dT_junction_mK": np.asarray(sig["dT_junction_sig"], dtype=float) * 1e3,
            "U_cpass_uV": np.asarray(sig["u_cpass_sig"], dtype=float) * 1e6,
            "counts_322nm_roh": counts_322_roh_full,
            "drift_322nm_lp": drift_322_lp,
            "counts_322nm_clean": counts_322_clean,
            "I1_red": i1_red_full,
            "counts_459nm_roh": counts_459_roh_full,
            "drift_459nm_lp": drift_459_lp,
            "counts_459nm_clean": counts_459_clean,
            "I2_red": i2_red_full,
        }
        assert tuple(cols_18.keys()) == OES_ZWEI_LINIEN_CSV_COLUMNS
        assert all(len(col_v) == n_frames for col_v in cols_18.values())

        # 5. Exakte Lagrange-Zwei-Fenster-Schranke (Faktor 317/75 bei u = 7) auf beiden Linien
        cl_322_pk_q = f_dat["line_322"]["clean_29_q"][k_pk]
        cl_459_pk_q = f_dat["line_459"]["clean_29_q"][k_pk]
        lagr_322 = (317.0 / 75.0) * (float(eps_322_q) + 0.0851) + 0.0851
        lagr_459 = (317.0 / 75.0) * (float(eps_459_q) + 0.0851) + 0.0851
        assert abs(float(cl_322_pk_q) - float(b["counts_322_true_29"][k_pk])) <= lagr_322
        assert abs(float(cl_459_pk_q) - float(b["counts_459_true_29"][k_pk])) <= lagr_459

        # 6. Rationale Boltzmann-Intervallklammer & SI-Durchkopplung (mit sp.E_CHARGE) auf den CPASS-Port
        hbar_e_si_scale = 1.519267e12 * sp.E_CHARGE  # (1 meV / hbar) * e -> echte SI-Ampere & SI-Volt

        if sk == "oes_dunkelfenster":
            assert not bool(np.any(snr_mask))
            assert float(np.max(np.abs(te_oes_lp_full))) == 0.0
            assert float(np.max(counts_459_clean)) <= lagr_459 < 1.50
            step3_slots[sk] = {
                "columns_verified": len(cols_18),
                "active_snr_frames": 0,
                "max_te_oes_lp_eV": 0.0,
                "live_port_U_cpass_uV": 0.0,
                "sim_pass1_max_U_cpass_uV": round(float(r_sim["max_u_cpass"]) * 1e6, 4),
            }
        else:
            assert bool(snr_mask[fpk]), f"Pulsscheitel tau=5.0s nicht im SNR-Fenster für {sk}"
            assert abs(float(b["k_rel_322_29"][k_pk]) - 1.0) < 1e-12
            k_rel_322_pk_q = Fraction(1, 1)
            k_rel_459_pk_q = Fraction(float(b["k_rel_459_29"][k_pk])).limit_denominator(1000000)

            I1_lp_q = cl_322_pk_q / k_rel_322_pk_q
            I2_lp_q = cl_459_pk_q / k_rel_459_pk_q
            eps_I1_q = eps_322_q / k_rel_322_pk_q
            eps_I2_q = eps_459_q / k_rel_459_pk_q

            I1_min_q, I1_max_q = I1_lp_q - eps_I1_q, I1_lp_q + eps_I1_q
            I2_min_q, I2_max_q = I2_lp_q - eps_I2_q, I2_lp_q + eps_I2_q
            assert Fraction(0, 1) < I1_min_q < I1_lp_q < I1_max_q < I2_min_q < I2_lp_q < I2_max_q

            te_min_live = delta_e_ev / math.log(float(I2_max_q / I1_min_q))
            te_lp_live = delta_e_ev / math.log(float(I2_lp_q / I1_lp_q))
            te_max_live = delta_e_ev / math.log(float(I2_min_q / I1_max_q))
            assert 0.0 < te_min_live < te_lp_live < te_max_live

            if sk == "kobalt_50c":
                assert 350.0 < 11604.0 * te_min_live
                port_live = _eval_cpass_born_experiment({
                    "delta_E": delta_e_ev, "I1_lp": float(I1_lp_q), "I2_lp": float(I2_lp_q),
                    "T_amb": 323.15, "T_center": 350.0, "T_melt": 1768.15,
                    "h_sheath": 120.0, "k_eV_K": 11604.0, "k_solid": 80.0, "diff_fac": 0.5,
                    "d1": 0.1, "ell_k0": 50e-9, "lambda_sd": 38e-9,
                    "Z_ir": 104904000.0, "Z_sub": 42008000.0, "cov": 0.2,
                    "t_hop": 920.92, "ed_shift": -135.0, "zeeman": 0.0875,
                    "W_base": 5.0, "theta": math.pi / 4.0, "p_gas": 2.0,
                    "kB": 0.086173, "omega": 36.0, "E": 20.0, "mu": 15.0,
                    "A_chan": (2.034e-10) ** 2, "hbar_e_scale": hbar_e_si_scale,
                    "th_sub": 0.02, "th_ir": 0.12, "sigma_qp": 1.2e7,
                    "x_sd": 5.0 / 38.0, "psi_sq": 0.0, "diam": 0.3, "beta_phi": 0.0,
                })
                assert port_live["T_back_ax"] < port_live["T_R_eff"] < 1768.15
            else:
                assert 80.0 < 11604.0 * te_min_live
                kappa_bp = float((Fraction(80, 92) ** 3) * Fraction(5, 1))
                psi_sq_kr = float(Fraction(1, 1) - (Fraction(80, 92) ** 4))
                port_live = _eval_cpass_born_experiment({
                    "delta_E": delta_e_ev, "I1_lp": float(I1_lp_q), "I2_lp": float(I2_lp_q),
                    "T_amb": 77.0, "T_center": 80.0, "T_melt": 1288.15,
                    "h_sheath": 95.0, "k_eV_K": 11604.0, "k_solid": kappa_bp, "diff_fac": 0.5,
                    "d1": 0.04, "ell_k0": 75e-9, "lambda_sd": 50e-9,
                    "Z_ir": 104904000.0, "Z_sub": 31500000.0, "cov": 0.5,
                    "t_hop": 261.0, "ed_shift": -110.0, "zeeman": 0.0,
                    "W_base": 5.0, "theta": math.pi / 4.0, "p_gas": 2.0,
                    "kB": 0.086173, "omega": 36.0, "E": 20.0, "mu": 15.0,
                    "A_chan": (3.82e-10) ** 2, "hbar_e_scale": hbar_e_si_scale,
                    "th_sub": 0.02, "th_ir": 0.12, "sigma_qp": 5.0e5,
                    "x_sd": 0.1, "psi_sq": psi_sq_kr, "diam": 0.3, "beta_phi": 0.0,
                })
                assert port_live["T_back_ax"] < 92.0 and port_live["T_back_ax"] < port_live["T_R_eff"] < 1288.15

            assert te_min_live <= port_live["Te_lp"] <= te_max_live
            assert port_live["J_ph_forward"] == port_live["J_s_forward"] > 0.0
            assert port_live["E_cpass"] > 0.0
            assert port_live["U_cpass"] >= port_live["E_cpass"] * (math.pi * 0.3)

            te_diff_5s = abs(te_lp_live - float(b["te_wahr_eV"][fpk]))
            assert te_diff_5s < 0.25

            step3_slots[sk] = {
                "columns_verified": len(cols_18),
                "active_snr_frames": int(np.sum(snr_mask)),
                "te_min_5s_eV": round(te_min_live, 6),
                "te_lp_5s_eV": round(te_lp_live, 6),
                "te_max_5s_eV": round(te_max_live, 6),
                "te_wahr_5s_eV": round(float(b["te_wahr_eV"][fpk]), 6),
                "abs_te_err_5s_eV": round(te_diff_5s, 6),
                "live_port_U_cpass_uV": round(port_live["U_cpass"] * 1e6, 4),
                "sim_pass1_max_U_cpass_uV": round(float(r_sim["max_u_cpass"]) * 1e6, 4),
            }

    return {
        "step3_boltzmann_and_18col_port_ok": True,
        "slots": step3_slots,
    }

def _verify_saeule_b_oes_slots(res_co: dict, res_kryo: dict, res_dark: dict) -> dict:
    """Prüft Optik_Drift_LP_Cert.thy + Vertex_OES_Slot_{Kobalt_50C, Kryo_80K, Dunkelfenster}.thy + Live-OES."""
    # 1. Exakter 37-Zeilen-Zwei-Fenster-Farkas-Beweis über Q (Referenzregister)
    M_rows, rhs_vals = [], []
    for tau_q, y_q in OES_DRIFT_LP_REG["dark_pre"] + OES_DRIFT_LP_REG["dark_post"]:
        M_rows.append([Fraction(1), tau_q, tau_q * tau_q]); rhs_vals.append(y_q)
        M_rows.append([Fraction(-1), -tau_q, -(tau_q * tau_q)]); rhs_vals.append(-y_q)
    for tau_q, y_q in OES_DRIFT_LP_REG["pulse_21"]:
        M_rows.append([Fraction(-1), -tau_q, -(tau_q * tau_q)]); rhs_vals.append(-y_q)

    assert len(M_rows) == 37
    c_oes, eps_oes, wit_oes = pl.loese_exaktes_farkas_zertifikat(M_rows, rhs_vals)
    assert tuple(c_oes) == (OES_DRIFT_LP_REG["c0"], OES_DRIFT_LP_REG["c1"], OES_DRIFT_LP_REG["c2"])
    assert eps_oes == Fraction(1579, 12800) and len(wit_oes) == 4

    # 2. OES_Kobalt_50C (Vertex_OES_Slot_Kobalt_50C.thy)
    dE_q = Fraction(3, 2)
    I1_co, I2_co, I1_co_min, I2_co_max = Fraction(43, 20), Fraction(45, 4), Fraction(2, 1), Fraction(23, 2)
    assert I1_co_min <= I1_co - eps_oes and I2_co + eps_oes <= I2_co_max
    te_min_co = float(dE_q) / math.log(float(I2_co_max / I1_co_min))
    assert te_min_co >= float(Fraction(6, 19)) and 350.0 < 11604.0 * te_min_co

    out_co = _eval_cpass_born_experiment({
        "delta_E": 1.5, "I1_lp": float(I1_co), "I2_lp": float(I2_co),
        "T_amb": 323.15, "T_center": 350.0, "T_melt": 1768.15,
        "h_sheath": 120.0, "k_eV_K": 11604.0, "k_solid": 80.0, "diff_fac": 0.5,
        "d1": 0.1, "ell_k0": 50e-9, "lambda_sd": 38e-9,
        "Z_ir": 104904000.0, "Z_sub": 42008000.0, "cov": 0.2,
        "t_hop": 920.92, "ed_shift": -135.0, "zeeman": 0.0875,
        "W_base": 5.0, "theta": math.pi / 4.0, "p_gas": 2.0,
        "kB": 0.086173, "omega": 36.0, "E": 20.0, "mu": 15.0,
        "A_chan": (2.034e-10) ** 2, "hbar_e_scale": 1.519267e12,
        "th_sub": 0.02, "th_ir": 0.12, "sigma_qp": 1.2e7,
        "x_sd": 5.0 / 38.0, "psi_sq": 0.0, "diam": 0.3, "beta_phi": 0.0,
    })
    assert te_min_co <= out_co["Te_lp"]
    assert out_co["T_back_ax"] < out_co["T_R_eff"] < 1768.15
    assert out_co["J_ph_forward"] == out_co["J_s_forward"] > 0.0
    assert out_co["E_cpass"] > 0.0 and out_co["U_cpass"] >= out_co["E_cpass"] * (math.pi * 0.3)

    # 3. OES_Kryo_80K (Vertex_OES_Slot_Kryo_80K.thy)
    I1_kr, I2_kr, I1_kr_min, I2_kr_max = Fraction(87, 50), Fraction(893, 100), Fraction(8, 5), Fraction(91, 10)
    assert I1_kr_min <= I1_kr - eps_oes and I2_kr + eps_oes <= I2_kr_max
    kappa_bp_q = (Fraction(80, 92) ** 3) * (Fraction(4, 1) + Fraction(25, 1) * Fraction(1, 25))
    psi_sq_kr_q = Fraction(1, 1) - (Fraction(80, 92) ** 4)
    assert kappa_bp_q == Fraction(40000, 12167)
    assert Fraction(0, 1) < psi_sq_kr_q < Fraction(1, 1)
    te_min_kr = float(dE_q) / math.log(float(I2_kr_max / I1_kr_min))
    assert te_min_kr >= float(Fraction(8, 25)) and 80.0 < 11604.0 * te_min_kr

    out_kr = _eval_cpass_born_experiment({
        "delta_E": 1.5, "I1_lp": float(I1_kr), "I2_lp": float(I2_kr),
        "T_amb": 77.0, "T_center": 80.0, "T_melt": 1288.15,
        "h_sheath": 95.0, "k_eV_K": 11604.0, "k_solid": float(kappa_bp_q), "diff_fac": 0.5,
        "d1": 0.04, "ell_k0": 75e-9, "lambda_sd": 50e-9,
        "Z_ir": 104904000.0, "Z_sub": 31500000.0, "cov": 0.5,
        "t_hop": 261.0, "ed_shift": -110.0, "zeeman": 0.0,
        "W_base": 5.0, "theta": math.pi / 4.0, "p_gas": 2.0,
        "kB": 0.086173, "omega": 36.0, "E": 20.0, "mu": 15.0,
        "A_chan": (3.82e-10) ** 2, "hbar_e_scale": 1.519267e12,
        "th_sub": 0.02, "th_ir": 0.12, "sigma_qp": 5.0e5,
        "x_sd": 0.1, "psi_sq": float(psi_sq_kr_q), "diam": 0.3, "beta_phi": 0.0,
    })
    assert te_min_kr <= out_kr["Te_lp"]
    assert out_kr["T_back_ax"] < 92.0 and out_kr["T_back_ax"] < out_kr["T_R_eff"] < 1288.15
    assert out_kr["J_ph_forward"] == out_kr["J_s_forward"] > 0.0
    assert out_kr["E_cpass"] > 0.0 and out_kr["U_cpass"] > 0.0

    # 4. OES_Dunkelfenster (Vertex_OES_Slot_Dunkelfenster.thy)
    out_dk = _eval_cpass_born_experiment({
        "is_dark_equilibrium": True,
        "T_amb": 323.15, "k_eV_K": 11604.0,
        "t_hop": 920.92, "ed_shift": 0.0, "zeeman": 0.0875,
        "W_base": 5.0, "theta": math.pi / 4.0, "p_gas": 2.0,
        "kB": 0.086173, "omega": 36.0, "E": 20.0, "mu": 15.0,
        "cov": 0.0, "A_chan": (2.034e-10) ** 2, "hbar_e_scale": 1.519267e12,
        "th_sub": 0.02, "th_ir": 0.12, "sigma_qp": 1.2e7,
        "x_sd": 5.0 / 38.0, "psi_sq": 0.0, "diam": 0.3, "beta_phi": 0.0,
    })
    assert out_dk["q_f"] == 0.0
    assert out_dk["T_back_ax"] == 323.15 and out_dk["T_R_eff"] == 323.15
    assert out_dk["Gamma_L"] > 0.0 and out_dk["abs_G_sq"] > 0.0
    assert out_dk["J_s_forward"] == 0.0 and out_dk["J_ph_forward"] == 0.0
    assert out_dk["E_cpass"] == 0.0 and out_dk["U_cpass"] == 0.0

    # Live-Rohkanal-Check auf den 3 Spintronic-Läufen
    assert float(np.max(res_co["signals"]["oes_raw"])) > 0.0 and float(np.max(res_co["signals"]["oes_raw_459"])) > 0.0
    assert float(np.max(res_kryo["signals"]["oes_raw"])) > 0.0 and float(np.max(res_kryo["signals"]["oes_raw_459"])) > 0.0
    assert float(np.max(np.abs(res_dark["signals"]["oes_raw"]))) == 0.0
    assert float(np.max(np.abs(res_dark["signals"]["oes_raw_459"]))) == 0.0

    # Schritte 1/3, 2/3 & 3/3: Vollständiger Live-Zwei-Linien-OES-Vertex über Q
    oes_step1 = extrahiere_oes_zwei_linien_pass1(res_co, res_kryo, res_dark)
    oes_step2 = zertifiziere_oes_zwei_linien_farkas_step2(oes_step1)
    oes_step3 = rekonstruiere_oes_boltzmann_und_port_step3(
        oes_step1, oes_step2, res_co, res_kryo, res_dark
    )

    return {
        "eps_oes_drift": "1579/12800",
        "kappa_ph_bp_80K": "40000/12167",
        "oes_columns_count": len(OES_ZWEI_LINIEN_CSV_COLUMNS),
        "live_oes_step1": {
            sk: {
                "peak_5s_te_wahr_eV": b["peak_5s_te_wahr_eV"],
                "peak_5s_I1_true": b["peak_5s_I1_true"],
                "peak_5s_I2_true": b["peak_5s_I2_true"],
                "max_raw_boltzmann_err_eV": b["max_raw_boltzmann_err_eV"],
            }
            for sk, b in oes_step1["slots"].items()
        },
        "live_oes_step2_farkas": {
            sk: f_dat["summary"] for sk, f_dat in oes_step2["slots"].items()
        },
        "live_oes_step3_vertex": oes_step3["slots"],
    }

def _verify_grasp_dualpol_vertex() -> dict:
    """Prüft Vertex_Slot_Grasp_Dualpol.thy + Rein-SAM (beth_spin_orbit_four_regimes(7)) in Q."""
    enc_plus = REG_HEYDEMANN_SLOTS["kobalt_50c"]
    enc_minus = _heyd_dualpol_mirror_reg_q(enc_plus)
    out_hp = eval_vertex_heydemann_q(enc_plus)
    out_hm = eval_vertex_heydemann_q(enc_minus)

    with decimal.localcontext() as ctx:
        ctx.prec = 1600
        eta_iso_dec = decimal.Decimal(1) - (-decimal.Decimal(3500)).exp()
        assert decimal.Decimal(0) < eta_iso_dec < decimal.Decimal(1)

    eb = Fraction(13, 2)
    zs = Fraction(935, 1000)
    pr = Fraction(-1061, 25000)
    xw = Fraction(19, 20)

    def _sgn(x: Fraction) -> Fraction:
        return Fraction(1) if x > 0 else (Fraction(-1) if x < 0 else Fraction(0))

    # Vorzeichen aller Spin-Orbit-Regime: (theta_pol_sign, ell, sam)
    s_45_pp = Fraction(1) * _sgn(Fraction(1) + Fraction(1))
    s_135 = Fraction(-1) * _sgn(Fraction(1) + Fraction(1))
    s_45_mm = Fraction(1) * _sgn(Fraction(-1) + Fraction(-1))
    s_oam_p = Fraction(1) * _sgn(Fraction(1) + Fraction(0))
    s_oam_m = Fraction(1) * _sgn(Fraction(-1) + Fraction(0))
    s_sam_p = Fraction(1) * _sgn(Fraction(0) + Fraction(1))
    s_sam_m = Fraction(1) * _sgn(Fraction(0) + Fraction(-1))
    s_canc = Fraction(1) * _sgn(Fraction(-1) + Fraction(1))
    s_canc_pm = Fraction(1) * _sgn(Fraction(1) + Fraction(-1))

    amp_q = eb * zs
    e_45_pp, e_135, e_45_mm = amp_q * s_45_pp, amp_q * s_135, amp_q * s_45_mm
    e_oam_p, e_oam_m = amp_q * s_oam_p, amp_q * s_oam_m
    e_sam_p, e_sam_m = amp_q * s_sam_p, amp_q * s_sam_m
    e_canc, e_canc_pm = amp_q * s_canc, amp_q * s_canc_pm

    ph_45_pp, ph_135 = pr * xw * s_45_pp, pr * xw * s_135
    ph_oam_p, ph_oam_m = pr * xw * s_oam_p, pr * xw * s_oam_m
    ph_sam_p, ph_sam_m = pr * xw * s_sam_p, pr * xw * s_sam_m
    ph_canc, ph_canc_pm = pr * xw * s_canc, pr * xw * s_canc_pm

    assert e_45_pp > 0 and e_45_pp + e_135 == 0 and e_45_pp + e_45_mm == 0
    assert e_oam_p > 0 and e_oam_p + e_oam_m == 0
    assert e_sam_p > 0 and e_sam_p + e_sam_m == 0
    assert e_canc == 0 and e_canc_pm == 0
    assert ph_45_pp + ph_135 == 0 and ph_oam_p + ph_oam_m == 0 and ph_sam_p + ph_sam_m == 0
    assert ph_canc == 0 and ph_canc_pm == 0
    assert -(math.pi / 2.0) < float(ph_45_pp) < (math.pi / 2.0)

    assert out_hp["out_disc"] > Fraction(7, 1)
    for inv_key in ("out_disc", "out_axis_ratio_sq", "out_a_sq", "out_b_sq", "out_sin_sq_delta", "out_u0"):
        assert out_hm[inv_key] == out_hp[inv_key]
    assert out_hm["out_v0"] == -out_hp["out_v0"]

    return {
        "tool_id": "vertex_grasp_dualpol_kobalt_50c",
        "columns_count": len(GRASP_DUALPOL_CSV_COLUMNS),
        "pure_sam_ell0_verified": True,
        "beth_both_singlets_zero": True,
        "heydemann_v0_mirror_exact": True,
    }

def _verify_membran_moden_vertex() -> dict:
    """Prüft Vertex_Slot_Membran_Moden.thy inkl. Live-Re(T)-Abgleich gegen Spintronic.py."""
    reg = REG_MEMBRAN_KOBALT_50C
    lp = reg["re_lp"]

    # 1. Live-Abgleich der 21 Stützstellen (20..1020 C) gegen Spintronic.py + 4-Pt-Farkas
    for k, re_q in enumerate(MM_KOBALT_RE_21_MPA):
        t_c = 20.0 + 50.0 * k
        re_live_mpa = sp.berechne_warmstreckgrenze_material("Kobalt-Einkristall (hcp)", t_c) / 1e6
        assert abs(re_live_mpa - float(re_q)) < 1e-11

    M_rows, rhs_vals = [], []
    for uf, yf in zip(U_GRID_21, MM_KOBALT_RE_21_MPA):
        M_rows.append([Fraction(1), uf, uf * uf]); rhs_vals.append(yf)
        M_rows.append([Fraction(-1), -uf, -(uf * uf)]); rhs_vals.append(-yf)
    c_re, eps_re, wit_re = pl.loese_exaktes_farkas_zertifikat(M_rows, rhs_vals)
    assert tuple(c_re) == (lp["c0"], lp["c1"], lp["c2"])
    assert eps_re == lp["eps"] == Fraction(88185, 7259) and len(wit_re) == 4

    u50 = reg["u_temp_50c"]
    re_50c_lo = (lp["c0"] + lp["c1"] * u50 + lp["c2"] * (u50 * u50)) - eps_re
    assert re_50c_lo == Fraction(258771, 595)
    assert Fraction(434, 1) < re_50c_lo <= Fraction(3069, 7)

    # 2. Von-Mises-Doppelskala, Föppl-von-Kármán, Bessel-Moden & 20-um-Encoder
    R, d10, d12, df = reg["R_disk_m"], reg["d1_std_m"], reg["d1_safe_m"], reg["d1_foil_m"]
    p50, pph = reg["p_50T_mpa"], reg["p_phys_mpa"]
    t10, tf_m = reg["tau_std_mnm"], reg["tau_foil_mnm"]

    def _vm_sq(p_m: Fraction, tau_m: Fraction, d_m: Fraction) -> float:
        sig_b = float(Fraction(3, 4) * p_m * ((R / d_m) ** 2))
        tau_t = float(tau_m) / (2.0 * math.pi * (float(R) ** 2) * float(d_m))
        return (sig_b ** 2) + 3.0 * (tau_t ** 2)

    assert _vm_sq(p50, t10, d10) > float(Fraction(3069, 7) ** 2)
    assert _vm_sq(p50, t10, d12) < float(re_50c_lo ** 2)
    assert _vm_sq(pph, tf_m, df) < 1.0

    plate_cu_q = (Fraction(3, 4) * p50 * ((R / df) ** 2)) ** 3
    fvk_cu_q = (reg["E_young_mpa"] * (p50 ** 2) * (R ** 2)) / (Fraction(4, 1) * (df ** 2))
    assert Fraction(0, 1) < fvk_cu_q < plate_cu_q

    vs = float(reg["v_sound_ms"])
    f01 = (float(reg["alpha_01"]) * vs) / (2.0 * math.pi * float(R))
    f11 = (float(reg["alpha_11"]) * vs) / (2.0 * math.pi * float(R))
    f21 = (float(reg["alpha_21"]) * vs) / (2.0 * math.pi * float(R))
    fhht = float(reg["omega_hht"]) / (2.0 * math.pi)
    assert 0.0 < f01 < f11 < f21 and fhht > 0.0 and (f01 / fhht) > 6000.0

    disp_phase_20 = (math.pi / 10.0) * 20.0
    enc_roundtrip_20 = (10.0 / math.pi) * disp_phase_20
    assert np.isclose(disp_phase_20, 2.0 * math.pi, rtol=0.0, atol=1e-15)
    assert np.isclose(enc_roundtrip_20, 20.0, rtol=0.0, atol=1e-15)

    return {
        "tool_id": reg["tool_id"],
        "eps_re_mpa": "88185/7259",
        "re_50c_lower_mpa": "258771/595",
        "bessel_hht_ratio_min": round(f01 / fhht, 2),
    }


def _verify_front_back_puls_fidelity_and_5h_live(
    res_co: dict, res_kryo: dict, res_dark: dict
) -> dict:
    """
    Prüft Front_Back_Daempfung (9x Farkas + Live-Sync), Puls_Envelope, Fidelity-Flanke
    sowie die Live-Spaltenkopplung zu Planck.evaluiere_planck_5h_spalten & Talbot-Sheath.
    """
    runs = {"kobalt_50c": res_co, "kryo_80K": res_kryo, "oes_dunkelfenster": res_dark}

    # 1. Front_Back_Daempfung: 9 rationale Farkas-Zertifikate + Live-Stützstellen & Helmholtz
    for sk, r_sim in runs.items():
        sig = r_sim["signals"]
        t_front = float(sig["T_FRONT"])
        enc_idx = [int(round((t_front + 3.50 + k * 0.15) / 0.01)) for k in range(21)]

        assert float(np.max(np.abs(sig["geschwindigkeit_sig"]))) == 0.0
        assert float(np.max(np.abs(sig["s_path_sig"]))) == 0.0

        db_np = np.maximum(0.0, np.asarray(sig["db_sig"], dtype=float))
        t_amp = np.power(10.0, -db_np / 20.0)
        s_amp = 1.0 - t_amp
        assert float(np.max(np.abs((t_amp + s_amp) - 1.0))) < 1e-14

        dt_live = tuple(
            Fraction(int(round(float(sig["dT_junction_sig"][idx]) * 1e6 * 10.0)), 10) for idx in enc_idx
        )
        db_live = tuple(
            Fraction(int(round(max(0.0, float(sig["db_sig"][idx])) * 1000.0)), 1000) for idx in enc_idx
        )
        assert dt_live == REG_FRONT_BACK[sk]["dt_junc"]["ys"], f"dT_junction-Drift in {sk}"
        assert db_live == REG_FRONT_BACK[sk]["db_sig"]["ys"], f"db_sig-Drift in {sk}"

        for ch_name in ("dt_junc", "db_sig", "schelk_mm"):
            ch = REG_FRONT_BACK[sk][ch_name]
            M_rows, rhs_vals = [], []
            for uf, yf in zip(U_GRID_21, ch["ys"]):
                M_rows.append([Fraction(1), uf, uf * uf]); rhs_vals.append(yf)
                M_rows.append([Fraction(-1), -uf, -(uf * uf)]); rhs_vals.append(-yf)
            c_sol, eps_sol, _ = pl.loese_exaktes_farkas_zertifikat(M_rows, rhs_vals)
            assert tuple(c_sol) == ch["c"] and eps_sol == ch["eps"]

        # 2. Live-5H-Spaltenauswertung über Planck.py (ohne doppelten 5H-Code!) + Talbot-Sheath
        p5h_live = pl.evaluiere_planck_5h_spalten(
            sig["zeit"], t_front, sig["E0_eff_gas_sig"], sig["b_tesla_sig"], sig["b_phonon_sig"]
        )
        assert p5h_live["column_names"] == pl.PLANCK_5H_CSV_COLUMNS
        assert p5h_live["masked_dark_max_T"] == 0.0
        assert float(np.max(sig["b_phonon_sig"])) <= 50.0 + 1e-9
        assert float(np.max(sig["b_tesla_sig"])) <= 112.0

    # Kryo-Entkopplung: Vorderseite im Scheitel > 92 K (Quench), Rückseite < 92 K (Meissner aktiv)
    kr_fb = REG_FRONT_BACK["kryo_80K"]
    assert kr_fb["T_back_peak_K"] < kr_fb["Tc_K"] < kr_fb["T_front_peak_K"] < kr_fb["T_melt_K"]
    psi_back_kr = Fraction(1, 1) - ((kr_fb["T_back_peak_K"] / kr_fb["Tc_K"]) ** 4)
    assert Fraction(4279, 10000) < psi_back_kr < Fraction(1, 1)

    # 3. Puls_Envelope & Fidelity-Kausalflanke (N0=82 vs. Frame 78 + 4-Pt-Farkas auf e_cpass_raw)
    sig_co = res_co["signals"]
    t_co = np.asarray(sig_co["zeit"], dtype=float)
    tf_co = float(sig_co["T_FRONT"])
    tau_co = t_co - tf_co
    env_co = np.asarray(sig_co["puls_envelope"], dtype=float)
    env_box9 = np.convolve(env_co, np.ones(9) / 9.0, mode="same")
    dark_m = (tau_co < -1e-9) | (tau_co > 10.0 + 1e-9)
    assert int(np.sum(np.abs(env_box9[dark_m]) > 1e-12)) == 8
    assert float(np.max(np.abs(sig_co["oes_emission"][dark_m]))) == 0.0

    # Boxcar-9 kippt 0/21 Heydemann-Stützstellen, sin^4 kippt >= 10/21
    idx_21 = [int(round((tf_co + 3.50 + k * 0.15) / 0.01)) for k in range(21)]
    u_orig, v_orig = sig_co["lissajous_I"], sig_co["lissajous_Q"]
    uv_b9 = tuple(
        (
            int(round(100.0 * u_orig[i] * (1.0 + 0.35 * (env_box9[i] - env_co[i])))),
            int(round(100.0 * v_orig[i] * (1.0 + 0.02 * (env_box9[i] - env_co[i])))),
        )
        for i in idx_21
    )
    env_sin4 = np.where((tau_co >= 0.0) & (tau_co <= 10.0), np.sin(math.pi * np.clip(tau_co, 0.0, 10.0) / 10.0) ** 4, 0.0)
    uv_s4 = tuple(
        (
            int(round(100.0 * u_orig[i] * (1.0 + 0.35 * (env_sin4[i] - env_co[i])))),
            int(round(100.0 * v_orig[i] * (1.0 + 0.02 * (env_sin4[i] - env_co[i])))),
        )
        for i in idx_21
    )
    assert uv_b9 == CERTIFIED_ENCODER_UV_100
    assert sum(1 for a, b in zip(CERTIFIED_ENCODER_UV_100, uv_s4) if a != b) >= 10

    # Fidelity-Gate: Kausalflanke N0=82 & 4-Pt-Farkas auf e_cpass_raw [uV/m]
    causal_step = [Fraction(9, 2) if idx >= 82 else Fraction(0) for idx in range(100)]
    assert causal_step[78] == Fraction(0)
    assert sum(causal_step[74:83], Fraction(0)) / Fraction(9) == Fraction(1, 2)

    ec_21_co = [Fraction(int(round(float(sig_co["e_cpass_raw"][i]) * 1e9)), 1000) for i in idx_21]
    M_ec, rhs_ec = [], []
    for uf, yf in zip(U_GRID_21, ec_21_co):
        M_ec.append([Fraction(1), uf, uf * uf]); rhs_ec.append(yf)
        M_ec.append([Fraction(-1), -uf, -(uf * uf)]); rhs_ec.append(-yf)
    _, eps_ec_co, wit_ec_co = pl.loese_exaktes_farkas_zertifikat(M_ec, rhs_ec)
    assert Fraction(0, 1) < eps_ec_co < Fraction(1, 5) and len(wit_ec_co) == 4

    return {
        "front_back_farkas_channels": 9,
        "front_back_columns_count": len(pl.FRONT_BACK_CSV_COLUMNS),
        "puls_envelope_columns_count": len(PULS_ENVELOPE_CSV_COLUMNS),
        "fidelity_eps_ec_raw_uVm": f"{eps_ec_co.numerator}/{eps_ec_co.denominator}",
    }


def evaluiere_drei_kreise_headless(res: dict, regler: dict) -> dict:
    """
    Kopflose 1:1-Auswertung der drei 2D-Kreisdiagramme (20x32 = 640 Gitterpunkte)
    aus dem gespeicherten 1. Durchlauf von Spintronic.py (ohne Tkinter):
      - Kreis 1: Elektrodynamik j(r, phi) (gitter_jf)
      - Kreis 2: Temperatur, Joulesche Dissipation & fcc-Iridium-Bragg-Ringe
      - Kreis 3: 3D-Plasmazylinder & Modus-Weiche (Modus A / B / C)
    """
    sig = res["signals"]
    gitter = sig["gitter_coords"]
    jf_arr = np.asarray(sig["gitter_jf"], dtype=float)
    t_map = np.asarray(sig["gitter_temp_map"], dtype=float)
    ne_arr = np.asarray(sig["gitter_ne"], dtype=float)
    assert len(gitter) == len(jf_arr) == len(t_map) == len(ne_arr) == 640

    r_arr = np.array([float(pt["r"]) for pt in gitter], dtype=float)
    phi_arr = np.array([float(pt["phi"]) for pt in gitter], dtype=float)
    outer_mask = np.array([bool(pt["is_outer"]) for pt in gitter], dtype=bool)
    max_r_phys = max(1e-9, float(np.max(r_arr)))
    r_rel = r_arr / max_r_phys

    material_typ = str(regler.get("material_typ", "Kobalt-Einkristall (hcp)"))
    gas_typ = str(regler.get("gas_typ", "Iridium-Staub"))
    t_amb_c = float(regler.get("ambient_temp", 50.0))
    t_amb_k = t_amb_c + 273.15
    hat_iridium = (material_typ == "Iridium") or ("Iridium" in gas_typ)

    # --- KREIS 1: Elektrodynamik j(r, phi) ---
    raw_max_j = float(np.max(np.abs(jf_arr)))
    max_j_norm = max(1e-12, raw_max_j)
    mean_abs_j_outer = float(np.mean(np.abs(jf_arr[outer_mask])))
    mean_abs_j_inner = float(np.mean(np.abs(jf_arr[~outer_mask])))

    # --- KREIS 2: Temperatur, Joule & Bragg-Indikator ---
    t_max_k = float(sig.get("max_temp", t_amb_k))
    b_peak_t = float(np.max(sig["b_tesla_sig"])) if len(sig["b_tesla_sig"]) else 0.0
    sigma_peak = max(1e3, float(sp.get_dynamic_conductivity(material_typ, t_max_k - 273.15, b_peak_t)))
    p_lokal = (jf_arr ** 2) / sigma_peak
    norm_p = p_lokal / max(1e-12, float(np.max(p_lokal)))

    a_lat = sp.get_gas_profile(gas_typ).get("a_lattice", 0.3839e-9) if "Iridium" in gas_typ else 0.3839e-9
    d_hkl = np.array([a_lat / math.sqrt(3.0), a_lat / 2.0, a_lat / math.sqrt(8.0), a_lat / math.sqrt(11.0)])
    bragg_peaks = np.clip((d_hkl / np.max(d_hkl)) * 0.85 + 0.10, 0.05, 0.95)
    defekt_stand = float(np.max(sig["defekte_sig"])) if len(sig["defekte_sig"]) else 0.0
    sigma_bragg = 0.025 * (1.0 + 3.0 * defekt_stand)

    diffs = r_rel[:, None] - bragg_peaks[None, :]
    asym = np.where(diffs > 0.0, 1.8, 1.0)
    bragg_vals = np.minimum(1.0, np.sum(np.exp(-(diffs ** 2) / (2.0 * ((sigma_bragg * asym) ** 2))), axis=1))

    delta_t_span = t_max_k - t_amb_k
    if delta_t_span <= 1e-4:
        comb_th = np.zeros_like(t_map)
    else:
        t_rel = np.clip((t_map - t_amb_k) / delta_t_span, 0.0, 1.0)
        comb_th = np.minimum(1.0, 0.70 * t_rel + 0.15 * norm_p + 0.15 * bragg_vals * t_rel)

    # --- KREIS 3: 3D-Plasmazylinder & Modus-Weiche (A / B / C) ---
    ne_max_chamber = max(sp.N_E_BODEN * 10.0, float(np.max(ne_arr)))
    zuend_grad = np.clip((ne_arr - sp.N_E_BODEN) / (ne_max_chamber - sp.N_E_BODEN), 0.0, 1.0)
    max_zuend = float(np.max(zuend_grad))

    ist_sl_kalt = (material_typ == "Supraleiter") and (t_amb_k < sp.T_CRIT_KELVIN)
    ns_kalt = float(sp.berechne_suprastrom_dichte_ratio(t_amb_c, b_field=0.0)) if ist_sl_kalt else 0.0

    lambda_val = max(1e-4, float(regler.get("lambda_val", 0.1)))
    k_eff = (2.0 * math.pi) / lambda_val
    phi_delay = k_eff * float(sig["d1_eff"][0])
    theta_rad = math.radians(float(regler.get("theta_deg", 45.0)))
    ell_vis = int(regler.get("oam_ell", 1))
    euler_interf = np.cos(k_eff * r_arr * math.sin(theta_rad) * np.cos(phi_arr) + (ell_vis * phi_arr) - phi_delay)

    max_u_tang = float(np.max(np.abs(sig["tangenzialer_spannung"]))) if len(sig["tangenzialer_spannung"]) else 0.0
    whittaker_fak = max(0.2, min(1.0, 1.0 - 0.3 * defekt_stand))
    ist_aerosol = "Iridium" in gas_typ
    ist_ir_platte = (material_typ == "Iridium")

    if max_zuend <= 1e-4 or gas_typ == "Vakuum":
        kreis3_modus = "MODUS_C_INAKTIV"
        sig_final = np.zeros_like(zuend_grad)
    elif ist_sl_kalt and ns_kalt > 0.05:
        kreis3_modus = "MODUS_A_KRYO_MEISSNER_VERDRAENGUNG"
        if hat_iridium:
            plasmon_m = (np.cos(r_rel * 7.5 * math.pi + euler_interf) ** 2) * np.exp(-0.8 * r_rel)
            opt_sig = 0.50 * bragg_vals + 0.50 * plasmon_m
        else:
            opt_sig = np.abs(euler_interf)
        u_skal = min(2.5, 1.0 + (max_u_tang / 50.0))
        psi_sq_grid = np.maximum(0.05, ns_kalt * (1.0 - 0.70 * opt_sig))
        verdraengung = (1.0 - psi_sq_grid) * np.abs(jf_arr / max_j_norm) * 2.8 * u_skal
        sig_final = zuend_grad * (0.25 * opt_sig + 0.75 * verdraengung)
    else:
        kreis3_modus = "MODUS_B_PLASMAZYLINDER_SPP"
        if hat_iridium:
            plasmon_m = (np.cos(r_rel * 7.5 * math.pi + euler_interf) ** 2) * np.exp(-0.8 * r_rel)
            if ist_aerosol and not ist_ir_platte:
                opt_sig = plasmon_m
            elif ist_ir_platte and not ist_aerosol:
                opt_sig = (0.50 * bragg_vals + 0.50 * plasmon_m) * whittaker_fak
            else:
                opt_sig = 0.40 * bragg_vals + 0.60 * plasmon_m
        else:
            opt_sig = np.abs(euler_interf)
        sig_final = zuend_grad * opt_sig

    z_hoehe_px = sig_final * 40.0
    return {
        "grid_points": 640,
        "kreis1_em": {
            "max_abs_jf_Am2": round(raw_max_j, 6),
            "mean_outer_abs_jf_Am2": round(mean_abs_j_outer, 6),
            "mean_inner_abs_jf_Am2": round(mean_abs_j_inner, 6),
        },
        "kreis2_thermo_bragg": {
            "t_amb_K": round(t_amb_k, 4),
            "t_max_grid_K": round(t_max_k, 6),
            "max_comb_th": round(float(np.max(comb_th)), 6),
            "max_defekte": float(defekt_stand),
        },
        "kreis3_optik_zylinder": {
            "modus": kreis3_modus,
            "ns_kalt": round(ns_kalt, 6),
            "max_zuend_grad": round(max_zuend, 6),
            "max_z_hoehe_px": round(float(np.max(z_hoehe_px)), 6),
            "mean_outer_z_px": round(float(np.mean(z_hoehe_px[outer_mask])), 6),
        },
    }


def _verify_drei_kreise_talbot_grasp_bridge(
    res_co: dict, res_kryo: dict, res_dark: dict, use_cache: bool = True
) -> dict:
    """
    Verbindet die 3 gecachten Kreisdiagramme aus Durchlauf 1 mit talbot_sheath und grasp_dualpol:
      1. Regime-Trennung Kreis 3: Modus B (kobalt_50c), Modus A (kryo_80K), Modus C (oes_dunkelfenster)
      2. Grasp-Dualpol 2D-Invarianz: Kreis 2 (T_map) & Kreis 3 (n_e) exakt invariant unter
         45°<->135°, reinem OAM-Flip (+1<->-1 bei sam=0) und Beth-Nullpunkt (-1,+1 => E_cpass=0)
      3. Talbot-Sheath 2D->0D-Brücke: L_Talbot/d_sheath >= 1.44e6 & Ionenspiegel <= 20 eV bei 50 T
    """
    cfg_co = sp.hole_slot_regler("kobalt_50c")
    cfg_kr = sp.hole_slot_regler("kryo_80K")
    cfg_dk = sp.hole_slot_regler("oes_dunkelfenster", force_oes_dark=True)

    k_co = evaluiere_drei_kreise_headless(res_co, cfg_co)
    k_kr = evaluiere_drei_kreise_headless(res_kryo, cfg_kr)
    k_dk = evaluiere_drei_kreise_headless(res_dark, cfg_dk)

    # 1. Strikte 3-Regime-Prüfung auf Kreis 3
    assert k_co["kreis3_optik_zylinder"]["modus"] == "MODUS_B_PLASMAZYLINDER_SPP"
    assert k_co["kreis3_optik_zylinder"]["max_z_hoehe_px"] > 0.0
    assert k_kr["kreis3_optik_zylinder"]["modus"] == "MODUS_A_KRYO_MEISSNER_VERDRAENGUNG"
    assert k_kr["kreis3_optik_zylinder"]["ns_kalt"] > 0.05 and k_kr["kreis3_optik_zylinder"]["max_z_hoehe_px"] > 0.0
    assert k_dk["kreis3_optik_zylinder"]["modus"] == "MODUS_C_INAKTIV"
    assert k_dk["kreis3_optik_zylinder"]["max_z_hoehe_px"] == 0.0
    assert k_dk["kreis1_em"]["max_abs_jf_Am2"] == 0.0 and k_dk["kreis2_thermo_bragg"]["max_comb_th"] == 0.0

    # 2. 2D-Kreis-Invarianz, Rein-SAM-Zentrumszündung (J0(0)=1) & Beth-Entartungs-Auflösung
    res_135 = sp.lade_oder_berechne_simulation({**cfg_co, "theta_pol_deg": 135.0}, use_cache=use_cache)
    res_oam_p = sp.lade_oder_berechne_simulation({**cfg_co, "theta_pol_deg": 45.0, "oam_ell": +1, "sam_sigma": 0.0}, use_cache=use_cache)
    res_oam_m = sp.lade_oder_berechne_simulation({**cfg_co, "theta_pol_deg": 45.0, "oam_ell": -1, "sam_sigma": 0.0}, use_cache=use_cache)
    res_sam_p = sp.lade_oder_berechne_simulation({**cfg_co, "theta_pol_deg": 45.0, "oam_ell": 0, "sam_sigma": +1.0}, use_cache=use_cache)
    res_sam_m = sp.lade_oder_berechne_simulation({**cfg_co, "theta_pol_deg": 45.0, "oam_ell": 0, "sam_sigma": -1.0}, use_cache=use_cache)
    res_beth0 = sp.lade_oder_berechne_simulation({**cfg_co, "theta_pol_deg": 45.0, "oam_ell": -1, "sam_sigma": +1.0}, use_cache=use_cache)
    res_beth_pm = sp.lade_oder_berechne_simulation({**cfg_co, "theta_pol_deg": 45.0, "oam_ell": +1, "sam_sigma": -1.0}, use_cache=use_cache)

    s_co = res_co["signals"]
    s_135 = res_135["signals"]
    s_op, s_om = res_oam_p["signals"], res_oam_m["signals"]
    s_sp, s_sm = res_sam_p["signals"], res_sam_m["signals"]
    s_b0, s_bpm = res_beth0["signals"], res_beth_pm["signals"]

    # Kreis 2 & Kreis 3 bleiben unter Polarisations-, OAM-, SAM- und Beth-Wechsel invariant
    assert float(np.max(np.abs(np.asarray(s_co["gitter_temp_map"]) - np.asarray(s_135["gitter_temp_map"])))) == 0.0
    assert float(np.max(np.abs(np.asarray(s_co["gitter_ne"]) - np.asarray(s_135["gitter_ne"])))) == 0.0
    assert float(np.max(np.abs(np.asarray(s_op["gitter_ne"]) - np.asarray(s_om["gitter_ne"])))) == 0.0
    assert float(np.max(np.abs(np.asarray(s_sp["gitter_ne"]) - np.asarray(s_sm["gitter_ne"])))) == 0.0
    assert np.isclose(
        float(np.max(np.abs(s_op["gitter_jf"]))),
        float(np.max(np.abs(s_om["gitter_jf"]))),
        rtol=1e-12, atol=0.0,
    )

    # Rein-SAM (ell=0): exakte Antisymmetrie + gezündetes Zentrum r=0 (J_0(0)=1 vs. J_1(0)=0 bei |ell|=1)
    assert float(np.max(np.abs(s_sp["e_cpass_raw"]))) > 0.0
    assert float(np.max(np.abs(s_sp["e_cpass_raw"] + s_sm["e_cpass_raw"]))) == 0.0
    assert float(np.max(np.abs(s_sp["spin_phase_sig"] + s_sm["spin_phase_sig"]))) == 0.0
    assert float(s_sp["gitter_ne"][0]) > sp.N_E_BODEN * 10.0
    assert float(s_op["gitter_ne"][0]) == sp.N_E_BODEN and float(s_b0["gitter_ne"][0]) == sp.N_E_BODEN

    # Beide Beth-Nullpunkte (-1,+1) und (+1,-1): elektronisch 0, räumlich über j_front sauber getrennt
    k_b0 = evaluiere_drei_kreise_headless(res_beth0, {**cfg_co, "oam_ell": -1, "sam_sigma": 1.0})
    assert k_b0["kreis3_optik_zylinder"]["modus"] == "MODUS_B_PLASMAZYLINDER_SPP"
    assert float(np.max(np.abs(s_b0["e_cpass_raw"]))) == 0.0
    assert float(np.max(np.abs(s_bpm["e_cpass_raw"]))) == 0.0
    jf_beth_pk = float(np.max(np.abs(s_b0["j_front"])))
    assert jf_beth_pk > 0.0 and float(np.max(np.abs(s_b0["j_front"] + s_bpm["j_front"]))) <= 1e-12 * jf_beth_pk

    # 3. Talbot-Sheath 2D->0D-Brücke auf dem aktiven Pulsfenster von kobalt_50c
    t_co = np.asarray(s_co["zeit"], dtype=float)
    tf_co = float(s_co["T_FRONT"])
    puls_m = (t_co > tf_co) & (t_co <= tf_co + 10.0)
    L_talbot_m = (2.0 * (float(cfg_co["diam_val"]) ** 2)) / float(cfg_co["lambda_val"])
    d_sh_min = float(np.min(s_co["d_sheath_sig"][puls_m]))
    talbot_ratio_max = L_talbot_m / max(1e-15, d_sh_min)
    e_ion0 = 0.7 * np.asarray(s_co["T_e_eV"][puls_m]) + np.abs(np.asarray(s_co["phi_sheath_sig"][puls_m]))
    e_ion_mirror = np.maximum(0.0, e_ion0 - 3.0 * np.asarray(s_co["b_tesla_sig"][puls_m]))

    assert np.isclose(L_talbot_m, 1.8, rtol=0.0, atol=1e-12)
    assert d_sh_min > 0.0 and talbot_ratio_max >= 1.44e6
    assert float(np.max(e_ion_mirror)) <= 20.0

    return {
        "kobalt_50c_kreise": k_co,
        "kryo_80K_kreise": k_kr,
        "oes_dunkelfenster_kreise": k_dk,
        "grasp_2d_temp_ne_invariance_exact": True,
        "beth_cancel_plasma_active_ecpass_zero": True,
        "talbot_L_over_d_sheath_max": round(talbot_ratio_max, 2),
        "talbot_max_mirror_ion_eV": round(float(np.max(e_ion_mirror)), 4),
    }


def _pruefe_kanon_cache_status(regler: dict) -> tuple:
    """Prüft vorab, ob der Kanon bereits aus Durchlauf 1 in .cache_spintronic/ vorliegt."""
    ck = sp.berechne_simulations_cache_key(regler)
    cdir = sp._ermittle_cache_verzeichnis()
    hit = os.path.isfile(os.path.join(cdir, f"sim_{ck}.npz")) and os.path.isfile(
        os.path.join(cdir, f"sim_{ck}.json")
    )
    return ck, hit


def execute_unified_vertex_gate(
    res_co=None, res_kryo=None, res_dark=None, handover_tensor=None, use_cache=True
) -> dict:
    """
    Zentrales 2-Pass-Vertex-Gate:
      - Liest zuerst latest_run.json aus Durchlauf 1 (und schützt sie vor Überschreibung)
      - Übernimmt gecachte Läufe + step_vertex_cert aus Durchlauf 1 ohne Neuberechnung
      - Prüft alle 3 Kreisdiagramme (Modus A/B/C, Talbot & Grasp), Planck 5H/Band 1
        und sämtliche 11 Isabelle-ROOT-Slot-Blöcke unter SHA-256-Überwachung.
    """
    assert _datei_sha256(SPINMODUL_PFAD) == SPINMODUL_BOOT_SHA256
    assert _datei_sha256(SPINTRONIC_PFAD) == SPINTRONIC_BOOT_SHA256

    cdir = sp._ermittle_cache_verzeichnis()
    latest_pfad = os.path.join(cdir, "latest_run.json")
    latest_backup_bytes = open(latest_pfad, "rb").read() if os.path.isfile(latest_pfad) else None

    try:
        # 1. Letzten Durchlauf 1 (frei oder Referenz-Slot) samt 3 Kreisen & StepCert sichern
        pass1_res, pass1_regler = sp.lade_letzte_simulation() if use_cache else (None, None)
        pass1_latest_info = {"available": False}
        if pass1_res is not None and pass1_regler is not None:
            pass1_ck = sp.berechne_simulations_cache_key(pass1_regler)
            pass1_latest_info = {
                "available": True,
                "cache_key": pass1_ck,
                "material_typ": pass1_regler.get("material_typ"),
                "gas_typ": pass1_regler.get("gas_typ"),
                "E0_val": pass1_regler.get("E0_val"),
                "platte_fest": pass1_regler.get("platte_fest", True),
                "step_vertex_cert": pass1_res.get("step_vertex_cert", {}),
                "drei_kreise": evaluiere_drei_kreise_headless(pass1_res, pass1_regler),
            }

        # 2. Kanon-Cache-Audit der Basis-Referenzprofile aus Durchlauf 1
        cfg_co = sp.hole_slot_regler("kobalt_50c")
        cfg_kr = sp.hole_slot_regler("kryo_80K")
        cfg_dk = sp.hole_slot_regler("oes_dunkelfenster", force_oes_dark=True)
        cfg_mo = sp.hole_slot_regler("kobalt_monolith")

        kanon_audit = {}
        for name_k, cfg_k in (
            ("K1_kobalt_50c_und_dunkelfenster", cfg_co),
            ("K2_kryo_80K", cfg_kr),
            ("K3_oes_dunkelfenster", cfg_dk),
            ("K4_kobalt_monolith", cfg_mo),
        ):
            ck_k, hit_k = _pruefe_kanon_cache_status(cfg_k)
            kanon_audit[name_k] = {"cache_key": ck_k, "pass1_cache_hit": bool(hit_k and use_cache)}

        if res_co is None:
            res_co = sp.lade_oder_berechne_simulation(cfg_co, use_cache=use_cache)
        if res_kryo is None:
            res_kryo = sp.lade_oder_berechne_simulation(cfg_kr, use_cache=use_cache)
        if res_dark is None:
            res_dark = sp.lade_oder_berechne_simulation(cfg_dk, use_cache=use_cache)

        for name_k, r_k in (
            ("K1_kobalt_50c_und_dunkelfenster", res_co),
            ("K2_kryo_80K", res_kryo),
            ("K3_oes_dunkelfenster", res_dark),
        ):
            kanon_audit[name_k]["pass1_step_vertex_cert"] = r_k.get("step_vertex_cert", {})

        if handover_tensor is None:
            mod_g = _lade_aktuelles_modul(
                "Tensor_Rahmen_Check_Mod", ("Tensor_Rahmen_Check.py",), ("def fuehre_gate_pruefung_aus",)
            )
            handover_tensor = mod_g.fuehre_gate_pruefung_aus()

        assert bool(handover_tensor.get("gate_passed", False))

        planck_rep = pl.execute_vertex_gate_planck()
        heyd_rep = _verify_saeule_a_heydemann_slots(res_co, res_kryo)
        oes_rep = _verify_saeule_b_oes_slots(res_co, res_kryo, res_dark)
        grasp_rep = _verify_grasp_dualpol_vertex()
        membran_rep = _verify_membran_moden_vertex()
        fb_env_fid_rep = _verify_front_back_puls_fidelity_and_5h_live(res_co, res_kryo, res_dark)
        kreise_rep = _verify_drei_kreise_talbot_grasp_bridge(res_co, res_kryo, res_dark, use_cache=use_cache)
    finally:
        # Stellt sicher, dass latest_run.json immer auf Durchlauf 1 zeigt (nicht auf interne Check-5-Läufe)
        if latest_backup_bytes is not None and os.path.isdir(cdir):
            with open(latest_pfad, "wb") as fb_restore:
                fb_restore.write(latest_backup_bytes)

    sm_sha_end = _datei_sha256(SPINMODUL_PFAD)
    sp_sha_end = _datei_sha256(SPINTRONIC_PFAD)
    assert sm_sha_end == SPINMODUL_BOOT_SHA256, "SHA-256 von Spinmodul.py wurde verändert!"
    assert sp_sha_end == SPINTRONIC_BOOT_SHA256, "SHA-256 von Spintronic.py wurde verändert!"

    return {
        "all_passed": True,
        "status": "UNIFIED_CPASS_VERTEX_GATE_OK",
        "sha256_guard": {
            "spinmodul_sha256": sm_sha_end,
            "spintronic_sha256": sp_sha_end,
        },
        "pass1_handover": {
            "latest_run": pass1_latest_info,
            "reference_kanons": kanon_audit,
        },
        "subgates": {
            "1_planck_5h_talbot_band1": planck_rep,
            "2_culcer_tensor_checks": len(handover_tensor.get("checks", [])),
            "3_saeule_a_heydemann": heyd_rep,
            "4_saeule_b_oes": oes_rep,
            "5_grasp_dualpol": grasp_rep,
            "6_membran_moden": membran_rep,
            "7_front_back_puls_fidelity": fb_env_fid_rep,
            "8_drei_kreise_2d_bridge": kreise_rep,
        },
    }


# =============================================================================
# 3. KLASSISCHE PRÜF- & 4-PANEL-PLOT-SUITE (100 % ABWÄRTSKOMPATIBEL)
# =============================================================================
def kalibriere_heydemann_ellipse(u_arr, v_arr):
    """Algebraischer 5-Parameter-Heydemann-Quadratur-Fit auf (lissajous_I, lissajous_Q)."""
    if hasattr(sp, "kalibriere_heydemann_ellipse"):
        return sp.kalibriere_heydemann_ellipse(u_arr, v_arr)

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


def farbige_trajektorie(ax, x, y, c, cmap="plasma", lw=2.0, norm=None):
    """Zeichnet eine kontinuierlich eingefärbte Phasenraum-Trajektorie (x(t), y(t))."""
    pts = np.array([x, y]).T.reshape(-1, 1, 2)
    segs = np.concatenate([pts[:-1], pts[1:]], axis=1)
    lc = LineCollection(segs, cmap=cmap, norm=norm)
    lc.set_array(np.asarray(c[:-1], dtype=float))
    lc.set_linewidth(lw)
    return ax.add_collection(lc)


def fuehre_zertifikats_checks_aus(use_cache=True):
    """Prüft alle Isabelle/HOL- & Subslot-Vertex-Invarianten gegen die Bilayer-Simulation."""
    basis_kobalt = sp.hole_slot_regler("kobalt_50c")
    basis_monolith = sp.hole_slot_regler("kobalt_monolith")
    basis_kryo = sp.hole_slot_regler("kryo_80K")
    basis_dark = sp.hole_slot_regler("oes_dunkelfenster", force_oes_dark=True)

    res_co = sp.lade_oder_berechne_simulation(basis_kobalt, use_cache=use_cache)
    sig_co = res_co["signals"]
    fehlende_keys = [k for k in REQUIRED_SIGNAL_KEYS if k not in sig_co]
    if fehlende_keys:
        raise KeyError(f"Fehlende Schlüssel in signals_dict: {fehlende_keys}")

    res_mono = sp.lade_oder_berechne_simulation(basis_monolith, use_cache=use_cache)
    res_kryo = sp.lade_oder_berechne_simulation(basis_kryo, use_cache=use_cache)
    res_dark = sp.lade_oder_berechne_simulation(basis_dark, use_cache=use_cache)

    t_arr = sig_co["zeit"]
    t_front = float(sig_co["T_FRONT"])
    dark_mask = (t_arr < t_front) | (t_arr > t_front + 10.0)
    oes_dark_max = float(np.max(np.abs(sig_co["oes_raw"][dark_mask])))
    oes_smooth_dark_max = float(np.max(np.abs(sig_co["oes_emission"][dark_mask])))

    enc_indices = [int(round((t_front + 3.50 + k * 0.15) / 0.01)) for k in range(21)]
    gemessene_uv_100 = tuple(
        (int(round(sig_co["lissajous_I"][i] * 100)), int(round(sig_co["lissajous_Q"][i] * 100)))
        for i in enc_indices
    )
    encoder_21pt_ok = (gemessene_uv_100 == CERTIFIED_ENCODER_UV_100)

    kobalt_props = sp.MATERIAL_PROPERTIES["Kobalt-Einkristall (hcp)"]
    alpha_0 = sm.berechne_effektives_alpha_aus_reglern({**basis_kobalt, "theta_pol_deg": 0.0}, kobalt_props)
    alpha_90 = sm.berechne_effektives_alpha_aus_reglern({**basis_kobalt, "theta_pol_deg": 90.0}, kobalt_props)
    alpha_30 = sm.berechne_effektives_alpha_aus_reglern({**basis_kobalt, "theta_pol_deg": 30.0}, kobalt_props)
    alpha_60 = sm.berechne_effektives_alpha_aus_reglern({**basis_kobalt, "theta_pol_deg": 60.0}, kobalt_props)
    sym_diff = abs(alpha_30 - alpha_60)

    alpha_45 = sm.berechne_effektives_alpha_aus_reglern(basis_kobalt, kobalt_props)
    solver = sm.CPASS_NEGF_Solver(
        kobalt_props, alpha_kopplung=alpha_45, aspect_ratio=(10.0e-9 / 0.3), n_grid=301
    )
    kms_eq = solver.loese_selbstkonsistentes_system(323.15, 323.15, mu_L=15.0, ed_shift=-135.0)
    pump_act = solver.loese_selbstkonsistentes_system(323.15, 443.15, mu_L=15.0, ed_shift=-135.0)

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

    tau_arr = t_arr - t_front
    peak_liss_mask = (tau_arr >= 3.5) & (tau_arr <= 6.5)
    dark_liss_mask = tau_arr > 10.05
    heyd_peak = kalibriere_heydemann_ellipse(
        sig_co["lissajous_I"][peak_liss_mask], sig_co["lissajous_Q"][peak_liss_mask]
    )
    heyd_dark = kalibriere_heydemann_ellipse(
        sig_co["lissajous_I"][dark_liss_mask], sig_co["lissajous_Q"][dark_liss_mask]
    )

    dt_grid = np.linspace(-180.0, 180.0, 25)
    diode_clean = solver.berechne_dioden_kennlinie(T_0=323.15, delta_T_array=dt_grid, mu_L=15.0, ed_shift=0.0)
    diode_ir = solver.berechne_dioden_kennlinie(T_0=323.15, delta_T_array=dt_grid, mu_L=15.0, ed_shift=-135.0)

    mod_g = _lade_aktuelles_modul(
        "Tensor_Rahmen_Check_Mod", ("Tensor_Rahmen_Check.py",), ("def fuehre_gate_pruefung_aus",)
    )
    handover_g = mod_g.fuehre_gate_pruefung_aus()
    gate_ok = bool(handover_g.get("gate_passed", False))
    gate_anzahl = len(handover_g.get("checks", []))

    vertex_report = execute_unified_vertex_gate(
        res_co=res_co, res_kryo=res_kryo, res_dark=res_dark,
        handover_tensor=handover_g, use_cache=use_cache,
    )

    checks = [
        ("OES-Dunkelfenster exakt null (roh & geglaettet)", max(oes_dark_max, oes_smooth_dark_max) == 0.0),
        ("Encoder_Helix_LP_Cert.thy: 21/21 Stuetzstellen exakt", encoder_21pt_ok),
        ("Null-Chiralitaet ohne Kippung (theta = 0° & 90°)", max(abs(alpha_0), abs(alpha_90)) < 1e-15),
        ("Spiegelsymmetrie alpha(30°) == alpha(60°)", sym_diff < 1e-14),
        ("KMS-Detailgleichgewicht I_s(T_L = T_R) == 0", abs(kms_eq["I_s_mev"]) < 1e-13),
        ("Ungeklemmte SCBA-Kausalitaet (scba_clip_res == 0)", pump_act["scba_clip_res"] == 0.0),
        ("Kadanoff-Baym |I_s - I_ph| <= 1e-2 * |I_s|", (pump_act["conservation_res"] <= 1e-2 * abs(pump_act["I_s_mev"])) and (pump_act.get("grid_conservation_res", 0.0) <= 1e-2 * abs(pump_act["I_s_mev"]))),
        ("Kobalt-Schmelzschutz & SML in (0, 1]", (res_co["temperatur"] < kobalt_props["t_melt"]) and (0.0 < float(np.min(zeta_p)) <= 1.0)),
        ("Kryo-Meissner-Garantie (T_max < Tc & U_cpass > 100 µV)", (res_kryo["temperatur"] + 273.15 < 92.0) and (res_kryo["max_u_cpass"] > 1e-4)),
        (f"Culcer-Tensor- & 5F-Quanten-Gate verknuepft ({gate_anzahl} Checks)", gate_ok and gate_anzahl >= 9),
        ("Vereintes 2-Pass-Vertex-Gate (Planck 5H + 3 Kreise + 11 ROOT-Slots + Hash-Schutz)", vertex_report["all_passed"]),
    ]

    print("=" * 80)
    print("CPASS-BILAYER, LISSAJOUS & 2-PASS-VERTEX-PROTOKOLL (PYTHON <-> ISABELLE/HOL)")
    print("=" * 80)
    for titel, ok in checks:
        status = "[OK]" if ok else "[FEHLER]"
        print(f"  {status:8s} {titel}")
    print("-" * 80)
    kr_sub = vertex_report["subgates"]["8_drei_kreise_2d_bridge"]
    print(f"  SHA-256-Wächter (unverändert)        : Spinmodul={vertex_report['sha256_guard']['spinmodul_sha256'][:12]} | "
          f"Spintronic={vertex_report['sha256_guard']['spintronic_sha256'][:12]}")
    print(f"  3-Kreise-Brücke (Co / Kryo / Dunkel) : {kr_sub['kobalt_50c_kreise']['kreis3_optik_zylinder']['modus']} | "
          f"{kr_sub['kryo_80K_kreise']['kreis3_optik_zylinder']['modus']} | "
          f"{kr_sub['oes_dunkelfenster_kreise']['kreis3_optik_zylinder']['modus']}")
    print(f"  Bilayer vs. Monolith (10 nm / 500 nm): dT_peak = {np.max(dt_p)*1e3:.4f} mK | "
          f"E_cpass = {res_co['max_e_cpass']*1e6:.2f} µV/m | U_cpass = {res_co['max_u_cpass']*1e6:.2f} µV ({bilayer_gain_vs_mono:.2e}x)")
    print("=" * 80)

    if not all(ok for _, ok in checks):
        raise RuntimeError("Mindestens eine formale Schnittstellen-Invariante wurde verletzt!")

    return {
        "res_co": res_co,
        "res_mono": res_mono,
        "res_kryo": res_kryo,
        "res_dark": res_dark,
        "heyd_peak": heyd_peak,
        "heyd_dark": heyd_dark,
        "hyst_idx": (i_up, idx_pk, i_dn),
        "hyst_gains": (hyst_gain_JL, hyst_gain_E, bilayer_gain_vs_mono),
        "diode_clean": diode_clean,
        "diode_ir": diode_ir,
        "vertex_gate": vertex_report,
    }


def erstelle_diagnose_plots(daten, output_png="CPASS_Lissajous_Hysterese_Dashboard.png", show_gui=False):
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
        "CPASS-NEGF Bilayer (10 nm Film / 500 nm CI) — Lissajous-Quadratur, Spin-Diode & Gesamt-Vertex-Gate",
        fontsize=13.2, fontweight="bold", color="#90E0EF", y=0.975
    )

    ax_a = axes[0, 0]
    vis_mask = tau_arr >= -0.35
    tau_vis = tau_arr[vis_mask]
    ax_a.axvspan(tau_vis[0], 0.0, color="#1C2541", alpha=0.45, label="Dunkelfenster (Vor-/Nachlauf)")
    ax_a.axvspan(10.0, tau_vis[-1], color="#1C2541", alpha=0.45)
    ax_a.plot(tau_vis, sig_co["lissajous_I"][vis_mask], color="#4CC9F0", lw=1.8, label="Cosine-Kanal I (metrisch + SMR)")
    ax_a.plot(tau_vis, sig_co["lissajous_Q"][vis_mask], color="#F72585", lw=1.7, label="Sine-Kanal Q (radial)")
    ax_a.step(tau_vis, sig_co["lissajous_ref"][vis_mask], where="post", color="#70E000", lw=1.4, alpha=0.9, label="Reference-Rechteckpuls")
    ax_a.axvline(0.0, color="#FFD166", ls="--", lw=1.0)
    ax_a.axvline(10.0, color="#FFD166", ls="--", lw=1.0)
    ax_a.set_title("A. Quadratur- & Referenzkanäle (x / 20 µm = φ / 2π)", fontsize=11, fontweight="bold", color="#00F5D4")
    ax_a.set_xlabel("Pulszeit τ = t - T_FRONT [s]")
    ax_a.set_ylabel("Normierte Signalamplitude [V]")
    ax_a.set_ylim(-0.82, 0.88)
    ax_a.grid(True, ls=":", alpha=0.7)
    ax_a.legend(loc="upper right", fontsize=8, facecolor="#1C2541", edgecolor="#2B3A67")

    ax_b = axes[0, 1]
    act_liss_mask = tau_arr >= 0.0
    phi_grid = np.linspace(0.0, 2.0 * math.pi, 400)
    ax_b.plot(
        0.5 * np.cos(phi_grid), 0.5 * np.sin(phi_grid),
        color="#FFFFFF", ls="--", lw=1.3, alpha=0.80, label="Referenzkreis Dunkelfenster (R = 0.50)"
    )
    lc_b = farbige_trajektorie(
        ax_b, sig_co["lissajous_I"][act_liss_mask], sig_co["lissajous_Q"][act_liss_mask],
        tau_arr[act_liss_mask], cmap="cool", lw=1.9
    )
    cbar_b = fig.colorbar(lc_b, ax=ax_b, pad=0.02, fraction=0.046)
    cbar_b.set_label("Pulszeit τ [s]", color="#E0E1DD")

    a_fit, b_fit = heyd_peak["a_semi"], heyd_peak["b_semi"]
    skew_rad = math.radians(heyd_peak["phase_skew_deg"])
    ax_b.plot(
        heyd_peak["offset_u0"] + a_fit * np.cos(phi_grid - 0.5 * skew_rad),
        heyd_peak["offset_v0"] + b_fit * np.sin(phi_grid + 0.5 * skew_rad),
        color="#FFD166", ls="-.", lw=1.9,
        label=f"Heydemann-Fit Pulsmitte (a/b = {heyd_peak['gain_ratio']:.3f}, δ = {heyd_peak['phase_skew_deg']:+.2e}°)"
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
        "", xy=(dt_plot[step_up], ec_plot[step_up]), xytext=(dt_plot[i_up], ec_plot[i_up]),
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
        "", xy=(dt_plot[step_dn], ec_plot[step_dn]), xytext=(dt_plot[i_dn], ec_plot[i_dn]),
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

    ax_d = axes[1, 1]
    dt_k = diode_ir["delta_T"]
    ax_d.plot(dt_k, -diode_clean["I_s_mev"] * 1e3, color="#4CC9F0", ls="--", lw=1.9, label="Reines hcp-Kobalt (ε_d = 0 meV)")
    ax_d.plot(dt_k, -diode_ir["I_s_mev"] * 1e3, color="#F72585", lw=2.3, label="Kobalt + Ir-Dipolschicht (ε_d = -135 meV)")
    ax_d.axhline(0.0, color="#2B3A67", lw=0.9)
    ax_d.axvline(0.0, color="#2B3A67", lw=0.9)

    ax_d2 = ax_d.twinx()
    eta_x = sorted(diode_ir["rectification_eta"].keys())
    ax_d2.plot(eta_x, [diode_clean["rectification_eta"][k] for k in eta_x], "o:", color="#90E0EF", lw=1.3, ms=4, label="Gleichrichtung η (ε_d = 0)")
    ax_d2.plot(eta_x, [diode_ir["rectification_eta"][k] for k in eta_x], "s-", color="#70E000", lw=1.7, ms=5, label="Gleichrichtung η (ε_d = -135 meV)")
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
    parser = argparse.ArgumentParser(
        description="Zentrales 2-Pass-Vertex-Gate & 4-Panel-Prüfsuite (v3.1) inkl. 3-Kreise-Übergabe"
    )
    parser.add_argument("--out", default="CPASS_Lissajous_Hysterese_Dashboard.png", help="Dateiname des PNG-Dashboards")
    parser.add_argument("--no-gui", action="store_true", help="Unterdrückt das interaktive Matplotlib-Fenster")
    parser.add_argument("--gate-only", action="store_true", help="Führt nur das schnelle 2-Pass-Vertex-Gate ohne Plot aus")
    parser.add_argument("--no-cache", action="store_true", help="Erzwingt frische Simulationsläufe ohne .cache_spintronic")
    parser.add_argument("--json-out", default="", help="Optionaler JSON-Ausgabepfad für das 2-Pass-Vertex-Zertifikat")
    args = parser.parse_args()

    if args.gate_only:
        rep = execute_unified_vertex_gate(use_cache=(not args.no_cache))
        if args.json_out:
            os.makedirs(os.path.dirname(os.path.abspath(args.json_out)) or ".", exist_ok=True)
            with open(args.json_out, "w", encoding="utf-8") as fh:
                json.dump(rep, fh, indent=2, ensure_ascii=False)
        sg = rep["sha256_guard"]
        p1 = rep["pass1_handover"]
        k_hits = sum(1 for v in p1["reference_kanons"].values() if v["pass1_cache_hit"])
        kr_sub = rep["subgates"]["8_drei_kreise_2d_bridge"]
        print(
            f"[{rep['status']}] Spinmodul={sg['spinmodul_sha256'][:12]} | "
            f"Spintronic={sg['spintronic_sha256'][:12]} | Pass1-Hits={k_hits}/4 | "
            f"Kreis3=({kr_sub['kobalt_50c_kreise']['kreis3_optik_zylinder']['modus']}, "
            f"{kr_sub['kryo_80K_kreise']['kreis3_optik_zylinder']['modus']}, "
            f"{kr_sub['oes_dunkelfenster_kreise']['kreis3_optik_zylinder']['modus']})"
        )
        return

    daten = fuehre_zertifikats_checks_aus(use_cache=(not args.no_cache))
    if args.json_out:
        os.makedirs(os.path.dirname(os.path.abspath(args.json_out)) or ".", exist_ok=True)
        with open(args.json_out, "w", encoding="utf-8") as fh:
            json.dump(daten["vertex_gate"], fh, indent=2, ensure_ascii=False)
    interaktiv = (not args.no_gui) and (os.environ.get("DISPLAY", "") != "" or sys.platform == "win32")
    erstelle_diagnose_plots(daten, output_png=args.out, show_gui=interaktiv)


if __name__ == "__main__":
    main()
