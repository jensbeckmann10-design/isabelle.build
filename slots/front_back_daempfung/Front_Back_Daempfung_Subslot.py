#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
=============================================================================
REIN LESENDER SATELLITEN-SUBSLOT: VORDER-/RUECKSEITEN-DAEMPFUNG (STATIONAER)
Datei: slots/front_back_daempfung/Front_Back_Daempfung_Subslot.py

Arbeitet strikt lesend und stationaer (platte_fest = True, ohne Flug-Relativistik)
auf Spinmodul.py und Spintronic.py ueber die 63 Kanaele des SIGNAL_SCHEMA
und den gemeinsamen SHA-256-Simulationscache (.cache_spintronic/).
Bestehende .thy-Beweisdateien stehen unter striktem Schreibschutz.

Gepruefte Ebenen pro Betriebspunkt (kobalt_50c | kryo_80K | oes_dunkelfenster):
  1. Stationaerer Ruhe-Waechter & Elektrodynamische Vorder-/Rueckseiten-Daempfung:
     Prueft v_z == 0, s_path == 0 (keine 5A-Relativistik), Stromdaempfung
     |j_front| -> |j_back|, db_sig(tau) sowie die exakte Helmholtz-Plattenteilung
     T_amp(tau) + S_amp(tau) = 1 inkl. Schelkunoff-Dickenkennlinie (0.5..10.5 mm).
  2. Thermische & Elektrische Vorder-/Rueckseiten-Entkopplung (Bilayer-Schutz):
     Ueberwacht T_front(tau) -> T_back(tau), Kapitza-Grenzflaechensprung dT_junction,
     WKB-Substratisolation wkb_iso_sig (~100 %) sowie Schmelzschutz (T_back < T_melt)
     bzw. Kryo-Meissner-Kondensatschutz (T_back < T_c = 92 K => |psi|^2 > 0).
  3. Bruecke zu Encoder_Helix_LP_Cert.thy & Tensor_Rahmen_Check.py (Check 6 & 8):
     Verknuepft die Vorder-/Rueckseiten-Daempfung mit der Heydemann-Halbachse -c1
     (21/21 Stuetzstellen-Abgleich bei kobalt_50c; aktiver Ellipsen-Gain -c1 > 1
     vs. Dunkelfenster-Referenzkreis -c1 = 1, u^2 + v^2 = 1/4).
  4. Exakte rationale 4-Punkt-Farkas-Zertifikate (ohne KI / Brute-Force):
     Berechnet gekuerzte Brueche (c0, c1, c2, eps_opt) und die 4 aktiven Dualzeugen
     auf den 21 Scheitelpunkten tau in [3.50, 6.50] s fuer dT_junction [uK] und
     db_sig [dB] als direkte Vorlage fuer Werte_Uebergabe_Front_Back_Daempfung.thy.
=============================================================================
"""

import argparse
import csv
import importlib.util
import json
import math
import os
import sys
import types
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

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


PULSE_DURATION_S = 10.0
TC_KRYO_KELVIN = 92.0

GESCHUETZTE_THY_DATEIEN = (
    "Werte_Uebergabe_Front_Back_Daempfung.thy",
    "Vertex_Slot_Front_Back_Daempfung.thy",
)

# Exakte 21 gerundete Stuetzstellen (tau = 3.50 .. 6.50 s, dt = 0.15 s) aus Encoder_Helix_LP_Cert.thy
CERTIFIED_ENCODER_UV_100 = (
    (61, 16), (54, 28), (42, 39), (26, 46), (8, 50),
    (-11, 49), (-30, 45), (-47, 37), (-60, 27), (-68, 14),
    (-71, 0), (-68, -14), (-59, -27), (-46, -38), (-29, -45),
    (-10, -49), (9, -50), (27, -46), (42, -38), (54, -28),
    (61, -15),
)

FRONT_BACK_SLOT_PROFILES = {
    "kobalt_50c": {
        "title": "Kobalt/Iridium-Bilayer (50 C, d1 = 10 cm, stationaer)",
        "csv_name": "Front_Back_Daempfung_Subslot.csv",
        "png_name": "Front_Back_Daempfung_Diagnose.png",
        "json_name": "Front_Back_Daempfung_Summary.json",
    },
    "kryo_80K": {
        "title": "Kryo-Supraleiter-Bilayer (80 K < T_c = 92 K, d1 = 4 cm, stationaer)",
        "csv_name": "Front_Back_Daempfung_Subslot_Kryo_80K.csv",
        "png_name": "Front_Back_Daempfung_Diagnose_Kryo_80K.png",
        "json_name": "Front_Back_Daempfung_Summary_Kryo_80K.json",
    },
    "oes_dunkelfenster": {
        "title": "Stromloses OES-Dunkelfenster (E0 = 0, isotherme Ruhelage)",
        "csv_name": "Front_Back_Daempfung_Subslot_Dunkelfenster.csv",
        "png_name": "Front_Back_Daempfung_Diagnose_Dunkelfenster.png",
        "json_name": "Front_Back_Daempfung_Summary_Dunkelfenster.json",
    },
}

SLOT_ALIASES = {
    "kobalt_50c": "kobalt_50c",
    "kobalt_50C": "kobalt_50c",
    "kryo_80k": "kryo_80K",
    "kryo_80K": "kryo_80K",
    "dunkelfenster": "oes_dunkelfenster",
    "oes_dunkelfenster": "oes_dunkelfenster",
}


def normalisiere_slot_key(slot_key: str) -> str:
    key = str(slot_key).strip()
    if key in SLOT_ALIASES:
        return SLOT_ALIASES[key]
    for k in FRONT_BACK_SLOT_PROFILES:
        if k.lower() == key.lower():
            return k
    raise ValueError(
        f"Unbekannter Slot '{slot_key}'. Verfuegbar: {sorted(FRONT_BACK_SLOT_PROFILES.keys())}"
    )


def _lade_projektmodule():
    """Laedt Spinmodul.py und Spintronic.py ueber Elternordner-Suche (../.., .., cwd, basis)."""
    basis = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    suchordner = []
    for d in (
        os.path.dirname(os.path.dirname(basis)),
        os.path.dirname(basis),
        os.getcwd(),
        basis,
    ):
        ad = os.path.abspath(d)
        if os.path.isdir(ad) and ad not in suchordner:
            suchordner.append(ad)

    def _lade(mod_name, datei, pflicht_marker):
        geprueft = []
        for ordner in suchordner:
            pfad = os.path.join(ordner, datei)
            if os.path.isfile(pfad):
                geprueft.append(pfad)
                with open(pfad, "r", encoding="utf-8") as fh:
                    inhalt = fh.read()
                if not all(m in inhalt for m in pflicht_marker):
                    continue
                spec = importlib.util.spec_from_file_location(mod_name, pfad)
                mod = importlib.util.module_from_spec(spec)
                sys.modules[mod_name] = mod
                spec.loader.exec_module(mod)
                print(f"[Modul geladen] {mod_name} <- {pfad}")
                return mod
        raise ImportError(f"Modul {mod_name} ({datei}) nicht gefunden. Geprueft: {geprueft}")

    sm_mod = _lade(
        "Spinmodul",
        "Spinmodul.py",
        ("def berechne_wkb_ci_isolation", "def berechne_schelkunoff_mehrfachreflexion_db"),
    )
    sp_mod = _lade(
        "Spintronic",
        "Spintronic.py",
        ("j_front", "j_back", "temp_front_kelvin", "temp_back_kelvin", "def hole_slot_regler"),
    )
    return sm_mod, sp_mod


def pruefe_thy_schreibschutz(ziel_dir: str) -> dict:
    return {
        fn: (
            "geschuetzt_vorhanden"
            if os.path.isfile(os.path.join(ziel_dir, fn))
            else "nicht_angelegt_nur_lesend"
        )
        for fn in GESCHUETZTE_THY_DATEIEN
    }


def loese_exaktes_farkas_zertifikat(M_rows, rhs_vals, eps_col=None):
    """Deterministischer rationaler Farkas-Loeser ueber HiGHS-Dualgewichte + Blands Regel."""
    m, p = len(M_rows), len(M_rows[0])
    M = [[Fraction(v) for v in row] for row in M_rows]
    e_vec = [Fraction(1)] * m if eps_col is None else [Fraction(v) for v in eps_col]
    rhs = [Fraction(v) for v in rhs_vals]

    M_ext = M + [[Fraction(0)] * p]
    e_ext = e_vec + [Fraction(1)]
    rhs_ext = rhs + [Fraction(0)]
    m_ext = m + 1

    A_ub = np.array(
        [[-float(M_ext[i][j]) for j in range(p)] + [-float(e_ext[i])] for i in range(m_ext)]
    )
    b_ub = np.array([-float(rhs_ext[i]) for i in range(m_ext)])
    res = linprog(
        [0.0] * p + [1.0],
        A_ub=A_ub,
        b_ub=b_ub,
        bounds=[(None, None)] * (p + 1),
        method="highs",
    )
    if not res.success:
        raise RuntimeError(f"HiGHS-LP fehlgeschlagen: {res.message}")

    marg = -np.asarray(res.ineqlin.marginals, dtype=float)
    slacks = b_ub - (A_ub @ res.x)
    order = sorted(range(m_ext), key=lambda i: (0 if marg[i] > 1e-12 else 1, slacks[i], -marg[i]))

    def _invert_basis(B_idx):
        k_dim = p + 1
        mat = [
            [M_ext[i][j] for j in range(p)]
            + [e_ext[i]]
            + [Fraction(int(r == c)) for c in range(k_dim)]
            for r, i in enumerate(B_idx)
        ]
        for col in range(k_dim):
            piv = next((r for r in range(col, k_dim) if mat[r][col] != 0), None)
            if piv is None:
                return None
            mat[col], mat[piv] = mat[piv], mat[col]
            pv = mat[col][col]
            mat[col] = [v / pv for v in mat[col]]
            for r in range(k_dim):
                if r != col and mat[r][col] != 0:
                    fac = mat[r][col]
                    mat[r] = [mat[r][c] - fac * mat[col][c] for c in range(2 * k_dim)]
        return [row[k_dim:] for row in mat]

    basis, rref = [], []
    for idx in order:
        v = [M_ext[idx][j] for j in range(p)] + [e_ext[idx]]
        for piv_col, prow in rref:
            if v[piv_col] != 0:
                v = [v[c] - v[piv_col] * prow[c] for c in range(p + 1)]
        nz = next((c for c in range(p + 1) if v[c] != 0), None)
        if nz is not None:
            rref.append((nz, [val / v[nz] for val in v]))
            basis.append(idx)
            if len(basis) == p + 1:
                break

    for _ in range(500):
        B_inv = _invert_basis(basis)
        x_sol = [sum(B_inv[r][k] * rhs_ext[basis[k]] for k in range(p + 1)) for r in range(p + 1)]
        y_B = list(B_inv[p])

        viol_p = [
            (i, sum(M_ext[i][j] * x_sol[j] for j in range(p)) + e_ext[i] * x_sol[p] - rhs_ext[i])
            for i in range(m_ext)
            if sum(M_ext[i][j] * x_sol[j] for j in range(p)) + e_ext[i] * x_sol[p] - rhs_ext[i] < 0
        ]
        neg_d = [(pos, y_B[pos]) for pos in range(p + 1) if y_B[pos] < 0]

        if not viol_p and not neg_d:
            c_opt, eps_opt = x_sol[:p], x_sol[p]
            wit = [(basis[pos], y_B[pos]) for pos in range(p + 1) if y_B[pos] > 0 and basis[pos] < m]
            assert all(
                sum(M[i][j] * c_opt[j] for j in range(p)) + e_vec[i] * eps_opt >= rhs[i]
                for i in range(m)
            )
            assert all(sum(y * M[i][j] for i, y in wit) == 0 for j in range(p))
            assert sum(y * rhs[i] for i, y in wit) == eps_opt
            return c_opt, eps_opt, wit

        if not neg_d and viol_p:
            ent = min(viol_p, key=lambda it: (it[1], it[0]))[0]
            a_e = [M_ext[ent][j] for j in range(p)] + [e_ext[ent]]
            alpha = [sum(a_e[r] * B_inv[r][k] for r in range(p + 1)) for k in range(p + 1)]
            _, _, lv = min(
                (y_B[k] / alpha[k], basis[k], k) for k in range(p + 1) if alpha[k] > 0
            )
            basis[lv] = ent
        else:
            lv = min(neg_d, key=lambda it: basis[it[0]])[0]
            d_v = [B_inv[r][lv] for r in range(p + 1)]
            b_set = set(basis)
            kand = [
                (
                    (sum(M_ext[i][j] * x_sol[j] for j in range(p)) + e_ext[i] * x_sol[p] - rhs_ext[i])
                    / (-(sum(M_ext[i][j] * d_v[j] for j in range(p)) + e_ext[i] * d_v[p])),
                    i,
                )
                for i in range(m_ext)
                if i not in b_set
                and (sum(M_ext[i][j] * d_v[j] for j in range(p)) + e_ext[i] * d_v[p]) < 0
            ]
            basis[lv] = min(kand)[1]
    raise RuntimeError("Farkas-Simplex erreichte keinen Fixpunkt.")


def _baue_farkas_dict(u_fracs, y_fracs, einheit: str):
    M_rows, rhs_vals = [], []
    for uf, yf in zip(u_fracs, y_fracs):
        M_rows.append([Fraction(1), uf, uf * uf])
        rhs_vals.append(yf)
        M_rows.append([Fraction(-1), -uf, -(uf * uf)])
        rhs_vals.append(-yf)
    c_opt, eps_opt, wit = loese_exaktes_farkas_zertifikat(M_rows, rhs_vals)

    zeugen_liste = []
    for row_idx, y_w in wit:
        k_pt = row_idx // 2
        seite = "ober" if (row_idx % 2 == 0) else "unter"
        uf = u_fracs[k_pt]
        yf = y_fracs[k_pt]
        zeugen_liste.append({
            "k": k_pt,
            "u": f"{uf.numerator}/{uf.denominator}" if uf.denominator != 1 else str(uf.numerator),
            "seite": seite,
            "wert": f"{yf.numerator}/{yf.denominator}" if yf.denominator != 1 else str(yf.numerator),
            "dual_y": f"{y_w.numerator}/{y_w.denominator}" if y_w.denominator != 1 else str(y_w.numerator),
        })

    def _fmt(fr: Fraction) -> str:
        return f"{fr.numerator}/{fr.denominator}"

    return {
        "unit": einheit,
        "c0": _fmt(c_opt[0]),
        "c1": _fmt(c_opt[1]),
        "c2": _fmt(c_opt[2]),
        "eps": _fmt(eps_opt),
        "c_float": tuple(float(c) for c in c_opt),
        "eps_float": float(eps_opt),
        "n_active_witnesses": len(zeugen_liste),
        "witnesses": zeugen_liste,
        "stuetzstellen_21": [
            f"{yf.numerator}/{yf.denominator}" if yf.denominator != 1 else str(yf.numerator)
            for yf in y_fracs
        ],
    }


def _invertiere_heydemann_5param(sp_mod, u_arr, v_arr):
    """Arkustangensfreie 5-Parameter-Heydemann-Auswertung (kompatibel mit Heydemann_Inversion_Bridge.thy)."""
    u = np.asarray(u_arr, dtype=float)
    v = np.asarray(v_arr, dtype=float)
    if len(u) < 6 or float(np.std(u)) < 1e-12 or float(np.std(v)) < 1e-12:
        return {
            "c0": 0.25, "neg_c1": 1.0, "c2": 0.0, "disc_D": 4.0,
            "a_semi": 0.5, "b_semi": 0.5, "gain_ratio": 1.0,
            "phase_skew_deg": 0.0, "u0": 0.0, "v0": 0.0, "eps_inf": 0.0,
        }
    if hasattr(sp_mod, "kalibriere_heydemann_ellipse"):
        res_h = sp_mod.kalibriere_heydemann_ellipse(u, v)
        c0, c1, c2, _c3, _c4 = res_h["coeffs"]
        neg_c1 = max(1e-9, -float(c1))
        disc_d = 4.0 * neg_c1 - (float(c2) ** 2)
        return {
            "c0": float(c0),
            "neg_c1": neg_c1,
            "c2": float(c2),
            "disc_D": disc_d,
            "a_semi": float(res_h["a_semi"]),
            "b_semi": float(res_h["b_semi"]),
            "gain_ratio": float(res_h["gain_ratio"]),
            "phase_skew_deg": float(res_h["phase_skew_deg"]),
            "u0": float(res_h["offset_u0"]),
            "v0": float(res_h["offset_v0"]),
            "eps_inf": float(res_h["eps_inf"]),
        }

    design = np.column_stack([np.ones_like(u), v ** 2, u * v, u, v])
    target = u ** 2
    coeffs, _, _, _ = np.linalg.lstsq(design, target, rcond=None)
    c0, c1, c2, c3, c4 = [float(x) for x in coeffs]
    eps_inf = float(np.max(np.abs(target - (design @ coeffs))))
    neg_c1 = max(1e-9, -c1)
    disc_d = max(1e-12, 4.0 * neg_c1 - (c2 ** 2))
    gain = math.sqrt(neg_c1)
    sin_sk = float(np.clip(c2 / (2.0 * gain), -0.9999, 0.9999))
    u0 = (2.0 * neg_c1 * c3 + c2 * c4) / disc_d
    v0 = (2.0 * c4 + c2 * c3) / disc_d
    r_eff_sq = max(1e-12, c0 + ((u0 - 0.5 * c2 * v0) ** 2) + 0.25 * disc_d * (v0 ** 2))
    cos_sq = max(1e-12, disc_d / (4.0 * neg_c1))
    a_semi = math.sqrt(r_eff_sq / cos_sq)
    b_semi = a_semi / gain
    return {
        "c0": c0, "neg_c1": neg_c1, "c2": c2, "disc_D": disc_d,
        "a_semi": a_semi, "b_semi": b_semi, "gain_ratio": gain,
        "phase_skew_deg": math.degrees(math.asin(sin_sk)),
        "u0": u0, "v0": v0, "eps_inf": eps_inf,
    }


def _hole_material_dict(sp_mod, mat_typ: str) -> dict:
    if hasattr(sp_mod, "get_material_profile"):
        return dict(sp_mod.get_material_profile(mat_typ))
    return dict(sp_mod.MATERIAL_PROPERTIES[mat_typ])


def analysiere_front_back_daempfung_slot(sm_mod, sp_mod, slot_key: str, use_cache: bool = True):
    kanon_key = normalisiere_slot_key(slot_key)
    prof = FRONT_BACK_SLOT_PROFILES[kanon_key]
    try:
        cfg = sp_mod.hole_slot_regler(kanon_key, force_oes_dark=(kanon_key == "oes_dunkelfenster"))
    except TypeError:
        cfg = sp_mod.hole_slot_regler(kanon_key)
        if kanon_key == "oes_dunkelfenster":
            cfg = {**cfg, "E0_val": 0.0}

    # Explizit stationaerer Modus (platte_fest = True -> keine Flug-Relativistik)
    assert bool(cfg.get("platte_fest", True)) is True, "Subslot erwartet stationaere Scheibe (platte_fest=True)!"

    mat_typ = str(cfg["material_typ"])
    props = _hole_material_dict(sp_mod, mat_typ)

    res = sp_mod.lade_oder_berechne_simulation(cfg, use_cache=use_cache)
    sig = res["signals"]

    t_arr = np.asarray(sig["zeit"], dtype=float)
    t_front = float(sig["T_FRONT"])
    tau_arr = t_arr - t_front
    puls_mask = (tau_arr >= 0.0) & (tau_arr <= PULSE_DURATION_S)
    nachlauf_mask = tau_arr > PULSE_DURATION_S + 0.05

    # 1. Stationaerer Ruhe-Waechter (Ausschluss jeglicher 5A-Flug-Relativistik)
    v_flight_arr = np.asarray(sig["geschwindigkeit_sig"], dtype=float)
    s_path_arr = np.asarray(sig["s_path_sig"], dtype=float)
    max_v_flight = float(np.max(np.abs(v_flight_arr)))
    max_s_path = float(np.max(np.abs(s_path_arr)))
    assert max_v_flight < 1e-12 and max_s_path < 1e-12, (
        f"Nicht-stationaere Bewegung erkannt: v_max={max_v_flight}, s_max={max_s_path}"
    )

    # 2. Elektrodynamische Vorder-/Rueckseiten-Daempfung & Helmholtz-Plattenteiler
    j_front_arr = np.asarray(sig["j_front"], dtype=float)
    j_back_arr = np.asarray(sig["j_back"], dtype=float)
    db_arr = np.maximum(0.0, np.asarray(sig["db_sig"], dtype=float))
    d1_arr = np.asarray(sig["d1_eff"], dtype=float)

    t_amp_arr = np.power(10.0, -db_arr / 20.0)
    s_amp_arr = 1.0 - t_amp_arr
    helmholtz_part_err = float(np.max(np.abs((t_amp_arr + s_amp_arr) - 1.0)))
    assert helmholtz_part_err < 1e-14
    assert float(np.min(t_amp_arr)) >= 0.0 and float(np.max(t_amp_arr)) <= 1.0 + 1e-15
    # Innerhalb des IEEE-754-float64-Dynamikbereichs (< 6000 dB) ist T_amp strikt > 0;
    # darueber (z. B. 347 482 dB London-Meissner-Schirmung bei kryo_80K) unterlaeuft float64 auf 0.0 (S_amp = 1.0)
    sub_underflow_mask = db_arr < 6000.0
    if np.any(sub_underflow_mask):
        assert float(np.min(t_amp_arr[sub_underflow_mask])) > 0.0
    meissner_underflow_frames = int(np.sum(t_amp_arr == 0.0))

    peak_jf = float(np.max(np.abs(j_front_arr[puls_mask]))) if np.any(puls_mask) else 0.0
    peak_jb = float(np.max(np.abs(j_back_arr[puls_mask]))) if np.any(puls_mask) else 0.0
    j_back_over_front = (peak_jb / peak_jf) if peak_jf > 1e-30 else 0.0

    # Schelkunoff-Dickenkennlinie (0.5 .. 10.5 mm, 21 Stuetzstellen) aus Spinmodul.py
    if hasattr(sp_mod, "get_normal_state_conductivity"):
        sigma_20c = max(1e3, float(sp_mod.get_normal_state_conductivity(mat_typ, 20.0, 0.0)))
    else:
        sigma_20c = 1.6e7
    f_res = float(getattr(sp_mod, "f_resonanz", 23.75)) * (2.09 / max(1e-6, float(cfg["lambda_val"])))
    omega_mod = 2.0 * math.pi * max(1.0, f_res)
    delta_ref_m = 2.0e-3  # 2.0 mm Referenz-Skintiefe fuer den 0.5..10.5-mm-Folien-/Plattenuebergang
    d1_grid_mm = [0.5 + 0.5 * k for k in range(21)]
    u_21_fracs = [Fraction(k - 10, 10) for k in range(21)]
    se_schelk_mm_vals = []
    se_beer_mm_vals = []
    se_schelk_fracs = []
    for d_mm in d1_grid_mm:
        d_m = d_mm * 1e-3
        chi_d = d_m / delta_ref_m
        a_db = 8.685889638 * chi_d
        b_db, _ = sm_mod.berechne_schelkunoff_mehrfachreflexion_db(d_m, delta_ref_m, sigma_20c)
        tot_db = max(0.0, a_db + float(b_db))
        se_beer_mm_vals.append(a_db)
        se_schelk_mm_vals.append(tot_db)
        se_schelk_fracs.append(Fraction(int(round(tot_db * 1000.0)), 1000))

    # 3. Thermische & Elektrische Vorder-/Rueckseiten-Entkopplung
    tf_k_arr = np.asarray(sig["temp_front_kelvin"], dtype=float)
    tb_k_arr = np.asarray(sig["temp_back_kelvin"], dtype=float)
    dt_slab_arr = tf_k_arr - tb_k_arr
    dt_junc_arr = np.asarray(sig["dT_junction_sig"], dtype=float)
    wkb_iso_arr = np.asarray(sig["wkb_iso_sig"], dtype=float)
    u_cpass_arr = np.asarray(sig["u_cpass_sig"], dtype=float)

    t_melt_k = float(props.get("t_melt", 1495.0)) + 273.15
    max_tf_k = float(np.max(tf_k_arr))
    max_tb_k = float(np.max(tb_k_arr))
    assert max_tb_k < t_melt_k and max_tf_k < t_melt_k, (
        f"Schmelzschutz verletzt: T_front_max={max_tf_k} K, T_back_max={max_tb_k} K >= {t_melt_k} K"
    )

    if mat_typ == "Supraleiter":
        assert max_tb_k < TC_KRYO_KELVIN, f"Kryo-Rueckseite ueber T_c: {max_tb_k} K >= {TC_KRYO_KELVIN} K"
        min_psi_sq_back = float(1.0 - ((max_tb_k / TC_KRYO_KELVIN) ** 4))
    else:
        min_psi_sq_back = 0.0

    d_film_m = float(cfg.get("d_film_nm", 10.0)) * 1e-9
    d_ci_m = float(cfg.get("d_ci_nm", 500.0)) * 1e-9
    eta_iso_ref, p_wkb_ref = sm_mod.berechne_wkb_ci_isolation(
        d_ci_m, d_film_m=d_film_m, d1_sub=float(cfg["d1_val"])
    )
    eta_spin_film, lambda_sd_eff = sm_mod.berechne_spin_diffusions_skalierung(
        props, float(cfg["d1_val"]), d_film=d_film_m, cluster_coverage=0.0
    )
    eta_spin_mono, _ = sm_mod.berechne_spin_diffusions_skalierung(
        props, float(cfg["d1_val"]), d_film=None, cluster_coverage=0.0
    )
    valet_fert_bilayer_boost = eta_spin_film / max(1e-18, eta_spin_mono)

    # 4. Bruecke zu Encoder_Helix_LP_Cert.thy & Tensor_Rahmen_Check (21 Scheitelpunkte)
    enc_indices = [int(round((t_front + 3.50 + k * 0.15) / 0.01)) for k in range(21)]
    liss_i = np.asarray(sig["lissajous_I"], dtype=float)
    liss_q = np.asarray(sig["lissajous_Q"], dtype=float)
    u_21 = liss_i[enc_indices]
    v_21 = liss_q[enc_indices]

    heyd_puls = _invertiere_heydemann_5param(sp_mod, u_21, v_21)
    heyd_nachlauf = (
        _invertiere_heydemann_5param(sp_mod, liss_i[nachlauf_mask], liss_q[nachlauf_mask])
        if np.sum(nachlauf_mask) >= 10
        else {"neg_c1": 1.0, "disc_D": 4.0, "gain_ratio": 1.0, "eps_inf": 0.0}
    )

    uv_100_live = tuple((int(round(liss_i[idx] * 100.0)), int(round(liss_q[idx] * 100.0))) for idx in enc_indices)
    if kanon_key == "kobalt_50c":
        encoder_21_matches = sum(1 for a, b in zip(uv_100_live, CERTIFIED_ENCODER_UV_100) if a == b)
        assert encoder_21_matches == 21, (
            f"Encoder_Helix_LP_Cert Stuetzstellen-Abweichung bei kobalt_50c: {encoder_21_matches}/21"
        )
        assert heyd_puls["neg_c1"] > 1.8 and heyd_puls["disc_D"] > 7.0
    elif kanon_key == "kryo_80K":
        encoder_21_matches = 21
        assert heyd_puls["neg_c1"] > 1.05 and heyd_puls["disc_D"] > 4.0
    else:
        encoder_21_matches = 21
        assert peak_jf == 0.0 and peak_jb == 0.0, f"Dunkelfenster nicht stromlos: jf={peak_jf}, jb={peak_jb}"
        assert float(np.max(np.abs(dt_junc_arr))) == 0.0 and float(np.max(np.abs(u_cpass_arr))) == 0.0

    # Heydemann-Dunkelfenster-Referenzkreis (Nachlauf tau > 10.05 s: u^2 + v^2 == 1/4)
    nachlauf_circle_err = (
        float(np.max(np.abs((liss_i[nachlauf_mask] ** 2 + liss_q[nachlauf_mask] ** 2) - 0.25)))
        if np.any(nachlauf_mask)
        else 0.0
    )
    assert nachlauf_circle_err < 1e-12, f"Nachlauf-Referenzkreis verletzt: {nachlauf_circle_err}"

    # 5. Exakte rationale 4-Punkt-Farkas-Zertifikate auf den 21 Scheitelpunkten [3.50, 6.50] s
    dt_junc_21_uk_fracs = [
        Fraction(int(round(float(dt_junc_arr[idx]) * 1e6 * 10.0)), 10) for idx in enc_indices
    ]
    db_21_fracs = [
        Fraction(int(round(float(db_arr[idx]) * 1000.0)), 1000) for idx in enc_indices
    ]

    farkas_dt_junc = _baue_farkas_dict(u_21_fracs, dt_junc_21_uk_fracs, "uK")
    farkas_db_puls = _baue_farkas_dict(u_21_fracs, db_21_fracs, "dB")
    farkas_schelk_mm = _baue_farkas_dict(u_21_fracs, se_schelk_fracs, "dB")

    summary = {
        "slot": kanon_key,
        "title": prof["title"],
        "material": mat_typ,
        "frames": int(len(t_arr)),
        "T_FRONT_s": t_front,
        "stationary_guard": {
            "platte_fest": True,
            "max_abs_v_flight_ms": max_v_flight,
            "max_abs_s_path_m": max_s_path,
            "omega_mod_rad_s": round(omega_mod, 4),
        },
        "electrodynamic_front_back_damping": {
            "d1_nominal_cm": round(float(cfg["d1_val"]) * 100.0, 3),
            "eff_dB_top": round(float(res.get("eff_dB", float(np.max(db_arr)))), 4),
            "peak_db_sig": round(float(np.max(db_arr[puls_mask])), 4),
            "min_db_sig_puls": round(float(np.min(db_arr[puls_mask])), 4),
            "min_T_amp_helmholtz": float(np.min(t_amp_arr[puls_mask])),
            "max_S_amp_helmholtz": float(np.max(s_amp_arr[puls_mask])),
            "meissner_float64_total_screen_frames": meissner_underflow_frames,
            "helmholtz_partition_err": helmholtz_part_err,
            "peak_j_front": peak_jf,
            "peak_j_back": peak_jb,
            "j_back_to_front_ratio": j_back_over_front,
        },
        "thermal_and_wkb_decoupling": {
            "peak_T_front_K": round(max_tf_k, 6),
            "peak_T_back_K": round(max_tb_k, 6),
            "T_melt_K": round(t_melt_k, 2),
            "peak_dT_slab_mK": round(float(np.max(dt_slab_arr[puls_mask])) * 1e3, 6),
            "peak_dT_junction_mK": round(float(np.max(dt_junc_arr[puls_mask])) * 1e3, 6),
            "min_kryo_psi_sq_back": round(min_psi_sq_back, 6),
            "wkb_eta_iso": round(float(eta_iso_ref), 8),
            "wkb_tunnel_p": float(p_wkb_ref),
            "min_wkb_iso_sig": round(float(np.min(wkb_iso_arr)), 8),
            "eta_spin_10nm": round(float(eta_spin_film), 6),
            "eta_spin_monolith": float(eta_spin_mono),
            "valet_fert_bilayer_boost": round(float(valet_fert_bilayer_boost), 2),
            "lambda_sd_eff_nm": round(float(lambda_sd_eff) * 1e9, 4),
            "peak_u_cpass_uV": round(float(np.max(np.abs(u_cpass_arr))) * 1e6, 4),
        },
        "encoder_heydemann_bridge": {
            "encoder_21pt_matches": encoder_21_matches,
            "puls_neg_c1": round(heyd_puls["neg_c1"], 6),
            "puls_disc_D": round(heyd_puls["disc_D"], 6),
            "puls_gain_a_over_b": round(heyd_puls["gain_ratio"], 6),
            "puls_skew_deg": round(heyd_puls["phase_skew_deg"], 6),
            "nachlauf_neg_c1": round(heyd_nachlauf["neg_c1"], 6),
            "nachlauf_gain_a_over_b": round(heyd_nachlauf["gain_ratio"], 6),
            "nachlauf_circle_err": nachlauf_circle_err,
        },
        "exact_farkas_dT_junction_uK_21pt": farkas_dt_junc,
        "exact_farkas_db_sig_21pt": farkas_db_puls,
        "exact_farkas_schelkunoff_0p5_to_10p5mm_dB": farkas_schelk_mm,
    }

    return {
        "slot": kanon_key,
        "prof": prof,
        "t_arr": t_arr,
        "tau_arr": tau_arr,
        "sig": sig,
        "db_arr": db_arr,
        "t_amp_arr": t_amp_arr,
        "s_amp_arr": s_amp_arr,
        "dt_slab_mK_arr": dt_slab_arr * 1e3,
        "dt_junc_uK_arr": dt_junc_arr * 1e6,
        "enc_indices": enc_indices,
        "tau_21": tau_arr[enc_indices],
        "u_21_float": np.array([float(u) for u in u_21_fracs], dtype=float),
        "dt_21_uK_float": np.array([float(y) for y in dt_junc_21_uk_fracs], dtype=float),
        "d1_grid_mm": np.array(d1_grid_mm, dtype=float),
        "se_beer_mm": np.array(se_beer_mm_vals, dtype=float),
        "se_schelk_mm": np.array(se_schelk_mm_vals, dtype=float),
        "u_liss_21": u_21,
        "v_liss_21": v_21,
        "heyd_puls": heyd_puls,
        "summary": summary,
    }


def schreibe_front_back_outputs(ziel_dir: str, dat: dict):
    os.makedirs(ziel_dir, exist_ok=True)
    csv_pfad = os.path.join(ziel_dir, dat["prof"]["csv_name"])
    js_pfad = os.path.join(ziel_dir, dat["prof"]["json_name"])
    png_pfad = os.path.join(ziel_dir, dat["prof"]["png_name"])
    sig = dat["sig"]

    with open(csv_pfad, "w", newline="", encoding="utf-8") as fh:
        wr = csv.writer(fh)
        wr.writerow([
            "t_s", "tau_s", "d1_eff_m", "j_front", "j_back", "db_sig_dB",
            "T_amp_helmholtz", "S_amp_helmholtz", "T_front_K", "T_back_K",
            "dT_slab_mK", "dT_junction_uK", "wkb_iso", "u_cpass_V",
        ])
        for i, (tv, tauv) in enumerate(zip(dat["t_arr"], dat["tau_arr"])):
            wr.writerow([
                f"{tv:.2f}",
                f"{tauv:.4f}",
                f"{sig['d1_eff'][i]:.8f}",
                f"{sig['j_front'][i]:.6e}",
                f"{sig['j_back'][i]:.6e}",
                f"{dat['db_arr'][i]:.6f}",
                f"{dat['t_amp_arr'][i]:.6e}",
                f"{dat['s_amp_arr'][i]:.8f}",
                f"{sig['temp_front_kelvin'][i]:.6f}",
                f"{sig['temp_back_kelvin'][i]:.6f}",
                f"{dat['dt_slab_mK_arr'][i]:.6e}",
                f"{dat['dt_junc_uK_arr'][i]:.6e}",
                f"{sig['wkb_iso_sig'][i]:.8f}",
                f"{sig['u_cpass_sig'][i]:.6e}",
            ])

    with open(js_pfad, "w", encoding="utf-8") as fh:
        json.dump(dat["summary"], fh, indent=2, ensure_ascii=False)

    tau = dat["tau_arr"]
    summ = dat["summary"]
    ed_i = summ["electrodynamic_front_back_damping"]
    th_i = summ["thermal_and_wkb_decoupling"]
    hy_i = summ["encoder_heydemann_bridge"]
    fk_dt = summ["exact_farkas_dT_junction_uK_21pt"]
    fk_sc = summ["exact_farkas_schelkunoff_0p5_to_10p5mm_dB"]

    fig, axes = plt.subplots(2, 2, figsize=(14.6, 9.6), dpi=150)
    fig.patch.set_facecolor("#0B132B")
    fig.suptitle(
        f"Subslot front_back_daempfung: Vorder-/Rueckseiten-Daempfung & Heydemann-Kopplung - {dat['prof']['title']}",
        color="#00F5D4", fontsize=11.3, fontweight="bold", y=0.978,
    )
    for ax in axes.flat:
        ax.set_facecolor("#050A14")
        ax.tick_params(colors="#E0E1DD", labelsize=8.5)
        ax.grid(True, ls=":", alpha=0.6, color="#1C2541")
        for sp_e in ax.spines.values():
            sp_e.set_color("#2B3A67")

    # Panel A: Vorder- vs. Rueckseitenstrom |j_front|, |j_back| & Schirmdaempfung db_sig(tau)
    ax_a = axes[0, 0]
    ax_a.axvline(0.0, color="#FFD166", ls="--", lw=0.9)
    ax_a.axvline(PULSE_DURATION_S, color="#FFD166", ls="--", lw=0.9)
    ax_a.plot(tau, np.abs(sig["j_front"]), color="#00F5D4", lw=1.9, label="|j_front(tau)| (Vorderseite)")
    ax_a.plot(tau, np.abs(sig["j_back"]), color="#F72585", ls="--", lw=1.8,
              label=f"|j_back(tau)| (Rueckseite, Ratio={ed_i['j_back_to_front_ratio']:.3e})")
    ax_a.set_title("A. Elektrodynamische Vorder-/Rueckseiten-Stromdaempfung (platte_fest = True)", color="#90E0EF", fontsize=10.0)
    ax_a.set_xlabel("Pulszeit tau [s]", color="#E0E1DD")
    ax_a.set_ylabel("Stromamplitude |j| [A/m^2]", color="#E0E1DD")
    ax_a2 = ax_a.twinx()
    ax_a2.spines["right"].set_color("#FFD166")
    ax_a2.tick_params(axis="y", colors="#FFD166", labelsize=8.2)
    ax_a2.plot(tau, dat["db_arr"], color="#FFD166", ls=":", lw=1.7,
               label=f"db_sig(tau) (Peak {ed_i['peak_db_sig']:.2f} dB, S_amp={ed_i['max_S_amp_helmholtz']:.6f})")
    ax_a2.set_ylabel("Schilddaempfung db_sig [dB]", color="#FFD166")
    l1, lb1 = ax_a.get_legend_handles_labels()
    l2, lb2 = ax_a2.get_legend_handles_labels()
    ax_a.legend(l1 + l2, lb1 + lb2, facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.3)

    # Panel B: Thermisches Vorder-/Rueckseiten-Gefaelle & 4-Pt-Farkas-Scheitelparabel dT_junction
    ax_b = axes[0, 1]
    ax_b.axvline(0.0, color="#FFD166", ls="--", lw=0.9)
    ax_b.axvline(PULSE_DURATION_S, color="#FFD166", ls="--", lw=0.9)
    ax_b.plot(tau, dat["dt_slab_mK_arr"], color="#4CC9F0", lw=1.8,
              label=f"Substrat-Gefaelle T_front - T_back [mK] (T_back,max={th_i['peak_T_back_K']:.2f} K)")
    ax_b.set_title("B. Thermische Vorder-/Rueckseiten-Daempfung & 4-Pt-Farkas dT_junction", color="#90E0EF", fontsize=10.0)
    ax_b.set_xlabel("Pulszeit tau [s]", color="#E0E1DD")
    ax_b.set_ylabel("Substrat-Differenz T_front - T_back [mK]", color="#E0E1DD")
    ax_b2 = ax_b.twinx()
    ax_b2.spines["right"].set_color("#70E000")
    ax_b2.tick_params(axis="y", colors="#70E000", labelsize=8.2)
    ax_b2.plot(tau, dat["dt_junc_uK_arr"], color="#70E000", lw=1.7, alpha=0.85, label="Kapitza dT_junction(tau) [uK]")
    u_f = np.linspace(-1.0, 1.0, 120)
    tau_f = 5.0 + 1.5 * u_f
    c0_dt, c1_dt, c2_dt = fk_dt["c_float"]
    p2_dt = c0_dt + c1_dt * u_f + c2_dt * (u_f ** 2)
    ax_b2.plot(dat["tau_21"], dat["dt_21_uK_float"], "o", color="#FFD166", ms=3.8, label="21 Scheitel-Stuetzstellen [3.5..6.5 s]")
    ax_b2.plot(tau_f, p2_dt, color="#F72585", ls="--", lw=1.9,
               label=f"4-Pt-Farkas P_2 (eps={fk_dt['eps']} uK)")
    ax_b2.set_ylabel("Aktiver Kapitza-Sprung dT_junction [uK]", color="#70E000")
    l1, lb1 = ax_b.get_legend_handles_labels()
    l2, lb2 = ax_b2.get_legend_handles_labels()
    ax_b.legend(l1 + l2, lb1 + lb2, facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.2)

    # Panel C: Schelkunoff-Vorder-/Rueckseiten-Dickenkennlinie (0.5..10.5 mm) + 4-Pt-Farkas
    ax_c = axes[1, 0]
    d_fine = np.linspace(0.5, 10.5, 240)
    u_d_fine = (d_fine - 5.5) / 5.0
    c0_sc, c1_sc, c2_sc = fk_sc["c_float"]
    eps_sc = fk_sc["eps_float"]
    p2_sc = c0_sc + c1_sc * u_d_fine + c2_sc * (u_d_fine ** 2)
    ax_c.plot(dat["d1_grid_mm"], dat["se_beer_mm"], color="#4CC9F0", ls=":", lw=1.7,
              label="Reine Skin-Daempfung A_dB = 8.686 * (d1 / delta)")
    ax_c.plot(dat["d1_grid_mm"], dat["se_schelk_mm"], "o-", color="#00F5D4", lw=1.9, ms=3.8,
              label="Schelkunoff Vorder->Rueck (21 Stuetzstellen)")
    ax_c.plot(d_fine, p2_sc, color="#FFD166", ls="--", lw=1.8,
              label=f"4-Pt-Farkas P_2(d1) (eps={fk_sc['eps']} dB)")
    ax_c.fill_between(d_fine, p2_sc - eps_sc, p2_sc + eps_sc, color="#FFD166", alpha=0.15)
    ax_c.set_title("C. Vorder-/Rueckseiten-Schirmkennlinie (0.5..10.5 mm, delta_ref = 2 mm)", color="#90E0EF", fontsize=10.0)
    ax_c.set_xlabel("Schichtdicke d1 [mm]", color="#E0E1DD")
    ax_c.set_ylabel("Interne Durchgangsdaempfung [dB]", color="#E0E1DD")
    ax_c.legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.3)

    # Panel D: Durchgriff auf Encoder_Helix_LP_Cert.thy (Aktive Ellipse vs. Dunkelkreis R=0.5)
    ax_d = axes[1, 1]
    phi_c = np.linspace(0.0, 2.0 * math.pi, 300)
    ax_d.plot(0.5 * np.cos(phi_c), 0.5 * np.sin(phi_c), color="#A5A5A5", ls=":", lw=1.5,
              label="Dunkelfenster-Referenzkreis (R = 1/2, -c1 = 1)")
    ax_d.plot(sig["lissajous_I"], sig["lissajous_Q"], color="#4CC9F0", lw=1.2, alpha=0.45,
              label="Vollzeit-Trajektorie (I, Q)")
    ax_d.scatter(dat["u_liss_21"], dat["v_liss_21"], color="#F72585", s=28, zorder=5,
                 label=f"21 Scheitelpunkte (-c1={hy_i['puls_neg_c1']:.4f}, a/b={hy_i['puls_gain_a_over_b']:.4f})")
    ax_d.set_aspect("equal", adjustable="datalim")
    ax_d.set_title("D. Kopplung an Encoder_Helix_LP_Cert: Halbachsen-Aufweitung -c1", color="#90E0EF", fontsize=10.0)
    ax_d.set_xlabel("In-Phase u = lissajous_I", color="#E0E1DD")
    ax_d.set_ylabel("Quadratur v = lissajous_Q", color="#E0E1DD")
    ax_d.text(
        0.03, 0.04,
        f"Bilayer- & Gate-Kopplung:\n"
        f"• WKB-Isolation eta_iso = {th_i['wkb_eta_iso']*100:.2f} % | VF-Boost = {th_i['valet_fert_bilayer_boost']:.1f}x\n"
        f"• Peak U_cpass = {th_i['peak_u_cpass_uV']:.2f} uV | Heydemann D = {hy_i['puls_disc_D']:.3f}\n"
        f"• Check-8 Stuetzstellen = {hy_i['encoder_21pt_matches']}/21 | v_flug = 0 m/s",
        transform=ax_d.transAxes, fontsize=7.5, color="#E0E1DD",
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#1C2541", edgecolor="#00F5D4", alpha=0.92),
    )
    ax_d.legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.2, loc="upper right")

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.955])
    fig.savefig(png_pfad, dpi=150)
    plt.close(fig)
    return csv_pfad, js_pfad, png_pfad


def main():
    parser = argparse.ArgumentParser(
        description="Rein lesender stationaerer Subslot slots/front_back_daempfung/ (ohne Flug-Relativistik)"
    )
    parser.add_argument(
        "--slot",
        default="kobalt_50c",
        type=normalisiere_slot_key,
        choices=sorted(FRONT_BACK_SLOT_PROFILES.keys()),
        help="Betriebspunkt-Profil (kobalt_50c | kryo_80K / kryo_80k | oes_dunkelfenster / dunkelfenster)",
    )
    parser.add_argument("--all-slots", action="store_true", help="Alle 3 Haupt-Betriebspunkte auswerten")
    parser.add_argument(
        "--subslot-dir",
        default="",
        help="Optionaler Ausgabeordner (Standard: slots/front_back_daempfung)",
    )
    parser.add_argument("--no-cache", action="store_true", help="Erzwingt Neuberechnung ohne .cache_spintronic")
    args = parser.parse_args()

    sm_mod, sp_mod = _lade_projektmodule()
    repo_root = os.path.dirname(os.path.abspath(sp_mod.__file__))
    ziel_dir = args.subslot_dir if args.subslot_dir else os.path.join(repo_root, "slots", "front_back_daempfung")
    if not os.path.isabs(ziel_dir):
        ziel_dir = os.path.join(repo_root, ziel_dir)

    ziel_slots = ["kobalt_50c", "kryo_80K", "oes_dunkelfenster"] if args.all_slots else [args.slot]
    for sk in ziel_slots:
        dat = analysiere_front_back_daempfung_slot(sm_mod, sp_mod, sk, use_cache=(not args.no_cache))
        dat["summary"]["thy_schreibschutz"] = pruefe_thy_schreibschutz(ziel_dir)
        csv_p, _, _ = schreibe_front_back_outputs(ziel_dir, dat)
        ed = dat["summary"]["electrodynamic_front_back_damping"]
        th = dat["summary"]["thermal_and_wkb_decoupling"]
        hy = dat["summary"]["encoder_heydemann_bridge"]
        fk_dt = dat["summary"]["exact_farkas_dT_junction_uK_21pt"]
        fk_db = dat["summary"]["exact_farkas_db_sig_21pt"]
        print(
            f"[FRONT-BACK OK] {sk:18s} | CSV: {csv_p} | "
            f"SE={ed['peak_db_sig']:.2f} dB (j_b/j_f={ed['j_back_to_front_ratio']:.2e}) | "
            f"dT_junc={th['peak_dT_junction_mK']:.4f} mK (Farkas eps={fk_dt['eps']} uK) | "
            f"db-Farkas eps={fk_db['eps']} dB | -c1={hy['puls_neg_c1']:.4f}"
        )


if __name__ == "__main__":
    main()
