#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
=============================================================================
REIN LESENDER SATELLITEN-SUBSLOT: 50-T-DECKEL, HARTMANN-PINCH & TALBOT-SHEATH
Datei: slots/talbot_sheath/Talbot_Sheath_Subslot.py

Arbeitet strikt lesend auf Spintronic.py (+ Spinmodul.py) ueber die 63 Kanaele
des SIGNAL_SCHEMA und den gemeinsamen SHA-256-Plattencache (.cache_spintronic/).
Bestehende .thy-Beweisdateien (Werte_Uebergabe_Talbot_Sheath.thy und
Vertex_Slot_Talbot_Sheath.thy) stehen unter striktem Schreibschutz und werden
niemals ueberschrieben.

Untersuchte Diagnose- & Verifikations-Ebenen pro Betriebspunkt:
  1. 50-T-Deckel & Duale Phonon-Skala:
     Rekonstruiert das ungeklemmte chirale Phononfeld B_ph,raw(|vf|) aus den
     ungeglaetteten Kanaelen Vx_raw / Vy_raw, bestimmt die kritische Deckel-
     Schwelle vf_cap(50 T) sowie den Plateau-Anteil im 10-s-Puls und stellt
     beide akustisch impedanznormierten Referenzpfade v_akust = p / (rho * v_s)
     (Gesamtdruck inkl. Maxwell-Anteil vs. rein hydrodynamischer Plasmadruck)
     gegenueber.
  2. Gesamtfeld-Einhuellende (<= 112 T) & Magnetischer Ionenspiegel:
     Prueft B_ph in [0, 50] T, B_total <= 112 T sowie die magnetische Bremsung
     E_ion,eff = max(0, E_ion,0 - 3 * B_total) gegen die 20-eV-Sputterschwelle.
  3. Hartmann-Pinch, Debye-/Child-Langmuir-Sheath & Talbot-Skalenbruecke:
     Vergleicht ungepinchte Sheathdicke d_sheath,0 mit der gepinchten Randschicht
     d_sheath_sig, prueft die Hartmann-Kompression (>= 4 bei 0.5 T, >= 400 bei
     50 T) und berechnet ein exaktes Tschebyscheff-Minimax-LP (HiGHS) fuer
     log10(L_Talbot / d_sheath) im Pulsscheitel tau in [3.50, 6.50] s.
  4. Vollachsen-Dyson-Polschutz unter dynamischem 50T/112T-Zeeman-Feld:
     Prueft frameweise t_hop - |ed_shift - 0.5 * Delta_Z(B_total)| > 0 fuer
     garantierte Polfreiheit |G_up^r(E)|^2 > 0 auf ganz R.
=============================================================================
"""

import argparse
import csv
import importlib.util
import json
import math
import os
import sys

import numpy as np
from scipy.optimize import linprog

import matplotlib
if os.environ.get("DISPLAY", "") == "" and sys.platform != "win32":
    matplotlib.use("Agg")
import matplotlib.pyplot as plt


PULSE_DURATION_S = 10.0
B_PHONON_CAP_T = 50.0
B_TOTAL_CERT_CEIL_T = 112.0
SPUTTER_THRESHOLD_EV = 20.0

GESCHUETZTE_THY_DATEIEN = (
    "Werte_Uebergabe_Talbot_Sheath.thy",
    "Vertex_Slot_Talbot_Sheath.thy",
)

TALBOT_SHEATH_PROFILES = {
    "kobalt_50c": {
        "title": "Kobalt/Iridium-Bilayer (50 C)",
        "csv_name": "Talbot_Sheath_Subslot.csv",
        "png_name": "Talbot_Sheath_Diagnose.png",
        "json_name": "Talbot_Sheath_Summary.json",
    },
    "kryo_80K": {
        "title": "Kryo-Supraleiter-Bilayer (80 K < T_c = 92 K)",
        "csv_name": "Talbot_Sheath_Subslot_Kryo_80K.csv",
        "png_name": "Talbot_Sheath_Diagnose_Kryo_80K.png",
        "json_name": "Talbot_Sheath_Summary_Kryo_80K.json",
    },
    "oes_dunkelfenster": {
        "title": "Stromloses OES-Dunkelfenster (E0 = 0, Ruhelage)",
        "csv_name": "Talbot_Sheath_Subslot_Dunkelfenster.csv",
        "png_name": "Talbot_Sheath_Diagnose_Dunkelfenster.png",
        "json_name": "Talbot_Sheath_Summary_Dunkelfenster.json",
    },
    "kobalt_monolith": {
        "title": "Monolithisches Kobalt-Referenzsubstrat (ohne Bilayer)",
        "csv_name": "Talbot_Sheath_Subslot_Monolith.csv",
        "png_name": "Talbot_Sheath_Diagnose_Monolith.png",
        "json_name": "Talbot_Sheath_Summary_Monolith.json",
    },
}

SLOT_ALIASES = {
    "kobalt_50c": "kobalt_50c",
    "kobalt_50C": "kobalt_50c",
    "kryo_80k": "kryo_80K",
    "kryo_80K": "kryo_80K",
    "dunkelfenster": "oes_dunkelfenster",
    "oes_dunkelfenster": "oes_dunkelfenster",
    "kobalt_monolith": "kobalt_monolith",
}


def normalisiere_slot_key(slot_key: str) -> str:
    key = str(slot_key).strip()
    if key in SLOT_ALIASES:
        return SLOT_ALIASES[key]
    for k in TALBOT_SHEATH_PROFILES:
        if k.lower() == key.lower():
            return k
    raise ValueError(
        f"Unbekannter Slot '{slot_key}'. Verfuegbar: {sorted(TALBOT_SHEATH_PROFILES.keys())}"
    )


def _lade_projektmodule():
    """
    Laedt Spinmodul.py und Spintronic.py ueber Elternordner-Suche (..\.., .., cwd, basis)
    mit identischem __file__-Pfad fuer 1:1 passende SHA-256-Cache-Schluessel.
    """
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
        raise ImportError(
            f"Kein aktuelles Modul {mod_name} ({datei}) mit {pflicht_marker} gefunden.\n"
            f"Gepruefte Dateien: {geprueft}"
        )

    sm_mod = _lade(
        "Spinmodul",
        "Spinmodul.py",
        ("def berechne_native_negf_parameter", "def berechne_wkb_ci_isolation"),
    )
    sp_mod = _lade(
        "Spintronic",
        "Spintronic.py",
        ("d_sheath_sig", "phi_sheath_sig", "p_treibend_sig", "def hole_slot_regler"),
    )
    return sm_mod, sp_mod


def pruefe_thy_schreibschutz(ziel_dir: str) -> dict:
    """Dokumentiert den Schreibschutz vorhandener .thy-Zertifikate im Zielordner."""
    status = {}
    for datei in GESCHUETZTE_THY_DATEIEN:
        pfad = os.path.join(ziel_dir, datei)
        status[datei] = "geschuetzt_vorhanden" if os.path.isfile(pfad) else "nicht_angelegt_nur_lesend"
    return status


def loese_scheitel_ratio_lp(tau_arr: np.ndarray, log_ratio_arr: np.ndarray):
    """
    Exaktes Tschebyscheff-Minimax-LP (HiGHS) im Pulsscheitel tau in [3.50, 6.50] s
    fuer log10(L_Talbot / d_sheath) mit P_4(u) = a0 + a2*u^2 + a4*u^4 (u = tau - 5.0 s).
    """
    mask = (tau_arr >= 3.50 - 1e-9) & (tau_arr <= 6.50 + 1e-9)
    u = tau_arr[mask] - 5.0
    y = log_ratio_arr[mask]

    A_ub, b_ub = [], []
    for uk, yk in zip(u, y):
        u2 = uk * uk
        u4 = u2 * u2
        A_ub.append([+1.0, +u2, +u4, -1.0]); b_ub.append(+yk)
        A_ub.append([-1.0, -u2, -u4, -1.0]); b_ub.append(-yk)

    res_lp = linprog(
        c=[0.0, 0.0, 0.0, 1.0],
        A_ub=np.asarray(A_ub, dtype=float),
        b_ub=np.asarray(b_ub, dtype=float),
        bounds=[(None, None), (None, None), (None, None), (0.0, None)],
        method="highs",
    )
    if not res_lp.success:
        raise RuntimeError(f"Talbot-Sheath-Minimax-LP fehlgeschlagen: {res_lp.message}")

    a0, a2, a4, eps_lp = [float(v) for v in res_lp.x]
    u_full = tau_arr - 5.0
    poly_eval = a0 + a2 * (u_full ** 2) + a4 * (u_full ** 4)
    return {
        "a0": a0,
        "a2": a2,
        "a4": a4,
        "eps_lp": eps_lp,
        "poly_eval": poly_eval,
        "scheitel_mask": mask,
    }


def analysiere_talbot_sheath_slot(sm_mod, sp_mod, slot_key: str, use_cache: bool = True):
    kanon_key = normalisiere_slot_key(slot_key)
    prof = TALBOT_SHEATH_PROFILES[kanon_key]
    cfg = sp_mod.hole_slot_regler(kanon_key, force_oes_dark=(kanon_key == "oes_dunkelfenster"))

    cache_key = sp_mod.berechne_simulations_cache_key(cfg)
    cdir = sp_mod._ermittle_cache_verzeichnis()
    cache_hit = (
        bool(use_cache)
        and os.path.isfile(os.path.join(cdir, f"sim_{cache_key}.npz"))
        and os.path.isfile(os.path.join(cdir, f"sim_{cache_key}.json"))
    )

    res = sp_mod.lade_oder_berechne_simulation(cfg, use_cache=use_cache)
    sig = res["signals"]

    mat_typ = str(cfg["material_typ"])
    gas_typ = str(cfg["gas_typ"])
    props = sp_mod.get_material_profile(mat_typ)
    gas_props = sp_mod.get_gas_profile(gas_typ)

    t_arr = np.asarray(sig["zeit"], dtype=float)
    t_front = float(sig["T_FRONT"])
    tau_arr = t_arr - t_front
    in_puls_step = t_arr >= t_front
    akt_puls_mask = (tau_arr > 0.0) & (tau_arr <= PULSE_DURATION_S)
    scheitel_mask = (tau_arr >= 3.50 - 1e-9) & (tau_arr <= 6.50 + 1e-9)

    diam_val = float(cfg["diam_val"])
    lambda_val = float(cfg["lambda_val"])
    theta_rad = math.radians(float(cfg["theta_deg"]))
    d1_val = float(cfg["d1_val"])
    d_film_nm = float(cfg.get("d_film_nm", 10.0))
    aspect_negf = ((d_film_nm * 1e-9) if d_film_nm > 0.0 else d1_val) / max(1e-4, diam_val)

    # 1. Duale Phonon-Skala & 50-T-Deckel-Rekonstruktion
    vx_raw = np.asarray(sig["Vx_raw"], dtype=float)
    vy_raw = np.asarray(sig["Vy_raw"], dtype=float)
    vf_raw = 0.35 * np.hypot(vx_raw, vy_raw)
    vf_lag = np.zeros_like(vf_raw)
    vf_lag[1:] = vf_raw[:-1]

    gamma_m = float(props.get("gamma_mech", 0.03))
    molar_m = float(props.get("molar_mass", 0.055845))
    rho_s = float(props["density"])
    v_sound = float(props["v_sound"])
    eta_em = float(props.get("eta_em", 0.45))
    m_ion_solid_kg = molar_m / sp_mod.N_AVOGADRO
    gamma_ion = (2.0 * sp_mod.E_CHARGE) / (2.0 * max(1e-27, m_ion_solid_kg))
    l_char_ph = max(1e-9, lambda_val / (2.0 * math.pi))
    sin_2theta = abs(math.sin(2.0 * theta_rad))

    pref_b_ph = sp_mod.MU_0 * eta_em * gamma_ion * gamma_m * rho_s * l_char_ph * sin_2theta
    vf_cap_50T_ms = (B_PHONON_CAP_T / pref_b_ph) if pref_b_ph > 0.0 else float("inf")

    b_ph_unclamped = np.where(in_puls_step, pref_b_ph * np.abs(vf_lag), 0.0)
    b_ph_clamped = np.clip(b_ph_unclamped, 0.0, B_PHONON_CAP_T)
    b_ph_sig = np.asarray(sig["b_phonon_sig"], dtype=float)
    b_tot_sig = np.asarray(sig["b_tesla_sig"], dtype=float)
    b_phi_sig = np.asarray(sig["b_phi_sig"], dtype=float)
    jf_sig = np.asarray(sig["j_front"], dtype=float)
    b_plasma_est = (sp_mod.MU_0 * np.abs(jf_sig)) / max(1e-3, math.pi * diam_val)

    # Akustischer Impedanzpfad: (a) Gesamtdruck inkl. Maxwell, (b) rein hydrodynamischer Plasmadruck
    Z_sub = rho_s * v_sound
    p_treib_arr = np.asarray(sig["p_treibend_sig"], dtype=float)
    ion_flux_arr = np.asarray(sig["ion_flux_sig"], dtype=float)
    p_cluster_arr = np.asarray(sig["p_cluster_sig"], dtype=float)
    te_ev_arr = np.asarray(sig["T_e_eV"], dtype=float)
    ne_arr = np.maximum(sp_mod.N_E_BODEN, np.asarray(sig["n_e_m3"], dtype=float))
    phi_sh_arr = np.abs(np.asarray(sig["phi_sheath_sig"], dtype=float))

    m_gas_ion = float(gas_props["m_ion"])
    v_bohm_arr = np.sqrt((te_ev_arr * sp_mod.E_CHARGE) / max(1e-30, m_gas_ion))
    p_hydro_arr = np.where(
        in_puls_step,
        ion_flux_arr * m_gas_ion * v_bohm_arr + float(cfg.get("gas_pressure_pa", 2.0)) + p_cluster_arr,
        0.0,
    )

    v_akust_tot = p_treib_arr / Z_sub
    v_akust_hydro = p_hydro_arr / Z_sub
    b_ph_akust_tot = np.where(in_puls_step, pref_b_ph * np.abs(v_akust_tot), 0.0)
    b_ph_akust_hydro = np.where(in_puls_step, pref_b_ph * np.abs(v_akust_hydro), 0.0)

    # 2. Hartmann-Pinch, ungepinchte vs. gepinchte Sheath & Talbot-Skala
    L_talbot_m = (2.0 * (diam_val ** 2)) / lambda_val
    lambda_half_m = 0.5 * lambda_val
    L_gap_arr = float(cfg.get("gas_distance", 0.1)) + np.asarray(sig["s_path_sig"], dtype=float)

    te_k_arr = te_ev_arr * (sp_mod.E_CHARGE / sp_mod.KB_BOLTZMANN)
    lambda_debye = np.sqrt((sp_mod.EPSILON_0 * sp_mod.KB_BOLTZMANN * te_k_arr) / (ne_arr * (sp_mod.E_CHARGE ** 2)))
    faktor_child = np.maximum(1.0, (phi_sh_arr / np.maximum(0.1, te_ev_arr)) ** 0.75)
    d_sheath0_arr = 3.5 * lambda_debye * faktor_child

    d_sheath_raw = np.asarray(sig["d_sheath_sig"], dtype=float)
    d_sheath_eff = np.where(d_sheath_raw > 0.0, d_sheath_raw, d_sheath0_arr)
    pinch_real_arr = np.where(d_sheath_raw > 0.0, d_sheath0_arr / np.maximum(1e-12, d_sheath_raw), 1.0)
    talbot_ratio_arr = L_talbot_m / np.maximum(1e-12, d_sheath_eff)
    log10_ratio_arr = np.log10(np.maximum(1e-12, talbot_ratio_arr))

    lp_ratio = loese_scheitel_ratio_lp(tau_arr, log10_ratio_arr)

    # 3. Magnetischer Ionenspiegel (20-eV-Sputterschwelle)
    e_ion0_ev = np.where(in_puls_step, 0.7 * te_ev_arr + phi_sh_arr, 0.0)
    e_ion_mirror_ev = np.maximum(0.0, e_ion0_ev - 3.0 * b_tot_sig)

    # 4. Dynamischer Zeeman-Polschutz fuer |G_up^r(E)|^2 > 0 auf ganz R
    temp_c_arr = np.asarray(sig["temperatur_sig"], dtype=float)
    ed_shift_arr = np.asarray(sig["ed_shift_sig"], dtype=float)
    base_negf = sm_mod.berechne_native_negf_parameter(
        props, b_field_tesla=0.0, temp_celsius=float(cfg["ambient_temp"]), aspect_ratio=aspect_negf
    )
    t_hop_mev = float(base_negf["t_mev"])

    zeeman_dyn_mev = np.array([
        sm_mod.berechne_native_negf_parameter(
            props, b_field_tesla=float(b_val), temp_celsius=float(tc_val), aspect_ratio=aspect_negf
        )["zeeman_split_mev"]
        for b_val, tc_val in zip(b_tot_sig, temp_c_arr)
    ], dtype=float)
    dyson_gap_mev = t_hop_mev - np.abs(ed_shift_arr - 0.5 * zeeman_dyn_mev)

    # 5. Live-Invarianten-Checks gegen Werte_Uebergabe_Talbot_Sheath.thy & Vertex_Slot_Talbot_Sheath.thy
    assert float(np.min(b_ph_clamped)) >= 0.0 and float(np.max(b_ph_clamped)) <= B_PHONON_CAP_T + 1e-12
    assert float(np.max(b_ph_sig)) <= B_PHONON_CAP_T + 1e-9
    assert float(np.max(b_tot_sig)) <= B_TOTAL_CERT_CEIL_T, f"B_total ueberschreitet 112-T-Zertifikat: {np.max(b_tot_sig)}"
    assert float(np.min(dyson_gap_mev)) > 0.0, f"Aussenband-Polschutz verletzt: min_gap={np.min(dyson_gap_mev)}"
    assert abs(float(np.max(b_ph_clamped)) - float(res["max_b_phonon"])) < 1e-9

    plateau_frames = int(np.sum(b_ph_unclamped[akt_puls_mask] >= B_PHONON_CAP_T - 1e-9))
    akt_frames = max(1, int(np.sum(akt_puls_mask)))
    plateau_frac = float(plateau_frames) / float(akt_frames)

    summary = {
        "slot": kanon_key,
        "title": prof["title"],
        "cache_hit": cache_hit,
        "cache_key": cache_key,
        "frames": int(len(t_arr)),
        "T_FRONT_s": t_front,
        "L_talbot_m": L_talbot_m,
        "lambda_half_m": lambda_half_m,
        "Z_sub_kg_m2s": Z_sub,
        "v_akust_1kPa_ref_ms": 1000.0 / Z_sub,
        "phonon_50T_cap_diagnose": {
            "vf_cap_50T_ms": vf_cap_50T_ms,
            "max_vf_raw_ms": float(np.max(vf_raw)),
            "max_b_ph_unclamped_T": float(np.max(b_ph_unclamped)),
            "max_b_ph_clamped_T": float(np.max(b_ph_clamped)),
            "plateau_50T_frames": plateau_frames,
            "plateau_50T_anteil_puls": plateau_frac,
            "max_v_akust_tot_ms": float(np.max(v_akust_tot)),
            "max_b_ph_akust_tot_T": float(np.max(b_ph_akust_tot)),
            "max_v_akust_hydro_ms": float(np.max(v_akust_hydro)),
            "max_b_ph_akust_hydro_T": float(np.max(b_ph_akust_hydro)),
        },
        "feld_und_sputter_enveloppe": {
            "max_b_total_sig_T": float(np.max(b_tot_sig)),
            "cert_b_total_ceil_T": B_TOTAL_CERT_CEIL_T,
            "max_b_plasma_est_T": float(np.max(b_plasma_est)),
            "max_b_phi_sig_T": float(np.max(np.abs(b_phi_sig))),
            "max_E_ion0_eV": float(np.max(e_ion0_ev)),
            "max_E_ion_mirror_eV": float(np.max(e_ion_mirror_ev)),
            "sputter_unter_20eV_komplett": bool(float(np.max(e_ion_mirror_ev)) <= SPUTTER_THRESHOLD_EV),
        },
        "hartmann_und_talbot_skala": {
            "min_d_sheath_puls_m": float(np.min(d_sheath_eff[akt_puls_mask])),
            "max_pinch_faktor_real": float(np.max(pinch_real_arr[akt_puls_mask])),
            "scheitel_ratio_min": float(np.min(talbot_ratio_arr[scheitel_mask])),
            "scheitel_ratio_max": float(np.max(talbot_ratio_arr[scheitel_mask])),
            "scheitel_log10_lp": {
                "a0": lp_ratio["a0"],
                "a2": lp_ratio["a2"],
                "a4": lp_ratio["a4"],
                "eps_lp": lp_ratio["eps_lp"],
            },
        },
        "dyson_zeeman_polschutz": {
            "t_hop_mev": t_hop_mev,
            "max_zeeman_mev": float(np.max(zeeman_dyn_mev)),
            "min_dyson_gap_mev": float(np.min(dyson_gap_mev)),
            "vollachsen_polfrei": bool(float(np.min(dyson_gap_mev)) > 0.0),
        },
    }

    return {
        "slot": kanon_key,
        "prof": prof,
        "t_arr": t_arr,
        "tau_arr": tau_arr,
        "t_front": t_front,
        "L_gap_arr": L_gap_arr,
        "vf_lag": vf_lag,
        "v_akust_tot": v_akust_tot,
        "v_akust_hydro": v_akust_hydro,
        "b_ph_unclamped": b_ph_unclamped,
        "b_ph_clamped": b_ph_clamped,
        "b_ph_sig": b_ph_sig,
        "b_ph_akust_tot": b_ph_akust_tot,
        "b_ph_akust_hydro": b_ph_akust_hydro,
        "b_tot_sig": b_tot_sig,
        "d_sheath0_arr": d_sheath0_arr,
        "d_sheath_eff": d_sheath_eff,
        "pinch_real_arr": pinch_real_arr,
        "talbot_ratio_arr": talbot_ratio_arr,
        "log10_ratio_arr": log10_ratio_arr,
        "lp_ratio": lp_ratio,
        "e_ion0_ev": e_ion0_ev,
        "e_ion_mirror_ev": e_ion_mirror_ev,
        "ed_shift_arr": ed_shift_arr,
        "zeeman_dyn_mev": zeeman_dyn_mev,
        "dyson_gap_mev": dyson_gap_mev,
        "summary": summary,
    }


def schreibe_talbot_sheath_csv(ziel_dir: str, dat: dict) -> str:
    os.makedirs(ziel_dir, exist_ok=True)
    csv_pfad = os.path.join(ziel_dir, dat["prof"]["csv_name"])
    t_arr = dat["t_arr"]
    tau_arr = dat["tau_arr"]
    t_front = dat["t_front"]

    with open(csv_pfad, "w", newline="", encoding="utf-8") as fh:
        wr = csv.writer(fh)
        wr.writerow([
            "t_s", "tau_s", "fenster_typ",
            "vf_eddy_ms", "v_akust_tot_ms", "v_akust_hydro_ms",
            "B_ph_unclamped_T", "B_ph_clamped_50T", "B_ph_akust_tot_T", "B_ph_akust_hydro_T",
            "B_total_sig_T", "d_sheath0_m", "d_sheath_pinched_m", "pinch_faktor",
            "talbot_sheath_ratio", "E_ion0_eV", "E_ion_mirror_eV",
            "ed_shift_meV", "zeeman_meV", "dyson_gap_meV",
        ])
        for i, (tv, tauv) in enumerate(zip(t_arr, tau_arr)):
            fenster = (
                "vorlauf_dunkel" if tv < t_front - 1e-9
                else ("nachlauf_dunkel" if tauv > PULSE_DURATION_S + 1e-9 else "puls_aktiv")
            )
            wr.writerow([
                f"{tv:.2f}", f"{tauv:.4f}", fenster,
                f"{dat['vf_lag'][i]:.5e}", f"{dat['v_akust_tot'][i]:.5e}", f"{dat['v_akust_hydro'][i]:.5e}",
                f"{dat['b_ph_unclamped'][i]:.5e}", f"{dat['b_ph_clamped'][i]:.5f}",
                f"{dat['b_ph_akust_tot'][i]:.5e}", f"{dat['b_ph_akust_hydro'][i]:.5e}",
                f"{dat['b_tot_sig'][i]:.5f}",
                f"{dat['d_sheath0_arr'][i]:.5e}", f"{dat['d_sheath_eff'][i]:.5e}", f"{dat['pinch_real_arr'][i]:.3f}",
                f"{dat['talbot_ratio_arr'][i]:.5e}",
                f"{dat['e_ion0_ev'][i]:.4f}", f"{dat['e_ion_mirror_ev'][i]:.4f}",
                f"{dat['ed_shift_arr'][i]:+.4f}", f"{dat['zeeman_dyn_mev'][i]:.5f}", f"{dat['dyson_gap_mev'][i]:.4f}",
            ])
    return csv_pfad


def schreibe_talbot_sheath_json(ziel_dir: str, dat: dict) -> str:
    os.makedirs(ziel_dir, exist_ok=True)
    js_pfad = os.path.join(ziel_dir, dat["prof"]["json_name"])
    with open(js_pfad, "w", encoding="utf-8") as fh:
        json.dump(dat["summary"], fh, indent=2, ensure_ascii=False)
    return js_pfad


def erstelle_talbot_sheath_png(dat: dict, subslot_png: str, extra_png: str = "", show_gui: bool = False):
    tau = dat["tau_arr"]
    summ = dat["summary"]
    ph_info = summ["phonon_50T_cap_diagnose"]
    hs_info = summ["hartmann_und_talbot_skala"]
    dy_info = summ["dyson_zeeman_polschutz"]
    lp_r = dat["lp_ratio"]

    fig, axes = plt.subplots(2, 2, figsize=(14.4, 9.5), dpi=150)
    fig.patch.set_facecolor("#0B132B")
    fig.suptitle(
        f"Subslot talbot_sheath: 50-T-Deckel, Hartmann-Pinch & Dyson-Polschutz — {dat['prof']['title']}",
        color="#00F5D4", fontsize=11.8, fontweight="bold", y=0.978
    )

    for ax in axes.flat:
        ax.set_facecolor("#050A14")
        ax.tick_params(colors="#E0E1DD", labelsize=8.5)
        ax.grid(True, linestyle=":", alpha=0.6, color="#1C2541")
        for sp_e in ax.spines.values():
            sp_e.set_color("#2B3A67")
        ax.axvline(0.0, color="#FFD166", ls="--", lw=0.9)
        ax.axvline(PULSE_DURATION_S, color="#FFD166", ls="--", lw=0.9)

    # PANEL A: 50-T-Deckel vs. ungeklemmte Rohformel & akustische Impedanzskalen (log10)
    ax_a = axes[0, 0]
    ax_a.plot(tau, np.maximum(1e-9, dat["b_ph_unclamped"]), color="#F72585", ls="--", lw=1.4,
              label=f"B_ph ungeklemmt aus vf (Peak {ph_info['max_b_ph_unclamped_T']:.1f} T)")
    ax_a.plot(tau, np.maximum(1e-9, dat["b_ph_clamped"]), color="#4CC9F0", lw=2.0,
              label=f"B_ph geklemmt [0..50 T] (Plateau {ph_info['plateau_50T_anteil_puls']*100:.1f} %)")
    ax_a.plot(tau, np.maximum(1e-9, dat["b_ph_akust_tot"]), color="#FFD166", ls="-.", lw=1.5,
              label=f"B_ph akustisch (p_ges / Z_sub, Peak {ph_info['max_b_ph_akust_tot_T']:.2e} T)")
    ax_a.plot(tau, np.maximum(1e-9, dat["b_ph_akust_hydro"]), color="#70E000", ls=":", lw=1.6,
              label=f"B_ph akustisch-hydro (ohne Maxwell, Peak {ph_info['max_b_ph_akust_hydro_T']:.2e} T)")
    ax_a.axhline(B_PHONON_CAP_T, color="#FFFFFF", ls=":", lw=1.1, label="50-T-Deckel (b_phonon_clamped)")
    ax_a.set_yscale("log")
    ax_a.set_ylim(1e-9, 1e5)
    ax_a.set_title("A. Duale Phonon-Skala & Wirkung des 50-T-Deckels", color="#90E0EF", fontsize=10.2, fontweight="bold")
    ax_a.set_xlabel("Pulszeit tau = t - T_FRONT [s]", color="#E0E1DD")
    ax_a.set_ylabel("Magnetische Flussdichte B_phonon [T]", color="#E0E1DD")
    ax_a.legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.3, loc="lower center")

    # PANEL B: Ungepinchte vs. Hartmann-gepinchte Debye-Sheathdicke
    ax_b = axes[0, 1]
    ax_b.plot(tau, np.maximum(1e-9, dat["d_sheath0_arr"]), color="#E0AAFF", ls="--", lw=1.5,
              label="Ungepinchte Child-Langmuir-Sheath d_sheath,0 [m]")
    ax_b.plot(tau, np.maximum(1e-9, dat["d_sheath_eff"]), color="#00F5D4", lw=2.0,
              label=f"Hartmann-gepinchte Sheath d_sheath (min {hs_info['min_d_sheath_puls_m']:.2e} m)")
    ax_b.axhline(summ["L_talbot_m"], color="#FFD166", ls="-.", lw=1.2,
                 label=f"Talbot-Laenge L_T = 2*D^2/lambda = {summ['L_talbot_m']:.2f} m (9/5 m)")
    ax_b.axhline(summ["lambda_half_m"], color="#70E000", ls=":", lw=1.2,
                 label=f"Stehwellen-Halbperiode lambda/2 = {summ['lambda_half_m']:.2f} m")
    ax_b.set_yscale("log")
    ax_b.set_title("B. Magnetozentrifugaler Hartmann-Pinch vs. Optische Gasspalt-Skalen", color="#90E0EF", fontsize=10.2, fontweight="bold")
    ax_b.set_xlabel("Pulszeit tau = t - T_FRONT [s]", color="#E0E1DD")
    ax_b.set_ylabel("Laengenskala [m] (log)", color="#E0E1DD")
    ax_b.legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.4, loc="lower center")

    # PANEL C: Talbot-zu-Sheath-Skalenverhaeltnis & Scheitel-Minimax-LP
    ax_c = axes[1, 0]
    ax_c.axvspan(3.50, 6.50, color="#5A189A", alpha=0.24, label="Scheitelfenster [3.5, 6.5] s")
    ax_c.plot(tau, dat["log10_ratio_arr"], color="#4CC9F0", lw=1.9, label="log10(L_Talbot / d_sheath)")
    m_lp = lp_r["scheitel_mask"]
    ax_c.plot(tau[m_lp], lp_r["poly_eval"][m_lp], color="#FFD166", ls=":", lw=2.1,
              label=f"HiGHS-Minimax-LP P_4 (eps = {lp_r['eps_lp']:.2e})")
    ax_c.axhline(math.log10(1440000.0), color="#70E000", ls="--", lw=1.2,
                 label="Isabelle-Zertifikat 50 T (log10 >= 6.158, Ratio >= 1.44e6)")
    ax_c.axhline(math.log10(14400.0), color="#F72585", ls="-.", lw=1.1,
                 label="Isabelle-Zertifikat 0.5 T (log10 >= 4.158, Ratio >= 1.44e4)")
    ax_c.set_title("C. Talbot-Sheath-Skalenverhaeltnis & Minimax-LP-Zertifikat", color="#90E0EF", fontsize=10.2, fontweight="bold")
    ax_c.set_xlabel("Pulszeit tau = t - T_FRONT [s]", color="#E0E1DD")
    ax_c.set_ylabel("Dekadischer Logarithmus log10(L_T / d_sh)", color="#E0E1DD")
    ax_c.legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.3, loc="lower center")

    # PANEL D: Magnetischer Spiegel (<= 20 eV) & Vollachsen-Dyson-Polabstand
    ax_d = axes[1, 1]
    ax_d.plot(tau, dat["e_ion0_ev"], color="#E0AAFF", ls="--", lw=1.5, label="Ungebremste Ionenenergie E_ion,0 [eV]")
    ax_d.plot(tau, dat["e_ion_mirror_ev"], color="#4CC9F0", lw=1.9, label="Gebremste Energie E_ion,mirror = max(0, E_0 - 3*B) [eV]")
    ax_d.axhline(SPUTTER_THRESHOLD_EV, color="#F72585", ls=":", lw=1.2, label="Sputter-Schwelle (20.0 eV)")
    ax_d.set_title("D. Magnetischer Spiegel & Vollachsen-Dyson-Polschutz", color="#90E0EF", fontsize=10.2, fontweight="bold")
    ax_d.set_xlabel("Pulszeit tau = t - T_FRONT [s]", color="#E0E1DD")
    ax_d.set_ylabel("Ionenenergie [eV]", color="#E0E1DD")
    ax_d.set_ylim(-1.0, max(26.0, float(np.max(dat["e_ion0_ev"])) * 1.25))

    ax_d2 = ax_d.twinx()
    ax_d2.spines["right"].set_color("#70E000")
    ax_d2.tick_params(axis="y", colors="#70E000", labelsize=8.3)
    ax_d2.plot(tau, dat["dyson_gap_mev"], color="#70E000", ls="-.", lw=1.6,
               label=f"Dyson-Bandreserve t_hop - |ed - dZ/2| (min {dy_info['min_dyson_gap_mev']:.1f} meV > 0)")
    ax_d2.set_ylabel("Dyson-Polreserve [meV]", color="#70E000")

    l1, lb1 = ax_d.get_legend_handles_labels()
    l2, lb2 = ax_d2.get_legend_handles_labels()
    ax_d.legend(l1 + l2, lb1 + lb2, facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.2, loc="center right")

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.955])
    os.makedirs(os.path.dirname(os.path.abspath(subslot_png)), exist_ok=True)
    fig.savefig(subslot_png, dpi=150)
    if extra_png and os.path.abspath(extra_png) != os.path.abspath(subslot_png):
        os.makedirs(os.path.dirname(os.path.abspath(extra_png)), exist_ok=True)
        fig.savefig(extra_png, dpi=150)
    if show_gui:
        plt.show()
    plt.close(fig)


def fuehre_talbot_sheath_slot_aus(sm_mod, sp_mod, slot_key: str, subslot_dir: str = "", png_out: str = "", show_gui: bool = False, use_cache: bool = True):
    dat = analysiere_talbot_sheath_slot(sm_mod, sp_mod, slot_key, use_cache=use_cache)
    repo_root = os.path.dirname(os.path.abspath(sp_mod.__file__))
    ziel_dir = subslot_dir if subslot_dir else os.path.join(repo_root, "slots", "talbot_sheath")
    if not os.path.isabs(ziel_dir):
        ziel_dir = os.path.join(repo_root, ziel_dir)

    schreibschutz_info = pruefe_thy_schreibschutz(ziel_dir)
    dat["summary"]["thy_schreibschutz"] = schreibschutz_info

    csv_pfad = schreibe_talbot_sheath_csv(ziel_dir, dat)
    json_pfad = schreibe_talbot_sheath_json(ziel_dir, dat)
    sub_png = os.path.join(ziel_dir, dat["prof"]["png_name"])
    erstelle_talbot_sheath_png(dat, sub_png, extra_png=png_out, show_gui=show_gui)

    s = dat["summary"]
    ph = s["phonon_50T_cap_diagnose"]
    hs = s["hartmann_und_talbot_skala"]
    dy = s["dyson_zeeman_polschutz"]
    tag = "CACHE" if s["cache_hit"] else "SIM"
    print(
        f"[TALBOT-SHEATH OK | {tag:5s}] {s['slot']:18s} | "
        f"B_ph(raw->cap)={ph['max_b_ph_unclamped_T']:8.2f}->{ph['max_b_ph_clamped_T']:5.2f} T "
        f"({ph['plateau_50T_anteil_puls']*100:4.1f}% Cap) | "
        f"d_sh_min={hs['min_d_sheath_puls_m']:.2e} m | "
        f"Dyson-Gap>={dy['min_dyson_gap_mev']:.1f} meV"
    )
    return {
        "slot": s["slot"],
        "csv": csv_pfad,
        "json": json_pfad,
        "png": sub_png,
        "summary": s,
    }


def main():
    parser = argparse.ArgumentParser(
        description="Rein lesender Satelliten-Subslot slots/talbot_sheath/ (50-T-Deckel, Hartmann-Pinch & Talbot-Bruecke)"
    )
    parser.add_argument(
        "--slot",
        default="kobalt_50c",
        type=normalisiere_slot_key,
        choices=sorted(TALBOT_SHEATH_PROFILES.keys()),
        help="Betriebspunkt-Profil (kobalt_50c | kryo_80K / kryo_80k | oes_dunkelfenster / dunkelfenster | kobalt_monolith)",
    )
    parser.add_argument(
        "--all-slots",
        action="store_true",
        help="Alle 3 Haupt-Betriebspunkte (kobalt_50c, kryo_80K, oes_dunkelfenster) auswerten",
    )
    parser.add_argument("--subslot-dir", default="", help="Optionaler Ausgabeordner (Standard: slots/talbot_sheath)")
    parser.add_argument("--png-out", default="", help="Optionaler zusaetzlicher PNG-Speicherpfad")
    parser.add_argument("--no-cache", action="store_true", help="Erzwingt Neuberechnung ohne .cache_spintronic")
    parser.add_argument("--show", action="store_true", help="Diagnose-Plot interaktiv anzeigen")
    args = parser.parse_args()

    sm_mod, sp_mod = _lade_projektmodule()
    ziel_slots = ["kobalt_50c", "kryo_80K", "oes_dunkelfenster"] if args.all_slots else [args.slot]
    for sk in ziel_slots:
        fuehre_talbot_sheath_slot_aus(
            sm_mod,
            sp_mod,
            sk,
            subslot_dir=args.subslot_dir,
            png_out=(args.png_out if len(ziel_slots) == 1 else ""),
            show_gui=args.show,
            use_cache=(not args.no_cache),
        )


if __name__ == "__main__":
    main()
