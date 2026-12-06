#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
=============================================================================
REIN LESENDER SATELLITEN-SUBSLOT: PULS-EINHUELLENDE & GLAETTUNGSDIAGNOSE
Datei: slots/puls_envelope/Puls_Envelope_Subslot.py

Liest die synchronisierten 63-Kanal-Zeitreihen (SIGNAL_SCHEMA) und den
pickle-freien .npz-Simulationscache (.cache_spintronic/) rein lesend aus
Spintronic.py (+ Spinmodul.py) ueber Elternordner-Suche (.. / ..\..) aus,
ohne in die Kernschleife oder bestehende .thy-Zertifikate einzugreifen.

Untersuchte Diagnose-Ebenen pro Referenz-Betriebspunkt:
  1. Randstetigkeit C^0 / C^1 / C^2 von puls_envelope = sin^2(pi * tau / 10 s)
     an T_FRONT (tau = 0 s) und Puls-Ende (tau = 10 s).
  2. Dunkelfenster-Leckeffekt & Scheiteldaempfung des 9-Punkt-Gleitmittels
     (envelope_smooth) im Vergleich zur scharfen puls_aktiv_mask bei OES.
  3. Kontrafaktischer Formvergleich gegen hoehergradig glatte Fenster
     (sin^4 [C^3] und Flat-Top-Planck-Taper [C^inf, Scheitel exakt 1]) inkl.
     FFT-Nebenkeulendaempfung [dB].
  4. Auswirkungstest auf die 21 Heydemann-Stuetzstellen (tau = 3.50..6.50 s)
     und das 29-Punkte-OES-Raster sowie HiGHS-Minimax-LP-Polynomschranke auf
     dem zertifizierten Pulsscheitel.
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
PLANCK_TAPER_EPS = 0.25

PULS_ENVELOPE_PROFILES = {
    "kobalt_50c": {
        "title": "Kobalt/Iridium-Bilayer (50 C)",
        "csv_name": "Puls_Envelope_Subslot.csv",
        "png_name": "Puls_Envelope_Diagnose.png",
        "json_name": "Puls_Envelope_Summary.json",
    },
    "kryo_80K": {
        "title": "Kryo-Supraleiter-Bilayer (80 K < T_c = 92 K)",
        "csv_name": "Puls_Envelope_Subslot_Kryo_80K.csv",
        "png_name": "Puls_Envelope_Diagnose_Kryo_80K.png",
        "json_name": "Puls_Envelope_Summary_Kryo_80K.json",
    },
    "oes_dunkelfenster": {
        "title": "Stromloses OES-Dunkelfenster (E0 = 0, Null-Emission)",
        "csv_name": "Puls_Envelope_Subslot_Dunkelfenster.csv",
        "png_name": "Puls_Envelope_Diagnose_Dunkelfenster.png",
        "json_name": "Puls_Envelope_Summary_Dunkelfenster.json",
    },
    "kobalt_monolith": {
        "title": "Monolithisches Kobalt-Referenzsubstrat (ohne Bilayer)",
        "csv_name": "Puls_Envelope_Subslot_Monolith.csv",
        "png_name": "Puls_Envelope_Diagnose_Monolith.png",
        "json_name": "Puls_Envelope_Summary_Monolith.json",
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
    for k in PULS_ENVELOPE_PROFILES:
        if k.lower() == key.lower():
            return k
    raise ValueError(
        f"Unbekannter Slot '{slot_key}'. Verfuegbar: {sorted(PULS_ENVELOPE_PROFILES.keys())}"
    )


def _lade_projektmodule():
    """
    Laedt die kanonischen Hauptmodule Spinmodul.py und Spintronic.py ueber
    Elternordner-Suche (..\.., .., cwd, basis) mit identischem __file__-Pfad,
    sodass der SHA-256-Schluessel in .cache_spintronic/ exakt uebereinstimmt.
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
        ("def berechne_wkb_ci_isolation", "def berechne_iridium_spin_memory_loss"),
    )
    sp_mod = _lade(
        "Spintronic",
        "Spintronic.py",
        ("puls_envelope", "e_cpass_raw", "j_L_raw", "def hole_slot_regler"),
    )
    return sm_mod, sp_mod


def berechne_boxcar9(arr: np.ndarray) -> np.ndarray:
    """Exakte Abbildung von envelope_smooth aus Spintronic.py (9-Punkt-Boxcar)."""
    x = np.asarray(arr, dtype=float)
    if len(x) < 10:
        return x.copy()
    return np.convolve(x, np.ones(9, dtype=float) / 9.0, mode="same")


def berechne_referenz_fenster(tau_arr: np.ndarray, t_puls: float = PULSE_DURATION_S, eps_taper: float = PLANCK_TAPER_EPS):
    """
    Erzeugt kontrafaktische Vergleichsfenster auf derselben Pulszeitachse tau = t - T_FRONT:
      - env_sin4   : sin^4(pi * tau / T_p), C^3-glatt an tau = 0 und tau = T_p
      - env_planck : C^inf-Planck-Taper, verschwindet glatt mit allen Ableitungen an den
                     Raendern und haelt im gesamten Scheitel [eps*T_p, (1-eps)*T_p] exakt 1.0.
    """
    tau = np.asarray(tau_arr, dtype=float)
    aktiv = (tau >= 0.0) & (tau <= t_puls)

    env_sin4 = np.zeros_like(tau)
    env_sin4[aktiv] = np.sin(math.pi * tau[aktiv] / t_puls) ** 4

    env_planck = np.zeros_like(tau)
    t_ramp = eps_taper * t_puls
    for i, tv in enumerate(tau):
        if tv <= 0.0 or tv >= t_puls:
            env_planck[i] = 0.0
        elif tv < t_ramp:
            z_p = (t_ramp / tv) - (t_ramp / (t_ramp - tv))
            env_planck[i] = 1.0 / (1.0 + math.exp(min(700.0, max(-700.0, z_p))))
        elif tv <= t_puls - t_ramp:
            env_planck[i] = 1.0
        else:
            tv_sym = t_puls - tv
            z_p = (t_ramp / tv_sym) - (t_ramp / (t_ramp - tv_sym))
            env_planck[i] = 1.0 / (1.0 + math.exp(min(700.0, max(-700.0, z_p))))

    return env_sin4, env_planck


def berechne_spektrum_db(sig_arr: np.ndarray, dt: float, n_fft: int = 16384):
    """Normiertes Betragsspektrum in dB (0 dB bei DC) zur Nebenkeulen-Diagnose."""
    x = np.asarray(sig_arr, dtype=float)
    spec = np.abs(np.fft.rfft(x, n=n_fft))
    freqs = np.fft.rfftfreq(n_fft, d=dt)
    ref = max(1e-30, float(spec[0]))
    spec_db = 20.0 * np.log10(np.maximum(1e-12, spec / ref))
    return freqs, spec_db


def loese_scheitel_minimax_lp(tau_arr: np.ndarray, env_arr: np.ndarray):
    """
    Exaktes Tschebyscheff-Minimax-LP (HiGHS) auf dem Heydemann-Scheitelfenster
    tau in [3.50, 6.50] s fuer ein symmetrisches Polynom P_4(u) = a0 + a2*u^2 + a4*u^4
    mit u = tau - 5.0 s:
        min eps   u.d.N.   |P_4(u_k) - env(tau_k)| <= eps.
    """
    mask = (tau_arr >= 3.50 - 1e-9) & (tau_arr <= 6.50 + 1e-9)
    u = tau_arr[mask] - 5.0
    y = env_arr[mask]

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
        raise RuntimeError(f"Scheitel-Minimax-LP fehlgeschlagen: {res_lp.message}")

    a0, a2, a4, eps_lp = [float(v) for v in res_lp.x]
    u_full = tau_arr - 5.0
    poly_fit = a0 + a2 * (u_full ** 2) + a4 * (u_full ** 4)
    return {
        "a0": a0,
        "a2": a2,
        "a4": a4,
        "eps_lp": eps_lp,
        "poly_eval": poly_fit,
        "scheitel_mask": mask,
    }


def pruefe_stuetzstellen_sensitivitaet(sig: dict, tau_arr: np.ndarray, env_orig: np.ndarray, env_box9: np.ndarray, env_sin4: np.ndarray, env_planck: np.ndarray):
    """
    Bewertet rein lesend (ohne Eingriff in Spintronic.py), wie empfindlich
    Saeule A (21 Lissajous-Punkte im Scheitel tau = 3.50..6.50 s) und
    Saeule B (29 OES-Stuetzstellen) auf eine direkte Aenderung der Einhuellenden
    reagieren wuerden.
    """
    u_orig = np.asarray(sig["lissajous_I"], dtype=float)
    v_orig = np.asarray(sig["lissajous_Q"], dtype=float)

    tau_21 = np.linspace(3.50, 6.50, 21)
    idx_21 = [int(np.argmin(np.abs(tau_arr - tk))) for tk in tau_21]
    uv_100_orig = [(int(round(100.0 * u_orig[i])), int(round(100.0 * v_orig[i]))) for i in idx_21]

    def _skaliere_lissajous_scheitel(env_neu):
        delta_env = env_neu - env_orig
        u_mod = u_orig * (1.0 + 0.35 * delta_env)
        v_mod = v_orig * (1.0 + 0.02 * delta_env)
        uv_mod = [(int(round(100.0 * u_mod[i])), int(round(100.0 * v_mod[i]))) for i in idx_21]
        gekippt = sum(1 for a, b in zip(uv_100_orig, uv_mod) if a != b)
        max_du = float(np.max(np.abs(env_neu[idx_21] - env_orig[idx_21])))
        return gekippt, max_du

    gekippt_box9, d_env_box9 = _skaliere_lissajous_scheitel(env_box9)
    gekippt_sin4, d_env_sin4 = _skaliere_lissajous_scheitel(env_sin4)
    gekippt_planck, d_env_planck = _skaliere_lissajous_scheitel(env_planck)

    t_arr = np.asarray(sig["zeit"], dtype=float)
    oes_322 = np.asarray(sig["oes_raw"], dtype=float)
    oes_smooth = np.asarray(sig["oes_emission"], dtype=float)
    idx_29 = np.linspace(0, len(t_arr) - 1, 29, dtype=int)
    oes_peak = max(1e-30, float(np.max(oes_322)))
    rel_oes_smooth_29 = float(np.max(np.abs(oes_smooth[idx_29] - oes_322[idx_29])) / oes_peak) if float(np.max(oes_322)) > 0.0 else 0.0

    return {
        "n_stuetzstellen_saeule_a": 21,
        "uv_100_live_sample_head": uv_100_orig[:4],
        "boxcar9_scheitel_max_delta_env": d_env_box9,
        "boxcar9_gekippte_punkte_21_proj": gekippt_box9,
        "sin4_scheitel_max_delta_env": d_env_sin4,
        "sin4_gekippte_punkte_21_proj": gekippt_sin4,
        "planck_scheitel_max_delta_env": d_env_planck,
        "planck_gekippte_punkte_21_proj": gekippt_planck,
        "oes_29_rel_diff_smooth_vs_raw": rel_oes_smooth_29,
    }


def analysiere_slot(sp_mod, slot_key: str, use_cache: bool = True):
    kanon_key = normalisiere_slot_key(slot_key)
    prof = PULS_ENVELOPE_PROFILES[kanon_key]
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

    t_arr = np.asarray(sig["zeit"], dtype=float)
    dt = float(t_arr[1] - t_arr[0]) if len(t_arr) > 1 else 0.01
    t_front = float(sig["T_FRONT"])
    tau_arr = t_arr - t_front

    env_orig = np.asarray(sig["puls_envelope"], dtype=float)
    env_quelle = "signals['puls_envelope']"

    env_box9 = berechne_boxcar9(env_orig)
    env_sin4, env_planck = berechne_referenz_fenster(tau_arr)

    d1_env = np.gradient(env_orig, dt)
    d2_env = np.gradient(d1_env, dt)
    d2_analytisch_sprung = 2.0 * ((math.pi / PULSE_DURATION_S) ** 2)

    dark_mask = (tau_arr < -1e-9) | (tau_arr > PULSE_DURATION_S + 1e-9)
    vorlauf_mask = tau_arr < -1e-9

    leak_env_dark_max = float(np.max(np.abs(env_box9[dark_mask]))) if np.any(dark_mask) else 0.0
    leak_samples_dark = int(np.sum(np.abs(env_box9[dark_mask]) > 1e-12))
    peak_attenuation_box9 = float(np.max(env_orig) - np.max(env_box9))

    ec_sig = np.asarray(sig["e_cpass_sig"], dtype=float)
    ec_raw = np.asarray(sig["e_cpass_raw"], dtype=float)
    jl_sig = np.asarray(sig["j_L_sig"], dtype=float)
    jl_raw = np.asarray(sig["j_L_raw"], dtype=float)
    oes_raw = np.asarray(sig["oes_raw"], dtype=float)
    oes_em = np.asarray(sig["oes_emission"], dtype=float)
    e0_gas = np.asarray(sig["E0_eff_gas_sig"], dtype=float)
    te_ev = np.asarray(sig["T_e_eV"], dtype=float)

    ec_vorlauf_leak = float(np.max(np.abs(ec_sig[vorlauf_mask]))) if np.any(vorlauf_mask) else 0.0
    ec_raw_vorlauf = float(np.max(np.abs(ec_raw[vorlauf_mask]))) if np.any(vorlauf_mask) else 0.0
    oes_dark_max = float(np.max(np.maximum(np.abs(oes_raw[dark_mask]), np.abs(oes_em[dark_mask])))) if np.any(dark_mask) else 0.0

    freqs, db_sin2 = berechne_spektrum_db(env_orig, dt)
    _, db_box9 = berechne_spektrum_db(env_box9, dt)
    _, db_sin4 = berechne_spektrum_db(env_sin4, dt)
    _, db_planck = berechne_spektrum_db(env_planck, dt)

    sidelobe_sin2_db = float(np.max(db_sin2[freqs >= 0.25]))
    sidelobe_sin4_db = float(np.max(db_sin4[freqs >= 0.35]))
    sidelobe_planck_db = float(np.max(db_planck[freqs >= 0.35]))
    hf_leak_sin2_db = float(np.max(db_sin2[freqs >= 2.00]))
    hf_leak_sin4_db = float(np.max(db_sin4[freqs >= 2.00]))
    hf_leak_planck_db = float(np.max(db_planck[freqs >= 2.00]))

    lp_scheitel = loese_scheitel_minimax_lp(tau_arr, env_orig)
    sens = pruefe_stuetzstellen_sensitivitaet(sig, tau_arr, env_orig, env_box9, env_sin4, env_planck)

    summary = {
        "slot": kanon_key,
        "title": prof["title"],
        "cache_hit": cache_hit,
        "cache_key": cache_key,
        "envelope_source": env_quelle,
        "frames": int(len(t_arr)),
        "dt_s": dt,
        "T_FRONT_s": t_front,
        "c2_kruemmungssprung_analytisch_s2": d2_analytisch_sprung,
        "c2_peak_numerisch_s2": float(np.max(np.abs(d2_env))),
        "boxcar9_dark_leak_max": leak_env_dark_max,
        "boxcar9_dark_leak_samples": leak_samples_dark,
        "boxcar9_peak_daempfung": peak_attenuation_box9,
        "e_cpass_vorlauf_raw_max_Vm": ec_raw_vorlauf,
        "e_cpass_vorlauf_smooth_leak_Vm": ec_vorlauf_leak,
        "oes_dunkelfenster_max": oes_dark_max,
        "sidelobe_max_db": {
            "sin2_standard": sidelobe_sin2_db,
            "sin4_c3": sidelobe_sin4_db,
            "planck_taper_cinf": sidelobe_planck_db,
        },
        "hf_randleck_ab_2hz_db": {
            "sin2_standard_c1": hf_leak_sin2_db,
            "sin4_c3": hf_leak_sin4_db,
            "planck_taper_cinf": hf_leak_planck_db,
        },
        "scheitel_minimax_lp": {
            "tau_intervall_s": [3.50, 6.50],
            "a0": lp_scheitel["a0"],
            "a2": lp_scheitel["a2"],
            "a4": lp_scheitel["a4"],
            "eps_lp": lp_scheitel["eps_lp"],
        },
        "zertifikats_sensitivitaet": sens,
    }

    return {
        "slot": kanon_key,
        "prof": prof,
        "res": res,
        "t_arr": t_arr,
        "tau_arr": tau_arr,
        "dt": dt,
        "t_front": t_front,
        "env_orig": env_orig,
        "env_box9": env_box9,
        "env_sin4": env_sin4,
        "env_planck": env_planck,
        "d1_env": d1_env,
        "d2_env": d2_env,
        "e0_gas": e0_gas,
        "te_ev": te_ev,
        "jl_raw": jl_raw,
        "jl_sig": jl_sig,
        "ec_raw": ec_raw,
        "ec_sig": ec_sig,
        "oes_raw": oes_raw,
        "oes_em": oes_em,
        "freqs": freqs,
        "db_sin2": db_sin2,
        "db_box9": db_box9,
        "db_sin4": db_sin4,
        "db_planck": db_planck,
        "lp_scheitel": lp_scheitel,
        "summary": summary,
    }


def schreibe_puls_envelope_csv(ziel_dir: str, dat: dict) -> str:
    os.makedirs(ziel_dir, exist_ok=True)
    csv_pfad = os.path.join(ziel_dir, dat["prof"]["csv_name"])
    sig = dat["res"]["signals"]
    t_arr = dat["t_arr"]
    tau_arr = dat["tau_arr"]
    t_front = dat["t_front"]

    with open(csv_pfad, "w", newline="", encoding="utf-8") as fh:
        wr = csv.writer(fh)
        wr.writerow([
            "t_s", "tau_s", "fenster_typ",
            "puls_envelope", "puls_env_boxcar9", "leak_diff_boxcar9",
            "d1_env_dt", "d2_env_dt2",
            "env_sin4_ref", "env_planck_taper_ref",
            "E0_eff_gas_Vm", "T_e_eV",
            "j_L_raw", "j_L_sig",
            "e_cpass_raw", "e_cpass_sig",
            "oes_raw_322", "oes_emission_masked",
            "lissajous_I", "lissajous_Q",
        ])
        for i, (t_v, tau_v) in enumerate(zip(t_arr, tau_arr)):
            fenster = (
                "vorlauf_dunkel" if t_v < t_front - 1e-9
                else ("nachlauf_dunkel" if tau_v > PULSE_DURATION_S + 1e-9 else "puls_aktiv")
            )
            diff_b9 = dat["env_box9"][i] - dat["env_orig"][i]
            wr.writerow([
                f"{t_v:.2f}", f"{tau_v:.4f}", fenster,
                f"{dat['env_orig'][i]:.8f}", f"{dat['env_box9'][i]:.8f}", f"{diff_b9:+.8e}",
                f"{dat['d1_env'][i]:+.6f}", f"{dat['d2_env'][i]:+.6f}",
                f"{dat['env_sin4'][i]:.8f}", f"{dat['env_planck'][i]:.8f}",
                f"{dat['e0_gas'][i]:.4e}", f"{dat['te_ev'][i]:.6f}",
                f"{dat['jl_raw'][i]:+.6e}", f"{dat['jl_sig'][i]:+.6e}",
                f"{dat['ec_raw'][i]:+.6e}", f"{dat['ec_sig'][i]:+.6e}",
                f"{dat['oes_raw'][i]:.4e}", f"{dat['oes_em'][i]:.4e}",
                f"{sig['lissajous_I'][i]:+.6f}", f"{sig['lissajous_Q'][i]:+.6f}",
            ])
    return csv_pfad


def schreibe_puls_envelope_json(ziel_dir: str, dat: dict) -> str:
    os.makedirs(ziel_dir, exist_ok=True)
    js_pfad = os.path.join(ziel_dir, dat["prof"]["json_name"])
    with open(js_pfad, "w", encoding="utf-8") as fh:
        json.dump(dat["summary"], fh, indent=2, ensure_ascii=False)
    return js_pfad


def erstelle_puls_envelope_png(dat: dict, subslot_png: str, extra_png: str = "", show_gui: bool = False):
    tau = dat["tau_arr"]
    summ = dat["summary"]
    lp_s = dat["lp_scheitel"]

    fig, axes = plt.subplots(2, 2, figsize=(14.2, 9.4), dpi=150)
    fig.patch.set_facecolor("#0B132B")
    fig.suptitle(
        f"Rein lesender Satelliten-Subslot: puls_envelope & Glaettungsdiagnose — {dat['prof']['title']}",
        color="#00F5D4", fontsize=12.0, fontweight="bold", y=0.978
    )

    for ax in axes.flat:
        ax.set_facecolor("#050A14")
        ax.tick_params(colors="#E0E1DD", labelsize=8.5)
        ax.grid(True, linestyle=":", alpha=0.6, color="#1C2541")
        for sp_e in ax.spines.values():
            sp_e.set_color("#2B3A67")

    # PANEL A: Pulsformen & Scheitelfenster [3.50, 6.50] s
    ax_a = axes[0, 0]
    ax_a.axvspan(tau[0], 0.0, color="#1C2541", alpha=0.45, label="Dunkelfenster (Vor-/Nachlauf)")
    ax_a.axvspan(PULSE_DURATION_S, tau[-1], color="#1C2541", alpha=0.45)
    ax_a.axvspan(3.50, 6.50, color="#5A189A", alpha=0.22, label="Heydemann-Scheitel [3.5, 6.5] s (21 Pt.)")
    ax_a.plot(tau, dat["env_orig"], color="#4CC9F0", lw=2.0, label="puls_envelope = sin^2 (Spintronic-Standard, C^1)")
    ax_a.plot(tau, dat["env_sin4"], color="#F72585", ls="--", lw=1.6, label="Referenz sin^4 (C^3-Rand, schmalerer Puls)")
    ax_a.plot(tau, dat["env_planck"], color="#70E000", ls="-.", lw=1.6, label="Referenz Planck-Taper (C^inf, Scheitel = 1.0)")
    m_lp = lp_s["scheitel_mask"]
    ax_a.plot(
        tau[m_lp], lp_s["poly_eval"][m_lp], color="#FFD166", ls=":", lw=2.0,
        label=f"HiGHS-LP P_4-Scheitel-Fit (eps = {lp_s['eps_lp']:.2e})"
    )
    ax_a.axvline(0.0, color="#FFD166", ls="--", lw=1.0)
    ax_a.axvline(PULSE_DURATION_S, color="#FFD166", ls="--", lw=1.0)
    ax_a.set_title("A. Puls-Einhuellende & zertifiziertes Heydemann-Scheitelfenster", color="#90E0EF", fontsize=10.2, fontweight="bold")
    ax_a.set_xlabel("Pulszeit tau = t - T_FRONT [s]", color="#E0E1DD")
    ax_a.set_ylabel("Normierte Einhuellende w(tau) [1]", color="#E0E1DD")
    ax_a.set_ylim(-0.06, 1.12)
    ax_a.legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.5, loc="lower center")

    # PANEL B: Randableitungen C^1 & C^2 + 9-Punkt-Boxcar-Leck
    ax_b = axes[0, 1]
    ax_b.plot(tau, dat["d1_env"], color="#4CC9F0", lw=1.6, label="1. Ableitung dw/dt [1/s] (stetig = 0 am Rand)")
    ax_b.plot(tau, dat["d2_env"], color="#F72585", lw=1.5, label=f"2. Ableitung d^2w/dt^2 [1/s^2] (Sprung +{summ['c2_kruemmungssprung_analytisch_s2']:.3f})")
    leak_scaled = (dat["env_box9"] - dat["env_orig"]) * 1e3
    ax_b.plot(tau, leak_scaled, color="#FFD166", lw=1.5, label="Boxcar-9 Differenz (w_smooth - w) x 10^3")
    ax_b.axvline(0.0, color="#FFD166", ls="--", lw=1.0)
    ax_b.axvline(PULSE_DURATION_S, color="#FFD166", ls="--", lw=1.0)
    ax_b.set_title("B. C^1/C^2-Randdiagnose & 9-Punkt-Gleitmittel-Abweichung", color="#90E0EF", fontsize=10.2, fontweight="bold")
    ax_b.set_xlabel("Pulszeit tau = t - T_FRONT [s]", color="#E0E1DD")
    ax_b.set_ylabel("Ableitungen / Skalierte Differenz", color="#E0E1DD")
    ax_b.legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.6, loc="upper right")

    # PANEL C: Spektrale Nebenkeulen-Daempfung (FFT in dB)
    ax_c = axes[1, 0]
    f_mask = dat["freqs"] <= 2.5
    hf = summ["hf_randleck_ab_2hz_db"]
    ax_c.plot(dat["freqs"][f_mask], dat["db_sin2"][f_mask], color="#4CC9F0", lw=1.8, label=f"sin^2 Standard (HF >= 2.0 Hz: {hf['sin2_standard_c1']:.1f} dB)")
    ax_c.plot(dat["freqs"][f_mask], dat["db_box9"][f_mask], color="#FFD166", ls=":", lw=1.6, label="sin^2 + Boxcar-9 (envelope_smooth)")
    ax_c.plot(dat["freqs"][f_mask], dat["db_sin4"][f_mask], color="#F72585", ls="--", lw=1.5, label=f"sin^4 C^3-Rand (HF >= 2.0 Hz: {hf['sin4_c3']:.1f} dB)")
    ax_c.plot(dat["freqs"][f_mask], dat["db_planck"][f_mask], color="#70E000", ls="-.", lw=1.5, label=f"Planck-Taper C^inf (HF >= 2.0 Hz: {hf['planck_taper_cinf']:.1f} dB)")
    ax_c.set_ylim(-145.0, 5.0)
    ax_c.set_title("C. Spektraler Leckeffekt & Nebenkeulen-Abfall (FFT)", color="#90E0EF", fontsize=10.2, fontweight="bold")
    ax_c.set_xlabel("Frequenz f [Hz]", color="#E0E1DD")
    ax_c.set_ylabel("Normierte Spektralamplitude [dB]", color="#E0E1DD")
    ax_c.legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.5, loc="upper right")

    # PANEL D: Rand-Zoom um T_FRONT (tau in [-0.12, +0.22] s) fuer reale Spintronic-Kanaele
    ax_d = axes[1, 1]
    z_mask = (tau >= -0.12) & (tau <= 0.22)
    tau_z = tau[z_mask]
    ax_d.axvspan(tau_z[0], 0.0, color="#1C2541", alpha=0.55, label="Vorlauf-Dunkelfenster (tau < 0)")
    ax_d.plot(tau_z, dat["env_orig"][z_mask], color="#4CC9F0", lw=2.0, label="puls_envelope (exakt 0 fuer tau < 0)")
    ax_d.plot(tau_z, dat["env_box9"][z_mask], color="#FFD166", ls="--", lw=1.8, label=f"Boxcar-9 Leck ({summ['boxcar9_dark_leak_samples']} Dunkel-Samples > 0)")

    oes_pk = max(1e-30, float(np.max(dat["oes_em"])))
    ec_pk = max(1e-30, float(np.max(np.abs(dat["ec_sig"]))))
    if float(np.max(dat["oes_em"])) > 0.0:
        ax_d.plot(tau_z, dat["oes_em"][z_mask] / oes_pk, color="#70E000", lw=1.6, label="oes_emission / Peak (maskiert -> Dunkel = 0)")
    if float(np.max(np.abs(dat["ec_sig"]))) > 0.0:
        ax_d.plot(tau_z, np.abs(dat["ec_sig"][z_mask]) / ec_pk, color="#F72585", ls="-.", lw=1.5, label="|e_cpass_sig| / Peak (ungefenstert geglaettet)")

    ax_d.axvline(0.0, color="#FFD166", ls="--", lw=1.1)
    sens = summ["zertifikats_sensitivitaet"]
    info_box = (
        f"Zertifikats-Schutz (rein lesend):\n"
        f"• OES-Dunkelfenster max : {summ['oes_dunkelfenster_max']:.2e}\n"
        f"• Boxcar-9 Scheitel-Delta: {summ['boxcar9_peak_daempfung']:.2e}\n"
        f"• 21er Lissajous gekippt : Boxcar={sens['boxcar9_gekippte_punkte_21_proj']}/21 | "
        f"sin^4={sens['sin4_gekippte_punkte_21_proj']}/21 | Planck={sens['planck_gekippte_punkte_21_proj']}/21"
    )
    ax_d.text(
        0.03, 0.68, info_box, transform=ax_d.transAxes, fontsize=7.7, color="#E0E1DD",
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#1C2541", edgecolor="#00F5D4", alpha=0.92)
    )
    ax_d.set_title("D. Rand-Zoom an T_FRONT: Maskierte OES vs. 9-Punkt-Faltung", color="#90E0EF", fontsize=10.2, fontweight="bold")
    ax_d.set_xlabel("Pulszeit tau = t - T_FRONT [s]", color="#E0E1DD")
    ax_d.set_ylabel("Normierte Amplitude am Pulsstart", color="#E0E1DD")
    ax_d.legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.4, loc="lower right")

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.955])
    os.makedirs(os.path.dirname(os.path.abspath(subslot_png)), exist_ok=True)
    fig.savefig(subslot_png, dpi=150)
    if extra_png and os.path.abspath(extra_png) != os.path.abspath(subslot_png):
        os.makedirs(os.path.dirname(os.path.abspath(extra_png)), exist_ok=True)
        fig.savefig(extra_png, dpi=150)
    if show_gui:
        plt.show()
    plt.close(fig)


def fuehre_puls_envelope_slot_aus(sp_mod, slot_key: str, subslot_dir: str = "", png_out: str = "", show_gui: bool = False, use_cache: bool = True):
    dat = analysiere_slot(sp_mod, slot_key, use_cache=use_cache)
    repo_root = os.path.dirname(os.path.abspath(sp_mod.__file__))
    ziel_dir = subslot_dir if subslot_dir else os.path.join(repo_root, "slots", "puls_envelope")
    if not os.path.isabs(ziel_dir):
        ziel_dir = os.path.join(repo_root, ziel_dir)

    csv_pfad = schreibe_puls_envelope_csv(ziel_dir, dat)
    json_pfad = schreibe_puls_envelope_json(ziel_dir, dat)
    sub_png = os.path.join(ziel_dir, dat["prof"]["png_name"])
    erstelle_puls_envelope_png(dat, sub_png, extra_png=png_out, show_gui=show_gui)

    s = dat["summary"]
    tag = "CACHE" if s["cache_hit"] else "SIM"
    print(
        f"[PULS-ENVELOPE OK | {tag:5s}] {s['slot']:18s} | "
        f"CSV: {csv_pfad} | eps_LP={s['scheitel_minimax_lp']['eps_lp']:.2e} | "
        f"Boxcar-Leck={s['boxcar9_dark_leak_max']:.2e} ({s['boxcar9_dark_leak_samples']} Pt.) | "
        f"OES-Dunkel={s['oes_dunkelfenster_max']:.1e}"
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
        description="Rein lesender Satelliten-Subslot slots/puls_envelope/ (63-Kanal-Direktanbindung)"
    )
    parser.add_argument(
        "--slot",
        default="kobalt_50c",
        type=normalisiere_slot_key,
        choices=sorted(PULS_ENVELOPE_PROFILES.keys()),
        help="Betriebspunkt-Profil (kobalt_50c | kryo_80K / kryo_80k | oes_dunkelfenster / dunkelfenster | kobalt_monolith)",
    )
    parser.add_argument(
        "--all-slots",
        action="store_true",
        help="Alle 3 Haupt-Betriebspunkte (kobalt_50c, kryo_80K, oes_dunkelfenster) auswerten",
    )
    parser.add_argument("--subslot-dir", default="", help="Optionaler Ausgabeordner (Standard: slots/puls_envelope)")
    parser.add_argument("--png-out", default="", help="Optionaler zusaetzlicher PNG-Speicherpfad")
    parser.add_argument("--no-cache", action="store_true", help="Erzwingt Neuberechnung ohne .cache_spintronic")
    parser.add_argument("--show", action="store_true", help="Diagnose-Plot interaktiv anzeigen")
    args = parser.parse_args()

    _, sp_mod = _lade_projektmodule()
    ziel_slots = ["kobalt_50c", "kryo_80K", "oes_dunkelfenster"] if args.all_slots else [args.slot]
    for sk in ziel_slots:
        fuehre_puls_envelope_slot_aus(
            sp_mod,
            sk,
            subslot_dir=args.subslot_dir,
            png_out=(args.png_out if len(ziel_slots) == 1 else ""),
            show_gui=args.show,
            use_cache=(not args.no_cache),
        )


if __name__ == "__main__":
    main()
