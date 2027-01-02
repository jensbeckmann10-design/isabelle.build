#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
BLACK OPAL 3.14 (OPAL-314-A) — ZWEITES ANALYSE-, AD9833- & TERMINAL-FENSTER
Datei: vertex_websocket.py  (100 % Python-Stdlib, kein `pip` erforderlich)

Startbar wie bisher ueber `Start_Vertex_Websocket.bat` (WPy64-31470):
  - WebSocket-Server : ws://127.0.0.1:8765  (kompatibel mit `--ask-vertex`)
  - Browser-Interface: http://127.0.0.1:8766

3-Zonen-Architektur:
  1. OBEN (Hauptinstrument):
     - Live-Pegel der 4 Kanaele (CH0..CH2 = 3x BPW 34 S, CH3 = Co/Ir-S4 unter
       geschwaerzter 5-mm-PCX-Linse #8032), DC_S4-Waechter (< 60 mV), g_cal,
       aktive Spin-Bahn-/Bell-Mode (6 Zustaende), Wootters C_BD & Verlauf.
     - AD9833 DDS-Steuerung (0..12,5 MHz, 0,093-Hz-Schritte, 5x-Verstaerker
       ~3,0 Vpp / 50 Ohm) fuer die zwei selbstklebenden Kupferband-Streifen an
       der linken (-X) und rechten (+X) Kante des 20x20x0,5-mm-Z-Cut-Quarz-
       Einkristalls (inkl. 143-kHz-d11-Resonanzsweep & Mosquitto-Bruecke).
     - Winkel-/Reflexions-Notiz fuer den 3,14-ct Schwarzen Opal.
  2. DARUNTER (Terminal-Dock & 2. Windows-Terminal):
     - 1-Klick-Schnellstarter fuer die Befehlskette aus Bild 1, Bild 2 und
       Bild 3 / GIF (startet schreibgeschuetzt mit `python -B`, 0 Byte Touch!).
     - Live-Ausgabekonsole direkt im Fenster + Knopf zum Oeffnen eines echten
       zweiten Windows-Terminals (`cmd.exe` mit gesetztem WPy64-Pfad & `p`).
  3. EINGEKLAPPT UNTEN (Extra-Gimmick):
     - Bestehende 4-Spalten-Quellen-CSV (`websocket_quellen.csv`), Unterordner-
       Verwaltung und Vertex-AI-Diagnose (inkl. 1-Klick-Messbericht-Uebergabe).
=============================================================================
"""

# --- FESTE PFAD-VERANKERUNG ---
import os as _os, sys as _sys
_sys.dont_write_bytecode = True
PROJEKT_BASIS = _os.path.dirname(_os.path.abspath(__file__))
if PROJEKT_BASIS not in _sys.path:
    _sys.path.insert(0, PROJEKT_BASIS)
_os.chdir(PROJEKT_BASIS)
# ------------------------------

import asyncio
import base64
import os
import csv
import datetime
import hashlib
import json
import math
import socket
import ssl
import struct
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

try:
    from google import genai
    from google.genai import types
    GENAI_VERFUEGBAR = True
except ImportError:
    genai = None
    types = None
    GENAI_VERFUEGBAR = False


# =====================================================================
# 1. PFADE, KONFIGURATION, AD9833-EINKRISTALL-PROFIL & CSV
# =====================================================================
WS_HOST = "127.0.0.1"
WS_PORT = 8765
HTTP_PORT = 8766

WS_LINK = f"ws://{WS_HOST}:{WS_PORT}"
WEB_LINK = f"http://{WS_HOST}:{HTTP_PORT}"


def _ermittle_arbeits_ordner() -> tuple[str, str]:
    """
    Erkennt automatisch den `slots/grin_faser`-Arbeitsordner (egal ob
    `vertex_websocket.py` in `slots/grin_faser/Vertex_Websocket` oder direkt
    in `slots/grin_faser` liegt) sowie das Hauptverzeichnis `isabelle.build-main`.
    """
    kandidaten = [
        PROJEKT_BASIS,
        os.path.dirname(PROJEKT_BASIS),
        os.path.dirname(os.path.dirname(PROJEKT_BASIS)),
    ]
    grin_dir = PROJEKT_BASIS
    for k in kandidaten:
        if os.path.isfile(os.path.join(k, "pi5_4rail_lockin_bridge.py")):
            grin_dir = k
            break
    root_dir = grin_dir
    for k in [grin_dir, os.path.dirname(grin_dir), os.path.dirname(os.path.dirname(grin_dir))]:
        if os.path.isfile(os.path.join(k, "Spinmodul.py")):
            root_dir = k
            break
    return grin_dir, root_dir


SLOTS_GRIN_ORDNER, REPO_ROOT_ORDNER = _ermittle_arbeits_ordner()

MEIN_API_KEY = (
    os.environ.get("VERTEX_API_KEY", "").strip()
    or ""
)

CSV_DATEI = os.path.join(PROJEKT_BASIS, "websocket_quellen.csv")
CSV_SPALTEN = ["Link", "PDF name", "Ordner", "Bezugsordner"]

MODELL_LISTE = [
    "gemini-2.5-flash",
    "gemini-3.1-pro-preview",
    "gemini-3-flash-preview",
    "gemini-2.5-pro",
]

client = None
if GENAI_VERFUEGBAR and MEIN_API_KEY:
    try:
        client = genai.Client(vertexai=True, api_key=MEIN_API_KEY)
    except Exception as e:
        print(f"[Vertex AI Hinweis]: Nutze direkten HTTPS-Client ({e})")


# Aktueller Live-Instrumentenzustand (4-Schienen + AD9833 + Mosquitto + Opal 3.14)
LIVE_STATE_LOCK = threading.Lock()
LIVE_INSTRUMENT_STATE = {
    "mask_id": "OPAL-314-A",
    "opal_angle_deg": 45.0,
    "opal_note": "3,14 ct Schwarzer Opal (45 deg Bragg-Reflexion auf mattschwarzem GS-Plexiglas)",
    "source": "Bereit (Klicke '4 Erst-Messungen & Loopback' oder verbinde Mosquitto)",
    "mod_freq_hz": 1000.0,
    "clock_mode": "mosfet",
    "preamp_gains_4ch": [251.0, 251.0, 251.0, 994.4],
    "ch_mV": [0.0, 0.0, 0.0, 0.0],
    "dc_offsets_mV": [0.0, 0.0, 0.0, 0.0],
    "rails_norm": [0.0, 0.0, 0.0, 1.0],
    "stokes_quv": [0.0, 0.0, 0.0],
    "g_cal_factor": 1.0,
    "decoded_1clock_hw": "---",
    "concurrence_rank4_wootters": 0.0,
    "bell_fidelities_rank4": [0.25, 0.25, 0.25, 0.25],
    "checks_4": {
        "m1_dark": None,
        "m2_cal": None,
        "m3_mirror": None,
        "m4_drift": None,
    },
    "alu_newman": None,
    "ad9833": {
        "model": "MakerMind AD9833 DDS (RBS17222, 5x Amp 50 Ohm + 100 nF DC-Block)",
        "electrodes": "2x 1,5 mm Kupferband (leitfaehig) an -X / +X Kante (17,0 mm freie Apertur)",
        "mclk_hz": 25_000_000,
        "step_hz": round(25_000_000 / (2 ** 28), 4),  # 0.0931 Hz
        "freq_hz": 143_000.0,
        "tuning_word_28bit": int(round(143_000.0 * (2 ** 28) / 25_000_000)),
        "waveform": "sine",       # sine | triangle | square
        "output_stage": "amp_5x", # amp_5x (~3.0 Vpp) | raw_0v6 (~0.6 Vpp)
        "vpp_est_V": 3.0,
        "enabled": True,
        "q_factor_est": 2500.0,
        "strain_est": 5.10e-7,
        "edge_disp_pm": 3244.0,
        "pi5_pins_bitbang": {"SDATA_BCM": 5, "SCLK_BCM": 6, "FSYNC_BCM": 13, "VCC": "3.3V (Pin 1/17)"},
    },
    "mqtt": {
        "connected": False,
        "host": os.environ.get("PI5_MQTT_HOST", "127.0.0.1").strip() or "127.0.0.1",
        "port": int(os.environ.get("PI5_MQTT_PORT", "1883")),
        "packets_rx": 0,
        "last_error": "",
    },
    "last_update_utc": None,
}


# Vordefinierte, weisse-Liste-gesicherte Schnellbefehle in 3 Funktions-Ebenen (0-Byte-Touch mit python -B)
PRESET_BEFEHLE = {
    # --- EBENE 1: 1. Hilfsfunktionen & .thy (Formale Bausteine & Trainings-Backup) ---
    "img1_koppel_reg2b_grin": {
        "ebene": 1,
        "gruppe": "1. Hilfsfunktionen & .thy",
        "titel": "Koppel-Gate: Register 2B (C-Order & G0) + Saito-GRIN (33/33) & Trainings-Backup",
        "kurz_skript": "Koppel_Reg2B_GrinFaser_Gate.py --gate-only",
        "cwd": "grin",
        "args": ["Koppel_Reg2B_GrinFaser_Gate.py", "--gate-only", "--json-out", ""],
    },
    "img1_direct650": {
        "ebene": 1,
        "gruppe": "1. Hilfsfunktionen & .thy",
        "titel": "Optik-Hilfsmodell: 650-nm-Direktroehrchen & 5-mm-Linse (#8032)",
        "kurz_skript": "Grin_Faser_Slot_Gate.py --optic-mode direct_650_pcx5mm",
        "cwd": "grin",
        "args": ["Grin_Faser_Slot_Gate.py", "--optic-mode", "direct_650_pcx5mm", "--gate-only", "--json-out", ""],
    },
    "img1_alu_h4": {
        "ebene": 1,
        "gruppe": "1. Hilfsfunktionen & .thy",
        "titel": "4-Schienen-ALU: 1-Takt-Multiplizierer & Newman-R9 ReLU (360 Neur.)",
        "kurz_skript": "holstermann_4rail_arithmetic.py --gate-only --d-co-nm 0.95",
        "cwd": "grin",
        "args": ["holstermann_4rail_arithmetic.py", "--gate-only", "--d-co-nm", "0.95"],
    },

    # --- EBENE 2: 2. Bauteil- & Physik-Checks (Einmal-Abnahme Messkopf & KI) ---
    "img1_strip095": {
        "ebene": 2,
        "gruppe": "2. Bauteil- & Physik-Checks",
        "titel": "Schritt-1-Messkopf: 0,95 nm Co / 4,0 nm Ir Streifen & 4-Rail-Bus",
        "kurz_skript": "co_ir_strip_node_standalone.py --gate-only --d-co-nm 0.95",
        "cwd": "grin",
        "args": ["co_ir_strip_node_standalone.py", "--gate-only", "--d-co-nm", "0.95"],
    },
    "img2_pruefer13": {
        "ebene": 2,
        "gruppe": "2. Bauteil- & Physik-Checks",
        "titel": "13-Stufen-Systempruefer (< 1 s, 164.319-B-Kern & .thy-Audit)",
        "kurz_skript": "gauge_muon_holstermann_4rail_lab.py --pruefer-only",
        "cwd": "grin",
        "args": ["gauge_muon_holstermann_4rail_lab.py", "--pruefer-only", "--json-out", ""],
    },
    "img2_alu_mbob": {
        "ebene": 2,
        "gruppe": "2. Bauteil- & Physik-Checks",
        "titel": "Rang-4-Tensor & 6-Moden-MBOB-Analysator (0,95 nm Co)",
        "kurz_skript": "tensor_mbob_4rail_analyzer.py --gate-only --d-co-nm 0.95",
        "cwd": "grin",
        "args": ["tensor_mbob_4rail_analyzer.py", "--gate-only", "--d-co-nm", "0.95"],
    },
    "img1_pinn": {
        "ebene": 2,
        "gruppe": "2. Bauteil- & Physik-Checks",
        "titel": "PINN Waermeglocke & Fokus-Versatz (Beam-Walk dx -> pinn_report)",
        "kurz_skript": "cpass_pinn_heat_ane_4rail.py --json-out pinn_report.json",
        "cwd": "grin",
        "args": ["cpass_pinn_heat_ane_4rail.py", "--json-out", "pinn_report.json"],
    },
    "img2_surrogate": {
        "ebene": 2,
        "gruppe": "2. Bauteil- & Physik-Checks",
        "titel": "NEGF-Surrogat (~1000x Speedup, Delta_mag >= 34 -> surrogate_report)",
        "kurz_skript": "cpass_fast_neural_surrogate_twin.py",
        "cwd": "grin",
        "args": ["cpass_fast_neural_surrogate_twin.py", "--json-out", "surrogate_twin_report.json"],
    },

    # --- EBENE 3: EB3_PLATZ29_ZONE1A_V5_3_TYPE (Einzelzustand oben + Platz-29 -> Zone 1A) ---
    "img3_wiring": {
        "ebene": 3,
        "gruppe": "3. Laufende Messung",
        "titel": "Vorstart Messung 1: MOSFET-Dunkel & 20-uF-Check (Typ-E 0 mA, 0,08 mm PFA)",
        "kurz_skript": "pi5_4rail_lockin_bridge.py --s4-bias-mode type_e_0mA --check-wiring",
        "cwd": "grin",
        "args": [
            "pi5_4rail_lockin_bridge.py", "--backend", "auto", "--non-interactive",
            "--clock-mode", "mosfet", "--mod-freq-hz", "1000",
            "--s4-bias-mode", "type_e_0mA", "--check-wiring", "--strict",
            "--report-out", "_cockpit_last_pi5_report.json",
        ],
    },
    "img3_loopback": {
        "ebene": 3,
        "gruppe": "3. Laufende Messung",
        "titel": "180-Grad-Laserschleife: Einzelzustand + Platz-29 10um-Waechter -> Zone 1A",
        "kurz_skript": "pi5_4rail_lockin_bridge.py --run-4checks --s4-5plus1-scan",
        "cwd": "grin",
        "args": [
            "pi5_4rail_lockin_bridge.py", "--backend", "auto", "--non-interactive",
            "--clock-mode", "mosfet", "--mod-freq-hz", "1000", "--sim-skew-deg", "0",
            "--s4-bias-mode", "type_e_0mA", "--s4-5plus1-scan", "--run-lab-pruefer",
            "--run-4checks", "--test-mqtt-loopback", "--cycles", "6", "--strict",
            "--report-out", "_cockpit_last_pi5_report.json",
        ],
    },
    "img3_opal_5plus1_typ_e": {
        "ebene": 3,
        "gruppe": "3. Laufende Messung",
        "titel": "Obere 90-Grad-Opal-Schleife (~1 s): Einzelzustand + Platz-29 10um-Waechter -> Zone 1A",
        "kurz_skript": "Kombi_180_Spalte1_Opal90.py --demux2-opal",
        "cwd": "grin",
        "args": [
            "Kombi_180_Spalte1_Opal90.py", "--demux2-opal", "--backend", "auto",
            "--s4-bias-mode", "type_e_0mA", "--report-out", "_cockpit_last_pi5_report.json",
        ],
    },
    "img3_lauf1_0train": {
        "ebene": 3,
        "gruppe": "3. Laufende Messung",
        "titel": "Demux 2 | 1. Lauf (einziger Lauf MIT 6er-Demo-Wechsel) -> PAUSE fuer MIN|0|MAX",
        "kurz_skript": "Kombi_180_Spalte1_Opal90.py --lauf1",
        "cwd": "grin",
        "args": [
            "Kombi_180_Spalte1_Opal90.py", "--lauf1", "--backend", "auto",
            "--s4-bias-mode", "type_e_0mA", "--report-out", "_cockpit_last_pi5_report.json",
        ],
    },
    "img3_min0max_check": {
        "ebene": 3,
        "gruppe": "3. Laufende Messung",
        "titel": "Demux 2 | [MIN | 0 | MAX] Richtung & Platz-29 +-10um-Rahmen (Pause zum Justieren)",
        "kurz_skript": "Kombi_180_Spalte1_Opal90.py --min0max",
        "cwd": "grin",
        "args": ["Kombi_180_Spalte1_Opal90.py", "--min0max"],
    },
    "img3_lauf2_retract": {
        "ebene": 3,
        "gruppe": "3. Laufende Messung",
        "titel": "Demux 2 | 2. Lauf (Einzelzustand, D=30 Retrakt direkt fertig -> Wechsel auf Zone 1A)",
        "kurz_skript": "Kombi_180_Spalte1_Opal90.py --lauf2",
        "cwd": "grin",
        "args": [
            "Kombi_180_Spalte1_Opal90.py", "--lauf2", "--backend", "auto",
            "--s4-bias-mode", "type_e_0mA", "--report-out", "_cockpit_last_pi5_report.json",
        ],
    },
    "img2_pinn_surrogat": {
        "ebene": 2,
        "gruppe": "2. Bauteil- & Physik-Checks",
        "titel": "PINN (650 nm Waermeglocke dx) + NEGF-Surrogat-Abweichung",
        "kurz_skript": "Kombi_180_Spalte1_Opal90.py --pinn-surrogat",
        "cwd": "grin",
        "args": [
            "Kombi_180_Spalte1_Opal90.py", "--pinn-surrogat",
            "--backend", "auto", "--s4-bias-mode", "type_e_0mA",
        ],
    },
    "img3_demux_6x4": {
        "ebene": 3,
        "gruppe": "3. Laufende Messung",
        "titel": "Basis-Demux 1 (vortrainiert): 6x4 Freistrahl-M_bob (20/20) -> 360 Neur. -> Gauge-Muon",
        "kurz_skript": "Kombi_180_Spalte1_Opal90.py --demux-6x4",
        "cwd": "grin",
        "args": [
            "Kombi_180_Spalte1_Opal90.py", "--demux-6x4", "--backend", "auto",
            "--s4-bias-mode", "type_e_0mA", "--report-out", "_cockpit_last_pi5_report.json",
        ],
    },
}


# =====================================================================
# 2. AD9833 + KUPFERBAND-QUARZ-RESONANZMODELL (X-ACHSE d11 & DICKENMODEN)
# =====================================================================
QUARTZ_MODES_HZ = (
    (6_200.0,     1200.0, "Biegemode (20x20x0,5 mm Platte)"),
    (95_000.0,    2400.0, "90-Grad Y-Schermode d26=-2*d11 (Kupferband -Y/+Y)"),
    (143_000.0,   2500.0, "X-Laengsdehnung d11 (Kupferband -X/+X)"),
    (3_800_000.0, 3200.0, "Dickenschermode (0,5 mm Z-Cut)"),
    (6_320_000.0, 3500.0, "Dickenlaengsmode (0,5 mm Z-Cut)"),
)


def berechne_ad9833_quarz_antwort(freq_hz: float, output_stage: str = "amp_5x", waveform: str = "sine", enabled: bool = True) -> dict:
    """
    Berechnet das exakte 28-Bit-Frequenzwort des AD9833 (25-MHz-Takt -> 0,0931 Hz
    Aufloesung) sowie die piezoelektrische Dehnung S_11 = d_11 * E_x * Q(f) zwischen
    den beiden 1,5-mm-Kupferband-Streifen (17,0 mm freie Apertur auf 20x20x0,5 mm Quarz).
    """
    f_clamped = float(max(0.0, min(12_500_000.0, float(freq_hz))))
    mclk = 25_000_000.0
    tuning_word = int(round(f_clamped * (2 ** 28) / mclk))
    f_actual = tuning_word * mclk / float(2 ** 28)

    vpp = 0.0 if not enabled else (3.0 if output_stage == "amp_5x" else 0.60)
    wf_fund = {"sine": 1.0, "triangle": 8.0 / (math.pi ** 2), "square": 4.0 / math.pi}.get(waveform, 1.0)
    v_pk_1f = 0.5 * vpp * wf_fund

    gap_x_m = 17.0e-3
    d_11 = 2.31e-12  # C/N fuer alpha-Quarz entlang X [11-20]
    s_static = d_11 * (v_pk_1f / gap_x_m)

    # Lorentz-Ueberlagerung der Einkristall-Eigenmoden:
    gain_res = 1.0
    nearest_lbl = "Ausserhalb Eigenresonanz (statische Piezo-Dehnung)"
    q_active = 1.0
    for f0, q_m, lbl in QUARTZ_MODES_HZ:
        gamma_hwhm = 0.5 * (f0 / q_m)
        lor = q_m / math.sqrt(1.0 + ((f_actual - f0) / max(0.1, gamma_hwhm)) ** 2)
        if lor > gain_res:
            gain_res = lor
            q_active = q_m
        if abs(f_actual - f0) <= 5.0 * gamma_hwhm:
            nearest_lbl = f"{lbl} @ {f0:,.1f} Hz (FWHM={2*gamma_hwhm:.1f} Hz)"

    s_dyn = s_static * gain_res
    u_edge_pm = s_dyn * (20.0e-3 / math.pi) * 1e12
    v_ac_mms = 2.0 * math.pi * f_actual * (u_edge_pm * 1e-12) * 1e3

    # 16-Bit-SPI-Registerworte fuer den AD9833 (B28=1, FREQ0):
    lsb_14 = 0x4000 | (tuning_word & 0x3FFF)
    msb_14 = 0x4000 | ((tuning_word >> 14) & 0x3FFF)
    ctrl_word = 0x2000 if waveform == "sine" else (0x2002 if waveform == "triangle" else 0x2028)
    if not enabled:
        ctrl_word |= 0x00C0  # SLEEP1 + SLEEP12

    return {
        "freq_hz": round(f_actual, 4),
        "tuning_word_28bit": tuning_word,
        "spi_words_hex": [f"0x{ctrl_word:04X}", f"0x{lsb_14:04X}", f"0x{msb_14:04X}"],
        "waveform": waveform,
        "output_stage": output_stage,
        "vpp_est_V": round(vpp, 2),
        "enabled": bool(enabled),
        "resonance_gain_x": round(gain_res, 2),
        "q_factor_est": q_active,
        "strain_est": float(f"{s_dyn:.3e}"),
        "edge_disp_pm": round(u_edge_pm, 2),
        "acoustic_vel_mms": round(v_ac_mms, 4),
        "nearest_mode": nearest_lbl,
    }


def berechne_ad9833_sweep_kurve(center_hz: float = 143_000.0, span_hz: float = 240.0, n_pts: int = 81) -> dict:
    with LIVE_STATE_LOCK:
        st_ad = dict(LIVE_INSTRUMENT_STATE["ad9833"])
    f_start = max(1.0, float(center_hz) - 0.5 * float(span_hz))
    f_stop = min(12_500_000.0, float(center_hz) + 0.5 * float(span_hz))
    freqs = [f_start + i * (f_stop - f_start) / max(1, n_pts - 1) for i in range(n_pts)]
    pts = []
    best_p = None
    for f_v in freqs:
        r = berechne_ad9833_quarz_antwort(
            f_v, output_stage=st_ad.get("output_stage", "amp_5x"), waveform=st_ad.get("waveform", "sine"), enabled=True
        )
        pt = {"f_hz": r["freq_hz"], "disp_pm": r["edge_disp_pm"], "gain_x": r["resonance_gain_x"]}
        pts.append(pt)
        if best_p is None or pt["disp_pm"] > best_p["disp_pm"]:
            best_p = pt
    return {"center_hz": center_hz, "span_hz": span_hz, "peak": best_p, "points": pts}


# =====================================================================
# 3. CSV-, ORDNER- & VERTEX-FUNKTIONEN (100 % ABWAERTSKOMPATIBEL)
# =====================================================================
def initialisiere_csv():
    if not os.path.exists(CSV_DATEI):
        with open(CSV_DATEI, mode="w", newline="", encoding="utf-8") as f:
            writer = csv.writer(f, delimiter=";")
            writer.writerow(CSV_SPALTEN)


def lade_csv_eintraege():
    initialisiere_csv()
    eintraege = []
    with open(CSV_DATEI, mode="r", encoding="utf-8-sig") as f:
        reader = csv.DictReader(f, delimiter=";")
        for row in reader:
            eintraege.append({sp: (row.get(sp, "") or "").strip() for sp in CSV_SPALTEN})
    return eintraege


def speichere_csv_eintraege(eintraege):
    with open(CSV_DATEI, mode="w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=CSV_SPALTEN, delimiter=";")
        writer.writeheader()
        for eintrag in eintraege:
            writer.writerow({sp: str(eintrag.get(sp, "")).strip() for sp in CSV_SPALTEN})


def _bereinige_relativpfad(teil):
    teil = (teil or "").strip().replace("/", os.sep).replace("\\", os.sep)
    teile = [p for p in teil.split(os.sep) if p and p not in (".", "..")]
    return os.sep.join(teile)


def berechne_unterordner_pfad(ordner_name, bezugsordner_name):
    ziel = PROJEKT_BASIS
    sicher_bezug = _bereinige_relativpfad(bezugsordner_name)
    sicher_ordner = _bereinige_relativpfad(ordner_name)
    if sicher_bezug:
        ziel = os.path.join(ziel, sicher_bezug)
    if sicher_ordner:
        ziel = os.path.join(ziel, sicher_ordner)
    return ziel


def lege_ordner_struktur_an(ordner_name, bezugsordner_name):
    ziel = berechne_unterordner_pfad(ordner_name, bezugsordner_name)
    if ziel != PROJEKT_BASIS:
        os.makedirs(ziel, exist_ok=True)
    return ziel


def liste_vorhandene_unterordner():
    ordner_liste = []
    for wurzel, verzeichnisse, _ in os.walk(PROJEKT_BASIS):
        verzeichnisse[:] = [d for d in verzeichnisse if not d.startswith(".") and d != "__pycache__"]
        for d in sorted(verzeichnisse):
            rel = os.path.relpath(os.path.join(wurzel, d), PROJEKT_BASIS).replace("\\", "/")
            ordner_liste.append(rel)
    return ordner_liste


def _erstelle_ssl_kontext():
    try:
        import certifi
        return ssl.create_default_context(cafile=certifi.where())
    except Exception:
        return ssl.create_default_context()


def _frage_ki_rest_direkt(prompt_text):
    letzter_fehler = ""
    ssl_ctx = _erstelle_ssl_kontext()
    payload = json.dumps(
        {
            "contents": [{"role": "user", "parts": [{"text": prompt_text}]}],
            "generationConfig": {"temperature": 0.2},
        }
    ).encode("utf-8")

    for modell in MODELL_LISTE:
        for api_ver in ("v1", "v1beta1"):
            url = (
                f"https://aiplatform.googleapis.com/{api_ver}/publishers/google/models/"
                f"{modell}:generateContent"
            )
            req = urllib.request.Request(
                url,
                data=payload,
                headers={
                    "Content-Type": "application/json",
                    "x-goog-api-key": MEIN_API_KEY,
                },
                method="POST",
            )
            try:
                with urllib.request.urlopen(req, timeout=45, context=ssl_ctx) as resp:
                    daten = json.loads(resp.read().decode("utf-8"))
                    kandidaten = daten.get("candidates") or []
                    if kandidaten:
                        teile = kandidaten[0].get("content", {}).get("parts") or []
                        texte = [t.get("text", "") for t in teile if t.get("text")]
                        if texte:
                            return "\n".join(texte).strip()
            except urllib.error.HTTPError as he:
                try:
                    err_body = he.read().decode("utf-8", errors="replace")[:300]
                except Exception:
                    err_body = str(he)
                letzter_fehler = f"{modell} ({api_ver}): HTTP {he.code} - {err_body}"
            except Exception as e:
                letzter_fehler = f"{modell} ({api_ver}): {e}"
        time.sleep(0.3)
    return f"Fehler bei Vertex-Anfrage: {letzter_fehler}"


def frage_ki(prompt_text):
    if client is not None and GENAI_VERFUEGBAR:
        konfig = types.GenerateContentConfig(temperature=0.2, response_mime_type="text/plain")
        for modell in MODELL_LISTE:
            try:
                res = client.models.generate_content(
                    model=modell,
                    contents=prompt_text,
                    config=konfig,
                )
                if res and res.text:
                    return res.text.strip()
            except Exception as e:
                print(f"[Websocket-Vertex | Modellwechsel nach Fehler bei {modell}: {e}]")
                time.sleep(0.4)
    return _frage_ki_rest_direkt(prompt_text)


# =====================================================================
# 4. MOSQUITTO-MITLESER & SUBPROZESS-TERMINAL-RUNNER (`python -B`)
# =====================================================================
VERBUNDENE_CLIENTS = set()
MAIN_ASYNC_LOOP: asyncio.AbstractEventLoop | None = None
AKTIVER_PROZESS_LOCK = threading.Lock()
AKTIVER_PROZESS: subprocess.Popen | None = None


def _mqtt_enc_varlen(n: int) -> bytes:
    out = bytearray()
    x = int(n)
    while True:
        d = x % 128
        x //= 128
        if x > 0:
            d |= 0x80
        out.append(d)
        if x == 0:
            break
    return bytes(out)


def _mqtt_enc_str(s: str) -> bytes:
    b = s.encode("utf-8")
    return struct.pack("!H", len(b)) + b


def _mqtt_recv_exact(sock: socket.socket, n: int) -> bytes:
    buf = bytearray()
    while len(buf) < n:
        ch = sock.recv(n - len(buf))
        if not ch:
            raise ConnectionError("MQTT getrennt")
        buf.extend(ch)
    return bytes(buf)


def _mqtt_recv_pkt(sock: socket.socket) -> tuple[int, bytes]:
    b0 = _mqtt_recv_exact(sock, 1)[0]
    mult, rem = 1, 0
    while True:
        d = _mqtt_recv_exact(sock, 1)[0]
        rem += (d & 0x7F) * mult
        if (d & 0x80) == 0:
            break
        mult *= 128
    body = _mqtt_recv_exact(sock, rem) if rem > 0 else b""
    return b0, body


class CockpitMqttListener:
    """Optionaler Hintergrund-Abonnent auf Mosquitto (`cpass/pi5/#` & `cpass/pluto/ao_rf`)."""

    def __init__(self):
        self._sock: socket.socket | None = None
        self._stop = threading.Event()
        self._thr: threading.Thread | None = None
        self._tx_lock = threading.Lock()

    def connect(self, host: str = "127.0.0.1", port: int = 1883) -> tuple[bool, str]:
        self.close()
        try:
            sock = socket.create_connection((host, int(port)), timeout=2.2)
            sock.settimeout(2.2)
            cid = f"opal314-cockpit-{os.getpid()}-{int(time.time()*1000)%99999}"
            vh = _mqtt_enc_str("MQTT") + bytes([0x04, 0x02]) + struct.pack("!H", 60)
            pl = _mqtt_enc_str(cid)
            sock.sendall(bytes([0x10]) + _mqtt_enc_varlen(len(vh) + len(pl)) + vh + pl)
            b0, ack = _mqtt_recv_pkt(sock)
            if (b0 & 0xF0) != 0x20 or len(ack) < 2 or ack[1] != 0:
                sock.close()
                return False, "MQTT CONNACK abgelehnt."

            sub = (
                struct.pack("!H", 1)
                + _mqtt_enc_str("cpass/pi5/messung") + b"\x00"
                + _mqtt_enc_str("cpass/pi5/checks") + b"\x00"
                + _mqtt_enc_str("cpass/pluto/ao_rf") + b"\x00"
            )
            sock.sendall(bytes([0x82]) + _mqtt_enc_varlen(len(sub)) + sub)
            sock.settimeout(0.5)
            self._sock = sock
            self._stop.clear()
            with LIVE_STATE_LOCK:
                LIVE_INSTRUMENT_STATE["mqtt"].update({
                    "connected": True, "host": host, "port": int(port), "last_error": ""
                })
            self._thr = threading.Thread(target=self._loop, daemon=True)
            self._thr.start()
            return True, f"Verbunden mit Mosquitto {host}:{port}"
        except Exception as exc:
            with LIVE_STATE_LOCK:
                LIVE_INSTRUMENT_STATE["mqtt"].update({
                    "connected": False, "host": host, "port": int(port), "last_error": str(exc)
                })
            return False, str(exc)

    def publish_json(self, topic: str, obj: dict) -> bool:
        if self._sock is None:
            return False
        tb = _mqtt_enc_str(topic)
        pb = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        pkt = bytes([0x30]) + _mqtt_enc_varlen(len(tb) + len(pb)) + tb + pb
        with self._tx_lock:
            try:
                self._sock.sendall(pkt)
                return True
            except Exception:
                return False

    def _loop(self):
        t_ping = time.monotonic()
        while not self._stop.is_set() and self._sock is not None:
            try:
                b0, body = _mqtt_recv_pkt(self._sock)
                if (b0 & 0xF0) == 0x30 and len(body) >= 2:
                    tl = struct.unpack("!H", body[:2])[0]
                    top = body[2:2 + tl].decode("utf-8", errors="replace")
                    raw = body[2 + tl:].decode("utf-8", errors="replace").strip()
                    if raw.startswith("{"):
                        self._on_json(top, json.loads(raw))
            except socket.timeout:
                pass
            except Exception:
                break
            if time.monotonic() - t_ping > 25.0 and self._sock is not None:
                with self._tx_lock:
                    try:
                        self._sock.sendall(b"\xC0\x00")
                    except Exception:
                        break
                t_ping = time.monotonic()
        with LIVE_STATE_LOCK:
            LIVE_INSTRUMENT_STATE["mqtt"]["connected"] = False
        _schedule_broadcast_live()

    def _on_json(self, topic: str, obj: dict):
        now_iso = datetime.datetime.now(datetime.timezone.utc).isoformat()
        with LIVE_STATE_LOCK:
            LIVE_INSTRUMENT_STATE["mqtt"]["packets_rx"] += 1
            LIVE_INSTRUMENT_STATE["last_update_utc"] = now_iso
            if topic.endswith("/messung"):
                _uebernehme_messzyklus_in_state(obj, quelle=f"Mosquitto Live ({topic})")
            elif topic.endswith("/checks"):
                _uebernehme_checks_in_state(obj)
            elif topic.endswith("/ao_rf"):
                f_hz_in = obj.get("freq_hz")
                if f_hz_in is None and obj.get("rf_freq_mhz") is not None:
                    f_hz_in = float(obj["rf_freq_mhz"]) * 1.0e6
                if f_hz_in is not None:
                    LIVE_INSTRUMENT_STATE["ad9833"].update(
                        berechne_ad9833_quarz_antwort(
                            float(f_hz_in),
                            output_stage=LIVE_INSTRUMENT_STATE["ad9833"].get("output_stage", "amp_5x"),
                            waveform=LIVE_INSTRUMENT_STATE["ad9833"].get("waveform", "sine"),
                            enabled=bool(obj.get("active", True)),
                        )
                    )
        _schedule_broadcast_live()

    def close(self):
        self._stop.set()
        if self._thr is not None:
            self._thr.join(timeout=0.6)
            self._thr = None
        if self._sock is not None:
            try:
                self._sock.close()
            except Exception:
                pass
            self._sock = None
        with LIVE_STATE_LOCK:
            LIVE_INSTRUMENT_STATE["mqtt"]["connected"] = False


MQTT_LISTENER = CockpitMqttListener()


def _uebernehme_checks_in_state(chk: dict) -> None:
    m1 = chk.get("1_dunkelfenster_20uF_offset") or chk.get("check_wiring")
    m2 = chk.get("2_unpol_und_coir_thermophase_cal")
    m3 = chk.get("3_dualpol_45_135_spiegeltest")
    m4 = chk.get("4_drift_25pct_und_3p5mA_dc_block")
    if m1:
        LIVE_INSTRUMENT_STATE["checks_4"]["m1_dark"] = bool(m1.get("passed"))
        if "dc_offsets_4ch_mV" in m1:
            LIVE_INSTRUMENT_STATE["dc_offsets_mV"] = list(m1["dc_offsets_4ch_mV"])
    if m2:
        LIVE_INSTRUMENT_STATE["checks_4"]["m2_cal"] = bool(m2.get("passed"))
        bpw = m2.get("bpw34_1f_mV", [0.0, 0.0, 0.0])
        s4v = m2.get("coir_s4_1f_mV", 0.0)
        if len(bpw) == 3:
            LIVE_INSTRUMENT_STATE["ch_mV"] = [float(bpw[0]), float(bpw[1]), float(bpw[2]), float(s4v)]
    if m3:
        LIVE_INSTRUMENT_STATE["checks_4"]["m3_mirror"] = bool(m3.get("passed"))
    if m4:
        LIVE_INSTRUMENT_STATE["checks_4"]["m4_drift"] = bool(m4.get("passed"))


def _uebernehme_messzyklus_in_state(ev: dict, quelle: str = "Pi-5 Lauf") -> None:
    LIVE_INSTRUMENT_STATE["source"] = quelle
    if "mod_freq_hz" in ev:
        LIVE_INSTRUMENT_STATE["mod_freq_hz"] = float(ev["mod_freq_hz"])
    if "preamp_gains_4ch" in ev:
        LIVE_INSTRUMENT_STATE["preamp_gains_4ch"] = list(ev["preamp_gains_4ch"])
    if "rails_norm" in ev:
        LIVE_INSTRUMENT_STATE["rails_norm"] = list(ev["rails_norm"])
    if "stokes_quv" in ev:
        LIVE_INSTRUMENT_STATE["stokes_quv"] = list(ev["stokes_quv"])
    if "g_cal_factor" in ev:
        LIVE_INSTRUMENT_STATE["g_cal_factor"] = float(ev["g_cal_factor"])
    if "decoded_1clock_hw" in ev:
        LIVE_INSTRUMENT_STATE["decoded_1clock_hw"] = str(ev["decoded_1clock_hw"])
    if "concurrence_rank4_wootters" in ev:
        LIVE_INSTRUMENT_STATE["concurrence_rank4_wootters"] = float(ev["concurrence_rank4_wootters"])
    if "bell_fidelities_rank4" in ev:
        LIVE_INSTRUMENT_STATE["bell_fidelities_rank4"] = list(ev["bell_fidelities_rank4"])
    if "sensor_input_1f_uV" in ev and "preamp_gains_4ch" in ev:
        in_uv = ev["sensor_input_1f_uV"]
        gs = ev["preamp_gains_4ch"]
        if len(in_uv) == 4 and len(gs) == 4:
            LIVE_INSTRUMENT_STATE["ch_mV"] = [
                round(float(in_uv[i]) * float(gs[i]) * 1e-3, 3) for i in range(4)
            ]
    elif "coir_ch3_mV" in ev:
        LIVE_INSTRUMENT_STATE["ch_mV"][3] = float(ev["coir_ch3_mV"])


def _lese_pi5_report_datei(pfad: str) -> None:
    if not os.path.isfile(pfad):
        return
    try:
        with open(pfad, "r", encoding="utf-8") as fh:
            rep = json.load(fh)
        with LIVE_STATE_LOCK:
            LIVE_INSTRUMENT_STATE["last_update_utc"] = rep.get("timestamp_utc")
            if "active_backend" in rep:
                LIVE_INSTRUMENT_STATE["backend"] = str(rep["active_backend"])
            if "erstmessungen_4checks" in rep:
                _uebernehme_checks_in_state(rep["erstmessungen_4checks"])
            if "check_wiring_messung1" in rep:
                _uebernehme_checks_in_state({"check_wiring": rep["check_wiring_messung1"]})
            if "letzter_messzyklus" in rep:
                _uebernehme_messzyklus_in_state(
                    rep["letzter_messzyklus"],
                    quelle=f"Pi-5 Bridge ({rep.get('active_backend', 'sim')} @ {rep.get('mod_freq_hz', 1000):.0f} Hz)",
                )
            if "alu_schritt3_newman" in rep:
                LIVE_INSTRUMENT_STATE["alu_newman"] = rep["alu_schritt3_newman"]
    except Exception:
        pass


def baue_status_paket() -> str:
    return json.dumps(
        {
            "typ": "csv_update",
            "projekt_basis": PROJEKT_BASIS,
            "slots_grin_ordner": SLOTS_GRIN_ORDNER,
            "repo_root_ordner": REPO_ROOT_ORDNER,
            "python_exe": sys.executable,
            "csv_pfad": CSV_DATEI,
            "spalten": CSV_SPALTEN,
            "eintraege": lade_csv_eintraege(),
            "unterordner": liste_vorhandene_unterordner(),
            "vertex_bereit": bool(MEIN_API_KEY),
            "presets": [
                {"key": k, "gruppe": v["gruppe"], "titel": v["titel"], "cmd_preview": "p -B " + " ".join(v["args"])}
                for k, v in PRESET_BEFEHLE.items()
            ],
        },
        ensure_ascii=False,
    )


def baue_live_paket() -> str:
    with LIVE_STATE_LOCK:
        snap = json.loads(json.dumps(LIVE_INSTRUMENT_STATE, ensure_ascii=False))
    return json.dumps({"typ": "live_4rail", "state": snap}, ensure_ascii=False)


async def _broadcast_raw(text: str):
    if not VERBUNDENE_CLIENTS:
        return
    await asyncio.gather(
        *(ws.send(text) for ws in list(VERBUNDENE_CLIENTS)),
        return_exceptions=True,
    )


def _schedule_broadcast_raw(text: str):
    if MAIN_ASYNC_LOOP is not None and not MAIN_ASYNC_LOOP.is_closed():
        asyncio.run_coroutine_threadsafe(_broadcast_raw(text), MAIN_ASYNC_LOOP)


def _schedule_broadcast_live():
    _schedule_broadcast_raw(baue_live_paket())


async def broadcast_csv_status():
    await _broadcast_raw(baue_status_paket())


def _starte_subprozess_im_hintergrund(cmd_args: list[str], cwd_dir: str, label: str, parse_report: str = ""):
    def _worker():
        global AKTIVER_PROZESS
        with AKTIVER_PROZESS_LOCK:
            if AKTIVER_PROZESS is not None and AKTIVER_PROZESS.poll() is None:
                _schedule_broadcast_raw(json.dumps({
                    "typ": "terminal_zeile",
                    "zeile": "[HINWEIS] Es laeuft bereits ein Befehl. Bitte warten oder 'Stopp' klicken.",
                    "status": "busy",
                }))
                return
            voll_cmd = [sys.executable, "-B"] + list(cmd_args)
            env = dict(os.environ)
            env["PYTHONDONTWRITEBYTECODE"] = "1"
            env["PYTHONIOENCODING"] = "utf-8"
            _schedule_broadcast_raw(json.dumps({
                "typ": "terminal_zeile",
                "zeile": f"\n$ ({cwd_dir}) > p -B {' '.join(cmd_args)}",
                "status": "running",
                "label": label,
            }))
            try:
                proc = subprocess.Popen(
                    voll_cmd,
                    cwd=cwd_dir,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    env=env,
                )
                AKTIVER_PROZESS = proc
            except Exception as exc:
                _schedule_broadcast_raw(json.dumps({
                    "typ": "terminal_zeile",
                    "zeile": f"[START-FEHLER] {exc}",
                    "status": "error",
                }))
                return

        try:
            assert proc.stdout is not None
            for line in proc.stdout:
                _schedule_broadcast_raw(json.dumps({
                    "typ": "terminal_zeile",
                    "zeile": line.rstrip("\r\n"),
                    "status": "running",
                }))
            rc = proc.wait()
        finally:
            with AKTIVER_PROZESS_LOCK:
                if AKTIVER_PROZESS is proc:
                    AKTIVER_PROZESS = None

        if parse_report:
            rep_full = os.path.join(cwd_dir, parse_report)
            _lese_pi5_report_datei(rep_full)
            try:
                if os.path.isfile(rep_full) and parse_report.startswith("_cockpit_"):
                    os.remove(rep_full)
            except OSError:
                pass
            _schedule_broadcast_live()

        _schedule_broadcast_raw(json.dumps({
            "typ": "terminal_zeile",
            "zeile": f"[BEENDET mit Exit-Code {rc}]",
            "status": "ok" if rc == 0 else "error",
            "exit_code": rc,
        }))

    threading.Thread(target=_worker, daemon=True).start()


def oeffne_zweites_windows_terminal(ziel_ordner: str) -> tuple[bool, str]:
    """
    Oeffnet unter Windows ein echtes, zweites `cmd.exe`-Fenster direkt in
    `slots\\grin_faser` mit voreingestelltem `WPy64`-Python-Pfad und `p`-Makro
    (`p ...` ruft automatisch `python.exe -B ...` auf).
    """
    py_exe = sys.executable
    py_dir = os.path.dirname(py_exe)
    scripts_dir = os.path.join(py_dir, "Scripts")
    if sys.platform != "win32":
        return False, f"Zweites Windows-Terminal ist nur unter Windows verfuegbar (Ordner: {ziel_ordner})."
    try:
        init_cmd = (
            f'title BLACK OPAL 3.14 - Terminal (slots\\grin_faser) && '
            f'set "PATH={py_dir};{scripts_dir};%PATH%" && '
            f'set "PYTHONDONTWRITEBYTECODE=1" && '
            f'doskey p="{py_exe}" -B $* && '
            f'echo ====================================================================== && '
            f'echo  BLACK OPAL 3.14 - Zweites Terminal bereit (p = python -B) && '
            f'echo  Ordner : {ziel_ordner} && '
            f'echo  Python : {py_exe} && '
            f'echo ====================================================================== '
        )
        subprocess.Popen(
            ["cmd.exe", "/K", init_cmd],
            cwd=ziel_ordner,
            creationflags=getattr(subprocess, "CREATE_NEW_CONSOLE", 0x00000010),
        )
        return True, f"Zweites Windows-Terminal in {ziel_ordner} geoeffnet."
    except Exception as exc:
        return False, str(exc)


# =====================================================================
# 5. WEBSOCKET-NACHRICHTENVERARBEITUNG
# =====================================================================
def _zerlege_sicheren_custom_befehl(cmd_txt: str) -> tuple[list[str], str]:
    """Erlaubt im eingebetteten Terminal nur sichere `p` / `python` `.py`-Aufrufe."""
    roh = cmd_txt.strip()
    if not roh:
        raise ValueError("Leerer Befehl.")
    import shlex
    teile = shlex.split(roh, posix=(sys.platform != "win32"))
    if teile[0].lower() in ("p", "python", "python3", "python.exe"):
        teile = teile[1:]
    while teile and teile[0] == "-B":
        teile = teile[1:]
    if not teile or not teile[0].endswith(".py"):
        raise ValueError("Bitte ein Python-Skript angeben (z. B. `p -B pi5_4rail_lockin_bridge.py --check-wiring`).")
    skript = teile[0]
    if os.path.isfile(os.path.join(SLOTS_GRIN_ORDNER, skript)):
        return teile, SLOTS_GRIN_ORDNER
    if os.path.isfile(os.path.join(REPO_ROOT_ORDNER, skript)):
        return teile, REPO_ROOT_ORDNER
    raise FileNotFoundError(f"Skript '{skript}' weder in {SLOTS_GRIN_ORDNER} noch in {REPO_ROOT_ORDNER} gefunden.")


async def verarbeite_ws_nachricht(websocket, roh_msg):
    try:
        daten = json.loads(roh_msg)
    except json.JSONDecodeError:
        await websocket.send(json.dumps({"typ": "fehler", "meldung": "Ungueltiges JSON empfangen."}))
        return

    aktion = daten.get("aktion", "")

    if aktion == "lade_csv":
        await websocket.send(baue_status_paket())
        await websocket.send(baue_live_paket())

    elif aktion == "set_ad9833":
        freq_hz = float(daten.get("freq_hz", 143_000.0))
        waveform = str(daten.get("waveform", "sine"))
        out_stage = str(daten.get("output_stage", "amp_5x"))
        enabled = bool(daten.get("enabled", True))
        opal_deg = float(daten.get("opal_angle_deg", 45.0))
        opal_note = str(daten.get("opal_note", "")).strip()

        res_ad = berechne_ad9833_quarz_antwort(freq_hz, output_stage=out_stage, waveform=waveform, enabled=enabled)
        with LIVE_STATE_LOCK:
            LIVE_INSTRUMENT_STATE["ad9833"].update(res_ad)
            LIVE_INSTRUMENT_STATE["opal_angle_deg"] = opal_deg
            if opal_note:
                LIVE_INSTRUMENT_STATE["opal_note"] = opal_note
            LIVE_INSTRUMENT_STATE["last_update_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()

        # Falls Mosquitto verbunden ist, gleichzeitig auf den offenen Akusto-Kanal publizieren:
        MQTT_LISTENER.publish_json(
            "cpass/pluto/ao_rf",
            {
                "active": enabled,
                "rf_freq_mhz": round(res_ad["freq_hz"] / 1e6, 6),
                "freq_hz": res_ad["freq_hz"],
                "vpp_V": res_ad["vpp_est_V"],
                "mode": f"ad9833_copper_x_edge_{waveform}",
                "spi_words_hex": res_ad["spi_words_hex"],
            },
        )
        await _broadcast_raw(baue_live_paket())

    elif aktion == "sweep_ad9833":
        center = float(daten.get("center_hz", 143_000.0))
        span = float(daten.get("span_hz", 240.0))
        sw = berechne_ad9833_sweep_kurve(center_hz=center, span_hz=span)
        await websocket.send(json.dumps({"typ": "ad9833_sweep", "sweep": sw}, ensure_ascii=False))

    elif aktion == "mqtt_verbinden":
        host = str(daten.get("host", "127.0.0.1")).strip() or "127.0.0.1"
        port = int(daten.get("port", 1883))
        ok, info = await asyncio.to_thread(MQTT_LISTENER.connect, host, port)
        await _broadcast_raw(baue_live_paket())
        await websocket.send(json.dumps({
            "typ": "terminal_zeile",
            "zeile": f"[MOSQUITTO] {info}",
            "status": "ok" if ok else "error",
        }))

    elif aktion == "mqtt_trennen":
        await asyncio.to_thread(MQTT_LISTENER.close)
        await _broadcast_raw(baue_live_paket())

    elif aktion == "start_preset":
        pkey = str(daten.get("preset", ""))
        if pkey not in PRESET_BEFEHLE:
            await websocket.send(json.dumps({"typ": "fehler", "meldung": f"Unbekanntes Preset: {pkey}"}))
            return
        pr = PRESET_BEFEHLE[pkey]
        cwd_use = SLOTS_GRIN_ORDNER if pr["cwd"] == "grin" else REPO_ROOT_ORDNER
        rep_name = "_cockpit_last_pi5_report.json" if "--report-out" in pr["args"] else ""
        _starte_subprozess_im_hintergrund(pr["args"], cwd_use, pr["titel"], parse_report=rep_name)

    elif aktion == "start_custom_cmd":
        cmd_str = str(daten.get("cmd", ""))
        try:
            args_list, cwd_use = _zerlege_sicheren_custom_befehl(cmd_str)
        except Exception as exc:
            await websocket.send(json.dumps({"typ": "fehler", "meldung": str(exc)}))
            return
        rep_c = "_cockpit_last_pi5_report.json" if "_cockpit_last_pi5_report.json" in args_list else ""
        _starte_subprozess_im_hintergrund(args_list, cwd_use, cmd_str, parse_report=rep_c)

    elif aktion == "stop_prozess":
        with AKTIVER_PROZESS_LOCK:
            if AKTIVER_PROZESS is not None and AKTIVER_PROZESS.poll() is None:
                AKTIVER_PROZESS.terminate()
                await websocket.send(json.dumps({
                    "typ": "terminal_zeile",
                    "zeile": "[STOPP] Laufender Prozess wurde beendet.",
                    "status": "error",
                }))

    elif aktion == "oeffne_zweites_cmd":
        ok, meldung = oeffne_zweites_windows_terminal(SLOTS_GRIN_ORDNER)
        await websocket.send(json.dumps({
            "typ": "terminal_zeile",
            "zeile": f"[2. TERMINAL] {meldung}",
            "status": "ok" if ok else "error",
        }))

    elif aktion == "oeffne_grin_ordner":
        if hasattr(os, "startfile"):
            os.startfile(SLOTS_GRIN_ORDNER)

    elif aktion == "hinzufuegen":
        neu = daten.get("eintrag", {})
        zeile = {sp: str(neu.get(sp, "")).strip() for sp in CSV_SPALTEN}
        eintraege = lade_csv_eintraege()
        eintraege.append(zeile)
        speichere_csv_eintraege(eintraege)
        if daten.get("ordner_erstellen", True):
            lege_ordner_struktur_an(zeile["Ordner"], zeile["Bezugsordner"])
        await broadcast_csv_status()

    elif aktion == "aktualisieren":
        idx = int(daten.get("index", -1))
        neu = daten.get("eintrag", {})
        eintraege = lade_csv_eintraege()
        if 0 <= idx < len(eintraege):
            zeile = {sp: str(neu.get(sp, "")).strip() for sp in CSV_SPALTEN}
            eintraege[idx] = zeile
            speichere_csv_eintraege(eintraege)
            if daten.get("ordner_erstellen", True):
                lege_ordner_struktur_an(zeile["Ordner"], zeile["Bezugsordner"])
            await broadcast_csv_status()

    elif aktion == "loeschen":
        idx = int(daten.get("index", -1))
        eintraege = lade_csv_eintraege()
        if 0 <= idx < len(eintraege):
            eintraege.pop(idx)
            speichere_csv_eintraege(eintraege)
            await broadcast_csv_status()

    elif aktion == "oeffne_ordner":
        idx = int(daten.get("index", -1))
        eintraege = lade_csv_eintraege()
        if 0 <= idx < len(eintraege):
            z = eintraege[idx]
            ziel = lege_ordner_struktur_an(z["Ordner"], z["Bezugsordner"])
        else:
            ziel = PROJEKT_BASIS
        if hasattr(os, "startfile"):
            os.startfile(ziel)
        await broadcast_csv_status()

    elif aktion == "ki_frage":
        frage = str(daten.get("frage", "")).strip()
        if not frage:
            return
        eintraege = lade_csv_eintraege()
        with LIVE_STATE_LOCK:
            live_ctx = json.dumps(LIVE_INSTRUMENT_STATE, ensure_ascii=False, indent=2)
        csv_kontext = json.dumps(eintraege, ensure_ascii=False, indent=2)
        voll_prompt = (
            f"Arbeitsverzeichnis: {SLOTS_GRIN_ORDNER}\n"
            "Projekt: BLACK OPAL 3.14 (OPAL-314-A) - 4-Schienen-Lock-in (3x BPW 34 S + 1x Co/Ir auf "
            "20x20x0,5 mm Z-Cut-Quarz unter 5-mm-PCX-Linse, 5 V USB-C -> +-5 V LDO, ADS131M04 24-Bit-ADC, "
            "1 kHz MOSFET-Laser LDM-10-650-M.1, AD9833 DDS mit 2 Kupferband-Streifen an den X-Kanten).\n\n"
            f"Aktueller Live-Mess- & AD9833-Zustand:\n{live_ctx}\n\n"
            f"Quellen-CSV:\n{csv_kontext}\n\n"
            f"Nutzer-Anfrage:\n{frage}"
        )
        antwort = await asyncio.to_thread(frage_ki, voll_prompt)
        await websocket.send(
            json.dumps({"typ": "ki_antwort", "frage": frage, "antwort": antwort}, ensure_ascii=False)
        )
    else:
        await websocket.send(json.dumps({"typ": "fehler", "meldung": f"Unbekannte Aktion: {aktion}"}))


class _StdlibWebSocketVerbindung:
    def __init__(self, reader, writer):
        self.reader = reader
        self.writer = writer

    async def send(self, text):
        daten = text.encode("utf-8")
        laenge = len(daten)
        if laenge < 126:
            kopf = struct.pack("!BB", 0x81, laenge)
        elif laenge < 65536:
            kopf = struct.pack("!BBH", 0x81, 126, laenge)
        else:
            kopf = struct.pack("!BBQ", 0x81, 127, laenge)
        self.writer.write(kopf + daten)
        await self.writer.drain()

    async def empfange_frame(self):
        fragmente = bytearray()
        while True:
            kopf = await self.reader.readexactly(2)
            fin = (kopf[0] & 0x80) != 0
            opcode = kopf[0] & 0x0F
            maskiert = (kopf[1] & 0x80) != 0
            laenge = kopf[1] & 0x7F
            if laenge == 126:
                (laenge,) = struct.unpack("!H", await self.reader.readexactly(2))
            elif laenge == 127:
                (laenge,) = struct.unpack("!Q", await self.reader.readexactly(8))
            maske = await self.reader.readexactly(4) if maskiert else None
            nutzdaten = await self.reader.readexactly(laenge)
            if maske:
                nutzdaten = bytes(b ^ maske[i & 3] for i, b in enumerate(nutzdaten))

            if opcode == 0x8:
                try:
                    self.writer.write(b"\x88\x00")
                    await self.writer.drain()
                except Exception:
                    pass
                return None
            if opcode == 0x9:
                self.writer.write(struct.pack("!BB", 0x8A, len(nutzdaten)) + nutzdaten)
                await self.writer.drain()
                continue
            if opcode == 0xA:
                continue

            fragmente.extend(nutzdaten)
            if fin:
                return fragmente.decode("utf-8", errors="replace")


async def _stdlib_ws_client_handler(reader, writer):
    try:
        kopf_bytes = await reader.readuntil(b"\r\n\r\n")
        kopf_zeilen = kopf_bytes.decode("latin-1").split("\r\n")
        ws_key = ""
        for z in kopf_zeilen[1:]:
            if ":" in z:
                k, v = z.split(":", 1)
                if k.strip().lower() == "sec-websocket-key":
                    ws_key = v.strip()
                    break
        if not ws_key:
            writer.close()
            return

        guid = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"
        accept = base64.b64encode(hashlib.sha1((ws_key + guid).encode("ascii")).digest()).decode("ascii")
        antwort = (
            "HTTP/1.1 101 Switching Protocols\r\n"
            "Upgrade: websocket\r\n"
            "Connection: Upgrade\r\n"
            f"Sec-WebSocket-Accept: {accept}\r\n\r\n"
        )
        writer.write(antwort.encode("ascii"))
        await writer.drain()

        ws = _StdlibWebSocketVerbindung(reader, writer)
        VERBUNDENE_CLIENTS.add(ws)
        try:
            await ws.send(baue_status_paket())
            await ws.send(baue_live_paket())
            while True:
                nachricht = await ws.empfange_frame()
                if nachricht is None:
                    break
                await verarbeite_ws_nachricht(ws, nachricht)
        finally:
            VERBUNDENE_CLIENTS.discard(ws)
    except (asyncio.IncompleteReadError, ConnectionError):
        pass
    finally:
        try:
            writer.close()
        except Exception:
            pass


# =====================================================================
# 6. NEUES 3-ZONEN-LABOR-INTERFACE (http://127.0.0.1:8766)
# =====================================================================
HTML_COCKPIT = r"""<!DOCTYPE html>
<html lang="de">
<head>
<meta charset="UTF-8">
<title>BLACK OPAL 3.14 — 4-Schienen, AD9833 & Terminal-Cockpit</title>
<style>
  :root {
    --bg: #070d19;
    --panel: #0f192d;
    --panel2: #15223c;
    --border: #25385c;
    --cyan: #00f5d4;
    --blue: #38bdf8;
    --gold: #ffd166;
    --pink: #f72585;
    --green: #4ade80;
    --text: #e2e8f0;
    --muted: #94a3b8;
  }
  * { box-sizing: border-box; }
  body {
    font-family: "Segoe UI", system-ui, -apple-system, sans-serif;
    background: radial-gradient(circle at top right, #13203b 0%, var(--bg) 55%);
    color: var(--text);
    margin: 0;
    padding: 16px 20px 28px;
  }
  .topbar {
    display: flex; justify-content: space-between; align-items: center;
    background: var(--panel); border: 1px solid var(--border);
    border-radius: 10px; padding: 12px 16px; margin-bottom: 14px;
    flex-wrap: wrap; gap: 10px;
  }
  .brand-title {
    display: flex; align-items: center; gap: 10px;
  }
  .opal-dot {
    width: 14px; height: 14px; border-radius: 50%;
    background: conic-gradient(#00f5d4, #f72585, #ffd166, #38bdf8, #00f5d4);
    box-shadow: 0 0 10px rgba(0, 245, 212, 0.7);
  }
  .brand-title h1 { margin: 0; font-size: 1.15rem; letter-spacing: 0.4px; color: #f8fafc; }
  .subline { font-size: 0.78rem; color: var(--muted); margin-top: 2px; font-family: Consolas, monospace; }
  .badges { display: flex; gap: 7px; align-items: center; flex-wrap: wrap; }
  .badge {
    padding: 4px 10px; border-radius: 999px; font-size: 0.77rem; font-weight: 600;
    font-family: Consolas, monospace; border: 1px solid transparent;
  }
  .ok { background: rgba(16, 185, 129, 0.16); color: #6ee7b7; border-color: rgba(16, 185, 129, 0.4); }
  .warn { background: rgba(245, 158, 11, 0.16); color: #fcd34d; border-color: rgba(245, 158, 11, 0.4); }
  .err { background: rgba(239, 68, 68, 0.18); color: #fca5a5; border-color: rgba(239, 68, 68, 0.45); }
  .info { background: rgba(56, 189, 248, 0.14); color: #7dd3fc; border-color: rgba(56, 189, 248, 0.35); }

  button {
    background: #1d4ed8; color: #fff; border: 1px solid #3b82f6;
    padding: 7px 12px; border-radius: 7px; cursor: pointer;
    font-weight: 600; font-size: 0.82rem; transition: 0.15s;
  }
  button:hover { background: #2563eb; transform: translateY(-1px); }
  button.cyan { background: #0f766e; border-color: #14b8a6; color: #ecfeff; }
  button.cyan:hover { background: #0d9488; }
  button.gold { background: #92400e; border-color: #f59e0b; color: #fef3c7; }
  button.gold:hover { background: #b45309; }
  button.sec { background: #1e293b; border-color: #334155; color: #cbd5e1; }
  button.sec:hover { background: #334155; }
  button.del { background: #991b1b; border-color: #ef4444; color: #fee2e2; }
  button.del:hover { background: #b91c1c; }

  input[type="text"], input[type="number"], select, textarea {
    background: #081020; border: 1px solid var(--border); color: #f8fafc;
    padding: 6px 9px; border-radius: 6px; font-size: 0.84rem;
    font-family: Consolas, monospace;
  }

  /* ZONE 1: 2-Spalten-Hauptinstrument */
  .zone1-grid {
    display: grid; grid-template-columns: 1.25fr 1fr; gap: 14px; margin-bottom: 14px;
  }
  @media (max-width: 1100px) { .zone1-grid { grid-template-columns: 1fr; } }

  .card {
    background: var(--panel); border: 1px solid var(--border);
    border-radius: 10px; padding: 14px 16px;
  }
  .card-hdr {
    display: flex; justify-content: space-between; align-items: center;
    border-bottom: 1px solid rgba(37, 56, 92, 0.7); padding-bottom: 8px; margin-bottom: 11px;
    flex-wrap: wrap; gap: 8px;
  }
  .card-hdr h2 {
    margin: 0; font-size: 0.96rem; color: var(--cyan); letter-spacing: 0.3px;
  }

  /* 4-Schienen Live-Balken */
  .rail-row {
    background: #091122; border: 1px solid #1d2d4d; border-radius: 8px;
    padding: 8px 10px; margin-bottom: 8px;
  }
  .rail-top {
    display: flex; justify-content: space-between; font-size: 0.8rem;
    font-family: Consolas, monospace; margin-bottom: 5px;
  }
  .bar-bg {
    height: 10px; background: #131f38; border-radius: 999px; overflow: hidden;
  }
  .bar-fill {
    height: 100%; width: 0%; border-radius: 999px; transition: width 0.25s ease;
  }
  .kpi-strip {
    display: grid; grid-template-columns: repeat(4, 1fr); gap: 8px; margin-top: 10px;
  }
  .kpi {
    background: #091122; border: 1px solid #1e3154; border-radius: 7px; padding: 7px 9px;
  }
  .kpi .lbl { font-size: 0.7rem; color: var(--muted); }
  .kpi .val { font-size: 0.92rem; font-weight: 700; font-family: Consolas, monospace; color: var(--gold); margin-top: 2px; }

  .checks-bar {
    display: grid; grid-template-columns: repeat(4, 1fr); gap: 7px; margin-top: 10px;
  }
  .chk-pill {
    font-size: 0.74rem; font-family: Consolas, monospace; text-align: center;
    padding: 5px 6px; border-radius: 6px; background: #0a1326; border: 1px solid #223559; color: var(--muted);
  }
  .chk-pill.pass { border-color: #10b981; color: #6ee7b7; background: rgba(16, 185, 129, 0.12); }
  .chk-pill.fail { border-color: #ef4444; color: #fca5a5; background: rgba(239, 68, 68, 0.15); }

  /* AD9833 + Kupferband Box */
  .ad-grid {
    display: grid; grid-template-columns: 1.2fr 0.9fr 0.9fr; gap: 8px; margin-bottom: 9px;
  }
  .preset-chips { display: flex; gap: 6px; flex-wrap: wrap; margin-bottom: 9px; }
  .chip {
    font-size: 0.74rem; padding: 4px 8px; border-radius: 6px;
    background: #13223f; border: 1px solid #2c4470; color: #bae6fd; cursor: pointer;
    font-family: Consolas, monospace;
  }
  .chip:hover { background: #1e3a6e; border-color: var(--cyan); }
  canvas.plot {
    width: 100%; height: 112px; background: #060b16;
    border: 1px solid #1e3154; border-radius: 7px; display: block; margin-top: 6px;
  }

  /* ZONE 2: Terminal-Dock in 3 optisch getrennten Funktions-Ebenen */
  .ebenen-flow {
    display: flex; align-items: center; gap: 8px; flex-wrap: wrap;
    font-size: 0.74rem; color: var(--muted); font-family: Consolas, monospace;
    background: #081020; border: 1px solid #1b2c4d; border-radius: 7px;
    padding: 6px 10px; margin-bottom: 10px;
  }
  .ebenen-flow .ef-step {
    display: inline-flex; align-items: center; gap: 5px; font-weight: 600;
  }
  .cmd-groups {
    display: grid; grid-template-columns: repeat(3, 1fr); gap: 11px; margin-bottom: 11px;
    align-items: stretch;
  }
  @media (max-width: 1050px) { .cmd-groups { grid-template-columns: 1fr; } }
  .cmd-box {
    background: #091122; border: 1px solid #1d2f52; border-radius: 9px;
    padding: 10px 11px; display: flex; flex-direction: column;
  }
  .cmd-box.ebene-1 {
    border-top: 3px solid var(--blue);
    background: linear-gradient(180deg, rgba(56, 189, 248, 0.07) 0%, #091122 46px);
  }
  .cmd-box.ebene-2 {
    border-top: 3px solid var(--gold);
    background: linear-gradient(180deg, rgba(255, 209, 102, 0.07) 0%, #091122 46px);
  }
  .cmd-box.ebene-3 {
    border-top: 3px solid var(--cyan);
    background: linear-gradient(180deg, rgba(0, 245, 212, 0.08) 0%, #091122 46px);
  }
  .ebene-top {
    display: flex; justify-content: space-between; align-items: center; gap: 6px; margin-bottom: 4px;
  }
  .ebene-pill {
    font-size: 0.67rem; font-family: Consolas, monospace; font-weight: 700;
    padding: 2px 7px; border-radius: 999px; letter-spacing: 0.3px;
  }
  .ebene-1 .ebene-pill { background: rgba(56, 189, 248, 0.16); color: #7dd3fc; border: 1px solid rgba(56, 189, 248, 0.38); }
  .ebene-2 .ebene-pill { background: rgba(255, 209, 102, 0.15); color: #fde68a; border: 1px solid rgba(255, 209, 102, 0.38); }
  .ebene-3 .ebene-pill { background: rgba(0, 245, 212, 0.15); color: #5eead4; border: 1px solid rgba(0, 245, 212, 0.42); }
  .cmd-box h4 { margin: 0 0 3px 0; font-size: 0.84rem; letter-spacing: 0.2px; }
  .cmd-box.ebene-1 h4 { color: var(--blue); }
  .cmd-box.ebene-2 h4 { color: var(--gold); }
  .cmd-box.ebene-3 h4 { color: var(--cyan); }
  .ebene-sub {
    font-size: 0.72rem; color: var(--muted); line-height: 1.35; margin-bottom: 8px;
    padding-bottom: 7px; border-bottom: 1px solid rgba(37, 56, 92, 0.55);
  }
  .cmd-btn-list { display: flex; flex-direction: column; gap: 6px; }
  .cmd-btn-list button {
    text-align: left; font-size: 0.77rem; padding: 6px 9px;
    display: flex; flex-direction: column; gap: 2px;
  }
  .cmd-btn-list button.eb1-btn { background: #10203a; border-color: #24436e; color: #e0f2fe; }
  .cmd-btn-list button.eb1-btn:hover { background: #163057; border-color: var(--blue); }
  .cmd-btn-list button.eb2-btn { background: #1b1c2e; border-color: #4b4429; color: #fef3c7; }
  .cmd-btn-list button.eb2-btn:hover { background: #2b2938; border-color: var(--gold); }
  .cmd-btn-list button.eb3-btn { background: #0c2b2e; border-color: #155e63; color: #ccfbf1; }
  .cmd-btn-list button.eb3-btn:hover { background: #114247; border-color: var(--cyan); }
  .cmd-btn-list button.eb3-primary { background: #0f766e; border-color: #2dd4bf; color: #f0fdfa; }
  .cmd-btn-list button.eb3-primary:hover { background: #0d9488; }
  .cmd-btn-list button.active-preset {
    box-shadow: 0 0 0 1px #fff, 0 0 10px rgba(0, 245, 212, 0.35);
  }
  .btn-sub {
    font-size: 0.68rem; font-family: Consolas, monospace; opacity: 0.78; font-weight: 400;
  }

  .term-console {
    background: #040811; color: #a7f3d0; font-family: Consolas, "Courier New", monospace;
    font-size: 0.8rem; line-height: 1.42; padding: 11px 13px; border-radius: 8px;
    border: 1px solid #1e3358; height: 220px; overflow-y: auto; white-space: pre-wrap;
  }
  .term-input-row {
    display: flex; gap: 8px; margin-top: 8px; flex-wrap: wrap;
  }
  .term-input-row input { flex: 1; min-width: 240px; }

  /* ZONE 3: Eingeklapptes Extra-Gimmick */
  details.gimmick {
    background: var(--panel); border: 1px dashed #364f7d; border-radius: 10px;
    padding: 10px 16px; margin-top: 14px;
  }
  details.gimmick summary {
    cursor: pointer; font-weight: 700; color: #93c5fd; font-size: 0.9rem;
    padding: 4px 0; user-select: none;
  }
  .csv-grid4 { display: grid; grid-template-columns: repeat(4, 1fr); gap: 8px; margin: 10px 0; }
  table { width: 100%; border-collapse: collapse; margin-top: 8px; font-size: 0.84rem; }
  th, td { text-align: left; padding: 7px 8px; border-bottom: 1px solid #1f2f4d; }
  th { color: #93c5fd; background: #091122; }
  a { color: #38bdf8; word-break: break-all; }
</style>
</head>
<body>

  <!-- KOPFLEISTE -->
  <div class="topbar">
    <div class="brand-title">
      <div class="opal-dot"></div>
      <div>
        <h1>BLACK OPAL 3.14 — 4-Schienen Lock-in, AD9833 Einkristall &amp; Terminal-Cockpit</h1>
        <div class="subline" id="pfadInfo">Initialisiere Arbeitsordner slots\grin_faser ...</div>
      </div>
    </div>
    <div class="badges">
      <span id="wsBadge" class="badge err">WS getrennt</span>
      <span id="mqttBadge" class="badge warn">Mosquitto: Standby</span>
      <span id="adBadge" class="badge info">AD9833: 143.0 kHz (3.0 Vpp)</span>
      <button class="sec" onclick="sende({aktion:'oeffne_grin_ordner'})">Ordner slots\grin_faser</button>
      <button class="gold" onclick="sende({aktion:'oeffne_zweites_cmd'})">&#128468; 2. Windows-Terminal (cmd) oeffnen</button>
    </div>
  </div>

  <!-- ZONE 1: HAUPTINSTRUMENT (4-SCHIENEN LIVE + AD9833 KUPFERBAND-DDS) -->
  <div class="zone1-grid">

    <!-- LINKS: 4-SCHIENEN-LIVE-PEGEL & 4 ERST-MESSUNGEN -->
    <div class="card">
      <div class="card-hdr">
        <h2>1A. Live-Pegel der 4 Kanaele (ADS131M04 24-Bit / 1 kHz MOSFET-Lock-in)</h2>
        <div style="display:flex; gap:6px; flex-wrap:wrap;">
          <button class="cyan" onclick="startPreset('img3_loopback')">&#9654; 4 Erst-Messungen &amp; Loopback testen</button>
          <button class="sec" onclick="startPreset('img3_wiring')">Dunkel-Check</button>
        </div>
      </div>

      <div id="quelleZeile" style="font-size:0.76rem; color:var(--muted); margin-bottom:8px; font-family:Consolas,monospace;">
        Quelle: Bereit
      </div>

      <!-- CH0..CH3 -->
      <div class="rail-row">
        <div class="rail-top">
          <span><b style="color:#38bdf8;">CH0 (S1 | Q1)</b> BPW 34 S Pol 0&deg; (G=251)</span>
          <span id="txtCh0">0.00 mV | Rail: +0.000</span>
        </div>
        <div class="bar-bg"><div id="barCh0" class="bar-fill" style="background:#38bdf8;"></div></div>
      </div>

      <div class="rail-row">
        <div class="rail-top">
          <span><b style="color:#00f5d4;">CH1 (S2 | Q2)</b> BPW 34 S Pol +45&deg; (G=251)</span>
          <span id="txtCh1">0.00 mV | Rail: +0.000</span>
        </div>
        <div class="bar-bg"><div id="barCh1" class="bar-fill" style="background:#00f5d4;"></div></div>
      </div>

      <div class="rail-row">
        <div class="rail-top">
          <span><b style="color:#c084fc;">CH2 (S3 | Q3)</b> BPW 34 S Zirkular &lambda;/4 (G=251)</span>
          <span id="txtCh2">0.00 mV | Rail: +0.000</span>
        </div>
        <div class="bar-bg"><div id="barCh2" class="bar-fill" style="background:#c084fc;"></div></div>
      </div>

      <div class="rail-row" style="border-color:#3b4220;">
        <div class="rail-top">
          <span><b style="color:#ffd166;">CH3 (S4 | Q4)</b> Typ-E (0 mA, 0,08 mm PFA) Z-Cut-Quarz + 5mm-PCX (#8032, G=994.4)</span>
          <span id="txtCh3">0.000 mV | DC_S4: +0.0 mV</span>
        </div>
        <div class="bar-bg"><div id="barCh3" class="bar-fill" style="background:#ffd166;"></div></div>
      </div>

      <div class="kpi-strip">
        <div class="kpi">
          <div class="lbl">Erkannte 1-Takt-Mode (6er Basis)</div>
          <div class="val" id="kpiMode" style="color:var(--cyan);">---</div>
        </div>
        <div class="kpi">
          <div class="lbl">Rang-4 Verschraenkung C_BD</div>
          <div class="val" id="kpiCbd">0.000</div>
        </div>
        <div class="kpi">
          <div class="lbl">S4-Driftfaktor g_cal</div>
          <div class="val" id="kpiGcal">1.000</div>
        </div>
        <div class="kpi">
          <div class="lbl">Newman-R9 (360 Neuronen)</div>
          <div class="val" id="kpiAlu">87.0 ms</div>
        </div>
      </div>

      <div class="checks-bar">
        <div id="chk1" class="chk-pill">1. MOSFET-Dunkel &amp; 20uF</div>
        <div id="chk2" class="chk-pill">2. 5mm-Linsen-Kalib.</div>
        <div id="chk3" class="chk-pill">3. Dualpol 45&deg;/135&deg;</div>
        <div id="chk4" class="chk-pill">4. Drift &amp; 20uF-Block (0mA)</div>
      </div>

      <!-- Mosquitto Direktverbindung zum Raspberry Pi 5 -->
      <div style="display:flex; gap:7px; align-items:center; margin-top:11px; flex-wrap:wrap; font-size:0.78rem;">
        <span style="color:var(--muted);">Mosquitto-Bruecke (Pi 5):</span>
        <input type="text" id="mqttHost" value="127.0.0.1" style="width:125px;" placeholder="Pi-5 IP / 127.0.0.1">
        <input type="number" id="mqttPort" value="1883" style="width:74px;">
        <button class="sec" onclick="verbindeMqtt()">MQTT verbinden</button>
        <button class="sec" onclick="sende({aktion:'mqtt_trennen'})">Trennen</button>
      </div>
    </div>

    <!-- RECHTS: AD9833 EINKRISTALL-DDS (KUPFERBAND -X/+X) & SCHWARZER OPAL 3.14 -->
    <div class="card">
      <div class="card-hdr">
        <h2>1B. AD9833 Einkristall-DDS (2&times; Kupferband an X-Kante) &amp; Opal 3.14</h2>
        <button class="cyan" onclick="startSweep()">Resonanz-Sweep (&plusmn;120 Hz)</button>
      </div>

      <div class="preset-chips">
        <span class="chip" onclick="setzeAdFreq(143000.0)">143.000 kHz (-X/+X Dehnung d11)</span>
        <span class="chip" onclick="setzeAdFreq(95000.0)">95.000 kHz (90&deg; -Y/+Y Scherung d26)</span>
        <span class="chip" onclick="setzeAdFreq(6200.0)">6.200 kHz (Platten-Biegung)</span>
        <span class="chip" onclick="setzeAdFreq(3800000.0)">3.800 MHz (0,5mm Scherung)</span>
        <span class="chip" onclick="setzeAdFreq(6320000.0)">6.320 MHz (0,5mm Dicke)</span>
      </div>

      <div class="ad-grid">
        <div>
          <label style="font-size:0.73rem; color:var(--muted);">AD9833 Frequenz [Hz] (0,093 Hz Schritt)</label>
          <input type="number" id="adFreq" value="143000.0" step="0.1" min="0" max="12500000" style="width:100%;" onchange="sendeAd9833()">
        </div>
        <div>
          <label style="font-size:0.73rem; color:var(--muted);">Wellenform</label>
          <select id="adWave" style="width:100%;" onchange="sendeAd9833()">
            <option value="sine" selected>Sinus (rein)</option>
            <option value="triangle">Dreieck</option>
            <option value="square">Rechteck (MSB)</option>
          </select>
        </div>
        <div>
          <label style="font-size:0.73rem; color:var(--muted);">Ausgang (RBS17222)</label>
          <select id="adOut" style="width:100%;" onchange="sendeAd9833()">
            <option value="amp_5x" selected>5x Amp (~3,0 Vpp / 50&Omega;)</option>
            <option value="raw_0v6">Original (~0,6 Vpp)</option>
          </select>
        </div>
      </div>

      <div id="adReadout" style="background:#091122; border:1px solid #1e3154; border-radius:7px; padding:8px 10px; font-family:Consolas,monospace; font-size:0.77rem; line-height:1.48;">
        Lade AD9833-Parameter ...
      </div>

      <canvas id="sweepCanvas" class="plot" width="520" height="112"></canvas>

      <div style="margin-top:10px; padding-top:9px; border-top:1px solid #1e3154; display:flex; gap:8px; align-items:center; flex-wrap:wrap;">
        <div style="width:110px;">
          <label style="font-size:0.72rem; color:var(--muted);">Opal-Winkel [&deg;]</label>
          <input type="number" id="opalDeg" value="45.0" step="0.5" style="width:100%;" onchange="sendeAd9833()">
        </div>
        <div style="flex:1; min-width:180px;">
          <label style="font-size:0.72rem; color:var(--muted);">Messnotiz Schwarzer Opal (3,14 ct / 0,628 g)</label>
          <input type="text" id="opalNote" value="3,14 ct Schwarzer Opal (45 deg Bragg-Reflexion auf mattschwarzem GS-Plexiglas)" style="width:100%;" onchange="sendeAd9833()">
        </div>
      </div>
    </div>
  </div>

  <!-- ZONE 2: TERMINAL-DOCK IN 3 FUNKTIONS-EBENEN -->
  <div class="card">
    <div class="card-hdr">
      <h2>2. Terminal-Dock &amp; 3-Ebenen-Befehlskette (schreibgeschuetzt mit <code>python -B</code> in <code>slots\grin_faser</code>)</h2>
      <div style="display:flex; gap:7px; flex-wrap:wrap; align-items:center;">
        <span id="aktiverLaufBadge" class="badge info" style="font-size:0.72rem;">Dock bereit</span>
        <button class="sec" onclick="leereKonsole()">Konsole leeren</button>
        <button class="del" onclick="sende({aktion:'stop_prozess'})">&#9632; Prozess stoppen</button>
        <button class="gold" onclick="sende({aktion:'oeffne_zweites_cmd'})">&#128468; Echtes 2. Windows-Terminal darunter oeffnen</button>
      </div>
    </div>

    <div class="ebenen-flow">
      <span class="ef-step" style="color:var(--blue);">[Ebene 1: Hilfsfunktionen &amp; .thy]</span>
      <span>&rarr;</span>
      <span class="ef-step" style="color:var(--gold);">[Ebene 2: Bauteil- &amp; Physik-Checks (Schritt-1-Bus)]</span>
      <span>&rarr;</span>
      <span class="ef-step" style="color:var(--cyan);">[Ebene 3: Laufende Messung (1 kHz Lock-in, AD9833 &amp; MQTT)]</span>
    </div>

    <div class="cmd-groups">
      <!-- EBENE 1 -->
      <div class="cmd-box ebene-1">
        <div class="ebene-top">
          <span class="ebene-pill">EBENE 1 &middot; FORMALE BASIS</span>
          <span style="font-size:0.68rem; color:var(--muted); font-family:Consolas,monospace;">0-Byte-Touch</span>
        </div>
        <h4>1. Hilfsfunktionen &amp; .thy</h4>
        <div class="ebene-sub">
          Mathematische Zuarbeit (C-Order <code>18&rarr;26</code>, Landauer-G<sub>0</sub>, 33 LG-Moden, ALU) &amp; Isabelle-Pruefung ohne Zeittakt.
        </div>
        <div class="cmd-btn-list">
          <button id="btn_img1_koppel_reg2b_grin" class="eb1-btn" style="border-color:#38bdf8;" title="p -B Koppel_Reg2B_GrinFaser_Gate.py --gate-only (verbindet slots\register_2b_quantenport + slots\grin_faser + Trainings-Backup)" onclick="startPreset('img1_koppel_reg2b_grin')">
            <span>&#9654; Reg2B (C-Order &amp; G<sub>0</sub>) + Saito-GRIN (33/33) Koppel-Gate</span>
            <span class="btn-sub">Koppel_Reg2B_GrinFaser_Gate.py &middot; Slot-Bruecke &amp; Trainings-Backup</span>
          </button>
          <button id="btn_img1_direct650" class="eb1-btn" title="p -B Grin_Faser_Slot_Gate.py --optic-mode direct_650_pcx5mm --gate-only" onclick="startPreset('img1_direct650')">
            <span>&#9654; Optik-Hilfsmodell: 650nm-Roehrchen &amp; 5mm-Linse</span>
            <span class="btn-sub">Grin_Faser_Slot_Gate.py --optic-mode direct_650_pcx5mm</span>
          </button>
          <button id="btn_img1_alu_h4" class="eb1-btn" title="p -B holstermann_4rail_arithmetic.py --gate-only --d-co-nm 0.95" onclick="startPreset('img1_alu_h4')">
            <span>&#9654; 4-Schienen-ALU &amp; Newman-R<sub>9</sub> ReLU (360 Neur.)</span>
            <span class="btn-sub">holstermann_4rail_arithmetic.py --gate-only --d-co-nm 0.95</span>
          </button>
        </div>
      </div>

      <!-- EBENE 2 -->
      <div class="cmd-box ebene-2">
        <div class="ebene-top">
          <span class="ebene-pill">EBENE 2 &middot; EINMAL-ABNAHME</span>
          <span style="font-size:0.68rem; color:var(--muted); font-family:Consolas,monospace;">Sensor &amp; KI</span>
        </div>
        <h4>2. Bauteil- &amp; Physik-Checks</h4>
        <div class="ebene-sub">
          Abnahme des physikalischen 4-Schienen-Messkopfs (Schritt 1), des <code>164.319 B</code>-Kerns sowie PINN &amp; Surrogat.
        </div>
        <div class="cmd-btn-list">
          <button id="btn_img1_strip095" class="eb2-btn" title="p -B co_ir_strip_node_standalone.py --gate-only --d-co-nm 0.95" onclick="startPreset('img1_strip095')">
            <span>&#9654; Schritt-1-Messkopf: 0,95 nm Co / 4,0 nm Ir &amp; Bus</span>
            <span class="btn-sub">co_ir_strip_node_standalone.py --gate-only (0T, 5450:1 DC)</span>
          </button>
          <button id="btn_img2_pruefer13" class="eb2-btn" title="p -B gauge_muon_holstermann_4rail_lab.py --pruefer-only --json-out &quot;&quot;" onclick="startPreset('img2_pruefer13')">
            <span>&#9654; 13-Stufen-Systempruefer (&lt; 1 s, 164.319-B-Kern)</span>
            <span class="btn-sub">gauge_muon_holstermann_4rail_lab.py --pruefer-only</span>
          </button>
          <button id="btn_img2_alu_mbob" class="eb2-btn" title="p -B tensor_mbob_4rail_analyzer.py --gate-only --d-co-nm 0.95" onclick="startPreset('img2_alu_mbob')">
            <span>&#9654; Rang-4-Tensor &amp; 6-Moden-MBOB-Analysator</span>
            <span class="btn-sub">tensor_mbob_4rail_analyzer.py --gate-only --d-co-nm 0.95</span>
          </button>
          <button id="btn_img1_pinn" class="eb2-btn" title="p -B cpass_pinn_heat_ane_4rail.py --json-out pinn_report.json" onclick="startPreset('img1_pinn')">
            <span>&#9654; PINN Waermeglocke &amp; Fokus-Versatz (Beam-Walk dx)</span>
            <span class="btn-sub">cpass_pinn_heat_ane_4rail.py &rarr; pinn_report.json</span>
          </button>
          <button id="btn_img2_surrogate" class="eb2-btn" title="p -B cpass_fast_neural_surrogate_twin.py --json-out surrogate_twin_report.json" onclick="startPreset('img2_surrogate')">
            <span>&#9654; Schnelles NEGF-Surrogat (~1000&times; Speedup, &Delta;<sub>mag</sub>&ge;34)</span>
            <span class="btn-sub">cpass_fast_neural_surrogate_twin.py &rarr; surrogate_report</span>
          </button>
        </div>
      </div>

      <!-- EBENE 3 -->
      <div class="cmd-box ebene-3">
        <div class="ebene-top">
          <span class="ebene-pill">EBENE 3 &middot; TAKTBETRIEB &amp; NETZ</span>
          <span style="font-size:0.68rem; color:var(--cyan); font-family:Consolas,monospace;">Live-&gt;1A</span>
        </div>
        <h4>3. Laufende Messung</h4>
        <div class="ebene-sub">
          Taktet den Schritt-1-Bus fortlaufend mit 1 kHz, regelt <code>g_cal</code> nach, sweept den Quarz und aktualisiert oben Cockpit 1A.
        </div>
        <div class="cmd-btn-list">
          <button id="btn_img3_wiring" class="eb3-btn" title="p -B pi5_4rail_lockin_bridge.py --backend sim --clock-mode mosfet --mod-freq-hz 1000 --check-wiring --strict" onclick="startPreset('img3_wiring')">
            <span>&#9654; Vorstart Messung 1: MOSFET-Dunkel &amp; 20-uF-Check</span>
            <span class="btn-sub">pi5_4rail_lockin_bridge.py --check-wiring (&lt; 60 mV DC)</span>
          </button>
          <button id="btn_img3_loopback" class="eb3-primary" title="p -B pi5_4rail_lockin_bridge.py --run-lab-pruefer --run-4checks --test-mqtt-loopback --cycles 4 --strict" onclick="startPreset('img3_loopback')">
            <span>&#9654; 180&deg;-Kalibrierlauf: 4 Erst-Messungen &amp; Loopback</span>
            <span class="btn-sub">Einzelzustand &middot; Platz-29 10&micro;m-Waechter &rarr; Zone 1A</span>
          </button>
          <button id="btn_img3_opal_5plus1_typ_e" class="eb3-primary" style="border-color:#00f5d4;" title="Obere 90°-Opal-Schleife: Fester Einzelzustand + Platz-29 +-10um-Waechter (<10um -> Zone 1A)" onclick="starteEb3Aktion('opal90')">
            <span>&#9654; 90&deg;-Opal 5+1-Schleife (~1 s): Einzelzustand &amp; Platz 29</span>
            <span class="btn-sub">Typ-E 0 mA &middot; Platz 29 &lt;10&micro;m &rarr; 1A Live-Pegel | &ge;10&micro;m &rarr; 1. Lauf</span>
          </button>
          <div style="display:flex; flex-direction:column; gap:6px; background:#071224; border:1px solid #26436c; border-radius:8px; padding:7px; margin-top:2px;">
            <div style="display:flex; justify-content:space-between; align-items:center; gap:6px;">
              <span id="badgePlatz29Status" style="font-size:0.65rem; color:#93c5fd; font-family:Consolas,monospace;">PLATZ-29-WAECHTER (&plusmn;10&micro;m): BEREIT</span>
              <label style="font-size:0.66rem; color:#cbd5e1; font-family:Consolas,monospace; display:flex; align-items:center; gap:4px;" title="0 oder leer = echte Messung | Zahl != 0 = Test-Versatz in um fuer Platz-29-Waechter">
                dx:<input type="text" id="inTestDxUm" value="0" placeholder="0=live" style="width:46px; padding:2px 4px; font-size:0.71rem; text-align:right;">
              </label>
            </div>
            <div style="display:grid; grid-template-columns:1fr 1.08fr 1fr; gap:5px;">
              <button id="btn_img3_lauf1_0train" class="eb3-btn" style="padding:6px 5px; text-align:center; border-color:#60a5fa;" title="Demux 2 | 1. Lauf: Einziger Lauf MIT 6er-Demo-Wechsel -> stoppt fuer Pause" onclick="starteEb3Aktion('lauf1')">
                <span>&#9654; 1. Lauf</span>
                <span class="btn-sub">6er-Demo &amp; Anker</span>
              </button>
              <button id="btn_img3_min0max_check" class="eb3-btn" style="padding:6px 5px; text-align:center; border-color:#38bdf8;" title="Demux 2 | Mitte: Richtung & [-10 | 0 | +10] um Platz-29-Mittenrahmen -> Pause fuer Handjustage #8032" onclick="starteEb3Aktion('min0max')">
                <span>&#8596; MIN | 0 | MAX</span>
                <span class="btn-sub">Pause / Justage</span>
              </button>
              <button id="btn_img3_lauf2_retract" class="eb3-primary" style="padding:6px 5px; text-align:center; border-color:#4ade80;" title="Demux 2 | 2. Lauf: Fester Einzelzustand in D=30 Retrakt -> direkt fertig -> Wechsel auf Zone 1A!" onclick="starteEb3Aktion('lauf2')">
                <span>&#9654; 2. Lauf</span>
                <span class="btn-sub">Einzelz. &rarr; 1A</span>
              </button>
            </div>
            <div style="display:grid; grid-template-columns:1fr 1fr; gap:5px;">
              <button id="btn_img2_pinn_surrogat" class="eb2-btn" style="padding:6px 7px; text-align:center;" title="Links unten: PINN (650nm Waermeglocke dx) + NEGF-Surrogat mit dieser Abweichung" onclick="starteEb3Aktion('pinn_surr')">
                <span>&#128269; PINN + Surrogat</span>
                <span class="btn-sub">650nm dx &amp; NEGF</span>
              </button>
              <button id="btn_img3_demux_6x4" class="eb3-btn" style="padding:6px 7px; text-align:center; border-color:#ffd166;" title="Rechts unten: Basis-Demux 1 (mit Muon-NS5-Vortrainierung) -> 4x(6x4)=20/20 Bell -> 360 Neur. -> Lab" onclick="startPreset('img3_demux_6x4')">
                <span>&#9733; 6&times;4 Basis-Demux 1</span>
                <span class="btn-sub">Vortrain. &middot; 20/20 &middot; 360N</span>
              </button>
            </div>
          </div>
        </div>
      </div>
    </div>

    <div id="termOut" class="term-console">Bereit. Waehle oben einen Prüf-Button oder gib unten einen `p -B ...`-Befehl ein.</div>

    <div class="term-input-row">
      <input type="text" id="customCmd" placeholder="Eigener Befehl in slots\grin_faser, z.B.: p -B pi5_4rail_lockin_bridge.py --backend sim --cycles 2 --strict" onkeydown="if(event.key==='Enter')sendeCustomCmd();">
      <button onclick="sendeCustomCmd()">Befehl im Dock ausfuehren</button>
    </div>
  </div>

  <!-- ZONE 3: EXTRA-GIMMICK (VERTEX AI & 4-SPALTEN-CSV EINGEKLAPPT) -->
  <details class="gimmick">
    <summary>&#9881; Extra-Gimmick: Vertex AI Diagnose &amp; 4-Spalten-Quellen-CSV (websocket_quellen.csv) &mdash; <span id="vertexStatus">pruefe...</span></summary>

    <div style="margin-top:12px; display:grid; grid-template-columns: 1fr 1fr; gap:14px;">
      <div>
        <h3 id="formTitel" style="margin:0 0 8px 0; font-size:0.88rem; color:var(--cyan);">Quellen-CSV &amp; Unterordner verwalten</h3>
        <div class="csv-grid4">
          <input type="text" id="inLink" placeholder="Link (https://...)">
          <input type="text" id="inPdf" placeholder="PDF name">
          <input type="text" id="inOrdner" list="ordnerVorschlaege" placeholder="Ordner">
          <input type="text" id="inBezug" list="ordnerVorschlaege" placeholder="Bezugsordner">
        </div>
        <datalist id="ordnerVorschlaege"></datalist>
        <div style="display:flex; justify-content:space-between; align-items:center; flex-wrap:wrap; gap:8px;">
          <label style="font-size:0.8rem; color:var(--muted);">
            <input type="checkbox" id="chkOrdner" checked> Unterordner direkt anlegen
          </label>
          <div style="display:flex; gap:6px;">
            <button id="btnAbbrechen" class="sec" style="display:none;" onclick="bearbeitungAbbrechen()">Abbrechen</button>
            <button id="btnSpeichern" onclick="eintragSenden()">In CSV speichern</button>
          </div>
        </div>

        <table>
          <thead>
            <tr><th>#</th><th>Link</th><th>PDF</th><th>Ordner</th><th>Bezug</th><th>Aktionen</th></tr>
          </thead>
          <tbody id="csvBody"></tbody>
        </table>
      </div>

      <div>
        <div style="display:flex; justify-content:space-between; align-items:center; margin-bottom:8px;">
          <h3 style="margin:0; font-size:0.88rem; color:var(--gold);">Vertex AI Labor-Assistent (inkl. Live-Messkontext)</h3>
          <button class="sec" onclick="frageVertexMessstand()">Aktuellen Messstand pruefen lassen</button>
        </div>
        <textarea id="kiFrage" rows="3" style="width:100%;" placeholder="Frage zu Schaltung, AD9833-Kupferband, Opal-Messung oder CSV eingeben..."></textarea>
        <div style="margin-top:7px; text-align:right;">
          <button onclick="sendeKiFrage()">An Vertex AI senden</button>
        </div>
        <pre id="kiAntwort" style="background:#050a14; border:1px solid #1e3154; padding:10px; border-radius:7px; white-space:pre-wrap; font-size:0.8rem; min-height:90px; margin-top:8px;">Bereit.</pre>
      </div>
    </div>
  </details>

<script>
  let ws;
  let aktuelleZeilen = [];
  let bearbeitungsIndex = -1;

  function sende(obj) {
    if (ws && ws.readyState === WebSocket.OPEN) {
      ws.send(JSON.stringify(obj));
    }
  }

  function verbinde() {
    ws = new WebSocket("ws://__WS_HOST__:__WS_PORT__");
    ws.onopen = () => {
      const el = document.getElementById("wsBadge");
      el.textContent = "WS aktiv (8765)";
      el.className = "badge ok";
      startSweep();
    };
    ws.onclose = () => {
      const el = document.getElementById("wsBadge");
      el.textContent = "WS getrennt - verbinde...";
      el.className = "badge err";
      setTimeout(verbinde, 1500);
    };
    ws.onmessage = (ev) => {
      const msg = JSON.parse(ev.data);
      if (msg.typ === "csv_update") {
        document.getElementById("pfadInfo").textContent =
          "Arbeitsordner: " + msg.slots_grin_ordner + "   |   Python: " + msg.python_exe;
        document.getElementById("vertexStatus").textContent =
          msg.vertex_bereit ? "Vertex AI bereit" : "Kein API-Key";
        aktuelleZeilen = msg.eintraege || [];
        aktualisiereVorschlaege(msg.unterordner || []);
        zeichneTabelle(aktuelleZeilen);
      } else if (msg.typ === "live_4rail") {
        aktualisiereLiveCockpit(msg.state);
      } else if (msg.typ === "ad9833_sweep") {
        zeichneSweep(msg.sweep);
      } else if (msg.typ === "terminal_zeile") {
        haengeKonsoleAn(msg.zeile);
        const bEl = document.getElementById("aktiverLaufBadge");
        if (bEl && msg.status === "ok") {
          bEl.textContent = "Letzter Lauf OK (Exit 0)";
          bEl.className = "badge ok";
        } else if (bEl && msg.status === "error") {
          bEl.textContent = "Lauf beendet / Hinweis";
          bEl.className = "badge err";
        }
      } else if (msg.typ === "ki_antwort") {
        document.getElementById("kiAntwort").textContent = msg.antwort;
      } else if (msg.typ === "fehler") {
        haengeKonsoleAn("[FEHLER] " + msg.meldung);
      }
    };
  }

  function aktualisiereLiveCockpit(st) {
    if (!st) return;
    document.getElementById("quelleZeile").textContent =
      "Quelle: " + st.source + (st.last_update_utc ? "  (" + st.last_update_utc + ")" : "");

    const mv = st.ch_mV || [0, 0, 0, 0];
    const rn = st.rails_norm || [0, 0, 0, 1];
    const dc = st.dc_offsets_mV || [0, 0, 0, 0];

    for (let i = 0; i < 3; i++) {
      const pct = Math.min(100, Math.max(2, (Math.abs(mv[i]) / 250.0) * 100));
      document.getElementById("barCh" + i).style.width = pct.toFixed(1) + "%";
      document.getElementById("txtCh" + i).textContent =
        mv[i].toFixed(2) + " mV | Rail: " + (rn[i] >= 0 ? "+" : "") + rn[i].toFixed(3);
    }
    const pct3 = Math.min(100, Math.max(2, (Math.abs(mv[3]) / 25.0) * 100));
    document.getElementById("barCh3").style.width = pct3.toFixed(1) + "%";
    document.getElementById("txtCh3").textContent =
      mv[3].toFixed(3) + " mV | DC_S4: " + (dc[3] >= 0 ? "+" : "") + dc[3].toFixed(2) + " mV";

    document.getElementById("kpiMode").textContent = st.decoded_1clock_hw || "---";
    document.getElementById("kpiCbd").textContent = Number(st.concurrence_rank4_wootters || 0).toFixed(3);
    document.getElementById("kpiGcal").textContent = Number(st.g_cal_factor || 1).toFixed(3);
    if (st.alu_newman && st.alu_newman.duration_ms_at_mod_freq) {
      document.getElementById("kpiAlu").textContent = st.alu_newman.duration_ms_at_mod_freq + " ms";
    }

    const c4 = st.checks_4 || {};
    setChk("chk1", c4.m1_dark, "1. MOSFET-Dunkel & 20uF");
    setChk("chk2", c4.m2_cal, "2. 5mm-Linsen-Kalib.");
    setChk("chk3", c4.m3_mirror, "3. Dualpol 45°/135°");
    setChk("chk4", c4.m4_drift, "4. Drift & 20uF-Block (0mA)");

    // MQTT Badge
    const mq = st.mqtt || {};
    const mhIn = document.getElementById("mqttHost"); const mpIn = document.getElementById("mqttPort");
    if (mhIn && mq.host && mhIn.getAttribute("data-bat") === null) { mhIn.value = mq.host; mhIn.setAttribute("data-bat", "1"); }
    if (mpIn && mq.port && mpIn.getAttribute("data-bat") === null) { mpIn.value = mq.port; mpIn.setAttribute("data-bat", "1"); }
    const bkTxt = String(st.backend || st.source || "");
    const bL1 = document.getElementById("btn_img3_lauf1_0train");
    const bMM = document.getElementById("btn_img3_min0max_check");
    if (typeof aktualisiereTypECockpitLabels === "function") { aktualisiereTypECockpitLabels(); requestAnimationFrame(aktualisiereTypECockpitLabels); }
    const p29B = document.getElementById("badgePlatz29Status");
    if (bkTxt.indexOf("1A Live-Pegel") !== -1) {
      if (bL1) bL1.style.borderColor = "#60a5fa";
      if (bMM) bMM.style.borderColor = "#38bdf8";
      if (p29B) { p29B.textContent = "PLATZ 29 < 10µm OK → 1A LIVE AKTIV"; p29B.style.color = "#4ade80"; }
      if (window._lastP29State !== bkTxt) { window._lastP29State = bkTxt; window.scrollTo({ top: 0, behavior: "smooth" }); }
    } else if (bkTxt.indexOf("1. Lauf justieren") !== -1) {
      if (bL1) bL1.style.borderColor = "#f59e0b";
      if (bMM) bMM.style.borderColor = "#ef4444";
      if (p29B) { p29B.textContent = "PLATZ 29 >= 10µm → 1. LAUF NEU JUSTIEREN!"; p29B.style.color = "#fbbf24"; }
      window._lastP29State = bkTxt;
    }
    const mqEl = document.getElementById("mqttBadge");
    if (mq.connected) {
      mqEl.textContent = "Mosquitto aktiv (" + mq.packets_rx + " Pkt)";
      mqEl.className = "badge ok";
    } else {
      mqEl.textContent = "Mosquitto: Standby";
      mqEl.className = "badge warn";
    }

    // AD9833 Anzeige
    const ad = st.ad9833 || {};
    if (ad.freq_hz !== undefined) {
      document.getElementById("adBadge").textContent =
        "AD9833: " + (ad.freq_hz >= 1e6 ? (ad.freq_hz / 1e6).toFixed(3) + " MHz" : (ad.freq_hz / 1e3).toFixed(3) + " kHz") +
        " (" + ad.vpp_est_V + " Vpp)";
      const spiHex = (ad.spi_words_hex || []).join(" ");
      document.getElementById("adReadout").innerHTML =
        "<b>Kupferband (-X/+X, 17 mm frei):</b> U_out = <span style='color:#00f5d4;'>" + ad.vpp_est_V + " Vpp</span> | " +
        "28-Bit-Wort = " + ad.tuning_word_28bit + " " + (spiHex ? "(SPI: " + spiHex + ")" : "") + "<br>" +
        "<b>Quarz-Antwort:</b> " + (ad.nearest_mode || "d11 X-Anregung") + "<br>" +
        "<b>Dehnung S_11:</b> <span style='color:#ffd166;'>" + ad.strain_est + "</span> | " +
        "<b>Kanten-Hub:</b> <span style='color:#4ade80;'>" + ad.edge_disp_pm + " pm</span>   " +
        "<span style='color:#94a3b8;'>(Pi 5 Bitbang-Pins: BCM 5/6/13 @ 3,3V)</span>";
    }
  }

  function setChk(id, val, txt) {
    const el = document.getElementById(id);
    if (val === true) { el.className = "chk-pill pass"; el.textContent = "✔ " + txt; }
    else if (val === false) { el.className = "chk-pill fail"; el.textContent = "✖ " + txt; }
    else { el.className = "chk-pill"; el.textContent = txt; }
  }

  function setzeAdFreq(f) {
    document.getElementById("adFreq").value = f.toFixed(1);
    sendeAd9833();
    const span = f > 1e6 ? 4000.0 : (f > 50000 ? 240.0 : 30.0);
    sende({ aktion: "sweep_ad9833", center_hz: f, span_hz: span });
  }

  function sendeAd9833() {
    sende({
      aktion: "set_ad9833",
      freq_hz: parseFloat(document.getElementById("adFreq").value || "143000"),
      waveform: document.getElementById("adWave").value,
      output_stage: document.getElementById("adOut").value,
      enabled: true,
      opal_angle_deg: parseFloat(document.getElementById("opalDeg").value || "45"),
      opal_note: document.getElementById("opalNote").value
    });
  }

  function startSweep() {
    const f = parseFloat(document.getElementById("adFreq").value || "143000");
    const span = f > 1e6 ? 4000.0 : (f > 50000 ? 240.0 : 30.0);
    sende({ aktion: "sweep_ad9833", center_hz: f, span_hz: span });
  }

  function zeichneSweep(sw) {
    const cv = document.getElementById("sweepCanvas");
    const ctx = cv.getContext("2d");
    const w = cv.width, h = cv.height;
    ctx.clearRect(0, 0, w, h);

    const pts = (sw && sw.points) || [];
    if (!pts.length) return;
    let maxY = 1e-9;
    pts.forEach(p => { if (p.disp_pm > maxY) maxY = p.disp_pm; });

    ctx.strokeStyle = "#162645";
    ctx.lineWidth = 1;
    for (let g = 1; g < 4; g++) {
      const gy = (h * g) / 4;
      ctx.beginPath(); ctx.moveTo(0, gy); ctx.lineTo(w, gy); ctx.stroke();
    }

    ctx.strokeStyle = "#00f5d4";
    ctx.lineWidth = 2;
    ctx.beginPath();
    pts.forEach((p, idx) => {
      const x = 12 + ((w - 24) * idx) / Math.max(1, pts.length - 1);
      const y = h - 18 - ((h - 30) * p.disp_pm) / maxY;
      if (idx === 0) ctx.moveTo(x, y); else ctx.lineTo(x, y);
    });
    ctx.stroke();

    ctx.fillStyle = "#94a3b8";
    ctx.font = "11px Consolas, monospace";
    const f0 = pts[0].f_hz, f1 = pts[pts.length - 1].f_hz;
    ctx.fillText(f0.toFixed(1) + " Hz", 10, h - 4);
    ctx.fillText("Peak: " + maxY.toFixed(1) + " pm @ " + sw.peak.f_hz.toFixed(1) + " Hz", w / 2 - 95, 13);
    ctx.fillText(f1.toFixed(1) + " Hz", w - 95, h - 4);
  }

  const EBENE_META = {
    img1_koppel_reg2b_grin: { eb: "Ebene 1", txt: "Koppel-Gate Reg2B + Saito-GRIN & Backup" },
    img1_direct650:    { eb: "Ebene 1", txt: "650nm-Optik-Gate" },
    img1_alu_h4:       { eb: "Ebene 1", txt: "4-Schienen-ALU & Newman-R9" },
    img1_strip095:     { eb: "Ebene 2", txt: "Schritt-1-Messkopf (0,95nm Co)" },
    img2_pruefer13:    { eb: "Ebene 2", txt: "13-Stufen-Systempruefer" },
    img2_alu_mbob:     { eb: "Ebene 2", txt: "Rang-4-Tensor & MBOB" },
    img1_pinn:         { eb: "Ebene 2", txt: "PINN Waerme & Fokus" },
    img2_surrogate:    { eb: "Ebene 2", txt: "NEGF-Surrogat" },
    img3_wiring:       { eb: "Ebene 3", txt: "Vorstart MOSFET & 20-uF (Typ-E 0 mA)" },
    img3_loopback:     { eb: "Ebene 3", txt: "180°-Laserschleife (Typ-E 0 mA -> Zone 1A)" },
    img3_opal_5plus1_typ_e: { eb: "Laser-Schleife", txt: "90°-Opal Einzelzustand + Platz-29 -> 1A" },
    img3_lauf1_0train:      { eb: "Demux 2", txt: "1. Lauf (6er-Demo & Anker -> Pause)" },
    img3_min0max_check:     { eb: "Demux 2", txt: "MIN|0|MAX Richtung & Platz-29 +-10um" },
    img3_lauf2_retract:     { eb: "Demux 2", txt: "2. Lauf (Einzelzustand D=30 -> Zone 1A)" },
    img2_pinn_surrogat:     { eb: "PINN+NEGF", txt: "650nm-PINN (dx) + NEGF-Surrogat" },
    img3_demux_6x4:         { eb: "Basis-Demux 1", txt: "6x4 vortrainiert -> 20/20 -> 360N -> Lab" }
  };

  function startPreset(key) {
    document.querySelectorAll(".cmd-btn-list button").forEach(b => b.classList.remove("active-preset"));
    const btn = document.getElementById("btn_" + key);
    if (btn) btn.classList.add("active-preset");
    const m = EBENE_META[key];
    const bEl = document.getElementById("aktiverLaufBadge");
    if (bEl && m) {
      bEl.textContent = m.eb + " aktiv: " + m.txt;
      bEl.className = "badge warn";
    }
    sende({ aktion: "start_preset", preset: key });
  }

  function _ersetzeCoIrTextZuTypE(s) {
    if (!s || (s.indexOf("Co") === -1 && s.indexOf("3,5 mA") === -1 && s.indexOf("3.5 mA") === -1 && s.indexOf("LM334") === -1)) return s;
    let out = s;
    out = out.replace(/Co\s*\/\s*Ir\s*[\(\-–—]?\s*3[.,]5\s*mA[^)\n]*\)?/g, "Typ-E (0 mA, 0,08 mm PFA)");
    out = out.replace(/3[.,]5\s*mA\s*(?:LM334Z\s*)?(?:CPASS(?:\+Seebeck)?|Co\s*\/\s*Ir)/g, "0 mA Typ-E (Seebeck)");
    out = out.replace(/0[.,]95\s*nm\s*Co\s*\/\s*4[.,]0?\s*nm\s*Ir/g, "0,08 mm Typ-E (PFA, 0 mA)");
    out = out.replace(/CoIr_S4/g, "TypE_S4");
    out = out.replace(/Co\s*\/\s*Ir[-\s]*S4/g, "Typ-E S4 (0 mA)");
    out = out.replace(/S4\s*\(\s*Co\s*\/\s*Ir[^)]*\)/g, "S4 (Typ-E 0 mA)");
    out = out.replace(/Co\s*\/\s*Ir[-\s]*Thermophase/g, "Typ-E-Thermophase");
    out = out.replace(/Co\s*\/\s*Ir[-\s]*Streifen/g, "Typ-E-Messspitze (0,08 mm)");
    out = out.replace(/Co\s*\/\s*Ir/g, "Typ-E (0 mA)");
    out = out.replace(/\bCoIr\b/g, "Typ-E");
    out = out.replace(/\(0 mA\)\s*\(0 mA\)/g, "(0 mA)");
    return out;
  }

  function _istTheorieSpalte1Oder2(node) {
    let p = node.nodeType === 1 ? node : node.parentElement;
    while (p && p !== document.body) {
      const tg = p.tagName;
      if (tg === "SCRIPT" || tg === "STYLE" || tg === "PRE" || tg === "CODE" || tg === "TEXTAREA" || tg === "INPUT" || p.id === "termOut" || p.id === "kiAntwort" || p.id === "konsole") return true;
      if (p.querySelector && !p.querySelector("#btn_img3_wiring") && !p.querySelector("[onclick*='img3_wiring']")) {
        if (p.querySelector(".eb1-btn") || p.querySelector("[id^='btn_img1_']")) return true;
        if (p.querySelector(".eb2-btn:not(#btn_img2_pinn_surrogat)")) return true;
      }
      p = p.parentElement;
    }
    return false;
  }

  function aktualisiereTypECockpitLabels() {
    if (!document.body) return;
    document.querySelectorAll("#btn_img3_wiring, button[onclick*='img3_wiring']").forEach(function(b) {
      b.title = "p -B pi5_4rail_lockin_bridge.py --backend auto --s4-bias-mode type_e_0mA --check-wiring --strict";
      const sub = b.querySelector(".btn-sub");
      if (sub) sub.textContent = "Typ-E 0 mA (0,08 mm PFA) · MOSFET-Dunkel & 20-µF-Check";
    });
    document.querySelectorAll("#btn_img3_loopback, button[onclick*='img3_loopback']").forEach(function(b) {
      b.title = "p -B pi5_4rail_lockin_bridge.py --backend auto --s4-bias-mode type_e_0mA --s4-5plus1-scan --run-4checks --cycles 6 --strict";
    });
    const walker = document.createTreeWalker(document.body, NodeFilter.SHOW_TEXT, null);
    let n;
    while ((n = walker.nextNode())) {
      if (_istTheorieSpalte1Oder2(n)) continue;
      const neu = _ersetzeCoIrTextZuTypE(n.nodeValue);
      if (neu !== n.nodeValue) n.nodeValue = neu;
    }
    document.querySelectorAll("[title]").forEach(function(el) {
      if (_istTheorieSpalte1Oder2(el)) return;
      const t0 = el.getAttribute("title");
      const t1 = _ersetzeCoIrTextZuTypE(t0);
      if (t1 !== t0) el.setAttribute("title", t1);
    });
  }
  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", aktualisiereTypECockpitLabels);
  } else {
    setTimeout(aktualisiereTypECockpitLabels, 0);
  }

  function starteEb3Aktion(modus) {
    const el = document.getElementById("inTestDxUm");
    const raw = (el ? el.value : "").trim().replace(",", ".");
    const hatDx = (raw !== "" && !Number.isNaN(Number(raw)) && Number(raw) !== 0);
    if (raw !== "" && Number.isNaN(Number(raw))) {
      haengeKonsoleAn("[HINWEIS] Bitte im Feld dx leer/0 (live) oder eine Zahl in um eingeben.");
      return;
    }
    if (!hatDx) {
      const mapPreset = {
        opal90: "img3_opal_5plus1_typ_e",
        lauf1: "img3_lauf1_0train",
        min0max: "img3_min0max_check",
        lauf2: "img3_lauf2_retract",
        pinn_surr: "img2_pinn_surrogat"
      };
      startPreset(mapPreset[modus]);
      return;
    }
    const dxArg = " --fehler-dx-um=" + Number(raw);
    let cmd = "p -B Kombi_180_Spalte1_Opal90.py";
    if (modus === "opal90") cmd += " --demux2-opal --report-out _cockpit_last_pi5_report.json" + dxArg;
    else if (modus === "lauf1") cmd += " --lauf1 --report-out _cockpit_last_pi5_report.json" + dxArg;
    else if (modus === "min0max") cmd += " --min0max" + dxArg;
    else if (modus === "lauf2") cmd += " --lauf2 --report-out _cockpit_last_pi5_report.json" + dxArg;
    else if (modus === "pinn_surr") cmd += " --pinn-surrogat" + dxArg;
    sende({ aktion: "start_custom_cmd", cmd: cmd });
  }

  function sendeCustomCmd() {
    const v = document.getElementById("customCmd").value.trim();
    if (!v) return;
    sende({ aktion: "start_custom_cmd", cmd: v });
  }

  function haengeKonsoleAn(zeile) {
    const el = document.getElementById("termOut");
    el.textContent += (el.textContent ? "\n" : "") + zeile;
    el.scrollTop = el.scrollHeight;
  }

  function leereKonsole() {
    document.getElementById("termOut").textContent = "";
  }

  function verbindeMqtt() {
    sende({
      aktion: "mqtt_verbinden",
      host: document.getElementById("mqttHost").value,
      port: parseInt(document.getElementById("mqttPort").value || "1883", 10)
    });
  }

  /* --- ZONE 3: CSV & VERTEX GIMMICK --- */
  function esc(s) {
    const d = document.createElement("div");
    d.textContent = s || "";
    return d.innerHTML;
  }

  function aktualisiereVorschlaege(ordner) {
    document.getElementById("ordnerVorschlaege").innerHTML =
      ordner.map(o => `<option value="${esc(o)}"></option>`).join("");
  }

  function zeichneTabelle(zeilen) {
    const tb = document.getElementById("csvBody");
    if (!zeilen.length) {
      tb.innerHTML = '<tr><td colspan="6" style="color:#94a3b8;">Keine CSV-Eintraege vorhanden.</td></tr>';
      return;
    }
    tb.innerHTML = zeilen.map((z, i) => {
      const lnk = z["Link"] || "";
      const lnkHtml = lnk.startsWith("http") ? `<a href="${esc(lnk)}" target="_blank">${esc(lnk)}</a>` : esc(lnk);
      return `<tr>
        <td>${i + 1}</td>
        <td>${lnkHtml}</td>
        <td>${esc(z["PDF name"])}</td>
        <td>${esc(z["Ordner"])}</td>
        <td>${esc(z["Bezugsordner"])}</td>
        <td style="display:flex; gap:4px; flex-wrap:wrap;">
          <button class="sec" onclick="sende({aktion:'oeffne_ordner', index:${i}})">Ordner</button>
          <button class="sec" onclick="ladeZumBearbeiten(${i})">Bearb.</button>
          <button class="del" onclick="sende({aktion:'loeschen', index:${i}})">X</button>
        </td>
      </tr>`;
    }).join("");
  }

  function eintragSenden() {
    const eintrag = {
      "Link": document.getElementById("inLink").value,
      "PDF name": document.getElementById("inPdf").value,
      "Ordner": document.getElementById("inOrdner").value,
      "Bezugsordner": document.getElementById("inBezug").value
    };
    const ordnerErstellen = document.getElementById("chkOrdner").checked;
    if (bearbeitungsIndex >= 0) {
      sende({ aktion: "aktualisieren", index: bearbeitungsIndex, eintrag, ordner_erstellen: ordnerErstellen });
      bearbeitungAbbrechen();
    } else {
      sende({ aktion: "hinzufuegen", eintrag, ordner_erstellen: ordnerErstellen });
      ["inLink", "inPdf", "inOrdner", "inBezug"].forEach(id => document.getElementById(id).value = "");
    }
  }

  function ladeZumBearbeiten(idx) {
    const z = aktuelleZeilen[idx];
    if (!z) return;
    bearbeitungsIndex = idx;
    document.getElementById("inLink").value = z["Link"] || "";
    document.getElementById("inPdf").value = z["PDF name"] || "";
    document.getElementById("inOrdner").value = z["Ordner"] || "";
    document.getElementById("inBezug").value = z["Bezugsordner"] || "";
    document.getElementById("formTitel").textContent = "CSV-Zeile #" + (idx + 1) + " bearbeiten";
    document.getElementById("btnSpeichern").textContent = "Speichern";
    document.getElementById("btnAbbrechen").style.display = "inline-block";
  }

  function bearbeitungAbbrechen() {
    bearbeitungsIndex = -1;
    ["inLink", "inPdf", "inOrdner", "inBezug"].forEach(id => document.getElementById(id).value = "");
    document.getElementById("formTitel").textContent = "Quellen-CSV & Unterordner verwalten";
    document.getElementById("btnSpeichern").textContent = "In CSV speichern";
    document.getElementById("btnAbbrechen").style.display = "none";
  }

  function sendeKiFrage() {
    const f = document.getElementById("kiFrage").value.trim();
    if (!f) return;
    document.getElementById("kiAntwort").textContent = "Vertex AI analysiert...";
    sende({ aktion: "ki_frage", frage: f });
  }

  function frageVertexMessstand() {
    document.getElementById("kiFrage").value =
      "Pruefe meinen aktuellen 4-Schienen-Pegel, die AD9833-Kupferband-Einstellung am 20x20x0,5mm Z-Cut-Quarz und gib mir 3 kurze Tipps fuer die naechste Messung am 3,14 ct Schwarzen Opal.";
    sendeKiFrage();
  }

  verbinde();
</script>
</body>
</html>
""".replace("__WS_HOST__", WS_HOST).replace("__WS_PORT__", str(WS_PORT))


SHUTDOWN_ASYNC_EVENT: asyncio.Event | None = None


class WiederverwendbarerHTTPServer(ThreadingHTTPServer):
    allow_reuse_address = True


class CockpitHandler(BaseHTTPRequestHandler):
    def do_GET(self):
        if self.path.startswith("/favicon.ico"):
            self.send_response(204)
            self.end_headers()
            return
        inhalt = HTML_COCKPIT.encode("utf-8")
        self.send_response(200)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
        self.send_header("Pragma", "no-cache")
        self.send_header("Content-Length", str(len(inhalt)))
        self.end_headers()
        self.wfile.write(inhalt)

    def do_POST(self):
        if self.path == "/__shutdown__" and self.client_address[0] == "127.0.0.1":
            self.send_response(200)
            self.send_header("Content-Type", "text/plain; charset=utf-8")
            self.end_headers()
            self.wfile.write(b"OK_SHUTDOWN")
            if MAIN_ASYNC_LOOP is not None and SHUTDOWN_ASYNC_EVENT is not None:
                MAIN_ASYNC_LOOP.call_soon_threadsafe(SHUTDOWN_ASYNC_EVENT.set)
            return
        self.send_response(404)
        self.end_headers()

    def log_message(self, format, *args):
        pass


def ist_port_belegt(host, port):
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.settimeout(0.3)
        return s.connect_ex((host, port)) == 0


def _ersetze_alte_cockpit_instanz_falls_aktiv() -> bool:
    """
    Falls auf Port 8765 oder 8766 noch ein aelteres Cockpit-Fenster laeuft,
    wird es sauber beendet (erst per POST /__shutdown__, unter Windows bei
    alten Instanzen per netstat/tasklist-Pruefung auf python.exe), damit
    nach einem Datei-Update garantiert die neue Version startet.
    """
    if not (ist_port_belegt(WS_HOST, WS_PORT) or ist_port_belegt(WS_HOST, HTTP_PORT)):
        return True

    print("[Update-Start] Alte Cockpit-Instanz auf Port 8765/8766 erkannt - loese sie ab...")
    try:
        req = urllib.request.Request(f"{WEB_LINK}/__shutdown__", data=b"1", method="POST")
        with urllib.request.urlopen(req, timeout=0.8):
            pass
    except Exception:
        pass

    for _ in range(12):
        if not (ist_port_belegt(WS_HOST, WS_PORT) or ist_port_belegt(WS_HOST, HTTP_PORT)):
            return True
        time.sleep(0.1)

    if sys.platform == "win32":
        try:
            ns_out = subprocess.check_output(
                ["netstat", "-aon", "-p", "tcp"],
                text=True, encoding="oem", errors="replace"
            )
            eigene_pid = os.getpid()
            ziel_pids = set()
            for zeile in ns_out.splitlines():
                teile = zeile.split()
                if len(teile) >= 5 and teile[0].upper() == "TCP":
                    lokal, fremd, pid_s = teile[1], teile[2], teile[-1]
                    if (lokal.endswith(f":{WS_PORT}") or lokal.endswith(f":{HTTP_PORT}")) and fremd.endswith(":0"):
                        if pid_s.isdigit() and int(pid_s) not in (0, eigene_pid):
                            ziel_pids.add(int(pid_s))
            for pid_alt in sorted(ziel_pids):
                tl_out = subprocess.check_output(
                    ["tasklist", "/FI", f"PID eq {pid_alt}", "/NH"],
                    text=True, encoding="oem", errors="replace"
                ).lower()
                if "python" in tl_out:
                    subprocess.run(
                        ["taskkill", "/F", "/PID", str(pid_alt)],
                        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL
                    )
        except Exception:
            pass

        for _ in range(15):
            if not (ist_port_belegt(WS_HOST, WS_PORT) or ist_port_belegt(WS_HOST, HTTP_PORT)):
                return True
            time.sleep(0.1)

    return not (ist_port_belegt(WS_HOST, WS_PORT) or ist_port_belegt(WS_HOST, HTTP_PORT))


async def main():
    global MAIN_ASYNC_LOOP, SHUTDOWN_ASYNC_EVENT
    MAIN_ASYNC_LOOP = asyncio.get_running_loop()
    SHUTDOWN_ASYNC_EVENT = asyncio.Event()
    initialisiere_csv()

    # Initialisiere AD9833-Startzustand (143 kHz X-Dehnung mit 5x Amp)
    with LIVE_STATE_LOCK:
        LIVE_INSTRUMENT_STATE["ad9833"].update(
            berechne_ad9833_quarz_antwort(143_000.0, output_stage="amp_5x", waveform="sine", enabled=True)
        )

    if ist_port_belegt(WS_HOST, WS_PORT) or ist_port_belegt(WS_HOST, HTTP_PORT):
        if "--open-if-running" in sys.argv or not _ersetze_alte_cockpit_instanz_falls_aktiv():
            print(f"[Info] Cockpit laeuft bereits auf {WEB_LINK} - oeffne Browser...")
            if "--no-browser" not in sys.argv:
                webbrowser.open(WEB_LINK)
            return

    http_server = WiederverwendbarerHTTPServer((WS_HOST, HTTP_PORT), CockpitHandler)
    threading.Thread(target=http_server.serve_forever, daemon=True).start()
    if os.environ.get("PI5_MQTT_AUTOCONNECT", "1").strip() == "1":
        threading.Thread(target=lambda: (print("[Mosquitto]", MQTT_LISTENER.connect(LIVE_INSTRUMENT_STATE["mqtt"]["host"], int(LIVE_INSTRUMENT_STATE["mqtt"]["port"]))[1]), _schedule_broadcast_live()), daemon=True).start()

    print("=" * 76)
    print(" BLACK OPAL 3.14 (OPAL-314-A) — 4-SCHIENEN, AD9833 & TERMINAL-COCKPIT")
    print("=" * 76)
    print(f" Python         : {sys.executable}")
    print(f" Cockpit-Ordner : {PROJEKT_BASIS}")
    print(f" Labor-Ordner   : {SLOTS_GRIN_ORDNER}")
    print(f" CSV-Datei      : {CSV_DATEI}")
    print(f" WebSocket-Link : {WS_LINK}")
    print(f" Browser-Link   : {WEB_LINK}")
    print("=" * 76)
    print(" Zum Beenden dieses Fenster schliessen oder STRG+C druecken.\n")

    server = await asyncio.start_server(_stdlib_ws_client_handler, WS_HOST, WS_PORT)
    try:
        async with server:
            if "--no-browser" not in sys.argv:
                # Cache-Bust-Query stellt sicher, dass der Browser sofort das neue JS laedt
                webbrowser.open(f"{WEB_LINK}/?v={int(time.time())}")
            await SHUTDOWN_ASYNC_EVENT.wait()
    finally:
        http_server.shutdown()
        http_server.server_close()
        MQTT_LISTENER.close()


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        MQTT_LISTENER.close()
        print("\n[Cockpit beendet]")
