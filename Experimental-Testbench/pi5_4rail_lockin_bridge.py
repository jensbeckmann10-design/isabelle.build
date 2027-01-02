#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
RASPBERRY PI 5 HARDWARE- & MQTT-BRUECKE (MOSFET, ADS131M04, PLUTO+ & VERTEX)
Datei: pi5_4rail_lockin_bridge.py

Komplette Steuerung fuer deinen luefter- und batterielosen Aufbau (Variante A):
  1. Optik & Sensorkopf (Direkt-Roehrchen ohne Faserverlust):
     - Laser  : LDM-10-650-M.1 (10 mW, 650 nm Rot, 0-5 V TTL bis 10 kHz) an 5 V USB-C.
     - Takt   : MOSFET / TTL an GPIO 18 (`--clock-mode mosfet`, Standard 1000 Hz,
                frei waehlbar z.B. 400..4000 Hz; optional `--clock-mode chopper` GPIO 17).
                Schaltet Messung 1 (Dunkel) und optional Messung 4a (-29 % 1f-Pulsbreite)
                rein elektronisch, ohne das geschlossene Roehrchen aufzuschrauben!
     - AO_SYNC: Synchroner 3,3-V-Referenztakt an GPIO 19 fuer den Pluto+ SDR / AOM.
     - Q1..Q3 : 3x ams OSRAM BPW 34 S (SMD, transparent, 10-Ohm-Shunt, Einzel-Gains).
     - Q4 (S4): Geschwaerzte 5mm x 5mm PCX-Sammellinse (#8032) ueber 0,4-mm-IWF22-Ir
                (vor 5-kOhm abgegriffen) auf Kobalt / Z-Cut-Quarz, 2x 20-uF-WIMA +
                2x 10-kOhm nach AGND, 3,5-mA-LM334Z aus der +5-V-Analogschiene.
  2. Digitalisierung & Strom aus 5 V USB-C:
     - `--backend ads131m04`: Simultaner 4-Kanal-24-Bit-SPI-Treiber (TI ADS131M04,
       SPI0 Mode 1, 18-Byte-Frames, DRDY GPIO 25, SYNC/RESET GPIO 24, 8,192-MHz-CLKIN,
       automatische OSR-Konfiguration fuer 1..32 kSPS).
     - Weitere Backends: `sim` (mit Carslaw-Jaeger-Quarz-Frequenzgang), `ad7606`,
       `audio`, `mcc128` oder `auto`.
  3. Mosquitto (MQTT v3.1.1) & Offenes Pluto+-Thema (ohne `pip`-Zwang!):
     - Eingebauter Stdlib-MQTT-3.1.1-Client (`--mqtt`, Standard `127.0.0.1:1883`):
       * Sendet live auf `cpass/pi5/status`, `cpass/pi5/checks` und `cpass/pi5/messung`.
       * Lauscht offen auf `cpass/pluto/ao_rf` (Andockstelle fuer Pluto+ SDR 70 MHz..6 GHz
         Akusto-Optik / Quarz-SAW) sowie `cpass/pi5/cmd` und haengt empfangene HF-Daten
         automatisch an jeden 4-Schienen-Messsatz an.
       * `--test-mqtt-loopback`: Eingebauter lokaler Mini-Broker-Selbsttest fuer Windows
         & Pi 5 (testet Pi <-> Mosquitto <-> Pluto+ `cpass/pluto/ao_rf` ohne Zusatzsoftware).
  4. Direkte Diagnose-Anbindung an `vertex_websocket.py` (`--ask-vertex`, Port 8765)
     und 13-Stufen-Systempruefer (`--run-lab-pruefer`, 100 % Zero-Byte-Touch).
=============================================================================
"""

from __future__ import annotations

import os
import sys

for _blas_env in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ.setdefault(_blas_env, "1")

sys.dont_write_bytecode = True

import argparse
import base64
import datetime
import hashlib
import importlib.util
import json
import math
import socket
import struct
import threading
import time
import numpy as np


# =============================================================================
# 0. HARDWARE- & MQTT-MANIFEST (5 V USB-C, MOSFET, ADS131M04 & PLUTO+ DOCK)
# =============================================================================
MQTT_TOPICS_DEFAULT = {
    "status": "cpass/pi5/status",
    "checks": "cpass/pi5/checks",
    "messung": "cpass/pi5/messung",
    "cmd_in": "cpass/pi5/cmd",
    "pluto_ao_in": "cpass/pluto/ao_rf",   # Offene Andockstelle fuer Pluto+ SDR (70..6000 MHz)
}

HARDWARE_MANIFEST_VARIANTE_A = {
    "mask_id": "OPAL-314-A",
    "power_supply": "2-Board getrennt: Platine 1 (5V USB-C -> NMH0512SC +-12V -> 78L05/79L05 +-5.0V, LM334Z, MOSFET) + Platine 2 (AC-Weissblechbox)",
    "laser_module": "LDM-10-650-M.1 (10 mW, 650 nm, TTL 0-5V bis 10 kHz, elektronisch per MOSFET ohne Lichtschranke)",
    "q4_optics": "Edmund Optics #8032 PCX Sammellinse 5mm D x 5mm f (VIS 0 deg, Rand geschwaerzt) ueber S4",
    "bench_geometries": {
        "180_cal": "180-Grad Direkt-Kalibrierachse (Laser -> 32,3 mm Roehrchen -> Ø16,4 mm Kegel auf Q1..Q4)",
        "90_opal": "90-Grad Reflexions-Winkel auf mattschwarzem GS-Plexiglas (45 deg Einfall/Ausfall am 3,14 ct Schwarzen Opal)",
    },
    "quartz_acoustic_drive": (
        "20x20x0,5 mm Z-Cut-alpha-Quarz Einkristall direkt (ohne SAW-Kaemme) mit 2x 1,5 mm Kupferband "
        "(-X/+X @ 143,0 kHz d11 | 90 deg -Y/+Y @ 95,0 kHz d26) ueber 100 nF DC-Block am AD9833 DDS (~3,0 Vpp / 50 Ohm)"
    ),
    "pins_bcm_pi5": {
        "laser_mosfet_pwm_bcm": 18,             # Pin 12: IRLML6344 Gate (100 Ohm Serie + 47 kOhm nach DGND) / Laser-TTL
        "ao_sync_pluto_bcm": 19,                # Pin 35: AO_SYNC (3,3-V-Referenztakt + GND)
        "ad9833_sdata_sclk_fsync_bcm": [5, 6, 13],  # Pins 29, 31, 33: AD9833 3-Draht SPI Mode 2 (CPOL=1, CPHA=0 @ 3,3V)
        "si5351a_i2c1_sda_scl_bcm": [2, 3],     # Pins 3, 5: Optionale I2C1-Alternative (Si5351A @ 0x60)
        "chopper_opt_in_bcm": 17,               # Pin 11: Legacy-Option (entfaellt im MOSFET-Modus komplett)
        "ads131m04_drdy_bcm": 25,               # Pin 22: ADS131M04 /DRDY (Data Ready, aktiv-low)
        "ads131m04_reset_bcm": 24,              # Pin 18: ADS131M04 /SYNC/RESET (aktiv-low)
        "spi0_mosi_miso_sclk_ce0": [10, 9, 11, 8],  # Pins 19, 21, 23, 24: Exklusiv 8 MHz SPI Mode 1 fuer ADS131M04
        "ad7606_convst_busy_reset": [22, 27, 23],
    },
    "channels": {
        "CH0_S1": "ams OSRAM BPW 34 S (SMD transparent, Pol 0 deg, 10-Ohm-Shunt -> AD8429 -> RC 1k+10nF -> AIN0P)",
        "CH1_S2": "ams OSRAM BPW 34 S (SMD transparent, Pol +45 deg, 10-Ohm-Shunt -> AD8429 -> RC 1k+10nF -> AIN1P)",
        "CH2_S3": "ams OSRAM BPW 34 S (SMD transparent, QWP + Pol +45 deg, 10-Ohm-Shunt -> AD8429 -> RC 1k+10nF -> AIN2P)",
        "CH3_S4": "Co/Ir auf 20x20x0,5mm Z-Cut-Quarz unter 5mm-Linse (IWF22 vor 5kOhm, 2x20uF WIMA + 2x10kOhm, LM334Z 3,5mA -> AD8429BRZ -> AIN3P)",
    },
    "mqtt_topics": MQTT_TOPICS_DEFAULT,
}


def _sha256(pfad: str) -> str:
    h = hashlib.sha256()
    with open(pfad, "rb") as fb:
        for chunk in iter(lambda: fb.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_vier_kanal_gains(gains_str: str = "", single_gain: float = 994.4) -> list[float]:
    """Liest 4 Einzelverstaerkungen [G1, G2, G3, G4] (z.B. '250,250,250,994.4') oder einen Einzelwert."""
    if not gains_str or not str(gains_str).strip():
        g = float(single_gain)
        if g <= 0.0:
            raise ValueError("Verstaerkungsfaktor muss > 0 sein.")
        return [g, g, g, g]
    roh = str(gains_str).replace(";", ",").split(",")
    teile = [float(x.strip()) for x in roh if x.strip()]
    if len(teile) == 1:
        if teile[0] <= 0.0:
            raise ValueError("Verstaerkungsfaktor muss > 0 sein.")
        return [teile[0]] * 4
    if len(teile) != 4 or any(g <= 0.0 for g in teile):
        raise ValueError(
            f"--preamp-gains erwartet genau 4 positive Werte 'G1,G2,G3,G4' (erhalten: '{gains_str}')."
        )
    return teile


def _quarz_ac_thermalfaktor(f_hz: float, spot_diam_m: float = 100.0e-6) -> tuple[float, float]:
    """
    Carslaw-Jaeger 3D->1D-Waermewellen-Uebergang auf Z-Cut-Quarz (D_th = 3,315 mm^2/s):
    Unter der 5-mm-PCX-Linse (Spot ~ 100 um) liegt die Eckfrequenz bei ~422 Hz
    (67,9 % Wechselhub bei 400 Hz, 50,5 % bei 1000 Hz, 38,2 % bei 2000 Hz).
    """
    d_th = 6.5 / (2650.0 * 740.0)
    delta_th = math.sqrt(d_th / (math.pi * max(1.0, float(f_hz))))
    asymp = (8.0 / (math.pi * math.sqrt(2.0))) * (delta_th / max(10.0e-6, float(spot_diam_m)))
    amp_ratio = 1.0 / math.sqrt(1.0 + (1.0 / asymp) ** 2)
    phase_deg = -25.0 - 38.0 * (1.0 / (1.0 + (asymp ** 1.35)))
    return float(amp_ratio), float(phase_deg)


# --- PLATZ29_DEMUX2_V5_TYPE: Eigenstaendige mV-Referenz in pi5_bridge + dimensionsloser D=30 Retrakt ---
_ACTIVE_S4_LABEL = "TypE_S4"
_ACTIVE_DC_LABEL = "DC_0mA"
SPOT_EFF_SIGMA_1KHZ_UM = 59.6
PLATZ29_MAX_DX_UM = 10.0
PLATZ29_MIN_ETA_10UM = math.exp(-(PLATZ29_MAX_DX_UM ** 2) / (2.0 * (SPOT_EFF_SIGMA_1KHZ_UM ** 2)))


def _waermeglocke_eta_pi5(dx_um: float) -> float:
    return math.exp(-(float(dx_um) ** 2) / (2.0 * (SPOT_EFF_SIGMA_1KHZ_UM ** 2)))


def berechne_onsager_s4_grundwert(
    material_typ: str,
    u_s4_in_uV: float,
    temp_kelvin: float = 295.15,
    seebeck_uV_K: float = 61.0,
    sigma_dyn: float = 1.15e6,
) -> dict:
    s_v_k = float(seebeck_uV_K) * 1.0e-6
    l_11 = float(sigma_dyn)
    l_12 = l_11 * s_v_k * float(temp_kelvin)
    l_22 = l_11 * (float(temp_kelvin) ** 2) * (2.44e-8 + (s_v_k ** 2))
    dt_mk = (float(u_s4_in_uV) / max(1e-9, float(seebeck_uV_K))) * 1.0e3
    return {
        "material_typ": material_typ,
        "dt_onsager_mK": round(dt_mk, 3),
        "onsager_L11_S_m": round(l_11, 2),
        "onsager_L12_eq_L21_A_m": round(l_12, 4),
        "onsager_L22_W_K_m": round(l_22, 4),
    }


def _ermittle_eigenen_pi5_s4_anker_mV(
    cal: dict,
    bench_geometry: str,
    pre_frame_s4_mV: float,
    sim_dx_um: float = 0.0,
) -> tuple[float, str]:
    """
    Bestimmt den S4-Referenzanker [mV] rein intern aus `cal` (Messung 2 /
    pi5_4rail_cal.json) bzw. dem akustikfreien Voranker — ohne externe Dateien.
    """
    if bench_geometry == "180_cal":
        kappa_v = cal.get("kappa_amp_V") or [0.0, 0.0, 0.0, 0.01304]
        return float(kappa_v[3]) * 1000.0, "pi5_cal_messung2_180"
    if cal.get("s4_90_opal_ref_mV"):
        return float(cal["s4_90_opal_ref_mV"]), "pi5_cal_90_opal"
    eta_sim = _waermeglocke_eta_pi5(sim_dx_um) if abs(float(sim_dx_um)) > 1e-12 else 1.0
    return float(pre_frame_s4_mV) / max(1e-6, eta_sim), "pi5_preframe_90_opal"


def packe_demux2_frame_30_und_pruefe_platz29(
    frame_rows_6: list[dict],
    frame_idx: int,
    s4_anchor_mV: float,
    anchor_source: str,
    demo_6states: bool,
) -> dict:
    """
    corder_retract (D = 30, S = 6) am Rahmenabschluss (cyc % 6 == 5, Platz 29):
      - Plaetze  0..23: dimensionslose Optik-Schienen (S1, S2, S3, 1.0)
      - Plaetze 24..28: dimensionslose Quarz-Verhaeltnisse (S4 / Onsager)
      - Platz   29    : Takt-6-Onsager-Anker (1.0000) + interner +-10-um-Check
    """
    buf_30 = [0.0] * 30
    opt_s123 = []
    for s_i, r in enumerate(frame_rows_6[:6]):
        rn = [float(x) for x in r.get("rails_norm", [0.0, 0.0, 0.0, 1.0])]
        tomo = [rn[0], rn[1], rn[2], 1.0]
        for r_i in range(4):
            buf_30[4 * s_i + r_i] = round(tomo[r_i], 5)
        opt_s123.append(tomo[:3])
        sc = r.get("s4_5plus1_scan") or {}
        buf_30[24 + s_i] = round(float(sc.get("s4_over_onsager_ratio", rn[3])), 5)
    opt_max_spread = 0.0
    if (not demo_6states) and len(opt_s123) == 6:
        for ax in range(3):
            vals = [v[ax] for v in opt_s123]
            opt_max_spread = max(opt_max_spread, max(vals) - min(vals))
    r_last = frame_rows_6[-1]
    s4_p29_mv = float(r_last.get("coir_ch3_mV", 0.0))
    eta_p29 = s4_p29_mv / max(1e-6, float(s4_anchor_mV))
    if eta_p29 >= 1.0:
        dx_est_um = 0.0
    else:
        dx_est_um = SPOT_EFF_SIGMA_1KHZ_UM * math.sqrt(-2.0 * math.log(max(1e-6, eta_p29)))
    within_10um = (PLATZ29_MIN_ETA_10UM <= eta_p29 <= 1.035) and (dx_est_um < PLATZ29_MAX_DX_UM)
    return {
        "frame_idx_cyc_div_6": int(frame_idx),
        "retract_D": 30,
        "retract_S": 6,
        "state_mode": ("demo_6states_lauf1" if demo_6states else "fixed_single_state_live"),
        "optical_constancy_spread": round(opt_max_spread, 5),
        "platz24_29_ratios": buf_30[24:30],
        "platz29_s4_mV": round(s4_p29_mv, 3),
        "platz29_lauf1_anchor_mV": round(float(s4_anchor_mV), 3),
        "platz29_min_10um_mV": round(float(s4_anchor_mV) * PLATZ29_MIN_ETA_10UM, 3),
        "anchor_source": anchor_source,
        "platz29_eta": round(eta_p29, 5),
        "platz29_est_abs_dx_um": round(dx_est_um, 2),
        "within_10um_frame": bool(within_10um),
        "recalibrate_lauf1_required": (not within_10um),
        "target_cockpit_zone": ("1A_LIVE_4CH" if within_10um else "LAUF1_MIN0MAX_PAUSE"),
        "buffer_30": buf_30,
    }


# =============================================================================
# 1. SCHREIBGESCHUETZTE ANBINDUNG AN DIE LABOR-SUITE (RAM-BRUECKE & SHA-256)
# =============================================================================
def _lade_oder_speichere_muon_json(
    alu, sf5_mod, gm6_mod, muon_json_pfad: str, train_if_missing: bool = False, epochs: int = 90
):
    if muon_json_pfad and os.path.isfile(muon_json_pfad):
        with open(muon_json_pfad, "r", encoding="utf-8") as fh:
            w_dat = json.load(fh)
        hid = int(w_dat.get("hidden_width", 12))
        net = sf5_mod.SwapEquivariantHolstermannReLUNet(alu, hidden_width=hid, seed=1)
        net.W1 = np.asarray(w_dat["W1"], dtype=float)
        net.b1 = np.asarray(w_dat["b1"], dtype=float)
        net.W2 = np.asarray(w_dat["W2"], dtype=float)
        net.b2 = np.asarray(w_dat["b2"], dtype=float)
        return net, {"source": "json_loaded", "path": muon_json_pfad}

    if not train_if_missing:
        return None, {"source": "disabled_fast_start"}

    net_muon, muon_bench = gm6_mod.vergleiche_adam_vs_eichfixiert_muon_auf_4rail_relu(
        alu, sf5_mod, epochs=int(epochs)
    )
    if muon_json_pfad:
        payload = {
            "hidden_width": int(net_muon.hid_dim),
            "W1": net_muon.W1.tolist(),
            "b1": net_muon.b1.tolist(),
            "W2": net_muon.W2.tolist(),
            "b2": net_muon.b2.tolist(),
            "val_acc_pct": muon_bench["gauge_fixed_muon_ns5"]["final_val_acc_pct"],
        }
        with open(muon_json_pfad, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(payload, fh, indent=2)
    return net_muon, {"source": "trained", "bench": muon_bench}


def _baue_pi5_einzeldatei_fallback(gm6_mod=None) -> dict:
    """
    Leichtgewichtiger Einzeldatei-Fallback, falls `pi5_4rail_lockin_bridge.py` allein
    auf eine frische Raspberry-Pi-5-SD-Karte kopiert wird (bevor `co_ir_strip_node_standalone.py`
    mitkopiert wurde). Sobald die Labor-Suite im Ordner liegt, hat diese immer Vorrang!
    """
    import types as _types

    def _millikan_g_cal(u_ref: float, s4_raw: float, guard_min: float = 1e-9) -> float:
        if abs(float(s4_raw)) < float(guard_min):
            raise ZeroDivisionError("S4 unter 15-%-Kollapsschwelle (millikan_g_cal Guard)!")
        return float(u_ref) / float(s4_raw)

    def _pass1_i_red_true(g_cal: float, k_ref: float, raw_val: float, k_val: float) -> float:
        return (float(g_cal) * float(k_ref)) * (float(raw_val) / float(k_val))

    csn_fb = _types.SimpleNamespace(
        millikan_g_cal=_millikan_g_cal,
        pass1_i_red_true=_pass1_i_red_true,
    )

    def _rekonstruiere_4basis_gewichte(rails_norm):
        r0, r1, r2, r3 = [float(x) for x in rails_norm]
        w_phi_p = 0.25 * (r3 + r2) + 0.5 * r0
        w_phi_m = 0.25 * (r3 - r2) - 0.5 * r1
        w_psi_p = 0.25 * (r3 - r2) + 0.5 * r1
        w_psi_m = 0.25 * (r3 + r2) - 0.5 * r0
        return np.array([w_phi_p, w_phi_m, w_psi_p, w_psi_m], dtype=float)

    bus_fb = _types.SimpleNamespace(
        bus_cfg={"mz_collapse_guard_min": 0.15},
        rekonstruiere_4basis_gewichte=_rekonstruiere_4basis_gewichte,
    )

    code_map = {
        (0, 1, 0): ("Psi_plus_Beth", [0, 1]),
        (0, 0, 1): ("Psi_minus_Beth", [1, 1]),
        (0, 0, 0): ("Beth_Gemisch", None),
        (1, 1, 0): ("Phi_plus_Hel", [0, 0]),
        (1, 0, 1): ("Phi_minus_Hel", [1, 0]),
        (1, 0, 0): ("Hel_Gemisch", None),
    }

    def _schwellen_abgriff(bus_out: dict) -> dict:
        r = bus_out["rails_norm"]
        wso = float(r[0]) + float(r[1])
        zp = float(r[0]) - float(r[1])
        g_hel = min(1.0, max(0.0, 0.5 * (1.0 + zp)))
        g_wp = min(1.0, max(0.0, wso))
        g_wm = min(1.0, max(0.0, -wso))
        code = (1 if g_hel >= 0.5 else 0, 1 if g_wp >= 0.5 else 0, 1 if g_wm >= 0.5 else 0)
        st_name, bits = code_map.get(code, ("unknown", None))
        return {
            "clock_cycles": 1,
            "code_3bit": code,
            "decoded_state": st_name,
            "superdence_bits": (list(bits) if bits is not None else None),
        }

    def _mul_1clk(x: float, y: float) -> dict:
        xy = 0.25 * (((x + y) ** 2) - ((x - y) ** 2))
        return {"xy_est": xy, "abs_err": abs(xy - (x * y))}

    def _newman_relu(z_arr: np.ndarray, n_deg: int = 9) -> dict:
        z = np.asarray(z_arr, dtype=float)
        vals = np.maximum(0.0, z)
        layers = {3: 15, 5: 25, 7: 35, 9: 45}.get(int(n_deg), 45)
        cyc = {3: 31, 5: 49, 7: 68, 9: 87}.get(int(n_deg), 87)
        return {
            "values": vals,
            "parallel_width8_layers_lemma65": layers,
            "parallel_strips_if_unrolled": layers * 8,
            "buffered_4rail_clock_cycles": cyc,
        }

    alu_fb = _types.SimpleNamespace(
        bus=bus_fb,
        csn=csn_fb,
        ein_takt_4schienen_schwellen_abgriff=_schwellen_abgriff,
        ein_takt_4quadranten_multiplizierer=_mul_1clk,
        evaluiere_newman_relu_zeitmultiplex=_newman_relu,
    )

    state_order_fb = (
        "Psi_plus_Beth",
        "Psi_minus_Beth",
        "Beth_Gemisch",
        "Phi_plus_Hel",
        "Phi_minus_Hel",
        "Hel_Gemisch",
    )
    return {
        "gm6": gm6_mod,
        "csn": csn_fb,
        "h4": None,
        "tm4": None,
        "sf5": None,
        "bus": bus_fb,
        "alu": alu_fb,
        "real_h4_alu": False,
        "standalone_pi5_fallback": True,
        "net_muon": None,
        "muon_info": {"source": "pi5_single_file_standalone"},
        "state_order": state_order_fb,
        "pfade": {},
        "sha_before": {},
    }


def lade_verifizierte_labor_suite(
    c_couple_s4_uF: float = 20.0,
    cmrr_s4_dB: float = 140.0,
    f_lockin_hz: float = 1000.0,
    i_dc_mA: float = 3.5,
    use_muon: bool = False,
    muon_json_pfad: str = "",
    train_muon: bool = False,
    muon_epochs: int = 90,
) -> dict:
    """Laedt schreibgeschuetzt ueber `..`, `..\\..` und `..\\..\\..` die eingefrorenen Labor-Module."""
    here = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    p1 = os.path.dirname(here)
    p2 = os.path.dirname(p1)
    p3 = os.path.dirname(p2)
    for d_sys in (p2, p1, here):
        if os.path.isdir(d_sys) and d_sys not in sys.path:
            sys.path.insert(0, d_sys)

    gm_pfad = next(
        (
            os.path.join(d_k, "gauge_muon_holstermann_4rail_lab.py")
            for d_k in (here, p1, p2, p3, os.getcwd())
            if os.path.isfile(os.path.join(d_k, "gauge_muon_holstermann_4rail_lab.py"))
        ),
        "",
    )
    gm6 = None
    if gm_pfad:
        spec = importlib.util.spec_from_file_location("gauge_muon_holstermann_4rail_lab", gm_pfad)
        gm6 = importlib.util.module_from_spec(spec)
        sys.modules["gauge_muon_holstermann_4rail_lab"] = gm6
        spec.loader.exec_module(gm6)
    else:
        try:
            import gauge_muon_holstermann_4rail_lab as gm6
        except ImportError:
            return _baue_pi5_einzeldatei_fallback(None)

    loaded, pfade, sha_before = {}, {}, {}
    try:
        csn_mod, csn_pfad = gm6._lade_modul(
            "co_ir_strip_node",
            ("co_ir_strip_node.py", "co_ir_strip_node_standalone.py", "co_ir_strip_node_3.py"),
        )
    except FileNotFoundError:
        return _baue_pi5_einzeldatei_fallback(gm6)
    loaded["co_ir_strip_node"] = csn_mod
    pfade["co_ir_strip_node"] = csn_pfad
    sha_before["co_ir_strip_node"] = _sha256(csn_pfad)

    for m_name, kands in (
        ("Spinmodul", ("Spinmodul.py", "co_ir_strip_node_standalone.py")),
        ("Planck", ("Planck.py", "cpass_sdk_bridge.py", "co_ir_strip_node_standalone.py")),
    ):
        m_obj, m_pfad = gm6._lade_modul(m_name, kands)
        if not hasattr(m_obj, "KOBALT_REFERENZ") and hasattr(m_obj, "KOBALT_BILAYER_REFERENZ"):
            m_obj.KOBALT_REFERENZ = m_obj.KOBALT_BILAYER_REFERENZ
        if not hasattr(m_obj, "KOBALT_BILAYER_REFERENZ") and hasattr(csn_mod, "KOBALT_BILAYER_REFERENZ"):
            m_obj.KOBALT_BILAYER_REFERENZ = csn_mod.KOBALT_BILAYER_REFERENZ
        loaded[m_name] = m_obj
        pfade[m_name] = m_pfad
        sha_before[m_name] = _sha256(m_pfad)

    _, h4_fallback, tm4_fallback, sf5_fallback = gm6._baue_standalone_selftest_module(csn_mod)

    for m_name, kands, fb_mod in (
        ("holstermann_4rail_arithmetic", ("holstermann_4rail_arithmetic.py",), h4_fallback),
        ("tensor_mbob_4rail_analyzer", ("tensor_mbob_4rail_analyzer.py",), tm4_fallback),
        (
            "superdence_fock_holstermann_ml",
            ("superdence_fock_holstermann_ml.py", "superdense_fock_holstermann_ml.py"),
            sf5_fallback,
        ),
    ):
        try:
            m_obj, m_pfad = gm6._lade_modul(m_name, kands)
            loaded[m_name] = m_obj
            pfade[m_name] = m_pfad
            sha_before[m_name] = _sha256(m_pfad)
        except FileNotFoundError:
            loaded[m_name] = fb_mod

    for m_obj in loaded.values():
        gm6._installiere_ram_modul_bruecke(m_obj, loaded, pfade)

    h4_mod = loaded["holstermann_4rail_arithmetic"]
    tm4_mod = loaded["tensor_mbob_4rail_analyzer"]
    sf5_mod = loaded["superdence_fock_holstermann_ml"]

    cfg_095 = dict(csn_mod.DEFAULT_STRIP_CFG)
    cfg_095["fabrication_mode"] = "sputtered_poly"
    cfg_095["d_co_m"] = 0.95e-9
    cfg_095["d_ir_m"] = 4.0e-9
    cfg_095["b_ext_tesla"] = 0.0
    cfg_095["i_dc_default_mA"] = float(i_dc_mA)
    cfg_095["f_lockin_hz"] = float(f_lockin_hz)

    bus_cfg_s4 = dict(csn_mod.DEFAULT_4RAIL_BUS_CFG)
    bus_cfg_s4["c_couple_leg_F"] = float(c_couple_s4_uF) * 1e-6
    bus_cfg_s4["cmrr_dB"] = float(cmrr_s4_dB)
    bus_cfg_s4["f_lockin_hz"] = float(f_lockin_hz)
    bus_cfg_s4["amp_noise_nV_rtHz"] = 1.00

    kobalt_ref = dict(csn_mod.KOBALT_BILAYER_REFERENZ)
    tol_scales = (1.000, 1.010, 0.990, 1.004)
    polarities = (+1, -1, +1, +1)
    strips = [
        csn_mod.CoIrQuartzStripNode(
            k, m_z=polarities[k], eps_d_mev=-135.0, cfg=cfg_095,
            sm_mod=loaded["Spinmodul"], kobalt_prop=kobalt_ref, thickness_scale=tol_scales[k],
        )
        for k in range(4)
    ]
    bus = csn_mod.FourRailLockinBus(strips, bus_cfg=bus_cfg_s4, i_dc_mA=float(i_dc_mA))

    if hasattr(h4_mod, "FourRailArithmeticUnit") and hasattr(loaded["Planck"], "loese_exaktes_farkas_zertifikat"):
        alu = h4_mod.FourRailArithmeticUnit(bus, csn_mod, loaded["Planck"])
        real_h4_alu = True
    else:
        alu, _, _ = h4_fallback.baue_standard_4schienen_rechenbank(cfg_095)
        alu.bus = bus
        real_h4_alu = False

    if use_muon or train_muon:
        net_muon, muon_info = _lade_oder_speichere_muon_json(
            alu, sf5_mod, gm6, muon_json_pfad, train_if_missing=bool(train_muon or use_muon), epochs=muon_epochs
        )
    else:
        net_muon, muon_info = None, {"source": "disabled_step1_fast_start"}

    return {
        "gm6": gm6,
        "csn": csn_mod,
        "h4": h4_mod,
        "tm4": tm4_mod,
        "sf5": sf5_mod,
        "bus": bus,
        "alu": alu,
        "real_h4_alu": real_h4_alu,
        "net_muon": net_muon,
        "muon_info": muon_info,
        "state_order": tuple(tm4_mod.STATE_ORDER),
        "pfade": pfade,
        "sha_before": sha_before,
    }


def pruefe_sha256_unveraendert(suite: dict) -> None:
    for m_name, m_pfad in suite["pfade"].items():
        assert _sha256(m_pfad) == suite["sha_before"][m_name], f"SHA-256-Verletzung bei {m_name}!"


# =============================================================================
# 2. MOSFET-LASERTAKT + AO_SYNC (GPIO 18 & GPIO 19) & ADS131M04-24-BIT-SPI-HAL
# =============================================================================
class MosfetLaserSyncController:
    """
    Steuert den elektronischen Lasertakt (IRLML6344-MOSFET / LDM-10-650-M.1 TTL
    an GPIO 18) sowie den phasenstarren Pluto+-Referenzausgang `AO_SYNC` (GPIO 19).
    Erlaubt elektronisches Dunkelschalten (`set_laser_enabled(False)`) fuer Messung 1
    und symmetrische Pulsweiten-Absenkung (`set_duty_cycle(0.25)` -> 70,71 % 1f-Hub
    bei exakt 0,00 deg Phasenversatz!) fuer Messung 4a im geschlossenen Roehrchen.
    """

    def __init__(
        self,
        freq_hz: float = 1000.0,
        pin_mosfet: int = 18,
        pin_ao_sync: int = 19,
        enable_hw_gpio: bool = True,
    ):
        self.freq_hz = max(10.0, float(freq_hz))
        self.pin_mosfet = int(pin_mosfet)
        self.pin_ao_sync = int(pin_ao_sync)
        self.laser_enabled = True
        self.duty_cycle = 0.50
        self._mode = "software_virtual"
        self._lgpio = None
        self._h = None
        self._rpigpio = None
        self._pwm_m = None
        self._pwm_ao = None
        self._t0 = time.perf_counter()

        if enable_hw_gpio:
            try:
                import lgpio
                for chip_idx in (4, 0):
                    try:
                        self._h = lgpio.gpiochip_open(chip_idx)
                        break
                    except Exception:
                        continue
                if self._h is not None:
                    self._lgpio = lgpio
                    lgpio.gpio_claim_output(self._h, self.pin_mosfet, 0)
                    lgpio.gpio_claim_output(self._h, self.pin_ao_sync, 0)
                    self._mode = "lgpio_tx_pwm"
                    self._apply_hw_pwm()
            except Exception:
                try:
                    import RPi.GPIO as GPIO
                    self._rpigpio = GPIO
                    GPIO.setwarnings(False)
                    GPIO.setmode(GPIO.BCM)
                    GPIO.setup(self.pin_mosfet, GPIO.OUT, initial=GPIO.LOW)
                    GPIO.setup(self.pin_ao_sync, GPIO.OUT, initial=GPIO.LOW)
                    self._pwm_m = GPIO.PWM(self.pin_mosfet, self.freq_hz)
                    self._pwm_ao = GPIO.PWM(self.pin_ao_sync, self.freq_hz)
                    self._pwm_m.start(50.0)
                    self._pwm_ao.start(50.0)
                    self._mode = "rpigpio_pwm"
                except Exception:
                    self._mode = "software_virtual"

    def _apply_hw_pwm(self) -> None:
        eff_duty_pct = (self.duty_cycle * 100.0) if self.laser_enabled else 0.0
        if self._mode == "lgpio_tx_pwm" and self._lgpio is not None and self._h is not None:
            self._lgpio.tx_pwm(self._h, self.pin_mosfet, self.freq_hz, eff_duty_pct)
            # AO_SYNC fuer Pluto+ laeuft auch im Dunkelfenster phasenstarr mit 50 % weiter!
            self._lgpio.tx_pwm(self._h, self.pin_ao_sync, self.freq_hz, 50.0)
        elif self._mode == "rpigpio_pwm" and self._pwm_m is not None and self._pwm_ao is not None:
            self._pwm_m.ChangeFrequency(self.freq_hz)
            self._pwm_m.ChangeDutyCycle(eff_duty_pct)
            self._pwm_ao.ChangeFrequency(self.freq_hz)
            self._pwm_ao.ChangeDutyCycle(50.0)

    def set_frequency(self, freq_hz: float) -> None:
        self.freq_hz = max(10.0, float(freq_hz))
        self._apply_hw_pwm()

    def set_laser_enabled(self, enabled: bool) -> None:
        self.laser_enabled = bool(enabled)
        self._apply_hw_pwm()

    def set_duty_cycle(self, duty_0_to_0p5: float) -> None:
        self.duty_cycle = float(np.clip(duty_0_to_0p5, 0.0, 0.50))
        self._apply_hw_pwm()

    def reference_square_wave(self, t_arr: np.ndarray) -> np.ndarray:
        """50-%-Referenztakt (= AO_SYNC) fuer den digitalen 1f/2f-Lock-in."""
        ph = (t_arr * self.freq_hz) % 1.0
        return (ph < 0.50).astype(float)

    def optical_gate_wave(self, t_arr: np.ndarray) -> np.ndarray:
        """Symmetrisch um t = T/4 zentrierter Laser-Puls (0,000 deg 1f-Phasenversatz bei Dimmung!)."""
        if (not self.laser_enabled) or self.duty_cycle <= 1e-6:
            return np.zeros_like(t_arr)
        ph = (t_arr * self.freq_hz) % 1.0
        lo = 0.25 - 0.5 * self.duty_cycle
        hi = 0.25 + 0.5 * self.duty_cycle
        return ((ph >= lo) & (ph < hi)).astype(float)

    def close(self) -> None:
        if self._mode == "lgpio_tx_pwm" and self._lgpio is not None and self._h is not None:
            try:
                self._lgpio.tx_pwm(self._h, self.pin_mosfet, self.freq_hz, 0.0)
                self._lgpio.tx_pwm(self._h, self.pin_ao_sync, self.freq_hz, 0.0)
                self._lgpio.gpiochip_close(self._h)
            except Exception:
                pass
            self._h = None
        elif self._mode == "rpigpio_pwm" and self._rpigpio is not None:
            try:
                if self._pwm_m is not None:
                    self._pwm_m.stop()
                if self._pwm_ao is not None:
                    self._pwm_ao.stop()
                self._rpigpio.cleanup([self.pin_mosfet, self.pin_ao_sync])
            except Exception:
                pass
            self._rpigpio = None


class FourRailBackendBase:
    backend_name: str = "base"
    mux_skew_factor: float = 0.0
    last_chopper_source: str = "unknown"
    mosfet_ctrl: MosfetLaserSyncController | None = None

    def capture_frame(self, n_samples: int, fs_hz: float) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        raise NotImplementedError

    def close(self) -> None:
        if self.mosfet_ctrl is not None:
            self.mosfet_ctrl.close()
            self.mosfet_ctrl = None

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc_val, exc_tb):
        self.close()
        return False


class _Pi5GpioAdapter:
    """Kapselt lgpio / RPi.GPIO fuer digitale Steuer- und Interrupt-Pins am Pi 5."""

    def __init__(
        self,
        input_pins: tuple[int, ...] = (17,),
        output_pins_init: dict[int, int] | None = None,
    ):
        self.input_pins = tuple(int(p) for p in input_pins)
        self.output_pins_init = dict(output_pins_init or {})
        self._mode = None
        self._h = None
        self._gpio = None

        try:
            import lgpio
            self._lgpio = lgpio
            for chip_idx in (4, 0):
                try:
                    self._h = lgpio.gpiochip_open(chip_idx)
                    break
                except Exception:
                    continue
            if self._h is None:
                raise RuntimeError("Kein gpiochip (4 oder 0) oeffenbar.")
            for p_in in self.input_pins:
                lgpio.gpio_claim_input(self._h, p_in)
            for p_out, val0 in self.output_pins_init.items():
                lgpio.gpio_claim_output(self._h, int(p_out), int(val0))
            self._mode = "lgpio"
        except Exception:
            import RPi.GPIO as GPIO
            self._gpio = GPIO
            GPIO.setwarnings(False)
            GPIO.setmode(GPIO.BCM)
            for p_in in self.input_pins:
                GPIO.setup(p_in, GPIO.IN)
            for p_out, val0 in self.output_pins_init.items():
                GPIO.setup(int(p_out), GPIO.OUT, initial=(GPIO.HIGH if val0 else GPIO.LOW))
            self._mode = "rpigpio"

    def read_pin(self, pin: int) -> int:
        if self._mode == "lgpio":
            return int(self._lgpio.gpio_read(self._h, pin))
        return int(self._gpio.input(pin))

    def write_pin(self, pin: int, val: int) -> None:
        if self._mode == "lgpio":
            self._lgpio.gpio_write(self._h, int(pin), int(val))
        elif self._gpio is not None:
            self._gpio.output(int(pin), int(val))

    def close(self) -> None:
        if self._mode == "lgpio" and self._h is not None:
            try:
                self._lgpio.gpiochip_close(self._h)
            finally:
                self._h = None
        elif self._mode == "rpigpio" and self._gpio is not None:
            try:
                all_p = list(self.input_pins) + list(self.output_pins_init.keys())
                if all_p:
                    self._gpio.cleanup(all_p)
            finally:
                self._gpio = None


QUARTZ_SINGLE_CRYSTAL_MODES_HZ = (
    (6_200.0,     1200.0, "Biegemode (20x20x0,5 mm Platte)"),
    (95_000.0,    2400.0, "90-Grad Y-Schermode d26=-2*d11 (Kupferband -Y/+Y)"),
    (143_000.0,   2500.0, "X-Laengsdehnung d11 (Kupferband -X/+X)"),
    (3_800_000.0, 3200.0, "Dickenschermode (0,5 mm Z-Cut)"),
    (6_320_000.0, 3500.0, "Dickenlaengsmode (0,5 mm Z-Cut)"),
)


class AD9833CopperStripController:
    """
    Pi-5-Hardware- & Simulations-Treiber fuer den AD9833 DDS-Synthesizer
    (0..12,5 MHz, 25-MHz-Quarz -> 0,0931-Hz-Schritte, MakerMind RBS17222 5x-Amp
    ~3,0 Vpp / 50 Ohm ueber 100 nF DC-Block an die zwei 1,5-mm-Kupferstreifen
    am 20x20x0,5-mm-Z-Cut-alpha-Quarz-Einkristall).

    Nutzt bewusst 3 freie GPIO-Pins im SPI-Mode-2-Bitbang (`SDATA=BCM 5` Pin 29,
    `SCLK=BCM 6` Pin 31, `FSYNC=BCM 13` Pin 33 @ 3,3 V), damit `SPI0` (Mode 1,
    8 MHz) unterbrechungsfrei fuer den 24-Bit-`ADS131M04` reserviert bleibt!
    """

    def __init__(
        self,
        pin_sdata: int = 5,
        pin_sclk: int = 6,
        pin_fsync: int = 13,
        mclk_hz: float = 25_000_000.0,
        freq_hz: float = 143_000.0,
        waveform: str = "sine",
        output_stage: str = "amp_5x",
        enabled: bool = True,
        enable_hw_gpio: bool = True,
    ):
        self.pin_sdata = int(pin_sdata)
        self.pin_sclk = int(pin_sclk)
        self.pin_fsync = int(pin_fsync)
        self.mclk_hz = float(mclk_hz)
        self._gpio: _Pi5GpioAdapter | None = None
        self.hw_mode = "software_virtual"
        self._initialized = False
        self.tx_word_log: list[int] = []

        if enable_hw_gpio:
            try:
                self._gpio = _Pi5GpioAdapter(
                    input_pins=(),
                    output_pins_init={
                        self.pin_sdata: 0,
                        self.pin_sclk: 1,
                        self.pin_fsync: 1,
                    },
                )
                self.hw_mode = f"pi5_{self._gpio._mode}_bitbang_bcm_{self.pin_sdata}_{self.pin_sclk}_{self.pin_fsync}"
            except Exception:
                self._gpio = None
                self.hw_mode = "software_virtual"

        self.state = self.set_output(
            freq_hz=freq_hz,
            waveform=waveform,
            output_stage=output_stage,
            enabled=enabled,
            reset_phase=True,
        )

    def _write_spi_word16_mode2(self, word16: int) -> None:
        w = int(word16) & 0xFFFF
        self.tx_word_log.append(w)
        if len(self.tx_word_log) > 64:
            self.tx_word_log = self.tx_word_log[-64:]
        if self._gpio is None:
            return
        g = self._gpio
        g.write_pin(self.pin_sclk, 1)
        g.write_pin(self.pin_fsync, 0)
        for bit_idx in range(15, -1, -1):
            g.write_pin(self.pin_sdata, (w >> bit_idx) & 1)
            g.write_pin(self.pin_sclk, 0)
            g.write_pin(self.pin_sclk, 1)
        g.write_pin(self.pin_fsync, 1)

    @staticmethod
    def berechne_quarz_piezo_antwort(
        freq_hz: float,
        output_stage: str = "amp_5x",
        waveform: str = "sine",
        enabled: bool = True,
        mclk_hz: float = 25_000_000.0,
    ) -> dict:
        f_clamped = float(max(0.0, min(0.5 * float(mclk_hz), float(freq_hz))))
        tuning_word = int(round(f_clamped * (2 ** 28) / float(mclk_hz)))
        f_actual = tuning_word * float(mclk_hz) / float(2 ** 28)

        vpp = 0.0 if not enabled else (3.0 if output_stage == "amp_5x" else 0.60)
        wf_fund = {"sine": 1.0, "triangle": 8.0 / (math.pi ** 2), "square": 4.0 / math.pi}.get(waveform, 1.0)
        v_pk_1f = 0.5 * vpp * wf_fund

        gap_m = 17.0e-3
        d_11 = 2.31e-12
        s_static = d_11 * (v_pk_1f / gap_m)

        gain_res = 1.0
        q_active = 1.0
        nearest_lbl = "Statische Piezo-Anregung (ausserhalb Eigenresonanz)"
        for f0, q_m, lbl in QUARTZ_SINGLE_CRYSTAL_MODES_HZ:
            gamma_hwhm = 0.5 * (f0 / q_m)
            lor = q_m / math.sqrt(1.0 + ((f_actual - f0) / max(0.1, gamma_hwhm)) ** 2)
            if lor > gain_res:
                gain_res = lor
                q_active = q_m
            if abs(f_actual - f0) <= 5.0 * gamma_hwhm:
                nearest_lbl = f"{lbl} @ {f0:,.1f} Hz"

        s_dyn = s_static * gain_res
        u_edge_pm = s_dyn * (20.0e-3 / math.pi) * 1e12

        lsb_14 = 0x4000 | (tuning_word & 0x3FFF)
        msb_14 = 0x4000 | ((tuning_word >> 14) & 0x3FFF)
        ctrl_run = 0x2000 if waveform == "sine" else (0x2002 if waveform == "triangle" else 0x2028)
        if not enabled:
            ctrl_run |= 0x00C0

        return {
            "active": bool(enabled),
            "driver": "ad9833_copper_strip",
            "freq_hz": round(f_actual, 4),
            "rf_freq_mhz": round(f_actual / 1.0e6, 7),
            "tuning_word_28bit": tuning_word,
            "ctrl_word_int": ctrl_run,
            "lsb14_word_int": lsb_14,
            "msb14_word_int": msb_14,
            "spi_words_hex": [f"0x{ctrl_run:04X}", f"0x{lsb_14:04X}", f"0x{msb_14:04X}"],
            "waveform": waveform,
            "output_stage": output_stage,
            "vpp_V": round(vpp, 2),
            "resonance_gain_x": round(gain_res, 2),
            "q_factor_est": q_active,
            "strain_est": float(f"{s_dyn:.3e}"),
            "edge_disp_pm": round(u_edge_pm, 2),
            "nearest_mode": nearest_lbl,
            "dds_band_0_160mhz_ok": True,
        }

    def set_output(
        self,
        freq_hz: float,
        waveform: str = "sine",
        output_stage: str = "amp_5x",
        enabled: bool = True,
        reset_phase: bool = False,
    ) -> dict:
        info = self.berechne_quarz_piezo_antwort(
            freq_hz=freq_hz,
            output_stage=output_stage,
            waveform=waveform,
            enabled=enabled,
            mclk_hz=self.mclk_hz,
        )
        ctrl_run = info.pop("ctrl_word_int")
        lsb_14 = info.pop("lsb14_word_int")
        msb_14 = info.pop("msb14_word_int")

        if reset_phase or (not self._initialized):
            self._write_spi_word16_mode2(0x2100)
            self._write_spi_word16_mode2(lsb_14)
            self._write_spi_word16_mode2(msb_14)
            self._write_spi_word16_mode2(0xC000)
            self._write_spi_word16_mode2(ctrl_run)
            self._initialized = True
        else:
            self._write_spi_word16_mode2(ctrl_run)
            self._write_spi_word16_mode2(lsb_14)
            self._write_spi_word16_mode2(msb_14)

        info["hw_mode"] = self.hw_mode
        info["pins_bcm"] = {"SDATA": self.pin_sdata, "SCLK": self.pin_sclk, "FSYNC": self.pin_fsync}
        info["mode"] = f"ad9833_copper_{waveform}"
        self.state = info
        return dict(info)

    def close(self) -> None:
        if self._gpio is not None:
            try:
                self._write_spi_word16_mode2(0x20C0)
            except Exception:
                pass
            self._gpio.close()
            self._gpio = None


class ADS131M04SpiBackend(FourRailBackendBase):
    """
    Simultaner 4-Kanal-24-Bit-Delta-Sigma-ADC TI ADS131M04 direkt an SPI0 des Pi 5
    (5V-USB-C-Versorgung -> +/-5V Analog fuer AD8429 + 3,3V AVDD/DVDD fuer ADS131M04):
      - SPI Mode 1 (CPOL=0, CPHA=1), 6 Woerter x 24 Bit = 18 Bytes pro Frame:
        [STATUS (3B), CH0 (3B), CH1 (3B), CH2 (3B), CH3 (3B), CRC (3B)]
      - Konfiguriert automatisch das CLOCK-Register (0x03) passend zur Abtastrate
        (250 SPS .. 32 kSPS bei 8,192 MHz CLKIN, f_MOD = 4,096 MHz).
      - Synchronisiert wahlweise auf den internen MOSFET/AO_SYNC-Takt (`mosfet`)
        oder auf GPIO 17 (`chopper`).
    """

    backend_name = "ads131m04"

    _OSR_TABLE = (
        (32000, 0b000),
        (16000, 0b001),
        (8000,  0b010),
        (4000,  0b011),
        (2000,  0b100),
        (1000,  0b101),
        (500,   0b110),
        (250,   0b111),
    )

    def __init__(
        self,
        spi_bus: int = 0,
        spi_dev: int = 0,
        pin_drdy: int = 25,
        pin_reset: int = 24,
        pin_chopper: int = 17,
        clock_mode: str = "mosfet",
        mod_freq_hz: float = 1000.0,
        pga_gain: int = 1,
        input_divider: float = 1.0,
    ):
        import spidev
        self.pin_drdy = int(pin_drdy)
        self.pin_reset = int(pin_reset)
        self.pin_chopper = int(pin_chopper)
        self.clock_mode = str(clock_mode)
        self.pga_gain = max(1, int(pga_gain))
        self.lsb_v = ((1.2 / float(self.pga_gain)) / 8_388_608.0) * float(input_divider)

        in_pins = (self.pin_drdy, self.pin_chopper) if self.clock_mode == "chopper" else (self.pin_drdy,)
        self.gpio = _Pi5GpioAdapter(input_pins=in_pins, output_pins_init={self.pin_reset: 1})

        self.spi = spidev.SpiDev()
        self.spi.open(int(spi_bus), int(spi_dev))
        self.spi.max_speed_hz = 8_000_000
        self.spi.mode = 0b01  # ADS131M04 verlangt zwingend SPI Mode 1 (CPOL=0, CPHA=1)!

        self._hardware_reset()
        self._configured_fs = 0.0

        if self.clock_mode != "chopper":
            self.mosfet_ctrl = MosfetLaserSyncController(freq_hz=mod_freq_hz, enable_hw_gpio=True)
            self.last_chopper_source = f"mosfet_gpio18_ao_sync_gpio19 ({self.mosfet_ctrl._mode})"
        else:
            self.last_chopper_source = "gpio17_tcst2103"

    def _hardware_reset(self) -> None:
        self.gpio.write_pin(self.pin_reset, 0)
        time.sleep(0.001)
        self.gpio.write_pin(self.pin_reset, 1)
        time.sleep(0.005)
        # Dummy-NULL-Frame zum Leeren des STATUS-Registers nach POR:
        self.spi.xfer2([0x00] * 18)

    def _write_reg_16(self, addr: int, val16: int) -> None:
        cmd = 0x6000 | ((int(addr) & 0x3F) << 7) | 0x00  # WREG 1 Register
        tx = [0x00] * 18
        tx[0], tx[1], tx[2] = (cmd >> 8) & 0xFF, cmd & 0xFF, 0x00
        tx[3], tx[4], tx[5] = (val16 >> 8) & 0xFF, val16 & 0xFF, 0x00
        self.spi.xfer2(tx)

    def _configure_osr_for_fs(self, fs_hz: float) -> float:
        best_sps, best_bits = min(self._OSR_TABLE, key=lambda it: abs(it[0] - float(fs_hz)))
        if abs(self._configured_fs - best_sps) > 1e-3:
            # CLOCK Register (0x03): CH3..CH0 = 1111 (0x0F00), OSR = best_bits << 2, PWR = 10 (High-Res)
            clock_val = 0x0F00 | (best_bits << 2) | 0x02
            self._write_reg_16(0x03, clock_val)
            self._configured_fs = float(best_sps)
        return self._configured_fs

    @staticmethod
    def decode_24bit_twos_complement_frame(raw18: list[int] | bytes) -> tuple[int, list[int]]:
        status16 = (raw18[0] << 8) | raw18[1]
        ch_codes = []
        for ch in range(4):
            off = 3 * (ch + 1)
            c24 = (raw18[off] << 16) | (raw18[off + 1] << 8) | raw18[off + 2]
            if c24 & 0x800000:
                c24 -= 0x1000000
            ch_codes.append(c24)
        return status16, ch_codes

    def _wait_drdy_low(self, timeout_s: float = 0.005) -> None:
        t_end = time.perf_counter() + timeout_s
        while self.gpio.read_pin(self.pin_drdy) == 1:
            if time.perf_counter() > t_end:
                break

    def capture_frame(self, n_samples: int, fs_hz: float) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        actual_fs = self._configure_osr_for_fs(fs_hz)
        data_v = np.zeros((int(n_samples), 4), dtype=float)
        chop_ref = np.zeros(int(n_samples), dtype=float)
        t_arr = np.zeros(int(n_samples), dtype=float)

        # Synchronisiere auf erste DRDY-Fallflanke:
        self._wait_drdy_low()
        t0 = time.perf_counter()

        for i in range(int(n_samples)):
            self._wait_drdy_low()
            t_now = time.perf_counter() - t0
            raw18 = self.spi.xfer2([0x00] * 18)
            _, codes = self.decode_24bit_twos_complement_frame(raw18)
            t_arr[i] = t_now
            for ch in range(4):
                data_v[i, ch] = codes[ch] * self.lsb_v
            if self.clock_mode == "chopper":
                chop_ref[i] = float(self.gpio.read_pin(self.pin_chopper))

        if self.clock_mode != "chopper" and self.mosfet_ctrl is not None:
            # Exakte digitale Phasenreferenz des eigenen MOSFET-/AO_SYNC-Takts:
            t_uniform = np.arange(int(n_samples), dtype=float) / actual_fs
            t_arr = t_uniform
            chop_ref = self.mosfet_ctrl.reference_square_wave(t_uniform)
        return t_arr, data_v, chop_ref

    def close(self) -> None:
        super().close()
        if getattr(self, "spi", None) is not None:
            try:
                self.spi.close()
            finally:
                self.spi = None
        if getattr(self, "gpio", None) is not None:
            self.gpio.close()
            self.gpio = None


class AD7606SpiBackend(FourRailBackendBase):
    """Simultane 4-Kanal-16-Bit-Erfassung (+/- 5 V) ueber SPI0."""

    backend_name = "ad7606"

    def __init__(
        self,
        spi_bus: int = 0,
        spi_dev: int = 0,
        v_range: float = 5.0,
        chopper_pin: int = 17,
        clock_mode: str = "mosfet",
        mod_freq_hz: float = 1000.0,
    ):
        import spidev
        self.v_range = float(v_range)
        self.clock_mode = str(clock_mode)
        self.pin_chopper = int(chopper_pin)
        self.gpio = _Pi5GpioAdapter(
            input_pins=(self.pin_chopper, 27),
            output_pins_init={22: 1, 23: 0},
        )
        self.gpio.write_pin(23, 1)
        time.sleep(0.00005)
        self.gpio.write_pin(23, 0)
        self.spi = spidev.SpiDev()
        self.spi.open(int(spi_bus), int(spi_dev))
        self.spi.max_speed_hz = 8_000_000
        self.spi.mode = 0b10
        if self.clock_mode != "chopper":
            self.mosfet_ctrl = MosfetLaserSyncController(freq_hz=mod_freq_hz, enable_hw_gpio=True)
            self.last_chopper_source = f"mosfet_gpio18_ao_sync_gpio19 ({self.mosfet_ctrl._mode})"
        else:
            self.last_chopper_source = "gpio17_tcst2103"

    def capture_frame(self, n_samples: int, fs_hz: float) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        dt = 1.0 / float(fs_hz)
        data_v = np.zeros((n_samples, 4), dtype=float)
        chop_ref = np.zeros(n_samples, dtype=float)
        t_arr = np.zeros(n_samples, dtype=float)
        lsb = self.v_range / 32768.0
        t0 = time.perf_counter()
        next_t = t0

        for i in range(n_samples):
            while time.perf_counter() < next_t:
                pass
            t_now = time.perf_counter() - t0
            self.gpio.write_pin(22, 0)
            self.gpio.write_pin(22, 1)
            t_dl = time.perf_counter() + 0.002
            while self.gpio.read_pin(27) == 1 and time.perf_counter() < t_dl:
                pass
            raw8 = self.spi.xfer2([0x00] * 8)
            if self.clock_mode == "chopper":
                chop_ref[i] = float(self.gpio.read_pin(self.pin_chopper))
            t_arr[i] = t_now
            for ch in range(4):
                code = (raw8[2 * ch] << 8) | raw8[2 * ch + 1]
                if code >= 0x8000:
                    code -= 0x10000
                data_v[i, ch] = code * lsb
            next_t += dt

        if self.clock_mode != "chopper" and self.mosfet_ctrl is not None:
            chop_ref = self.mosfet_ctrl.reference_square_wave(t_arr)
        return t_arr, data_v, chop_ref

    def close(self) -> None:
        super().close()
        if getattr(self, "spi", None) is not None:
            try:
                self.spi.close()
            finally:
                self.spi = None
        if getattr(self, "gpio", None) is not None:
            self.gpio.close()
            self.gpio = None


class HybridTwinSimulatorBackend(FourRailBackendBase):
    """
    Physikalischer Emulator deines finalen Direkt-Roehrchen-Aufbaus:
      - Laser   : LDM-10-650-M.1 (10 mW, 650 nm, TTL per MOSFET an GPIO 18 + AO_SYNC GPIO 19)
      - Q1..Q3  : 3x ams OSRAM BPW 34 S (10-Ohm-Shunt -> AD8429 [G1..G3])
      - Q4 (S4) : Geschwaerzte 5-mm-PCX-Linse (#8032) -> 0,4-mm-IWF22-Ir auf Kobalt/Z-Cut-Quarz
                  inkl. Carslaw-Jaeger-Frequenzgang (400 Hz .. 10 kHz), 20-uF-WIMA, 3,5-mA-LM334Z
                  aus +/-5,0 V (5V USB-C DC/DC + LDO) -> 24-Bit-ADS131M04.
    """

    backend_name = "sim"

    STATE_STOKES = {
        "Psi_plus_Beth":  ( 0.0,                  +1.0 / math.sqrt(2.0), -1.0 / math.sqrt(2.0)),
        "Psi_minus_Beth": (-1.0 / math.sqrt(2.0),  0.0,                  +1.0 / math.sqrt(2.0)),
        "Beth_Gemisch":   (-0.5 / math.sqrt(2.0), +0.5 / math.sqrt(2.0),  0.0),
        "Phi_plus_Hel":   (+1.0 / math.sqrt(2.0),  0.0,                  +1.0 / math.sqrt(2.0)),
        "Phi_minus_Hel":  ( 0.0,                  -1.0 / math.sqrt(2.0), -1.0 / math.sqrt(2.0)),
        "Hel_Gemisch":    (+0.5 / math.sqrt(2.0), -0.5 / math.sqrt(2.0),  0.0),
        "Unpol_Cal":      ( 0.0,                   0.0,                   0.0),
        "Dualpol_45":     ( 0.0,                  +1.0 / math.sqrt(2.0), +1.0 / math.sqrt(2.0)),
        "Dualpol_135":    ( 0.0,                  -1.0 / math.sqrt(2.0), -1.0 / math.sqrt(2.0)),
    }

    def __init__(
        self,
        mod_freq_hz: float = 1000.0,
        clock_mode: str = "mosfet",
        fiber_skew_deg: float = 28.0,
        laser_on: bool = True,
        laser_drift: float = 1.0,
        i_dc_s4_mA: float = 3.5,
        c_couple_s4_uF: float = 20.0,
        preamp_gains: list[float] | None = None,
        seed: int = 42,
    ):
        self.clock_mode = str(clock_mode)
        self.mosfet_ctrl = MosfetLaserSyncController(freq_hz=mod_freq_hz, enable_hw_gpio=False)
        self.mosfet_ctrl.set_laser_enabled(laser_on)
        self.last_chopper_source = (
            "sim_mosfet_gpio18_ao_sync_gpio19" if self.clock_mode != "chopper" else "sim_gpio17_tcst2103"
        )
        self.fiber_skew_deg = float(fiber_skew_deg)
        self.laser_drift = float(laser_drift)
        self.i_dc_s4_mA = float(i_dc_s4_mA)
        self.c_couple_s4_uF = float(c_couple_s4_uF)
        self.preamp_gains = list(preamp_gains) if preamp_gains is not None else [250.0, 250.0, 250.0, 994.4]
        self.s4_contact_scale = 1.0
        self.bench_geometry = "180_cal"
        self.opal_angle_deg = 45.0
        self.s4_bias_mode = "cp_3p5mA"
        self.ad9833_strain = 0.0
        self.current_state = "Phi_plus_Hel"
        self.rng = np.random.default_rng(int(seed))
        self.closed = False

    @property
    def laser_on(self) -> bool:
        return self.mosfet_ctrl.laser_enabled if self.mosfet_ctrl is not None else True

    @laser_on.setter
    def laser_on(self, val: bool) -> None:
        if self.mosfet_ctrl is not None:
            self.mosfet_ctrl.set_laser_enabled(bool(val))

    def capture_frame(self, n_samples: int, fs_hz: float) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        t_arr = np.arange(int(n_samples), dtype=float) / float(fs_hz)
        f_mod = self.mosfet_ctrl.freq_hz if self.mosfet_ctrl is not None else 1000.0
        chop_sq = self.mosfet_ctrl.reference_square_wave(t_arr)
        opt_gate = self.mosfet_ctrl.optical_gate_wave(t_arr)
        g_vec = np.asarray(self.preamp_gains, dtype=float)

        # +/-5,0-V-LDO-Analogschiene + AD8429 Eingangs-Offset + 20-uF-DC-Block vor ADS131M04 (+/-1,2 V FS):
        dc_offsets_v = np.array([0.008, -0.011, 0.006, 0.014], dtype=float) * (g_vec / 994.4)
        v_cm_s4_v = (self.i_dc_s4_mA * 1e-3) * 19.5
        r_leak_ohm, r_bias_ohm = 20.0e9, 10.0e3
        cmrr_lin = 10.0 ** (-140.0 / 20.0)
        dc_offsets_v[3] += v_cm_s4_v * (r_bias_ohm / (r_bias_ohm + 2.0 * r_leak_ohm)) * cmrr_lin * g_vec[3]

        if not np.any(opt_gate > 0.0):
            noise_dark = self.rng.normal(0.0, 0.00009, size=(int(n_samples), 4))
            return t_arr, dc_offsets_v[None, :] + noise_dark, chop_sq

        # Thermischer LTI-Antwortfilter des Z-Cut-Quarz unter der 5-mm-PCX-Linse (#8032):
        ac_th_amp, th_lag_deg = _quarz_ac_thermalfaktor(f_mod, spot_diam_m=100.0e-6)
        fc_s4 = 1.0 / (2.0 * math.pi * r_bias_ohm * (self.c_couple_s4_uF * 1e-6))
        phi_rc_s4 = math.atan2(fc_s4, f_mod)

        # Exakte LTI-Faltung des MOSFET-Pulses fuer thermischen Quarz-Kontakt S4 (erhaelt Fourier-1f-Skalierung!):
        tau_eq = math.tan(abs(math.radians(th_lag_deg))) / (2.0 * math.pi * f_mod)
        dt = 1.0 / float(fs_hz)
        alpha_lti = dt / (max(1e-6, tau_eq) + dt)
        # 6 Perioden Einschwingvorlauf, damit kein Start-Transientenartefakt im Fenster liegt:
        n_warm = max(64, int(round(6.0 * fs_hz / f_mod)))
        t_warm = np.arange(-n_warm, int(n_samples), dtype=float) / float(fs_hz)
        gate_warm = self.mosfet_ctrl.optical_gate_wave(t_warm)
        th_wave = np.empty_like(gate_warm)
        acc = float(np.mean(gate_warm[: max(1, n_warm // 2)]))
        for idx_w, gw in enumerate(gate_warm):
            acc += alpha_lti * (float(gw) - acc)
            th_wave[idx_w] = acc
        ac_coir = th_wave[n_warm:] - np.mean(th_wave[n_warm:])
        # Normiere 1f-Gain auf Carslaw-Jaeger-Amplitude + 20-uF-RC-Phasendrehung:
        if abs(phi_rc_s4) > 1e-6:
            ac_coir = ac_coir * math.cos(phi_rc_s4)
        ac_opt = opt_gate - np.mean(opt_gate)

        s1_0, s2_0, s3_0 = self.STATE_STOKES[self.current_state]
        th = math.radians(self.fiber_skew_deg)
        s1 = math.cos(th) * s1_0 - math.sin(th) * s2_0
        s2 = math.sin(th) * s1_0 + math.cos(th) * s2_0
        s3 = s3_0 * math.cos(0.35 * th)

        g_i0 = self.laser_drift
        # LDM-10-650-M.1 (10 mW, 650 nm) im Direkt-Roehrchen + 5mm-PCX-Linse (#8032) auf Q4:
        # BPW 34 S an 10 Ohm: ~700 uV Spitze-Spitze (~175 mV bei G=250, innerhalb +/-1,2 V ADS131M04!)
        # Co/Ir S4 mit 5mm-Linse: ~38 uV Referenzhub * ac_th_amp (~19 mV bei 1 kHz & G=994,4)
        geom_refl = 1.0
        if self.bench_geometry == "90_opal":
            ang_detune = (float(self.opal_angle_deg) - 45.0) / 18.0
            geom_refl = 0.62 * math.exp(-0.5 * (ang_detune ** 2))
        if self.s4_bias_mode == "type_e_0mA":
            bias_fac = 0.646 * (61.0 / 31.8)
        elif self.s4_bias_mode == "seebeck_0mA" or abs(self.i_dc_s4_mA) < 0.05:
            bias_fac = 0.646
        else:
            bias_fac = 1.0
        if getattr(self, "apply_dx_fault", False):
            bias_fac *= _waermeglocke_eta_pi5(float(getattr(self, "sim_s4_dx_um", 0.0)))
        piezo_boost = 1.0 + min(0.18, float(self.ad9833_strain) * 1.2e5)
        in_bpw_v = np.array([704.0e-6, 688.0e-6, 712.0e-6], dtype=float) * g_vec[:3] * geom_refl
        in_coir_v = (56.0e-6 * ac_th_amp * g_vec[3]) * self.s4_contact_scale * geom_refl * bias_fac * piezo_boost

        u0 = in_bpw_v[0] * g_i0 * 0.5 * (1.0 + s1) * ac_opt
        u1 = in_bpw_v[1] * g_i0 * 0.5 * (1.0 + s2) * ac_opt
        u2 = in_bpw_v[2] * g_i0 * 0.5 * (1.0 + s3) * ac_opt
        u3_coir = in_coir_v * g_i0 * ac_coir

        noise_v = self.rng.normal(0.0, 0.00009, size=(int(n_samples), 4))
        return t_arr, dc_offsets_v[None, :] + np.column_stack([u0, u1, u2, u3_coir]) + noise_v, chop_sq

    def close(self) -> None:
        super().close()
        self.closed = True


def oeffne_backend(
    choice: str,
    sim_skew_deg: float,
    c_couple_s4_uF: float = 20.0,
    preamp_gains: list[float] | None = None,
    chopper_pin: int = 17,
    clock_mode: str = "mosfet",
    mod_freq_hz: float = 1000.0,
    adc_divider: float = 1.0,
) -> FourRailBackendBase:
    if choice == "ads131m04":
        return ADS131M04SpiBackend(
            pin_chopper=chopper_pin, clock_mode=clock_mode, mod_freq_hz=mod_freq_hz, input_divider=adc_divider
        )
    if choice == "ad7606":
        return AD7606SpiBackend(chopper_pin=chopper_pin, clock_mode=clock_mode, mod_freq_hz=mod_freq_hz)
    if choice == "sim":
        return HybridTwinSimulatorBackend(
            mod_freq_hz=mod_freq_hz,
            clock_mode=clock_mode,
            fiber_skew_deg=sim_skew_deg,
            c_couple_s4_uF=c_couple_s4_uF,
            preamp_gains=preamp_gains,
        )

    for name, builder in (
        (
            "ads131m04",
            lambda: ADS131M04SpiBackend(
                pin_chopper=chopper_pin, clock_mode=clock_mode, mod_freq_hz=mod_freq_hz, input_divider=adc_divider
            ),
        ),
        (
            "ad7606",
            lambda: AD7606SpiBackend(chopper_pin=chopper_pin, clock_mode=clock_mode, mod_freq_hz=mod_freq_hz),
        ),
    ):
        try:
            hw = builder()
            print(f"[AUTO-BACKEND] Pi-5-SPI-ADC '{name}' erkannt (Taktmodus={clock_mode}, f={mod_freq_hz:.0f} Hz).")
            return hw
        except Exception:
            continue
    print(f"[AUTO-BACKEND] Kein SPI-ADC am Bus -> starte Direkt-Roehrchen-Simulator (`sim`, {clock_mode} @ {mod_freq_hz:.0f} Hz).")
    return HybridTwinSimulatorBackend(
        mod_freq_hz=mod_freq_hz,
        clock_mode=clock_mode,
        fiber_skew_deg=sim_skew_deg,
        c_couple_s4_uF=c_couple_s4_uF,
        preamp_gains=preamp_gains,
    )


# =============================================================================
# 3. MOSQUITTO (MQTT v3.1.1) BRUECKE + OFFENES PLUTO+ THEMA (`cpass/pluto/ao_rf`)
# =============================================================================
def _mqtt_encode_varlen(length: int) -> bytes:
    out = bytearray()
    x = int(length)
    while True:
        digit = x % 128
        x //= 128
        if x > 0:
            digit |= 0x80
        out.append(digit)
        if x == 0:
            break
    return bytes(out)


def _mqtt_recv_exact(sock: socket.socket, n: int) -> bytes:
    buf = bytearray()
    while len(buf) < n:
        ch = sock.recv(n - len(buf))
        if not ch:
            raise ConnectionError("MQTT-Socket geschlossen.")
        buf.extend(ch)
    return bytes(buf)


def _mqtt_recv_packet(sock: socket.socket) -> tuple[int, bytes]:
    b0 = _mqtt_recv_exact(sock, 1)[0]
    mult = 1
    rem_len = 0
    while True:
        digit = _mqtt_recv_exact(sock, 1)[0]
        rem_len += (digit & 0x7F) * mult
        if (digit & 0x80) == 0:
            break
        mult *= 128
        if mult > 128 * 128 * 128:
            raise ValueError("Ungueltige MQTT Remaining Length.")
    payload = _mqtt_recv_exact(sock, rem_len) if rem_len > 0 else b""
    return b0, payload


def _mqtt_encode_str(s: str) -> bytes:
    b = s.encode("utf-8")
    return struct.pack("!H", len(b)) + b


class CpassMosquittoPlutoBridge:
    """
    Standardkonformer MQTT-3.1.1-Client (100 % Python-Stdlib, kein `pip` noetig!)
    fuer Eclipse Mosquitto zwischen Raspberry Pi 5, Windows-PC und Pluto+ SDR:
      - Publiziert: `cpass/pi5/status`, `cpass/pi5/checks`, `cpass/pi5/messung`
      - Abonniert : `cpass/pluto/ao_rf` (offene Akusto-Optik-Andockstelle fuer Pluto+)
                    sowie `cpass/pi5/cmd` (optionale Live-Befehle von Windows).
    """

    def __init__(
        self,
        host: str = "127.0.0.1",
        port: int = 1883,
        topic_prefix: str = "cpass",
        ao_sync_bcm: int = 19,
    ):
        self.host = str(host)
        self.port = int(port)
        pfx = topic_prefix.strip().rstrip("/") or "cpass"
        self.topics = {
            "status": f"{pfx}/pi5/status",
            "checks": f"{pfx}/pi5/checks",
            "messung": f"{pfx}/pi5/messung",
            "cmd_in": f"{pfx}/pi5/cmd",
            "pluto_ao_in": f"{pfx}/pluto/ao_rf",
        }
        self._sock: socket.socket | None = None
        self._tx_lock = threading.Lock()
        self._state_lock = threading.Lock()
        self._stop = threading.Event()
        self._rx_thr: threading.Thread | None = None
        self.connected = False
        self.connect_error = ""
        self.messages_published = 0
        self.pluto_packets_received = 0
        self.last_cmd: dict | None = None

        self._pluto_state: dict = {
            "active": False,
            "topic": self.topics["pluto_ao_in"],
            "ao_sync_bcm": int(ao_sync_bcm),
            "rf_freq_mhz": None,
            "rf_power_dbm": None,
            "ao_phase_deg": None,
            "s11_return_loss_db": None,
            "mode": "open_dock_idle",
            "pluto_band_70_6000mhz_ok": None,
            "last_update_utc": None,
        }

    def connect(self, timeout_s: float = 2.5) -> bool:
        try:
            sock = socket.create_connection((self.host, self.port), timeout=timeout_s)
            sock.settimeout(timeout_s)
            cid = f"cpass-pi5-{os.getpid()}-{int(time.time()*1000)%100000}"
            var_hdr = _mqtt_encode_str("MQTT") + bytes([0x04, 0x02]) + struct.pack("!H", 60)
            pld = _mqtt_encode_str(cid)
            pkt = bytes([0x10]) + _mqtt_encode_varlen(len(var_hdr) + len(pld)) + var_hdr + pld
            sock.sendall(pkt)

            b0, ack = _mqtt_recv_packet(sock)
            if (b0 & 0xF0) != 0x20 or len(ack) < 2 or ack[1] != 0x00:
                sock.close()
                self.connect_error = f"MQTT CONNACK abgelehnt (Code={ack[1] if len(ack)>=2 else '?'})."
                return False

            # Abonniere offenes Pluto+-Akusto-Optik-Thema & Pi-Kommando-Thema (QoS 0):
            sub_pld = (
                struct.pack("!H", 1)
                + _mqtt_encode_str(self.topics["pluto_ao_in"]) + b"\x00"
                + _mqtt_encode_str(self.topics["cmd_in"]) + b"\x00"
            )
            sub_pkt = bytes([0x82]) + _mqtt_encode_varlen(len(sub_pld)) + sub_pld
            sock.sendall(sub_pkt)
            b_sub, _ = _mqtt_recv_packet(sock)
            if (b_sub & 0xF0) != 0x90:
                # Falls vorher bereits eine Retained-Message ankam, verarbeite sie sofort:
                if (b_sub & 0xF0) == 0x30:
                    self._handle_incoming_publish(b_sub, _)

            sock.settimeout(0.5)
            self._sock = sock
            self.connected = True
            self._stop.clear()
            self._rx_thr = threading.Thread(target=self._rx_loop, daemon=True)
            self._rx_thr.start()
            return True
        except Exception as exc:
            self.connected = False
            self.connect_error = str(exc)
            return False

    def _handle_incoming_publish(self, b0: int, body: bytes) -> None:
        if len(body) < 2:
            return
        t_len = struct.unpack("!H", body[:2])[0]
        idx = 2 + t_len
        if idx > len(body):
            return
        topic = body[2:idx].decode("utf-8", errors="replace")
        qos = (b0 >> 1) & 0x03
        if qos > 0:
            if idx + 2 > len(body):
                return
            pkt_id = body[idx:idx + 2]
            idx += 2
            if qos == 1 and self._sock is not None:
                with self._tx_lock:
                    try:
                        self._sock.sendall(b"\x40\x02" + pkt_id)
                    except Exception:
                        pass
        raw_txt = body[idx:].decode("utf-8", errors="replace").strip()
        try:
            obj = json.loads(raw_txt) if raw_txt.startswith("{") else {"raw": raw_txt}
        except json.JSONDecodeError:
            obj = {"raw": raw_txt}

        now_iso = datetime.datetime.now(datetime.timezone.utc).isoformat()
        with self._state_lock:
            if topic == self.topics["pluto_ao_in"]:
                rf_mhz = obj.get("rf_freq_mhz")
                freq_hz_raw = obj.get("freq_hz")
                if rf_mhz is None and freq_hz_raw is not None:
                    rf_val = float(freq_hz_raw) / 1.0e6
                else:
                    rf_val = float(rf_mhz) if rf_mhz is not None else None
                freq_hz_val = float(freq_hz_raw) if freq_hz_raw is not None else (rf_val * 1.0e6 if rf_val is not None else None)
                band_ok = (70.0 <= rf_val <= 6000.0) if rf_val is not None else None
                dds_band_ok = (0.0 <= freq_hz_val <= 160.0e6) if freq_hz_val is not None else None
                self._pluto_state.update({
                    "active": bool(obj.get("active", True)),
                    "rf_freq_mhz": rf_val,
                    "freq_hz": freq_hz_val,
                    "rf_power_dbm": float(obj["rf_power_dbm"]) if obj.get("rf_power_dbm") is not None else None,
                    "vpp_V": float(obj["vpp_V"]) if obj.get("vpp_V") is not None else None,
                    "ao_phase_deg": float(obj["ao_phase_deg"]) if obj.get("ao_phase_deg") is not None else None,
                    "s11_return_loss_db": float(obj["s11_return_loss_db"]) if obj.get("s11_return_loss_db") is not None else None,
                    "mode": str(obj.get("mode", "pluto_ao_active")),
                    "pluto_band_70_6000mhz_ok": band_ok,
                    "dds_band_0_160mhz_ok": dds_band_ok,
                    "last_update_utc": now_iso,
                })
                if "extra" in obj:
                    self._pluto_state["extra"] = obj["extra"]
                self.pluto_packets_received += 1
            elif topic == self.topics["cmd_in"]:
                self.last_cmd = {"ts_utc": now_iso, **obj}

    def _rx_loop(self) -> None:
        last_ping = time.monotonic()
        while not self._stop.is_set() and self._sock is not None:
            try:
                b0, body = _mqtt_recv_packet(self._sock)
                ptype = b0 & 0xF0
                if ptype == 0x30:
                    self._handle_incoming_publish(b0, body)
                elif ptype == 0xE0:
                    break
            except socket.timeout:
                pass
            except Exception:
                break

            if time.monotonic() - last_ping >= 25.0 and self._sock is not None:
                with self._tx_lock:
                    try:
                        self._sock.sendall(b"\xC0\x00")  # MQTT PINGREQ
                    except Exception:
                        break
                last_ping = time.monotonic()

    def publish_json(self, topic_key_or_full: str, payload_dict: dict, retain: bool = False) -> bool:
        if not self.connected or self._sock is None:
            return False
        topic = self.topics.get(topic_key_or_full, topic_key_or_full)
        t_bytes = _mqtt_encode_str(topic)
        p_bytes = json.dumps(payload_dict, ensure_ascii=False).encode("utf-8")
        b0 = 0x31 if retain else 0x30
        pkt = bytes([b0]) + _mqtt_encode_varlen(len(t_bytes) + len(p_bytes)) + t_bytes + p_bytes
        with self._tx_lock:
            try:
                self._sock.sendall(pkt)
                self.messages_published += 1
                return True
            except Exception:
                self.connected = False
                return False

    def hole_pluto_ao_snapshot(self) -> dict:
        with self._state_lock:
            return dict(self._pluto_state)

    def close(self) -> None:
        self._stop.set()
        if self._rx_thr is not None:
            self._rx_thr.join(timeout=0.8)
            self._rx_thr = None
        if self._sock is not None:
            with self._tx_lock:
                try:
                    self._sock.sendall(b"\xE0\x00")  # MQTT DISCONNECT
                except Exception:
                    pass
                try:
                    self._sock.close()
                except Exception:
                    pass
            self._sock = None
        self.connected = False


class _MiniMqttLoopbackBroker:
    """
    Winziger lokaler MQTT-3.1.1-Testbroker NUR fuer `--test-mqtt-loopback`, damit du
    auf Windows oder dem Pi 5 die komplette Mosquitto- & Pluto+-Kette (`cpass/pluto/ao_rf`
    -> 4-Schienen-Lock-in -> `cpass/pi5/messung`) ohne externen Dienst pruefen kannst.
    """

    def __init__(self, host: str = "127.0.0.1", port: int = 0):
        self._srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        self._srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self._srv.bind((host, int(port)))
        self._srv.listen(8)
        self._srv.settimeout(0.3)
        self.host, self.port = self._srv.getsockname()
        self._stop = threading.Event()
        self._clients: list[socket.socket] = []
        self._lock = threading.Lock()
        self.published_log: list[tuple[str, dict]] = []
        self._thr = threading.Thread(target=self._accept_loop, daemon=True)

    def start(self) -> None:
        self._thr.start()

    def _accept_loop(self) -> None:
        while not self._stop.is_set():
            try:
                conn, _ = self._srv.accept()
                conn.settimeout(0.4)
                with self._lock:
                    self._clients.append(conn)
                threading.Thread(target=self._client_worker, args=(conn,), daemon=True).start()
            except socket.timeout:
                continue
            except Exception:
                break

    def _client_worker(self, conn: socket.socket) -> None:
        try:
            while not self._stop.is_set():
                try:
                    b0, body = _mqtt_recv_packet(conn)
                except socket.timeout:
                    continue
                ptype = b0 & 0xF0
                if ptype == 0x10:  # CONNECT -> CONNACK
                    conn.sendall(b"\x20\x02\x00\x00")
                elif ptype == 0x80:  # SUBSCRIBE -> SUBACK
                    pkt_id = body[:2]
                    # Zaehle angefragte Topics fuer SUBACK Return-Codes
                    idx, n_top = 2, 0
                    while idx + 2 <= len(body):
                        tl = struct.unpack("!H", body[idx:idx + 2])[0]
                        idx += 2 + tl + 1
                        n_top += 1
                    ack_pld = pkt_id + (b"\x00" * max(1, n_top))
                    conn.sendall(bytes([0x90]) + _mqtt_encode_varlen(len(ack_pld)) + ack_pld)
                elif ptype == 0x30:  # PUBLISH -> Broadcast an alle verbundenen Clients
                    tl = struct.unpack("!H", body[:2])[0]
                    top = body[2:2 + tl].decode("utf-8", errors="replace")
                    raw_p = body[2 + tl:].decode("utf-8", errors="replace")
                    try:
                        self.published_log.append((top, json.loads(raw_p)))
                    except Exception:
                        self.published_log.append((top, {"raw": raw_p}))
                    fwd = bytes([0x30]) + _mqtt_encode_varlen(len(body)) + body
                    with self._lock:
                        for cl in list(self._clients):
                            try:
                                cl.sendall(fwd)
                            except Exception:
                                pass
                elif ptype == 0xC0:  # PINGREQ -> PINGRESP
                    conn.sendall(b"\xD0\x00")
                elif ptype == 0xE0:  # DISCONNECT
                    break
        except Exception:
            pass
        finally:
            with self._lock:
                if conn in self._clients:
                    self._clients.remove(conn)
            try:
                conn.close()
            except Exception:
                pass

    def close(self) -> None:
        self._stop.set()
        try:
            self._srv.close()
        except Exception:
            pass
        with self._lock:
            for cl in list(self._clients):
                try:
                    cl.close()
                except Exception:
                    pass
            self._clients.clear()


# =============================================================================
# 4. PHASENSTARRER 1f/2f-LOCK-IN & EINZEL-GAIN-AUSWERTUNG UEBER LABOR-SUITE
# =============================================================================
def demoduliere_1f_2f_lockin(
    t_arr: np.ndarray,
    data_v: np.ndarray,
    chop_ref: np.ndarray,
    f_nominal_hz: float = 1000.0,
    mcc128_mux_skew_s: float = 0.0,
    chopper_source: str = "mosfet_gpio18_ao_sync_gpio19",
) -> dict:
    ref_c = chop_ref - np.mean(chop_ref)
    has_pulse = float(np.std(ref_c)) > 1e-6
    rising = np.where((ref_c[:-1] <= 0.0) & (ref_c[1:] > 0.0))[0] if has_pulse else np.array([], dtype=int)
    if len(rising) >= 3:
        f_est = 1.0 / float(np.median(np.diff(t_arr[rising])))
    else:
        f_est = float(f_nominal_hz)

    w = 2.0 * math.pi * f_est
    win = np.hanning(len(t_arr))
    win /= np.mean(win)

    phi_chop = float(np.angle(np.mean(win * ref_c * np.exp(-1j * w * t_arr)))) if has_pulse else 0.0
    phasors_1f = np.zeros(4, dtype=complex)
    phasors_2f = np.zeros(4, dtype=complex)
    for ch in range(4):
        sig_c = data_v[:, ch] - np.mean(data_v[:, ch])
        t_ch = t_arr + float(ch) * float(mcc128_mux_skew_s)
        phasors_1f[ch] = 2.0 * np.mean(win * sig_c * np.exp(-1j * (w * t_ch + phi_chop)))
        phasors_2f[ch] = 2.0 * np.mean(win * sig_c * np.exp(-1j * 2.0 * (w * t_ch + phi_chop)))

    return {
        "f_chop_hz": round(f_est, 3),
        "edge_count": int(len(rising)),
        "chopper_source": chopper_source,
        "phasors_1f_V": phasors_1f,
        "phasors_2f_V": phasors_2f,
        "amps_1f_mV": np.abs(phasors_1f) * 1e3,
        "amps_2f_mV": np.abs(phasors_2f) * 1e3,
        "dc_means_mV": np.mean(data_v, axis=0) * 1e3,
        "rms_noise_mV": np.std(data_v, axis=0) * 1e3,
        "peaks_abs_V": np.max(np.abs(data_v), axis=0),
    }


def kalibriere_unpolarisierten_referenzpunkt(
    lockin_out: dict,
    preamp_gains: list[float] | None = None,
    c_couple_s4_uF: float = 20.0,
) -> dict:
    g4 = list(preamp_gains) if preamp_gains is not None else [250.0, 250.0, 250.0, 994.4]
    p1 = lockin_out["phasors_1f_V"]
    f_act = max(1.0, float(lockin_out["f_chop_hz"]))
    fc_s4 = 1.0 / (2.0 * math.pi * 10.0e3 * (float(c_couple_s4_uF) * 1e-6))
    rc_phase_deg = math.degrees(math.atan2(fc_s4, f_act))
    return {
        "mod_freq_cal_hz": round(f_act, 3),
        "preamp_gain_G": float(g4[3]),
        "preamp_gains_4ch": [round(float(g), 4) for g in g4],
        "c_couple_s4_uF": float(c_couple_s4_uF),
        "s4_highpass_fc_hz": round(fc_s4, 4),
        "s4_20uF_phase_error_deg": round(rc_phase_deg, 4),
        "s4_20uF_phase_error_400Hz_deg": round(math.degrees(math.atan2(fc_s4, 400.0)), 4),
        "kappa_amp_V": [
            float(2.0 * abs(p1[0])),
            float(2.0 * abs(p1[1])),
            float(2.0 * abs(p1[2])),
            float(abs(p1[3])),
        ],
        "unit_phasors": [
            [float(np.real(p / max(1e-12, abs(p)))), float(np.imag(p / max(1e-12, abs(p))))]
            for p in p1
        ],
        "coir_thermal_phase_lag_deg": round(float(np.degrees(np.angle(p1[3] / p1[0]))), 2),
    }


def _hole_kalibrierte_4kanal_gains(cal: dict) -> np.ndarray:
    if "preamp_gains_4ch" in cal and len(cal["preamp_gains_4ch"]) == 4:
        return np.maximum(1.0, np.asarray(cal["preamp_gains_4ch"], dtype=float))
    g_single = max(1.0, float(cal.get("preamp_gain_G", 994.4)))
    return np.full(4, g_single, dtype=float)


def werte_hybrid_lockin_ueber_lab_bus_aus(
    lockin_out: dict,
    cal: dict,
    suite: dict,
    pluto_ao_snapshot: dict | None = None,
    fixed_g_cal: float | None = None,
) -> dict:
    csn = suite["csn"]
    alu = suite["alu"]
    bus = suite["bus"]
    net_muon = suite.get("net_muon")
    state_order = suite["state_order"]

    p1 = lockin_out["phasors_1f_V"]
    g_vec = _hole_kalibrierte_4kanal_gains(cal)
    kap_v = np.maximum(1e-9, np.asarray(cal["kappa_amp_V"], dtype=float))
    u_ref = np.asarray([complex(re_v, im_v) for re_v, im_v in cal["unit_phasors"]], dtype=complex)

    amps_proj_v = np.real(p1 * np.conj(u_ref))
    u_ref_s4_in_uV = (kap_v[3] / float(g_vec[3])) * 1e6
    s4_raw_in_uV = (float(amps_proj_v[3]) / float(g_vec[3])) * 1e6
    in_amps_uV = [round((float(abs(p1[i])) / float(g_vec[i])) * 1e6, 3) for i in range(4)]

    guard_uV = float(bus.bus_cfg["mz_collapse_guard_min"]) * u_ref_s4_in_uV
    g_cal_live = csn.millikan_g_cal(u_ref_s4_in_uV, s4_raw_in_uV, guard_min=guard_uV)
    g_cal = float(fixed_g_cal) if fixed_g_cal is not None else g_cal_live
    s4_norm = csn.pass1_i_red_true(g_cal, 1.0, s4_raw_in_uV, 1.0) / u_ref_s4_in_uV

    rt2 = math.sqrt(2.0)
    opt_cal = [
        csn.pass1_i_red_true(g_cal, 1.0, float(amps_proj_v[i]), 1.0) / float(kap_v[i])
        for i in range(3)
    ]
    q_s1 = float(np.clip(2.0 * opt_cal[0] - 1.0, -1.25, 1.25))
    u_s2 = float(np.clip(2.0 * opt_cal[1] - 1.0, -1.25, 1.25))
    v_s3 = float(np.clip(2.0 * opt_cal[2] - 1.0, -1.25, 1.25))

    rails_norm = [round(rt2 * q_s1, 6), round(rt2 * u_s2, 6), round(rt2 * v_s3, 6), round(float(s4_norm), 6)]
    scale_raw = s4_raw_in_uV / max(1e-12, u_ref_s4_in_uV)
    rails_raw_uV = [round(r * u_ref_s4_in_uV * scale_raw, 6) for r in rails_norm[:3]] + [round(s4_raw_in_uV, 6)]

    bus_cycle_proxy = {"rails_norm": rails_norm, "rails_raw_uV": rails_raw_uV}
    tap_1clk = alu.ein_takt_4schienen_schwellen_abgriff(bus_cycle_proxy)

    rails_tomo = (rails_norm[:3] + [1.0]) if fixed_g_cal is not None else rails_norm
    bell_fids = np.clip(bus.rekonstruiere_4basis_gewichte(rails_tomo), 0.0, 1.0)
    wootters_cbd = max(0.0, 2.0 * float(np.max(bell_fids)) - 1.0)

    if net_muon is not None:
        muon_idx = int(net_muon.predict(np.array([rails_norm], dtype=float))[0])
        muon_state = state_order[muon_idx]
    else:
        muon_state = "aus_step1"

    out = {
        "mod_freq_hz": lockin_out["f_chop_hz"],
        "rails_norm": rails_norm,
        "rails_raw_uV": rails_raw_uV,
        "sensor_input_1f_uV": in_amps_uV,
        "preamp_gains_4ch": [round(float(g), 2) for g in g_vec],
        "stokes_quv": [round(q_s1, 4), round(u_s2, 4), round(v_s3, 4)],
        "g_cal_factor": round(g_cal, 6),
        "g_cal_locked_to_takt6": bool(fixed_g_cal is not None),
        "coir_ch3_mV": round(float(lockin_out["amps_1f_mV"][3]), 3),
        "coir_ch3_2f_mV": round(float(lockin_out["amps_2f_mV"][3]), 4),
        "decoded_1clock_hw": tap_1clk["decoded_state"],
        "code_3bit": tap_1clk["code_3bit"],
        "superdence_bits_1clock": tap_1clk.get("superdence_bits"),
        "decoded_muon_ns5": muon_state,
        "concurrence_1clock": tap_1clk.get("concurrence_1clock", round(wootters_cbd, 6)),
        "concurrence_rank4_wootters": round(wootters_cbd, 6),
        "purity_1clock_diode": tap_1clk.get("purity_1clock_diode"),
        "bell_fidelities_rank4": [round(float(x), 5) for x in bell_fids],
    }
    if pluto_ao_snapshot is not None:
        out["pluto_ao_rf"] = pluto_ao_snapshot
    return out


# =============================================================================
# 5. GEFUEHRTER TISCH-ASSISTENT (ELEKTRONISCHER MOSFET-DUNKEL- & DRIFTTEST!)
# =============================================================================
def _tisch_assistent_live_prompt(
    hw: FourRailBackendBase,
    titel: str,
    anweisung: str,
    samples: int,
    fs_hz: float,
    mux_skew: float,
    interaktiv: bool,
    f_nominal_hz: float = 1000.0,
) -> dict:
    if not interaktiv:
        t_a, v_a, r_a = hw.capture_frame(samples, fs_hz)
        return demoduliere_1f_2f_lockin(
            t_a, v_a, r_a, f_nominal_hz=f_nominal_hz, mcc128_mux_skew_s=mux_skew, chopper_source=hw.last_chopper_source
        )

    print(f"\n--- {titel} ---")
    print(f"  Handgriff: {anweisung}")
    while True:
        t_a, v_a, r_a = hw.capture_frame(samples, fs_hz)
        li = demoduliere_1f_2f_lockin(
            t_a, v_a, r_a, f_nominal_hz=f_nominal_hz, mcc128_mux_skew_s=mux_skew, chopper_source=hw.last_chopper_source
        )
        a1 = li["amps_1f_mV"]
        dc = li["dc_means_mV"]
        print(
            f"  [LIVE-PEGEL] Takt={li['f_chop_hz']:6.1f} Hz ({li['edge_count']} Flanken, {li['chopper_source']}) | "
            f"BPW34S=[{a1[0]:6.2f}, {a1[1]:6.2f}, {a1[2]:6.2f}] mV | "
            f"{_ACTIVE_S4_LABEL}={a1[3]:6.2f} mV (DC_S4={dc[3]:+6.2f} mV)"
        )
        try:
            antw = input("  -> Bereit? [Enter]=Messung uebernehmen | [m]=neu messen | [q]=Abbruch: ").strip().lower()
        except EOFError:
            return li
        if antw == "q":
            raise KeyboardInterrupt("Abbruch durch Nutzer im Tisch-Assistenten.")
        if antw == "":
            t_b, v_b, r_b = hw.capture_frame(samples, fs_hz)
            return demoduliere_1f_2f_lockin(
                t_b, v_b, r_b, f_nominal_hz=f_nominal_hz, mcc128_mux_skew_s=mux_skew, chopper_source=hw.last_chopper_source
            )


def pruefe_messung1_verdrahtung(
    hw: FourRailBackendBase,
    samples: int = 800,
    fs_hz: float = 16000.0,
    f_nominal_hz: float = 1000.0,
    interaktiv: bool = False,
) -> dict:
    """
    Messung 1 (`--check-wiring`): Schaltet im MOSFET-Modus den Laser an GPIO 18
    automatisch elektronisch dunkel (`duty = 0 %`), waehrend AO_SYNC & Referenz-
    takt weiterlaufen, und prueft Ruheoffsets < 60 mV sowie ADS131M04-Aussteuerung!
    """
    mux_skew = hw.mux_skew_factor / float(fs_hz)
    hat_mosfet = hw.mosfet_ctrl is not None
    if hat_mosfet:
        prev_en = hw.mosfet_ctrl.laser_enabled
        hw.mosfet_ctrl.set_laser_enabled(False)
        anweisung = "MOSFET (GPIO 18) hat den Laser elektronisch AUSGESCHALTET (geschlossenes Roehrchen bleibt zu!)."
    else:
        anweisung = "Laser abdecken / ausschalten, Chopperrad und +/-5-V-Verstaerker laufen lassen."

    try:
        li1 = _tisch_assistent_live_prompt(
            hw,
            "MESSUNG 1 (--check-wiring): Elektronisches Dunkelfenster & 20-uF-Ruheoffset",
            anweisung,
            samples,
            fs_hz,
            mux_skew,
            interaktiv=interaktiv,
            f_nominal_hz=f_nominal_hz,
        )
    finally:
        if hat_mosfet:
            hw.mosfet_ctrl.set_laser_enabled(prev_en)

    max_dc_mv = float(np.max(np.abs(li1["dc_means_mV"])))
    max_pk_v = float(np.max(li1["peaks_abs_V"]))
    max_dark_1f_mv = float(np.max(li1["amps_1f_mV"]))
    adc_fs_v = 1.18 if hw.backend_name == "ads131m04" else 4.75
    chop_ok = (li1["edge_count"] >= 3) and (50.0 <= li1["f_chop_hz"] <= 12000.0)
    dc_ok = (max_dc_mv < 60.0) and (max_pk_v < adc_fs_v)
    dark_ok = max_dark_1f_mv < 3.5

    hinweise = []
    if not chop_ok:
        hinweise.append("Kein Referenztakt erkannt: Pruefe MOSFET-Takt (GPIO 18) bzw. Lichtschranke (GPIO 17).")
    if not dc_ok:
        hinweise.append(
            f"DC-Ruheoffset >= 60 mV oder ADC-Anschlag (>={adc_fs_v:.2f} V): Pruefe +/-5-V-LDOs (78L05/79L05), "
            "die zwei 20-uF-WIMA-Folien und beide 10-kOhm-Biaswiderstaende nach AGND am AD8429."
        )
    if not dark_ok:
        hinweise.append(
            "1f-Dunkeluebersprechen (> 3,5 mV): Fuehre die Minus-Rueckleitung des MOSFET-Lasers getrennt von AGND "
            "direkt zum 5-V-USB-C-Eingang und pruefe 47-kOhm-Gate-Pulldown."
        )

    return {
        "passed": bool(chop_ok and dc_ok and dark_ok),
        "electronic_mosfet_dark": bool(hat_mosfet),
        "chopper_source": li1["chopper_source"],
        "f_chop_hz": li1["f_chop_hz"],
        "chopper_edges": li1["edge_count"],
        "dc_offsets_4ch_mV": [round(float(x), 3) for x in li1["dc_means_mV"]],
        "max_dc_offset_mV": round(max_dc_mv, 3),
        "dark_1f_4ch_mV": [round(float(x), 4) for x in li1["amps_1f_mV"]],
        "max_dark_1f_floor_mV": round(max_dark_1f_mv, 4),
        "max_peak_abs_V": round(max_pk_v, 4),
        "adc_headroom_limit_V": adc_fs_v,
        "hints": hinweise,
    }


def fuehre_4_entscheidende_erstmessungen_aus(
    hw: FourRailBackendBase,
    suite: dict,
    samples: int = 800,
    fs_hz: float = 16000.0,
    f_nominal_hz: float = 1000.0,
    preamp_gains: list[float] | None = None,
    c_couple_s4_uF: float = 20.0,
    cal_file: str = "",
    interaktiv: bool = False,
) -> tuple[dict, dict]:
    g4 = list(preamp_gains) if preamp_gains is not None else [250.0, 250.0, 250.0, 994.4]
    is_sim = isinstance(hw, HybridTwinSimulatorBackend)
    hat_mosfet = hw.mosfet_ctrl is not None
    mux_skew = hw.mux_skew_factor / float(fs_hz)
    report: dict = {}

    if is_sim:
        orig_skew = hw.fiber_skew_deg
        orig_idc = hw.i_dc_s4_mA

    # --- MESSUNG 1: Elektronisches Dunkelfenster & 20-uF-Ruheoffset ---
    report["1_dunkelfenster_20uF_offset"] = pruefe_messung1_verdrahtung(
        hw, samples=samples, fs_hz=fs_hz, f_nominal_hz=f_nominal_hz, interaktiv=interaktiv
    )

    # --- MESSUNG 2: Unpolarisierte 4-Quadranten- & 5mm-Linsen-Thermophasen-Kalibrierung ---
    if hat_mosfet:
        hw.mosfet_ctrl.set_laser_enabled(True)
        hw.mosfet_ctrl.set_duty_cycle(0.50)
    if is_sim:
        hw.laser_drift = 1.0
        hw.s4_contact_scale = 1.0
        hw.current_state = "Unpol_Cal"
    li2 = _tisch_assistent_live_prompt(
        hw,
        "MESSUNG 2 (--calibrate): 4-Quadranten- & 5mm-PCX-Linsen-Kalibrierung",
        "LDM-10-650-M.1 aktiv (50 % PWM), ohne Sender-Polfilter: Roehrchen-Kegel (~16,4 mm) & 5mm-Linse ueber Q4 pruefen.",
        samples,
        fs_hz,
        mux_skew,
        interaktiv=interaktiv,
        f_nominal_hz=f_nominal_hz,
    )
    cal = kalibriere_unpolarisierten_referenzpunkt(li2, preamp_gains=g4, c_couple_s4_uF=c_couple_s4_uF)
    if cal_file:
        with open(cal_file, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(cal, fh, indent=2)

    in_uV_cal = [(float(li2["amps_1f_mV"][c]) * 1e3) / float(g4[c]) for c in range(4)]
    adc_clip_ok = float(np.max(li2["peaks_abs_V"])) < (1.18 if hw.backend_name == "ads131m04" else 4.75)
    m2_ok = all(in_uV_cal[c] > 5.0 for c in range(3)) and (in_uV_cal[3] > 0.5) and adc_clip_ok
    m2_hints = []
    if not adc_clip_ok:
        m2_hints.append("Signal uebersteuert ADS131M04 (+/-1,2 V): Reduziere G1..G3 auf ca. 200..250 (R_G = 24..30 Ohm am AD8429).")
    if not m2_ok and adc_clip_ok:
        m2_hints.append("S4-Hub zu klein: Sitz der geschwaerzten 5mm-PCX-Linse (#8032, 5 mm ueber Co/Ir) und IWF22-Kontakt vor 5-kOhm pruefen.")
    report["2_unpol_und_coir_thermophase_cal"] = {
        "passed": bool(m2_ok),
        "mod_freq_hz": li2["f_chop_hz"],
        "preamp_gains_4ch": cal["preamp_gains_4ch"],
        "bpw34_1f_mV": [round(float(x), 2) for x in li2["amps_1f_mV"][:3]],
        "coir_s4_1f_mV": round(float(li2["amps_1f_mV"][3]), 3),
        "sensor_input_1f_uV": [round(x, 2) for x in in_uV_cal],
        "coir_thermal_phase_lag_deg": cal["coir_thermal_phase_lag_deg"],
        "s4_20uF_phase_error_deg": cal["s4_20uF_phase_error_deg"],
        "hints": m2_hints,
    }

    # --- MESSUNG 3: Dualpol +45 deg / +135 deg Spiegeltest ---
    if is_sim:
        hw.current_state = "Dualpol_45"
    li_45 = _tisch_assistent_live_prompt(
        hw,
        "MESSUNG 3a: Dualpol +45 deg",
        "Sender-Polfilter im Teil-Roehrchen auf +45 deg stellen.",
        samples,
        fs_hz,
        mux_skew,
        interaktiv=interaktiv,
        f_nominal_hz=f_nominal_hz,
    )
    ev_45 = werte_hybrid_lockin_ueber_lab_bus_aus(li_45, cal, suite)

    if is_sim:
        hw.current_state = "Dualpol_135"
    li_135 = _tisch_assistent_live_prompt(
        hw,
        "MESSUNG 3b: Dualpol +135 deg (Spiegelprobe)",
        "Sender-Polfilter um 90 deg weiter auf +135 deg drehen (S1..S3 kippen, S4 bleibt 1,00).",
        samples,
        fs_hz,
        mux_skew,
        interaktiv=interaktiv,
        f_nominal_hz=f_nominal_hz,
    )
    ev_135 = werte_hybrid_lockin_ueber_lab_bus_aus(li_135, cal, suite)

    r45 = np.asarray(ev_45["rails_norm"][:3], dtype=float)
    r135 = np.asarray(ev_135["rails_norm"][:3], dtype=float)
    mirror_sum_err = float(np.max(np.abs(r45 + r135)))
    s4_invariance_err = max(abs(ev_45["rails_norm"][3] - 1.0), abs(ev_135["rails_norm"][3] - 1.0))
    m3_ok = (mirror_sum_err < 0.04) and (s4_invariance_err < 0.03)
    report["3_dualpol_45_135_spiegeltest"] = {
        "passed": bool(m3_ok),
        "rails_45deg": ev_45["rails_norm"],
        "rails_135deg": ev_135["rails_norm"],
        "max_s123_mirror_sum_err": round(mirror_sum_err, 5),
        "s4_pol_blind_dev": round(s4_invariance_err, 5),
    }

    # --- MESSUNG 4a & 4b: Elektronischer MOSFET-Drifttest (-29,3 % 1f) & 3,5-mA-LM334Z-DC-Block ---
    if is_sim:
        hw.fiber_skew_deg = 0.0
        hw.current_state = "Phi_plus_Hel"
        hw.laser_drift = 1.00
    li_100 = _tisch_assistent_live_prompt(
        hw,
        "MESSUNG 4a (Teil 1 - 100 % Referenz)",
        "Voller 50-%-MOSFET-Puls (100 % 1f-Referenz vor Leistungsdrift-Test).",
        samples,
        fs_hz,
        mux_skew,
        interaktiv=interaktiv,
        f_nominal_hz=f_nominal_hz,
    )
    ev_100 = werte_hybrid_lockin_ueber_lab_bus_aus(li_100, cal, suite)

    if hat_mosfet:
        # Symmetrischer 25-%-Puls um T/4 reduziert die 1f-Grundwelle auf exakt sin(pi/4)=70,71 % ohne Phasenfehler!
        hw.mosfet_ctrl.set_duty_cycle(0.25)
        drift_anweisung = "MOSFET-Pulsbreite elektronisch auf 25 % gesetzt (70,7 % 1f-Laserhub ohne Roehrchen-Oeffnen!)."
    else:
        if is_sim:
            hw.laser_drift = 0.75
        drift_anweisung = "Laser um ca. 25 % abschwaechen (Graufilter)."

    try:
        li_att = _tisch_assistent_live_prompt(
            hw,
            "MESSUNG 4a (Teil 2 - Elektronische Laser-Abschwaechung)",
            drift_anweisung,
            samples,
            fs_hz,
            mux_skew,
            interaktiv=interaktiv,
            f_nominal_hz=f_nominal_hz,
        )
        ev_att = werte_hybrid_lockin_ueber_lab_bus_aus(li_att, cal, suite)
    finally:
        if hat_mosfet:
            hw.mosfet_ctrl.set_duty_cycle(0.50)

    drift_cancel_err = float(np.max(np.abs(np.asarray(ev_100["rails_norm"]) - np.asarray(ev_att["rails_norm"]))))

    if is_sim:
        hw.i_dc_s4_mA = 3.50 if getattr(hw, "s4_bias_mode", "type_e_0mA") == "cp_3p5mA" else 0.0
    li_dc = _tisch_assistent_live_prompt(
        hw,
        "MESSUNG 4b: 3,5-mA-LM334Z-Gleichstrom-Blocktest (aus +5V-LDO)",
        "LM334Z-Stromquelle (3,5 mA aus +5,0-V-Analogschiene) an S4 aktiv -> 20-uF-Folien blocken DC.",
        samples,
        fs_hz,
        mux_skew,
        interaktiv=interaktiv,
        f_nominal_hz=f_nominal_hz,
    )
    dc_s4_mv = float(li_dc["dc_means_mV"][3])

    collapse_caught = False
    try:
        u_ref_chk = 38.0
        guard_chk = float(suite["bus"].bus_cfg["mz_collapse_guard_min"]) * u_ref_chk
        suite["csn"].millikan_g_cal(u_ref_chk, 0.05 * u_ref_chk, guard_min=guard_chk)
    except ZeroDivisionError:
        collapse_caught = True

    if is_sim:
        hw.s4_contact_scale = 1.0
        hw.laser_drift = 1.0
        hw.fiber_skew_deg = orig_skew
        hw.i_dc_s4_mA = orig_idc

    m4_ok = (drift_cancel_err < 0.035) and (abs(dc_s4_mv) < 60.0) and collapse_caught
    report["4_drift_25pct_und_3p5mA_dc_block"] = {
        "passed": bool(m4_ok),
        "electronic_mosfet_dimming": bool(hat_mosfet),
        "coir_s4_at_100pct_mV": ev_100["coir_ch3_mV"],
        "coir_s4_attenuated_mV": ev_att["coir_ch3_mV"],
        "g_cal_compensation_factor": ev_att["g_cal_factor"],
        "max_rail_drift_err": round(drift_cancel_err, 5),
        "s4_dc_offset_with_3p5mA_mV": round(dc_s4_mv, 3),
        "s4_15pct_collapse_guard_active": bool(collapse_caught),
    }
    report["all_4_initial_measurements_ok"] = all(
        report[k]["passed"]
        for k in (
            "1_dunkelfenster_20uF_offset",
            "2_unpol_und_coir_thermophase_cal",
            "3_dualpol_45_135_spiegeltest",
            "4_drift_25pct_und_3p5mA_dc_block",
        )
    )
    return cal, report


# =============================================================================
# 6. DIREKTER STDLIB-CLIENT FUER DEIN `vertex_websocket.py` (ws://127.0.0.1:8765)
# =============================================================================
def _ws_sende_maskierten_text(sock: socket.socket, text: str) -> None:
    payload = text.encode("utf-8")
    n = len(payload)
    mask_key = os.urandom(4)
    masked = bytes(b ^ mask_key[i & 3] for i, b in enumerate(payload))
    if n < 126:
        header = struct.pack("!BB", 0x81, 0x80 | n)
    elif n < 65536:
        header = struct.pack("!BBH", 0x81, 0x80 | 126, n)
    else:
        header = struct.pack("!BBQ", 0x81, 0x80 | 127, n)
    sock.sendall(header + mask_key + masked)


def _ws_lese_exakt(sock: socket.socket, n: int) -> bytes:
    buf = bytearray()
    while len(buf) < n:
        chunk = sock.recv(n - len(buf))
        if not chunk:
            raise ConnectionError("WebSocket-Verbindung vorzeitig geschlossen.")
        buf.extend(chunk)
    return bytes(buf)


def _ws_empfange_server_text(sock: socket.socket) -> str | None:
    frag = bytearray()
    while True:
        b0, b1 = _ws_lese_exakt(sock, 2)
        fin = (b0 & 0x80) != 0
        opcode = b0 & 0x0F
        masked = (b1 & 0x80) != 0
        length = b1 & 0x7F
        if length == 126:
            (length,) = struct.unpack("!H", _ws_lese_exakt(sock, 2))
        elif length == 127:
            (length,) = struct.unpack("!Q", _ws_lese_exakt(sock, 8))
        mkey = _ws_lese_exakt(sock, 4) if masked else None
        data = _ws_lese_exakt(sock, length)
        if mkey:
            data = bytes(b ^ mkey[i & 3] for i, b in enumerate(data))
        if opcode == 0x8:
            return None
        if opcode in (0x9, 0xA):
            continue
        frag.extend(data)
        if fin:
            return frag.decode("utf-8", errors="replace")


def sende_diagnose_an_vertex_websocket(
    diagnose_paket: dict,
    zusatz_frage: str = "",
    ws_host: str = "127.0.0.1",
    ws_port: int = 8765,
    timeout_s: float = 55.0,
) -> dict:
    frage_kern = zusatz_frage.strip() or (
        "Pruefe diesen Lauf von pi5_4rail_lockin_bridge.py (5V USB-C, MOSFET-Takt GPIO 18, "
        "AO_SYNC GPIO 19, ADS131M04 24-Bit-ADC, LDM-10-650-M.1 + 3x BPW 34 S + 5mm-PCX-Linse auf S4 "
        "und offenes Mosquitto-Thema cpass/pluto/ao_rf). Fasse kurz auf Deutsch zusammen, ob alle "
        "Werte sauber sind und was beim Schaltungsaufbau als Naechstes ansteht."
    )
    prompt = f"{frage_kern}\n\nAktueller Mess-, MQTT- & Prueferbericht (JSON):\n{json.dumps(diagnose_paket, ensure_ascii=False, indent=2)}"

    try:
        with socket.create_connection((ws_host, int(ws_port)), timeout=timeout_s) as sock:
            sock.settimeout(timeout_s)
            key_b64 = base64.b64encode(os.urandom(16)).decode("ascii")
            req = (
                f"GET / HTTP/1.1\r\n"
                f"Host: {ws_host}:{ws_port}\r\n"
                f"Upgrade: websocket\r\n"
                f"Connection: Upgrade\r\n"
                f"Sec-WebSocket-Key: {key_b64}\r\n"
                f"Sec-WebSocket-Version: 13\r\n\r\n"
            )
            sock.sendall(req.encode("ascii"))
            hdr = bytearray()
            while not hdr.endswith(b"\r\n\r\n"):
                ch = sock.recv(1)
                if not ch:
                    raise ConnectionError("Kein HTTP-101-Handshake von vertex_websocket.py.")
                hdr.extend(ch)
            _ws_sende_maskierten_text(sock, json.dumps({"aktion": "ki_frage", "frage": prompt}, ensure_ascii=False))

            for _ in range(8):
                raw_msg = _ws_empfange_server_text(sock)
                if raw_msg is None:
                    break
                msg = json.loads(raw_msg)
                if msg.get("typ") == "ki_antwort":
                    try:
                        sock.sendall(b"\x88\x80\x00\x00\x00\x00")
                    except Exception:
                        pass
                    return {"connected": True, "antwort": msg.get("antwort", "")}
                if msg.get("typ") == "fehler":
                    return {"connected": True, "error": msg.get("meldung", "Unbekannter Fehler")}
    except Exception as exc:
        return {
            "connected": False,
            "error": (
                f"Vertex-WebSocket unter ws://{ws_host}:{ws_port} nicht erreichbar ({exc}). "
                "Starte zuerst Start_Vertex_Websocket.bat."
            ),
        }
    return {"connected": False, "error": "Keine Antwort vom Vertex-WebSocket erhalten."}


def fuehre_pi5_ad9833_quarz_sweep_aus(
    ad_ctrl: AD9833CopperStripController,
    hw: FourRailBackendBase,
    center_hz: float = 143_000.0,
    span_hz: float = 240.0,
    n_points: int = 17,
    samples: int = 800,
    fs_hz: float = 16000.0,
    f_mod_hz: float = 1000.0,
    mqtt_bridge: CpassMosquittoPlutoBridge | None = None,
) -> dict:
    n_pts = max(3, int(n_points))
    f_lo = max(1.0, float(center_hz) - 0.5 * float(span_hz))
    f_hi = min(12_500_000.0, float(center_hz) + 0.5 * float(span_hz))
    freqs = np.linspace(f_lo, f_hi, n_pts)
    wf = ad_ctrl.state.get("waveform", "sine")
    out_st = ad_ctrl.state.get("output_stage", "amp_5x")
    mux_skew = hw.mux_skew_factor / float(fs_hz)

    points = []
    best_pt = None
    for idx, f_val in enumerate(freqs):
        st_i = ad_ctrl.set_output(float(f_val), waveform=wf, output_stage=out_st, enabled=True, reset_phase=(idx == 0))
        if isinstance(hw, HybridTwinSimulatorBackend):
            hw.ad9833_strain = float(st_i["strain_est"])
        t_s, v_s, r_s = hw.capture_frame(int(samples), float(fs_hz))
        li_s = demoduliere_1f_2f_lockin(
            t_s, v_s, r_s, f_nominal_hz=f_mod_hz, mcc128_mux_skew_s=mux_skew, chopper_source=hw.last_chopper_source
        )
        s4_mv = float(li_s["amps_1f_mV"][3])
        pt = {
            "freq_hz": st_i["freq_hz"],
            "s4_1f_mV": round(s4_mv, 4),
            "edge_disp_pm": st_i["edge_disp_pm"],
            "strain_est": st_i["strain_est"],
            "resonance_gain_x": st_i["resonance_gain_x"],
        }
        points.append(pt)
        if best_pt is None or (pt["s4_1f_mV"], pt["edge_disp_pm"]) > (best_pt["s4_1f_mV"], best_pt["edge_disp_pm"]):
            best_pt = pt

    locked_state = ad_ctrl.set_output(float(best_pt["freq_hz"]), waveform=wf, output_stage=out_st, enabled=True)
    if isinstance(hw, HybridTwinSimulatorBackend):
        hw.ad9833_strain = float(locked_state["strain_est"])
    if mqtt_bridge is not None and mqtt_bridge.connected:
        mqtt_bridge.publish_json(mqtt_bridge.topics["pluto_ao_in"], locked_state)

    return {
        "center_hz": round(float(center_hz), 3),
        "span_hz": round(float(span_hz), 3),
        "n_points": n_pts,
        "locked_peak": best_pt,
        "locked_ad9833_state": locked_state,
        "points": points,
    }


# =============================================================================
# 7. HAUPTPROGRAMM (MOSFET + ADS131M04 + AD9833 EINKRISTALL + OPAL 3.14 + MQTT)
# =============================================================================
def main():
    ap = argparse.ArgumentParser(
        description="Pi-5 4-Schienen-Bruecke (5V USB-C, MOSFET-Takt, ADS131M04 24-Bit-SPI, Mosquitto + Pluto+ AO-Thema & Vertex)"
    )
    ap.add_argument("--backend", choices=("auto", "sim", "ads131m04", "ad7606"), default="auto")
    ap.add_argument("--clock-mode", choices=("mosfet", "chopper"), default="mosfet",
                    help="mosfet = elektronischer Lasertakt GPIO 18 + AO_SYNC GPIO 19 (Standard); chopper = Lichtschranke GPIO 17")
    ap.add_argument("--mod-freq-hz", type=float, default=1000.0,
                    help="MOSFET-/Lock-in-Taktrate in Hz (Standard: 1000 Hz fuer Co/Ir + 5mm-Linse; 400..4000 Hz empfohlen)")
    ap.add_argument("--fs", type=float, default=16000.0,
                    help="ADC-Abtastrate in SPS (ADS131M04 Stufen: 4000, 8000, 16000, 32000; Standard: 16000)")
    ap.add_argument("--samples", type=int, default=1600, help="Samples pro Lock-in-Fenster (1600 @ 16 kSPS = 100 ms)")
    ap.add_argument("--adc-divider", type=float, default=1.0, help="Optionaler Eingangsteiler vor ADS131M04 (Standard 1.0)")
    ap.add_argument("--chopper-pin", type=int, default=17)
    ap.add_argument("--preamp-gain", type=float, default=994.4)
    ap.add_argument("--preamp-gains", default="250,250,250,994.4",
                    help="Einzel-Verstaerkungen 'G1,G2,G3,G4' (Standard '250,250,250,994.4' passend zum +/-1,2-V-ADS131M04)")
    ap.add_argument("--c-s4-uf", type=float, default=20.0)
    ap.add_argument("--cal-file", default="pi5_hybrid_4rail_cal.json")
    ap.add_argument("--check-wiring", action="store_true", help="Messung 1: Elektronisches Dunkelfenster & 20-uF-DC-Check")
    ap.add_argument("--calibrate", action="store_true", help="Messung 2: Unpolarisierte 4-Kanal-Kalibrierung")
    ap.add_argument("--run-4checks", action="store_true", help="Gefuehrter 4-Messungen-Assistent (1, 2, 3, 4a/4b)")
    ap.add_argument("--interactive", action="store_true", help="Schritt-fuer-Schritt-Modus mit [Enter] auch im Simulator")
    ap.add_argument("--non-interactive", action="store_true", help="Keine [Enter]-Abfragen an echter Hardware")
    ap.add_argument("--strict", action="store_true", help="Exit-Code 1 falls ein Hardware-Check ausserhalb Toleranz liegt")
    ap.add_argument("--run-lab-pruefer", action="store_true", help="Startet vorab den 13-Stufen-Systempruefer der Labor-Suite")
    ap.add_argument("--use-muon", action="store_true")
    ap.add_argument("--train-muon", action="store_true")
    ap.add_argument("--muon-json", default="pi5_muon_weights.json")
    ap.add_argument("--newman-deg", type=int, choices=(3, 5, 7, 9), default=9)
    ap.add_argument("--cycles", type=int, default=4)
    ap.add_argument("--sim-skew-deg", type=float, default=32.0)
    ap.add_argument("--jsonl-out", default="")
    ap.add_argument("--report-out", default="")

    # Mosquitto (MQTT) & offenes Pluto+-Thema (`cpass/pluto/ao_rf`):
    ap.add_argument("--mqtt", action="store_true", help="Verbindet mit Mosquitto-Broker und oeffnet cpass/pluto/ao_rf")
    ap.add_argument("--mqtt-host", default="127.0.0.1", help="IP/Hostname des Mosquitto-Brokers (Pi 5 oder Windows-PC)")
    ap.add_argument("--mqtt-port", type=int, default=1883)
    ap.add_argument("--mqtt-prefix", default="cpass", help="MQTT-Basis-Praefix (Standard: cpass -> cpass/pluto/ao_rf)")
    ap.add_argument("--test-mqtt-loopback", action="store_true",
                    help="Selbsttest mit lokalem Mini-MQTT-Broker + simuliertem 80-MHz-Pluto+-Akusto-Optik-Paket")

    # Pi-5 Erweiterung: AD9833 Einkristall-Kupferstreifen (-X/+X 143 kHz | 90 deg -Y/+Y 95 kHz) & 90-Grad Opal 3.14:
    ap.add_argument("--acoustic-driver", choices=("ad9833", "pluto_mqtt", "off"), default="ad9833",
                    help="ad9833 = Pi-5 Bitbang BCM 5/6/13 fuer Quarz-Kupferstreifen (Standard); pluto_mqtt = externer Pluto+; off = aus")
    ap.add_argument("--ad9833-freq-hz", type=float, default=143000.0,
                    help="AD9833 Quarzfrequenz in Hz (143000 = -X/+X Dehnung d11; 95000 = 90-Grad -Y/+Y Scherung d26)")
    ap.add_argument("--ad9833-wave", choices=("sine", "triangle", "square"), default="sine")
    ap.add_argument("--ad9833-out-stage", choices=("amp_5x", "raw_0v6"), default="amp_5x")
    ap.add_argument("--ad9833-pins", default="5,6,13",
                    help="BCM-Pins 'SDATA,SCLK,FSYNC' fuer AD9833 an 3,3 V (Standard: '5,6,13' = Pin 29,31,33)")
    ap.add_argument("--ad9833-sweep", action="store_true",
                    help="Faehrt ein Resonanzfenster um --ad9833-freq-hz ab und rastet auf dem Quarz-Peak ein")
    ap.add_argument("--ad9833-sweep-span-hz", type=float, default=240.0)
    ap.add_argument("--ad9833-sweep-points", type=int, default=17)
    ap.add_argument("--bench-geometry", choices=("180_cal", "90_opal"), default="180_cal",
                    help="180_cal = gerade Kalibrierachse; 90_opal = 90-Grad-Reflexion am 3,14 ct Schwarzen Opal")
    ap.add_argument("--opal-angle-deg", type=float, default=45.0,
                    help="Opal-Reflexionswinkel auf dem schwarzen GS-Plexiglas (Standard: 45,0 deg nahe Brewster)")
    ap.add_argument("--s4-bias-mode", choices=("cp_3p5mA", "seebeck_0mA", "type_e_0mA"), default="type_e_0mA",
                    help="cp_3p5mA = 3,5 mA Co/Ir; seebeck_0mA = 0 mA Co/Ir; type_e_0mA = 0 mA Typ-E (~61 uV/K)")
    ap.add_argument("--s4-5plus1-scan", action="store_true",
                    help="Demux 2 (D=30, cyc // 6): Takte 1..5 Quarzmoden (24..28), Takt 6 Onsager & +-10um-Waechter (Platz 29)")
    ap.add_argument("--demo-6states", action="store_true",
                    help="6er-Demo-Wechsel durch alle 6 Klassen (nur fuer 1. Lauf unten; ohne Flag 1 fester Zustand pro Rahmen)")
    ap.add_argument("--fixed-state", default="Phi_plus_Hel",
                    help="Fester Einzelzustand im oberen Sim-Laserlauf (Standard: Phi_plus_Hel)")
    ap.add_argument("--sim-dx-um", type=float, default=0.0,
                    help="Optionaler Test-Fokusversatz [um] auf S4 fuer den Platz-29 +-10-um-Waechter")

    # Vertex-WebSocket-Uebergabe:
    ap.add_argument("--ask-vertex", action="store_true")
    ap.add_argument("--vertex-prompt", default="")
    ap.add_argument("--ws-host", default="127.0.0.1")
    ap.add_argument("--ws-port", type=int, default=8765)
    args = ap.parse_args()

    here_dir = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    if args.cal_file and not os.path.isabs(args.cal_file) and not os.path.isfile(args.cal_file):
        for cand_d in (here_dir, os.path.dirname(here_dir)):
            cand_cal = os.path.join(cand_d, args.cal_file)
            if os.path.isfile(cand_cal):
                args.cal_file = cand_cal
                break
        else:
            args.cal_file = os.path.join(here_dir, args.cal_file)

    if args.muon_json and not os.path.isabs(args.muon_json):
        args.muon_json = os.path.join(here_dir, args.muon_json)

    global _ACTIVE_S4_LABEL, _ACTIVE_DC_LABEL
    _ACTIVE_S4_LABEL = "TypE_S4" if args.s4_bias_mode == "type_e_0mA" else "CoIr_S4"
    gains_4ch = parse_vier_kanal_gains(args.preamp_gains, args.preamp_gain)
    i_dc_eff_mA = 0.0 if args.s4_bias_mode in ("seebeck_0mA", "type_e_0mA") else 3.5
    _ACTIVE_DC_LABEL = "DC_0mA" if i_dc_eff_mA == 0.0 else "DC_3.5mA"
    if args.s4_5plus1_scan and int(args.cycles) < 6:
        args.cycles = 6

    ad_pins = [int(x.strip()) for x in str(args.ad9833_pins).split(",") if x.strip()]
    if len(ad_pins) != 3:
        raise ValueError("--ad9833-pins erwartet genau 3 BCM-Pins 'SDATA,SCLK,FSYNC' (z. B. '5,6,13').")
    ad9833_ctrl: AD9833CopperStripController | None = None
    if args.acoustic_driver == "ad9833":
        ad9833_ctrl = AD9833CopperStripController(
            pin_sdata=ad_pins[0],
            pin_sclk=ad_pins[1],
            pin_fsync=ad_pins[2],
            freq_hz=args.ad9833_freq_hz,
            waveform=args.ad9833_wave,
            output_stage=args.ad9833_out_stage,
            enabled=True,
            enable_hw_gpio=(args.backend != "sim"),
        )

    suite = lade_verifizierte_labor_suite(
        c_couple_s4_uF=args.c_s4_uf,
        cmrr_s4_dB=140.0,
        f_lockin_hz=args.mod_freq_hz,
        i_dc_mA=(3.5 if i_dc_eff_mA <= 0.0 else i_dc_eff_mA),
        use_muon=args.use_muon,
        muon_json_pfad=args.muon_json,
        train_muon=args.train_muon,
    )
    gm6 = suite["gm6"]
    alu = suite["alu"]

    # Optionaler lokaler Loopback-Broker fuer sofortigen Selbsttest ohne Mosquitto-Installation:
    mini_broker: _MiniMqttLoopbackBroker | None = None
    mqtt_bridge: CpassMosquittoPlutoBridge | None = None
    pluto_sim_sender: CpassMosquittoPlutoBridge | None = None

    if args.test_mqtt_loopback:
        mini_broker = _MiniMqttLoopbackBroker(host="127.0.0.1", port=0)
        mini_broker.start()
        mqtt_bridge = CpassMosquittoPlutoBridge(
            host=mini_broker.host, port=mini_broker.port, topic_prefix=args.mqtt_prefix
        )
    elif args.mqtt:
        mqtt_bridge = CpassMosquittoPlutoBridge(
            host=args.mqtt_host, port=args.mqtt_port, topic_prefix=args.mqtt_prefix
        )

    try:
        if mqtt_bridge is not None:
            ok_mq = mqtt_bridge.connect()
            if ok_mq:
                print(
                    f"[MOSQUITTO MQTT AKTIV] Broker={mqtt_bridge.host}:{mqtt_bridge.port} | "
                    f"Offenes Pluto+-Thema abonniert: '{mqtt_bridge.topics['pluto_ao_in']}'"
                )
                mqtt_bridge.publish_json(
                    "status",
                    {
                        "event": "pi5_bridge_online",
                        "clock_mode": args.clock_mode,
                        "mod_freq_hz": args.mod_freq_hz,
                        "ao_sync_bcm": 19,
                        "open_pluto_topic": mqtt_bridge.topics["pluto_ao_in"],
                        "preamp_gains_4ch": gains_4ch,
                    },
                    retain=True,
                )
                if args.test_mqtt_loopback and mini_broker is not None:
                    # Simuliere ein echtes Pluto+ SDR Paket (80 MHz Quarz-SAW/AOM) auf dem offenen Thema:
                    pluto_sim_sender = CpassMosquittoPlutoBridge(
                        host=mini_broker.host, port=mini_broker.port, topic_prefix=args.mqtt_prefix
                    )
                    if pluto_sim_sender.connect():
                        pluto_sim_sender.publish_json(
                            mqtt_bridge.topics["pluto_ao_in"],
                            {
                                "active": True,
                                "rf_freq_mhz": 80.0,
                                "rf_power_dbm": 3.5,
                                "ao_phase_deg": 45.0,
                                "s11_return_loss_db": -19.2,
                                "mode": "pluto_plus_quartz_saw_80mhz",
                            },
                        )
                        for _ in range(50):
                            if mqtt_bridge.pluto_packets_received >= 1:
                                break
                            time.sleep(0.02)
            else:
                print(
                    f"[MOSQUITTO HINWEIS] Kein Broker unter {mqtt_bridge.host}:{mqtt_bridge.port} erreichbar "
                    f"({mqtt_bridge.connect_error}) -> Messung laeuft lokal weiter."
                )

        gm_pfad_chk = getattr(gm6, "__file__", "") or ""
        gm_sz_chk = os.path.getsize(gm_pfad_chk) if (gm_pfad_chk and os.path.isfile(gm_pfad_chk)) else None
        gesamtreport: dict = {
            "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "frozen_164319_lab_guard": {
                "path": gm_pfad_chk,
                "size_bytes": gm_sz_chk,
                "exact_164319_bytes": (gm_sz_chk == 164_319),
                "sha256_16": _sha256(gm_pfad_chk)[:16] if (gm_pfad_chk and os.path.isfile(gm_pfad_chk)) else None,
            },
            "hardware_manifest": HARDWARE_MANIFEST_VARIANTE_A,
            "mask_id": "OPAL-314-A",
            "bench_geometry": args.bench_geometry,
            "opal_angle_deg": args.opal_angle_deg,
            "s4_bias_mode": args.s4_bias_mode,
            "i_dc_s4_mA": i_dc_eff_mA,
            "acoustic_driver": args.acoustic_driver,
            "ad9833_state": (ad9833_ctrl.state if ad9833_ctrl is not None else None),
            "clock_mode": args.clock_mode,
            "mod_freq_hz": args.mod_freq_hz,
            "fs_sps": args.fs,
            "preamp_gains_4ch": gains_4ch,
            "muon_status": suite["muon_info"]["source"],
        }

        if args.run_lab_pruefer:
            if suite.get("standalone_pi5_fallback"):
                print("[LAB-PRUEFER HINWEIS] Einzeldatei-Modus aktiv (co_ir_strip_node_standalone.py nicht im Pfad) -> ueberspringe 13-Stufen-Suite.")
            else:
                pr_rep = gm6.fuehre_integrierten_12stufen_systempruefer_aus(
                    csn_mod=suite["csn"], alu_base=alu, sf5_mod=suite["sf5"]
                )
                gesamtreport["lab_pruefer_13stufen"] = {
                    "status": pr_rep["status"],
                    "checks_passed": pr_rep["checks_passed"],
                    "checks_total": pr_rep["checks_total"],
                    "spinmodul_sha256": str(pr_rep["spinmodul_sha256"])[:16],
                }
                print(
                    f"[LAB-PRUEFER OK] {pr_rep['status']} ({pr_rep['checks_passed']}/{pr_rep['checks_total']}) "
                    f"in {pr_rep['elapsed_seconds']:.2f}s | Spinmodul={str(pr_rep['spinmodul_sha256'])[:12]}"
                )

        with oeffne_backend(
            args.backend,
            sim_skew_deg=args.sim_skew_deg,
            c_couple_s4_uF=args.c_s4_uf,
            preamp_gains=gains_4ch,
            chopper_pin=args.chopper_pin,
            clock_mode=args.clock_mode,
            mod_freq_hz=args.mod_freq_hz,
            adc_divider=args.adc_divider,
        ) as hw:
            gesamtreport["active_backend"] = hw.backend_name
            if isinstance(hw, HybridTwinSimulatorBackend):
                hw.bench_geometry = args.bench_geometry
                hw.opal_angle_deg = float(args.opal_angle_deg)
                hw.s4_bias_mode = args.s4_bias_mode
                hw.i_dc_s4_mA = i_dc_eff_mA
                if ad9833_ctrl is not None:
                    hw.ad9833_strain = float(ad9833_ctrl.state.get("strain_est", 0.0))
            if ad9833_ctrl is not None and mqtt_bridge is not None and mqtt_bridge.connected and (not args.test_mqtt_loopback):
                mqtt_bridge.publish_json(mqtt_bridge.topics["pluto_ao_in"], ad9833_ctrl.state)
            ist_echte_hw = not isinstance(hw, HybridTwinSimulatorBackend)
            interaktiv = bool(args.interactive or (ist_echte_hw and not args.non_interactive))
            mux_skew = hw.mux_skew_factor / float(args.fs)

            if args.ad9833_sweep and ad9833_ctrl is not None:
                sw_rep = fuehre_pi5_ad9833_quarz_sweep_aus(
                    ad9833_ctrl,
                    hw,
                    center_hz=args.ad9833_freq_hz,
                    span_hz=args.ad9833_sweep_span_hz,
                    n_points=args.ad9833_sweep_points,
                    samples=max(400, args.samples // 2),
                    fs_hz=args.fs,
                    f_mod_hz=args.mod_freq_hz,
                    mqtt_bridge=mqtt_bridge,
                )
                gesamtreport["ad9833_quartz_sweep"] = sw_rep
                gesamtreport["ad9833_state"] = ad9833_ctrl.state
                pk = sw_rep["locked_peak"]
                print(
                    f"[AD9833 QUARZ-SWEEP OK] Peak={pk['freq_hz']:.2f} Hz (Gain={pk['resonance_gain_x']:.0f}x, "
                    f"Hub={pk['edge_disp_pm']:.1f} pm, S4={pk['s4_1f_mV']:.3f} mV, SPI={ad9833_ctrl.state['spi_words_hex']})"
                )

            if args.s4_5plus1_scan and ad9833_ctrl is not None and (not args.ad9833_sweep):
                ad9833_ctrl.set_output(
                    args.ad9833_freq_hz, waveform=args.ad9833_wave, output_stage=args.ad9833_out_stage, enabled=False
                )
                if isinstance(hw, HybridTwinSimulatorBackend):
                    hw.ad9833_strain = 0.0
                    hw.apply_dx_fault = False

            if args.check_wiring and not args.run_4checks:
                m1 = pruefe_messung1_verdrahtung(
                    hw, samples=args.samples, fs_hz=args.fs, f_nominal_hz=args.mod_freq_hz, interaktiv=interaktiv
                )
                gesamtreport["check_wiring_messung1"] = m1
                if mqtt_bridge is not None and mqtt_bridge.connected:
                    mqtt_bridge.publish_json("checks", {"check_wiring": m1})
                print(
                    f"[VERDRAHTUNGS-CHECK (--check-wiring): {'GRUEN / OK' if m1['passed'] else 'PRUEFEN'}]\n"
                    f"  Taktquelle         : {m1['f_chop_hz']:.1f} Hz ({m1['chopper_edges']} Flanken, {m1['chopper_source']}, elektronisch_dunkel={m1['electronic_mosfet_dark']})\n"
                    f"  DC-Ruheoffsets 4Ch : {m1['dc_offsets_4ch_mV']} mV (Max={m1['max_dc_offset_mV']:.2f} mV < 60 mV, ADC-Limit < {m1['adc_headroom_limit_V']:.2f} V)\n"
                    f"  1f-Dunkelrauschen  : {m1['dark_1f_4ch_mV']} mV"
                )
                for h_txt in m1["hints"]:
                    print(f"  [HINWEIS] {h_txt}")
                if args.strict and not m1["passed"]:
                    sys.exit(1)

            else:
                cal = None
                if args.run_4checks:
                    cal, chk4 = fuehre_4_entscheidende_erstmessungen_aus(
                        hw,
                        suite,
                        samples=args.samples,
                        fs_hz=args.fs,
                        f_nominal_hz=args.mod_freq_hz,
                        preamp_gains=gains_4ch,
                        c_couple_s4_uF=args.c_s4_uf,
                        cal_file=args.cal_file,
                        interaktiv=interaktiv,
                    )
                    gesamtreport["erstmessungen_4checks"] = chk4
                    if mqtt_bridge is not None and mqtt_bridge.connected:
                        mqtt_bridge.publish_json("checks", chk4)
                    m1 = chk4["1_dunkelfenster_20uF_offset"]
                    m2 = chk4["2_unpol_und_coir_thermophase_cal"]
                    m3 = chk4["3_dualpol_45_135_spiegeltest"]
                    m4 = chk4["4_drift_25pct_und_3p5mA_dc_block"]
                    print(
                        f"[4 ERST-MESSUNGEN: {'ALLE 4 OK' if chk4['all_4_initial_measurements_ok'] else 'HINWEIS / PRUEFEN'}]\n"
                        f"  1. MOSFET-Dunkel&DC : f={m1['f_chop_hz']:.1f} Hz ({m1['chopper_source']}) | max_DC={m1['max_dc_offset_mV']:.2f} mV | OK={m1['passed']}\n"
                        f"  2. 5mm-Linsen-Kalib : Gains={m2['preamp_gains_4ch']} | BPW34S={m2['bpw34_1f_mV']} mV | {_ACTIVE_S4_LABEL}={m2['coir_s4_1f_mV']:.2f} mV "
                        f"(Phase={m2['coir_thermal_phase_lag_deg']:+.1f} deg, 20uF-Err={m2['s4_20uF_phase_error_deg']:.3f} deg) | OK={m2['passed']}\n"
                        f"  3. Dualpol 45/135   : |S(45)+S(135)|={m3['max_s123_mirror_sum_err']:.4f} | S4-Abw={m3['s4_pol_blind_dev']:.4f} | OK={m3['passed']}\n"
                        f"  4. MOSFET-Drift&DC  : S4={m4['coir_s4_at_100pct_mV']:.2f}->{m4['coir_s4_attenuated_mV']:.2f} mV (g_cal={m4['g_cal_compensation_factor']:.3f}, "
                        f"Drift-Err={m4['max_rail_drift_err']:.4f}) | {_ACTIVE_DC_LABEL}={m4['s4_dc_offset_with_3p5mA_mV']:+.2f} mV | 15%-Sperre={m4['s4_15pct_collapse_guard_active']} | OK={m4['passed']}"
                    )
                    for m_sub in (m1, m2):
                        for h_txt in m_sub.get("hints", []):
                            print(f"  [HINWEIS] {h_txt}")
                    if args.strict and not chk4["all_4_initial_measurements_ok"]:
                        sys.exit(1)

                else:
                    need_recal = args.calibrate or (not os.path.isfile(args.cal_file))
                    if not need_recal:
                        with open(args.cal_file, "r", encoding="utf-8") as fh:
                            cal = json.load(fh)
                        # Falls sich mod_freq_hz oder Gains gegenueber der alten Datei geaendert haben, im Sim neu kalibrieren:
                        cal_f = float(cal.get("mod_freq_cal_hz", 400.0))
                        cal_g = [round(float(x), 1) for x in _hole_kalibrierte_4kanal_gains(cal)]
                        cur_g = [round(float(x), 1) for x in gains_4ch]
                        cal_bm = cal.get("s4_bias_mode_cal", "cp_3p5mA")
                        cal_5p1 = bool(cal.get("s4_5plus1_scan_cal", False))
                        if isinstance(hw, HybridTwinSimulatorBackend) and (
                            abs(cal_f - args.mod_freq_hz) > 1.0
                            or cal_g != cur_g
                            or cal_bm != args.s4_bias_mode
                            or cal_5p1 != bool(args.s4_5plus1_scan)
                        ):
                            need_recal = True

                    if need_recal:
                        if isinstance(hw, HybridTwinSimulatorBackend):
                            hw.current_state = "Unpol_Cal"
                        li_c = _tisch_assistent_live_prompt(
                            hw,
                            "KALIBRIERUNG (--calibrate)",
                            "Unpolarisiertes Licht auf alle 4 Quadranten (Q1..Q3 BPW 34 S + Q4 5mm-Linse).",
                            args.samples,
                            args.fs,
                            mux_skew,
                            interaktiv=interaktiv,
                            f_nominal_hz=args.mod_freq_hz,
                        )
                        cal = kalibriere_unpolarisierten_referenzpunkt(
                            li_c, preamp_gains=gains_4ch, c_couple_s4_uF=args.c_s4_uf
                        )
                        cal["s4_bias_mode_cal"] = args.s4_bias_mode
                        cal["s4_5plus1_scan_cal"] = bool(args.s4_5plus1_scan)
                        with open(args.cal_file, "w", encoding="utf-8", newline="\n") as fh:
                            json.dump(cal, fh, indent=2)
                        print(f"[KALIBRIERUNG GESPEICHERT] {args.cal_file} (f={cal['mod_freq_cal_hz']} Hz, Gains={cal['preamp_gains_4ch']})")

                if args.s4_5plus1_scan and (not args.demo_6states):
                    _fx_st = args.fixed_state if args.fixed_state in suite["state_order"] else suite["state_order"][3]
                    demo_states = [_fx_st] * len(suite["state_order"])
                else:
                    demo_states = suite["state_order"]
                last_ev = None
                li_m = None
                zyklen_liste = []
                cur_demux2_rows = []
                demux2_frames_all = []
                jsonl_fh = open(args.jsonl_out, "a", encoding="utf-8", newline="\n") if args.jsonl_out else None
                g_cal_onsager_anchor = None
                s4_platz29_anchor_mV = float(cal["kappa_amp_V"][3]) * 1000.0
                s4_anchor_src = "pi5_cal_messung2_180"
                s4_seebeck_uV_K = 61.0 if args.s4_bias_mode == "type_e_0mA" else 31.8
                s4_mat_typ = "type_e_chromel_constantan" if args.s4_bias_mode == "type_e_0mA" else "co_ir_bimetallic"
                if isinstance(hw, HybridTwinSimulatorBackend):
                    hw.sim_s4_dx_um = float(args.sim_dx_um)
                    hw.apply_dx_fault = (abs(float(args.sim_dx_um)) > 1e-12)
                if args.s4_5plus1_scan:
                    if ad9833_ctrl is not None:
                        ad9833_ctrl.set_output(
                            args.ad9833_freq_hz, waveform=args.ad9833_wave, output_stage=args.ad9833_out_stage, enabled=False
                        )
                    if isinstance(hw, HybridTwinSimulatorBackend):
                        hw.ad9833_strain = 0.0
                        hw.current_state = "Unpol_Cal"
                        hw.laser_drift = 1.0
                    t_0, v_0, r_0 = hw.capture_frame(args.samples, args.fs)
                    li_0 = demoduliere_1f_2f_lockin(
                        t_0, v_0, r_0, f_nominal_hz=args.mod_freq_hz, mcc128_mux_skew_s=mux_skew, chopper_source=hw.last_chopper_source
                    )
                    ev_0 = werte_hybrid_lockin_ueber_lab_bus_aus(li_0, cal, suite, fixed_g_cal=None)
                    g_cal_onsager_anchor = float(ev_0["g_cal_factor"])
                    s4_platz29_anchor_mV, s4_anchor_src = _ermittle_eigenen_pi5_s4_anker_mV(
                        cal, args.bench_geometry, float(li_0["amps_1f_mV"][3]), float(args.sim_dx_um)
                    )

                try:
                    for cyc in range(int(args.cycles)):
                        # Optionale Live-Steuerung ueber MQTT `cpass/pi5/cmd` & `cpass/pluto/ao_rf` (vom Cockpit):
                        if mqtt_bridge is not None and mqtt_bridge.last_cmd is not None:
                            cmd_obj = mqtt_bridge.last_cmd
                            mqtt_bridge.last_cmd = None
                            c_name = str(cmd_obj.get("cmd", ""))
                            if c_name == "set_mod_freq_hz" and hw.mosfet_ctrl is not None:
                                hw.mosfet_ctrl.set_frequency(float(cmd_obj["value"]))
                            elif c_name == "set_ad9833_freq_hz" and ad9833_ctrl is not None:
                                ad9833_ctrl.set_output(
                                    float(cmd_obj["value"]),
                                    waveform=str(cmd_obj.get("waveform", ad9833_ctrl.state.get("waveform", "sine"))),
                                    output_stage=str(cmd_obj.get("output_stage", ad9833_ctrl.state.get("output_stage", "amp_5x"))),
                                    enabled=bool(cmd_obj.get("enabled", True)),
                                )
                            elif c_name == "set_opal_angle_deg" and isinstance(hw, HybridTwinSimulatorBackend):
                                hw.opal_angle_deg = float(cmd_obj["value"])

                        if mqtt_bridge is not None and ad9833_ctrl is not None:
                            ao_rx = mqtt_bridge.hole_pluto_ao_snapshot()
                            rx_mode = str(ao_rx.get("mode", ""))
                            rx_f = ao_rx.get("freq_hz")
                            if rx_mode.startswith("ad9833") and rx_f is not None:
                                if abs(float(rx_f) - float(ad9833_ctrl.state["freq_hz"])) > 0.05 or (
                                    bool(ao_rx.get("active", True)) != bool(ad9833_ctrl.state.get("active", True))
                                ):
                                    wf_rx = "triangle" if "triangle" in rx_mode else ("square" if "square" in rx_mode else "sine")
                                    ad9833_ctrl.set_output(
                                        float(rx_f),
                                        waveform=wf_rx,
                                        output_stage=ad9833_ctrl.state.get("output_stage", "amp_5x"),
                                        enabled=bool(ao_rx.get("active", True)),
                                    )
                                    if isinstance(hw, HybridTwinSimulatorBackend):
                                        hw.ad9833_strain = float(ad9833_ctrl.state.get("strain_est", 0.0))

                        use_fixed_gcal = None
                        s4_slot_meta = None
                        if args.s4_5plus1_scan:
                            sub_takt = cyc % 6
                            if sub_takt < 5:
                                f_q, _, lbl_q = QUARTZ_SINGLE_CRYSTAL_MODES_HZ[sub_takt]
                                if ad9833_ctrl is not None:
                                    st_q = ad9833_ctrl.set_output(
                                        f_q, waveform=args.ad9833_wave, output_stage=args.ad9833_out_stage, enabled=True
                                    )
                                    if isinstance(hw, HybridTwinSimulatorBackend):
                                        hw.ad9833_strain = float(st_q["strain_est"])
                                    if mqtt_bridge is not None and mqtt_bridge.connected:
                                        mqtt_bridge.publish_json(mqtt_bridge.topics["pluto_ao_in"], st_q)
                                use_fixed_gcal = g_cal_onsager_anchor
                                s4_slot_meta = {
                                    "frame_idx": cyc // 6, "takt_in_frame": sub_takt + 1, "retract_slot": 24 + sub_takt,
                                    "role": "quartz_mode_scan", "freq_hz": f_q, "label": lbl_q,
                                }
                            else:
                                if ad9833_ctrl is not None:
                                    st_q = ad9833_ctrl.set_output(
                                        ad9833_ctrl.state["freq_hz"], waveform=args.ad9833_wave, output_stage=args.ad9833_out_stage, enabled=False
                                    )
                                    if isinstance(hw, HybridTwinSimulatorBackend):
                                        hw.ad9833_strain = 0.0
                                    if mqtt_bridge is not None and mqtt_bridge.connected:
                                        mqtt_bridge.publish_json(mqtt_bridge.topics["pluto_ao_in"], st_q)
                                use_fixed_gcal = None
                                s4_slot_meta = {
                                    "frame_idx": cyc // 6, "takt_in_frame": 6, "retract_slot": 29,
                                    "role": "onsager_platz29_anchor", "freq_hz": 0.0,
                                    "label": "Platz 29: Onsager L12=L21 & +-10um-Waechter (AD9833 AUS)",
                                }

                        if isinstance(hw, HybridTwinSimulatorBackend):
                            hw.current_state = demo_states[cyc % len(demo_states)]
                            hw.laser_drift = 1.0 if args.s4_5plus1_scan else (0.74 + 0.08 * (cyc % 4))

                        t_m, v_m, r_m = hw.capture_frame(args.samples, args.fs)
                        li_m = demoduliere_1f_2f_lockin(
                            t_m,
                            v_m,
                            r_m,
                            f_nominal_hz=args.mod_freq_hz,
                            mcc128_mux_skew_s=mux_skew,
                            chopper_source=hw.last_chopper_source,
                        )
                        if args.s4_5plus1_scan and ad9833_ctrl is not None:
                            pluto_snap = dict(ad9833_ctrl.state)
                        elif mqtt_bridge is not None and mqtt_bridge.pluto_packets_received > 0:
                            pluto_snap = mqtt_bridge.hole_pluto_ao_snapshot()
                        elif ad9833_ctrl is not None:
                            pluto_snap = dict(ad9833_ctrl.state)
                        elif mqtt_bridge is not None:
                            pluto_snap = mqtt_bridge.hole_pluto_ao_snapshot()
                        else:
                            pluto_snap = {
                                "active": False,
                                "topic": f"{args.mqtt_prefix}/pluto/ao_rf",
                                "ao_sync_bcm": 19,
                                "mode": "open_dock_idle",
                            }
                        ev = werte_hybrid_lockin_ueber_lab_bus_aus(
                            li_m, cal, suite, pluto_ao_snapshot=pluto_snap, fixed_g_cal=use_fixed_gcal
                        )
                        if args.s4_5plus1_scan and s4_slot_meta is not None:
                            ons = berechne_onsager_s4_grundwert(
                                s4_mat_typ, float(ev["sensor_input_1f_uV"][3]), temp_kelvin=295.15, seebeck_uV_K=s4_seebeck_uV_K
                            )
                            s4_slot_meta.update(ons)
                            s4_slot_meta["s4_over_onsager_ratio"] = round(float(ev["rails_norm"][3]), 5)
                            s4_slot_meta["s4_2f_mV"] = ev["coir_ch3_2f_mV"]
                            ev["s4_5plus1_scan"] = s4_slot_meta
                            cur_demux2_rows.append(ev)
                            if s4_slot_meta["takt_in_frame"] == 6:
                                d2_chk = packe_demux2_frame_30_und_pruefe_platz29(
                                    cur_demux2_rows, cyc // 6, s4_platz29_anchor_mV, s4_anchor_src, bool(args.demo_6states)
                                )
                                ev["demux2_platz29_check"] = d2_chk
                                demux2_frames_all.append(d2_chk)
                                cur_demux2_rows = []
                                if d2_chk["within_10um_frame"]:
                                    g_cal_onsager_anchor = float(ev["g_cal_factor"])
                        last_ev = ev
                        truth = f" (Soll={hw.current_state:14s})" if isinstance(hw, HybridTwinSimulatorBackend) else ""
                        if pluto_snap.get("active") and pluto_snap.get("rf_freq_mhz") is not None:
                            _rf_m = float(pluto_snap["rf_freq_mhz"])
                            _f_lbl = f"{_rf_m:.2f}MHz" if _rf_m >= 1.0 else f"{_rf_m * 1e3:.1f}kHz"
                            if pluto_snap.get("rf_power_dbm") is not None:
                                _p_lbl = f"({float(pluto_snap['rf_power_dbm']):+.1f}dBm)"
                            elif pluto_snap.get("vpp_V") is not None:
                                _p_lbl = f"({float(pluto_snap['vpp_V']):.1f}Vpp)"
                            else:
                                _p_lbl = ""
                            pluto_tag = f" | PlutoAO={_f_lbl}{_p_lbl}"
                        else:
                            pluto_tag = " | PlutoAO=offen"
                        print(
                            f"[Zyklus {cyc+1:02d}{truth}] Rails={[round(x, 3) for x in ev['rails_norm']]} | "
                            f"{_ACTIVE_S4_LABEL}={ev['coir_ch3_mV']:.2f} mV (g_cal={ev['g_cal_factor']:.2f}) | "
                            f"1-Takt-ALU={ev['decoded_1clock_hw']:14s} | C_BD={ev['concurrence_rank4_wootters']:.3f}{pluto_tag}"
                        )
                        row = {
                            "ts_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
                            "cycle": cyc + 1,
                            **ev,
                        }
                        zyklen_liste.append(row)
                        if mqtt_bridge is not None and mqtt_bridge.connected:
                            mqtt_bridge.publish_json("messung", row)
                        if jsonl_fh is not None:
                            jsonl_fh.write(json.dumps(row, ensure_ascii=False) + "\n")
                            jsonl_fh.flush()
                finally:
                    if jsonl_fh is not None:
                        jsonl_fh.close()

                if zyklen_liste:
                    gesamtreport["letzter_messzyklus"] = zyklen_liste[-1]
                    if args.s4_5plus1_scan:
                        scan_rows = [
                            {
                                "cycle": r["cycle"],
                                "takt_in_frame": r["s4_5plus1_scan"]["takt_in_frame"],
                                "retract_slot": r["s4_5plus1_scan"]["retract_slot"],
                                "freq_hz": r["s4_5plus1_scan"]["freq_hz"],
                                "label": r["s4_5plus1_scan"]["label"],
                                "s4_1f_mV": r["coir_ch3_mV"],
                                "s4_2f_mV": r["coir_ch3_2f_mV"],
                                "s4_over_onsager_ratio": r["s4_5plus1_scan"]["s4_over_onsager_ratio"],
                                "dt_onsager_mK": r["s4_5plus1_scan"]["dt_onsager_mK"],
                                "g_cal_used": r["g_cal_factor"],
                            }
                            for r in zyklen_liste if "s4_5plus1_scan" in r
                        ]
                        gesamtreport["s4_5plus1_quarz_onsager_scan"] = {
                            "s4_bias_mode": args.s4_bias_mode,
                            "material_typ": s4_mat_typ,
                            "seebeck_coeff_uV_K": s4_seebeck_uV_K,
                            "rows": scan_rows,
                        }
                        print("[S4 5+1 QUARZ- & ONSAGER-SCAN (DEMUX 2 PLAETZE 24..29)]")
                        for sr in scan_rows[-6:]:
                            print(
                                f"  Platz {sr['retract_slot']} (Takt {sr['takt_in_frame']}/6) | f={sr['freq_hz']:9.1f} Hz | "
                                f"S4={sr['s4_1f_mV']:6.3f} mV (2f={sr['s4_2f_mV']:.4f} mV) | "
                                f"S4/Onsager={sr['s4_over_onsager_ratio']:.4f} | dT={sr['dt_onsager_mK']:6.2f} mK"
                            )
                        if demux2_frames_all:
                            d2_last = demux2_frames_all[-1]
                            gesamtreport["demux2_platz29_guard"] = d2_last
                            if not args.demo_6states:
                                base_bk = str(gesamtreport.get("active_backend", args.backend))
                                gesamtreport["active_backend"] = (
                                    f"{base_bk} (Platz 29 < 10um -> 1A Live-Pegel)"
                                    if d2_last["within_10um_frame"]
                                    else f"{base_bk} (WARNUNG Platz 29 >= 10um -> 1. Lauf justieren)"
                                )
                            if d2_last["within_10um_frame"]:
                                print(
                                    f"[PLATZ29_GUARD_OK_1A] Rahmen k={d2_last['frame_idx_cyc_div_6']} (Modus={d2_last['state_mode']}): "
                                    f"Platz 29 S4={d2_last['platz29_s4_mV']:.2f} mV >= {d2_last['platz29_min_10um_mV']:.2f} mV "
                                    f"(|dx|~{d2_last['platz29_est_abs_dx_um']:.2f} um < 10.0 um) -> Baut auf Messung-2-Anker auf -> 1A. Live-Pegel aktiv!"
                                )
                            else:
                                print(
                                    f"[PLATZ29_GUARD_RECAL_LAUF1] Rahmen k={d2_last['frame_idx_cyc_div_6']}: "
                                    f"Platz 29 S4={d2_last['platz29_s4_mV']:.2f} mV < {d2_last['platz29_min_10um_mV']:.2f} mV "
                                    f"(|dx|~{d2_last['platz29_est_abs_dx_um']:.2f} um >= 10.0 um) -> Bitte unten '1. Lauf' + 'MIN|0|MAX' neu justieren!"
                                )

                if last_ev is not None and li_m is not None and hasattr(alu, "evaluiere_newman_relu_zeitmultiplex"):
                    rn = last_ev["rails_norm"]
                    z_par = float(rn[0] - rn[1])
                    mul_1clk = alu.ein_takt_4quadranten_multiplizierer(float(rn[0]), float(rn[1]))
                    r_newman = alu.evaluiere_newman_relu_zeitmultiplex(
                        np.array([-z_par, +z_par]), n_deg=int(args.newman_deg)
                    )
                    n_neurons = int(r_newman["parallel_strips_if_unrolled"])
                    n_cycles = int(r_newman["buffered_4rail_clock_cycles"])
                    f_eff = max(1.0, float(li_m["f_chop_hz"]))
                    dur_ms = round(n_cycles * (1000.0 / f_eff), 2)
                    vals = np.asarray(r_newman["values"], dtype=float)
                    abs_via_alu = float(vals[0] + vals[1])
                    alu_summary = {
                        "s1_mul_s2_1clock": round(float(mul_1clk["xy_est"]), 6),
                        "mul_abs_err": float(mul_1clk["abs_err"]),
                        "newman_degree": int(args.newman_deg),
                        "virtual_neurons": n_neurons,
                        "clock_cycles": n_cycles,
                        "duration_ms_at_mod_freq": dur_ms,
                        "mod_freq_hz": f_eff,
                        "z_parity_in": round(z_par, 6),
                        "relu_z": round(float(vals[1]), 6),
                        "abs_z_reconstructed": round(abs_via_alu, 6),
                    }
                    gesamtreport["alu_schritt3_newman"] = alu_summary
                    print(
                        f"[ALU SCHRITT 3 DIREKT | 1-Takt S1*S2={mul_1clk['xy_est']:+.5f} (|Delta|={mul_1clk['abs_err']:.1e}) | "
                        f"Newman-R_{args.newman_deg}: {n_neurons} Neuronen ({r_newman['parallel_width8_layers_lemma65']}x8) "
                        f"in {n_cycles} Takten ({dur_ms} ms @ {f_eff:.0f} Hz) -> "
                        f"ReLU({z_par:+.4f})={vals[1]:.5f}, |z|={abs_via_alu:.5f}]"
                    )

        if mqtt_bridge is not None:
            time.sleep(0.05)
            gesamtreport["mqtt_summary"] = {
                "connected": mqtt_bridge.connected or (mini_broker is not None),
                "topics": mqtt_bridge.topics,
                "messages_published": mqtt_bridge.messages_published,
                "pluto_packets_received": mqtt_bridge.pluto_packets_received,
                "pluto_last_state": mqtt_bridge.hole_pluto_ao_snapshot(),
            }
            if args.test_mqtt_loopback and mini_broker is not None:
                print(
                    f"[MQTT LOOPBACK-SELBSTTEST OK] Gesendet={mqtt_bridge.messages_published} Pakete | "
                    f"Pluto+ '{mqtt_bridge.topics['pluto_ao_in']}' empfangen={mqtt_bridge.pluto_packets_received} "
                    f"(80,0 MHz SAW/AOM, BandCheck={gesamtreport['mqtt_summary']['pluto_last_state']['pluto_band_70_6000mhz_ok']})"
                )
                if args.strict:
                    assert mqtt_bridge.pluto_packets_received >= 1
                    assert any(t in (mqtt_bridge.topics["messung"], mqtt_bridge.topics["checks"]) for t, _ in mini_broker.published_log)

        pruefe_sha256_unveraendert(suite)
        gesamtreport["sha256_guard_ok"] = True

        if args.report_out:
            rep_pfad = args.report_out if os.path.isabs(args.report_out) else os.path.join(here_dir, args.report_out)
            with open(rep_pfad, "w", encoding="utf-8", newline="\n") as fh:
                json.dump(gesamtreport, fh, indent=2, ensure_ascii=False)
            print(f"[REPORT GESPEICHERT] {rep_pfad}")

        if args.ask_vertex:
            print(f"[VERTEX-ANFRAGE] Sende Bericht an ws://{args.ws_host}:{args.ws_port} ...")
            v_res = sende_diagnose_an_vertex_websocket(
                gesamtreport, zusatz_frage=args.vertex_prompt, ws_host=args.ws_host, ws_port=args.ws_port
            )
            if v_res.get("connected") and "antwort" in v_res:
                print("\n" + "=" * 74)
                print(" VERTEX AI DIAGNOSE & ARBEITSHINWEIS:")
                print("=" * 74)
                print(v_res["antwort"])
                print("=" * 74)
            else:
                print(f"[VERTEX-HINWEIS] {v_res.get('error')}")

    finally:
        if ad9833_ctrl is not None:
            ad9833_ctrl.close()
        if pluto_sim_sender is not None:
            pluto_sim_sender.close()
        if mqtt_bridge is not None:
            mqtt_bridge.close()
        if mini_broker is not None:
            mini_broker.close()


if __name__ == "__main__":
    main()
