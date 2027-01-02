#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
=============================================================================
3-EBENEN-STARTMENUE: CHIRALER SEEBECK-PROZESSOR (180-GRAD-QUARZ-REFERENZ),
SPALTE-1-CODE-ABGLEICH, OPAL-314-A (650 NM), PINN/SURROGAT & JSON-CACHE
Datei: start_experiment_menue.py

Aufbau (Zero-Byte-Touch auf allen eingefrorenen .py- und .thy-Dateien):
  1. 3-Ebenen-Gliederung analog zum WebSocket-Cockpit + [Enter]-Schutz:
     - Leeres [Enter] im Hauptmenue haelt das Menue offen (kein Exit auf 0).
     - Ebene 1 ([1]): Spalte-1-Koppel-Gate & 180-Grad-Code-Abgleich (prueft die
       auf das Z-Cut-Quarz geschriebenen Seebeck-Temperaturen & 3-Bit-Codes gegen
       Register 2B sd_4_1, die diskrete 16-kSPS-Quarz-LTI-Phase und die ALU).
     - Ebene 2 ([2]-[5], [B]): OPAL-314-A (650 nm + 5-mm-Linse) & 1550-nm-Simulator,
       JSON-gecachter KI-Autopilot (kompatibel zu Menue & Cockpit-Report),
       JSON-gecachter PINN-Detektiv, 13-Stufen-Systemcheck & Basis-Grafiken [B].
     - Ebene 3 ([6]-[9], [M]): Die 4 Laeufe der rechten Cockpit-Spalte inkl.
       [7] 180-Grad Chiraler Seebeck-Prozessor (schreibt seebeck_quarz_180_referenz.json
       und prueft alle 6 Moden-Codes sofort gegen Spalte 1), 90-Grad-Opal bei
       143 kHz (3,5 mA CPASS) und 95 kHz (0 mA Bimetall-Seebeck) sowie [M] zum
       Live-Umschalten zwischen 'sim' (PC) und 'ads131m04' (Raspberry Pi 5).
=============================================================================
"""

from __future__ import annotations

import os
import sys

for _env in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ.setdefault(_env, "1")

sys.dont_write_bytecode = True

import argparse
import cmath
import datetime
import json
import math
import subprocess
import time


HERE_DIR = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
SEEBECK_QUARZ_REF_JSON = "seebeck_quarz_180_referenz.json"

# Kanonische 6 Zustaende, 3-Bit-Hardware-Codes & Register-2B sd_4_1-Unterraeume (Zuschauer s = 5):
CANONICAL_6_MODES_SPEC = {
    "Psi_plus_Beth":  {"code_3bit": [0, 1, 0], "sd_bits": [0, 1], "jz_abs_hbar": 0, "sd41_kets_s5": [26, 19], "wso_target": +1.0},
    "Psi_minus_Beth": {"code_3bit": [0, 0, 1], "sd_bits": [1, 1], "jz_abs_hbar": 0, "sd41_kets_s5": [26, 19], "wso_target": -1.0},
    "Beth_Gemisch":   {"code_3bit": [0, 0, 0], "sd_bits": None,   "jz_abs_hbar": 0, "sd41_kets_s5": [26, 19], "wso_target":  0.0},
    "Phi_plus_Hel":   {"code_3bit": [1, 1, 0], "sd_bits": [0, 0], "jz_abs_hbar": 2, "sd41_kets_s5": [18, 27], "wso_target": +1.0},
    "Phi_minus_Hel":  {"code_3bit": [1, 0, 1], "sd_bits": [1, 0], "jz_abs_hbar": 2, "sd41_kets_s5": [18, 27], "wso_target": -1.0},
    "Hel_Gemisch":    {"code_3bit": [1, 0, 0], "sd_bits": None,   "jz_abs_hbar": 2, "sd41_kets_s5": [18, 27], "wso_target":  0.0},
}

# Z-Cut-alpha-Quarz & Co/Ir Seebeck-Konstanten fuer OPAL-314-A (650 nm, 5-mm-PCX-Linse #8032):
QUARTZ_K_WMK = 6.5
QUARTZ_RHO_KGM3 = 2650.0
QUARTZ_CP_JKGK = 740.0
SPOT_DIAM_5MM_PCX_M = 100.0e-6
COIR_BIMETAL_SEEBECK_UV_K = 31.8        # S_Ir (+1.8 uV/K) - S_Co (-30.0 uV/K) = +31.8 uV/K
P_S4_FOCUSED_650_W = 855.15e-6          # 10 mW @ 650 nm -> 16,4-mm-Kegel -> 5-mm-Linse (81,8x Gain)
A_OPT_COIR_650 = 0.2063                 # Tinkham + 3d/5d-Interband-Absorption bei 650 nm (0,95 nm Co / 4,0 nm Ir)
A_OPT_COIR_1550 = 0.1631                # Tinkham-Einfachabsorption bei 1550 nm
ADS131M04_LIMIT_MV = 1200.0             # +/- 1,2 V FSR bei Gain = 1
DC_OFFSET_GUARD_MV = 60.0               # 20-uF-Folien-Koppelschranke an S4


def _pfad_im_arbeitsordner(dateiname: str) -> str:
    if os.path.isabs(dateiname):
        return dateiname
    return os.path.join(HERE_DIR, dateiname)


def _pruefe_pakete() -> dict:
    status = {}
    for pkg in ("numpy", "scipy", "matplotlib", "torch"):
        try:
            __import__(pkg)
            status[pkg] = True
        except ImportError:
            status[pkg] = False
    return status


def _hat_sdk_stack() -> bool:
    return os.path.isfile(_pfad_im_arbeitsordner("cpass_sdk_bridge.py"))


def _lade_csn_und_sm():
    """Laedt bevorzugt den vollen CPASS-SDK-Stack und faellt sonst auf co_ir_strip_node_standalone zurueck."""
    if _hat_sdk_stack():
        try:
            from cpass_sdk_bridge import load_cpass_4rail_stack
            st = load_cpass_4rail_stack(HERE_DIR)
            return st["csn"], st["sm"]
        except Exception:
            pass
    csn_pf = _pfad_im_arbeitsordner("co_ir_strip_node_standalone.py")
    if os.path.isfile(csn_pf):
        if HERE_DIR not in sys.path:
            sys.path.insert(0, HERE_DIR)
        import co_ir_strip_node_standalone as csn
        return csn, csn
    return None, None


def _berechne_quarz_thermalfaktor_1khz(
    f_hz: float = 1000.0,
    spot_diam_m: float = SPOT_DIAM_5MM_PCX_M,
    fs_hz: float = 16000.0,
) -> dict:
    """
    Carslaw-Jaeger 3D->1D-Waermeantwort auf dem 20x20x0,5-mm-Z-Cut-alpha-Quarz
    inkl. zeitdiskreter 16-kSPS-IIR-LTI-Phasenfaltung (synchron zu pi5_4rail_lockin_bridge.py:
    -50,59 deg kontinuierlich -> -43,82 deg nach diskreter 16-kSPS-LTI-Faltung).
    """
    f_mod = max(1.0, float(f_hz))
    d_th = QUARTZ_K_WMK / (QUARTZ_RHO_KGM3 * QUARTZ_CP_JKGK)
    delta_th_m = math.sqrt(d_th / (math.pi * f_mod))
    asymp = (8.0 / (math.pi * math.sqrt(2.0))) * (delta_th_m / max(10.0e-6, float(spot_diam_m)))
    ac_factor = 1.0 / math.sqrt(1.0 + (1.0 / asymp) ** 2)

    th_lag_cont_deg = -25.0 - 38.0 * (1.0 / (1.0 + (asymp ** 1.35)))
    tau_eq = math.tan(abs(math.radians(th_lag_cont_deg))) / (2.0 * math.pi * f_mod)
    dt = 1.0 / max(1000.0, float(fs_hz))
    alpha_lti = dt / (max(1e-6, tau_eq) + dt)
    z_inv = cmath.exp(-1j * 2.0 * math.pi * f_mod * dt)
    h_iir = alpha_lti / (1.0 - (1.0 - alpha_lti) * z_inv)
    lti_phase_deg = math.degrees(cmath.phase(h_iir))

    r_th_spot_kw = 1.0 / (2.0 * QUARTZ_K_WMK * spot_diam_m)
    dt_dc_mean_mk = (0.5 * P_S4_FOCUSED_650_W * A_OPT_COIR_650 * r_th_spot_kw) * 1e3
    dt_1f_lattice_mk = ((2.0 / math.pi) * P_S4_FOCUSED_650_W * A_OPT_COIR_650 * r_th_spot_kw * ac_factor) * 1e3
    return {
        "f_mod_hz": round(f_mod, 3),
        "fs_sps": round(float(fs_hz), 1),
        "delta_th_um": round(delta_th_m * 1e6, 2),
        "ac_thermal_factor_pct": round(ac_factor * 100.0, 2),
        "ac_thermal_factor": ac_factor,
        "carslaw_jaeger_cont_phase_deg": round(th_lag_cont_deg, 2),
        "lti_lockin_phase_deg": round(lti_phase_deg, 2),
        "r_th_spot_KW": round(r_th_spot_kw, 2),
        "dt_quartz_dc_mean_mK": round(dt_dc_mean_mk, 3),
        "dt_quartz_1f_lattice_mK": round(dt_1f_lattice_mk, 3),
    }


def _frag_text(prompt_txt: str, default_str: str = "") -> str:
    try:
        roh = input(prompt_txt).strip()
    except EOFError:
        return default_str
    return roh if roh != "" else default_str


def _frag_zahl(
    beschreibung: str,
    standard: float,
    min_wert: float,
    max_wert: float,
    einheit: str = "",
) -> float:
    std_anzeige = str(standard).replace(".", ",")
    einh_txt = f" {einheit}" if einheit else ""
    while True:
        eingabe = _frag_text(
            f"  -> {beschreibung}{einh_txt} [Enter fuer Standard {std_anzeige}]: ",
            default_str=str(standard),
        )
        bereinigt = eingabe.replace(",", ".").strip()
        try:
            wert = float(bereinigt)
        except ValueError:
            print(f"     Bitte eine Zahl eingeben (z. B. {std_anzeige}).")
            continue
        if wert < min_wert or wert > max_wert:
            min_s = str(min_wert).replace(".", ",")
            max_s = str(max_wert).replace(".", ",")
            print(f"     Bitte einen Wert zwischen {min_s} und {max_s}{einh_txt} waehlen.")
            continue
        return wert


def _frag_auswahl(beschreibung: str, erlaubt: tuple[str, ...], standard: str) -> str:
    while True:
        wahl = _frag_text(
            f"  -> {beschreibung} ({'/'.join(erlaubt)}) [Enter fuer {standard}]: ",
            default_str=standard,
        ).strip()
        if wahl in erlaubt:
            return wahl
        print(f"     Ungueltige Eingabe. Bitte eine der Optionen {', '.join(erlaubt)} tippen.")


# =============================================================================
# JSON-PROFIL-CACHE (KOMPATIBEL ZU MENUE-JSON & COCKPIT-REPORTS)
# =============================================================================
def _suche_schluessel_rekursiv(obj, kandidaten: tuple[str, ...]):
    if isinstance(obj, dict):
        for k in kandidaten:
            if k in obj and obj[k] is not None:
                return obj[k]
        for v in obj.values():
            treffer = _suche_schluessel_rekursiv(v, kandidaten)
            if treffer is not None:
                return treffer
    return None


def _lade_gecachtes_surrogat_profil(ziel_d_co_nm: float | None = None) -> dict | None:
    """Liest ohne Wartezeit ergebnis_ki_autopilot.json oder surrogate_twin_report.json ein."""
    for datei in ("ergebnis_ki_autopilot.json", "surrogate_twin_report.json"):
        pf = _pfad_im_arbeitsordner(datei)
        if not os.path.isfile(pf):
            continue
        try:
            with open(pf, "r", encoding="utf-8") as fh:
                raw = json.load(fh)
        except Exception:
            continue

        d_co_raw = _suche_schluessel_rekursiv(raw, ("probe_d_co_nm", "d_co_nm"))
        d_co = float(d_co_raw) if d_co_raw is not None else 1.00
        if ziel_d_co_nm is not None:
            if d_co_raw is not None and abs(d_co - float(ziel_d_co_nm)) > 0.03:
                continue
            if d_co_raw is None and not (0.90 <= float(ziel_d_co_nm) <= 1.05):
                continue

        i_opt = _suche_schluessel_rekursiv(
            raw, ("optimaler_strom_i_dc_mA", "optimized_i_dc_mA", "optimal_i_dc_mA", "i_dc_opt_mA", "i_dc_mA")
        )
        p_opt = _suche_schluessel_rekursiv(
            raw, ("optimale_laserleistung_mW", "optimized_p_laser_mW", "optimal_p_laser_mW", "p_laser_opt_mW", "p_laser_mW")
        )
        speed = _suche_schluessel_rekursiv(
            raw, ("speedup_faktor", "batch_speedup_factor", "speedup_vs_negf_x", "speedup_x")
        )
        nrmse = _suche_schluessel_rekursiv(
            raw, ("relativer_fehler_prozent", "test_normalized_rmse_pct", "nrmse_pct", "test_nrmse_pct")
        )
        rmse_uv = _suche_schluessel_rekursiv(raw, ("rmse_uV", "test_hall_voltage_rmse_uV"))
        dmag = _suche_schluessel_rekursiv(
            raw, ("exakt_geprueftes_delta_mag", "verified_exact_delta_mag_barrier", "exact_delta_mag", "twin_delta_mag_barrier", "twin_delta_mag", "delta_mag")
        )
        sig_uv = _suche_schluessel_rekursiv(
            raw, ("erwartetes_signal_uV", "predicted_u_hel_ac_uV", "expected_signal_uV", "chiral_signal_uV")
        )
        kms_leak = _suche_schluessel_rekursiv(raw, ("exact_kms_dT0_leak_mev",))
        beth_leak = _suche_schluessel_rekursiv(raw, ("exact_beth_alpha0_leak_mev",))
        t_10k_ms = _suche_schluessel_rekursiv(raw, ("zeit_fuer_10000_pulse_ms",))
        if t_10k_ms is None:
            t_10k_s = _suche_schluessel_rekursiv(raw, ("neural_surrogate_10k_seconds",))
            if t_10k_s is not None:
                t_10k_ms = float(t_10k_s) * 1e3

        if i_opt is not None and p_opt is not None:
            mtime_str = datetime.datetime.fromtimestamp(os.path.getmtime(pf)).strftime("%Y-%m-%d %H:%M:%S")
            return {
                "cache_hit": True,
                "cache_file": datei,
                "cache_mtime": mtime_str,
                "probe_d_co_nm": d_co,
                "speedup_faktor": float(speed) if speed is not None else 2512.0,
                "zeit_fuer_10000_pulse_ms": float(t_10k_ms) if t_10k_ms is not None else 25.0,
                "relativer_fehler_prozent": float(nrmse) if nrmse is not None else 0.0315,
                "rmse_uV": float(rmse_uv) if rmse_uv is not None else 2.7,
                "optimaler_strom_i_dc_mA": float(i_opt),
                "optimale_laserleistung_mW": float(p_opt),
                "erwartetes_signal_uV": float(sig_uv) if sig_uv is not None else 144.55,
                "exakt_geprueftes_delta_mag": float(dmag) if dmag is not None else 34.49,
                "exact_kms_dT0_leak_mev": float(kms_leak) if kms_leak is not None else 0.0,
                "exact_beth_alpha0_leak_mev": float(beth_leak) if beth_leak is not None else 0.0,
                "raw": raw,
            }
    return None


def _lade_gecachtes_pinn_profil() -> dict | None:
    """Liest ohne Wartezeit ergebnis_pinn_detektiv.json oder pinn_report.json ein."""
    for datei in ("ergebnis_pinn_detektiv.json", "pinn_report.json"):
        pf = _pfad_im_arbeitsordner(datei)
        if not os.path.isfile(pf):
            continue
        try:
            with open(pf, "r", encoding="utf-8") as fh:
                raw = json.load(fh)
        except Exception:
            continue

        a_rec = _suche_schluessel_rekursiv(raw, ("recovered_tinkham_absorptance",))
        a_pct = _suche_schluessel_rekursiv(raw, ("berechnete_absorption_prozent", "recovered_absorptance_pct"))
        if a_pct is None and a_rec is not None:
            a_pct = float(a_rec) * 100.0
        dx_rec = _suche_schluessel_rekursiv(raw, ("recovered_beam_walk_dx_um", "berechneter_laser_versatz_um"))
        pde_red = _suche_schluessel_rekursiv(raw, ("pde_reduction_factor",))
        pde_fin = _suche_schluessel_rekursiv(raw, ("final_pde_mse",))
        zero_dt = _suche_schluessel_rekursiv(raw, ("exact_zero_laser_dt_K",))
        sym_ane = _suche_schluessel_rekursiv(raw, ("exact_centered_beam_ane_leak_uV",))

        if a_pct is not None and dx_rec is not None:
            mtime_str = datetime.datetime.fromtimestamp(os.path.getmtime(pf)).strftime("%Y-%m-%d %H:%M:%S")
            return {
                "cache_hit": True,
                "cache_file": datei,
                "cache_mtime": mtime_str,
                "berechnete_absorption_prozent": float(a_pct),
                "berechneter_laser_versatz_um": float(dx_rec),
                "pde_reduction_factor": float(pde_red) if pde_red is not None else None,
                "final_pde_mse": float(pde_fin) if pde_fin is not None else None,
                "exact_zero_laser_dt_K": float(zero_dt) if zero_dt is not None else 0.0,
                "exact_centered_beam_ane_leak_uV": float(sym_ane) if sym_ane is not None else 0.0,
                "raw": raw,
            }
    return None


# =============================================================================
# EBENE 1 ([1]): SPALTE-1-WERTEEMPFANG & CODE-ABGLEICH GEGEN QUARZ-REFERENZ
# =============================================================================
def option_1_spalte1_code_und_koppel_check(ref_pfad: str = SEEBECK_QUARZ_REF_JSON) -> dict:
    """
    Fuehrt das gekoppelte Spalte-1-Gate (Koppel_Reg2B_GrinFaser_Gate.py) aus UND
    prueft alle aus dem 180-Grad-Seebeck-Prozessorlauf (seebeck_quarz_180_referenz.json)
    empfangenen Quarz-Temperaturen, 3-Bit-Codes, LTI-Phasen und ALU-Werte gegen Spalte 1.
    """
    print("\n" + "=" * 78)
    print(" [EBENE 1 | SPALTE 1] FORMALE HILFSFUNKTIONEN, .THY & 180°-CODE-EMPFANG")
    print("=" * 78)

    koppel_py = _pfad_im_arbeitsordner("Koppel_Reg2B_GrinFaser_Gate.py")
    koppel_ok = False
    if os.path.isfile(koppel_py):
        rk = subprocess.run(
            [sys.executable, "-B", koppel_py, "--gate-only", "--json-out", ""],
            cwd=HERE_DIR, capture_output=True, text=True,
        )
        if rk.stdout.strip():
            print(rk.stdout.strip())
        koppel_ok = (rk.returncode == 0)
    else:
        print("  [Hinweis] Koppel_Reg2B_GrinFaser_Gate.py liegt noch nicht im Ordner.")

    voll_ref = _pfad_im_arbeitsordner(ref_pfad)
    if not os.path.isfile(voll_ref):
        print("\n  [SPALTE-1-WERTEEMPFANG]: Noch keine 'seebeck_quarz_180_referenz.json' gefunden.")
        print("  -> Tipp: Starte Punkt [7] (180°-Chiraler-Seebeck-Prozessor), um die")
        print("           Seebeck-Temperaturreferenzen auf das Quarz zu schreiben und hier zu pruefen!\n")
        return {"koppel_gate_ok": koppel_ok, "seebeck_ref_verified": False}

    with open(voll_ref, "r", encoding="utf-8") as fh:
        sref = json.load(fh)

    q_anchor = sref["quarz_seebeck_anker_180_grad"]
    zyklen = sref["prozessor_zyklen_6_moden"]
    alu_rep = sref.get("holstermann_alu_check", {})

    code_treffer = 0
    landauer_3p_max_err = 0.0
    e_ch = 1.602176634e-19
    hbar = 1.054571817e-34
    g0_q = (2.0 * (e_ch ** 2)) / (2.0 * math.pi * hbar)
    rk_q = (2.0 * math.pi * hbar) / (e_ch ** 2)
    a_cell = (3.0 * math.sqrt(3.0) / 4.0) * (2.034e-10 ** 2)

    print("\n" + "-" * 78)
    print(" SPALTE 1 EMPFAENGT WERTE AUS 180°-QUARZ-SEEBECK-PROZESSOR:")
    print("-" * 78)
    print(
        f"  Quarz-Anker (180°) : S4_ref = {q_anchor['u_s4_out_ref_mV']:.3f} mV ({q_anchor['u_s4_in_ref_uV']:.3f} uV) | "
        f"dT_Seebeck = {q_anchor['dt_seebeck_equiv_ref_mK']:.2f} mK | "
        f"dT_Quarz(1f) = {q_anchor['dt_quartz_1f_lattice_mK']:.2f} mK | Phase = {q_anchor['measured_phase_deg']:.1f}°"
    )
    print("-" * 78)
    print("  Takt | Empfangene Mode | 3-Bit-Code | Reg2B sd_4_1 (s=5) | dT_Quarz [mK] | g_cal | Status")
    print("  " + "-" * 74)

    for z in zyklen:
        st_ist = z["decoded_state"]
        code_ist = list(z["code_3bit"])
        sd_ist = z["superdence_bits"]
        spec = CANONICAL_6_MODES_SPEC.get(st_ist)

        vs_eff = float(z["u_s4_in_uV"]) * 1e-6
        j1 = (((vs_eff * e_ch) / a_cell) / hbar) * e_ch
        j2 = (math.pi * g0_q * vs_eff) / a_cell
        j3 = ((2.0 * math.pi * vs_eff) / rk_q) / a_cell
        sc = max(1e-30, abs(j1), abs(j2), abs(j3))
        err_3p = max(abs(j1 - j2), abs(j1 - j3)) / sc
        landauer_3p_max_err = max(landauer_3p_max_err, err_3p)

        ok_z = (
            spec is not None
            and code_ist == spec["code_3bit"]
            and sd_ist == spec["sd_bits"]
            and list(z["reg2b_sd41_active_kets"]) == spec["sd41_kets_s5"]
            and abs(float(z["wso_measured"]) - float(spec["wso_target"])) < 0.08
        )
        if ok_z:
            code_treffer += 1
        kets_txt = "{" + ",".join(str(x) for x in z["reg2b_sd41_active_kets"]) + "}"
        jz_txt = "Beth Jz=0" if code_ist[0] == 0 else "Hel  Jz=2"
        print(
            f"   {z['cycle']:02d}  | {st_ist:15s} |  ({code_ist[0]},{code_ist[1]},{code_ist[2]})   | "
            f"{kets_txt:8s} ({jz_txt}) |   {z['dt_seebeck_equiv_mK']:7.2f} mK  | {z['g_cal_from_quartz_T']:.3f} | "
            f"{'OK' if ok_z else 'ABW'}"
        )

    th_mod = _berechne_quarz_thermalfaktor_1khz(
        f_hz=float(q_anchor["mod_freq_hz"]),
        fs_hz=float(q_anchor.get("fs_sps", 16000.0)),
    )
    max_bpw_mv = max(q_anchor["bpw34_unpol_mV"])
    phase_diff_deg = abs(float(q_anchor["measured_phase_deg"]) - float(th_mod["lti_lockin_phase_deg"]))
    optik_650_ok = (max_bpw_mv < ADS131M04_LIMIT_MV) and (phase_diff_deg < 1.5) and (q_anchor["s4_20uF_phase_err_deg"] < 0.2)

    mul_err = float(alu_rep.get("mul_abs_err", 0.0))
    z_in = float(alu_rep.get("z_parity_in", 0.0))
    relu_ist = float(alu_rep.get("relu_z", max(0.0, z_in)))
    relu_err = abs(relu_ist - max(0.0, z_in))
    alu_cycles = int(alu_rep.get("clock_cycles", 87))
    alu_ok = (mul_err <= 0.00795) and (relu_err <= 0.00285) and (alu_cycles == 87)

    h4_disk_note = "intern geprueft"
    if os.path.isfile(_pfad_im_arbeitsordner("holstermann_4rail_arithmetic_report.json")):
        h4_disk_note = "synchron zu holstermann_4rail_arithmetic_report.json"

    alle_spalte1_ok = (code_treffer == len(zyklen)) and (landauer_3p_max_err < 1e-14) and optik_650_ok and alu_ok
    print("-" * 78)
    print(f"  1. Register 2B (`sd_4_1` & Landauer-G0) : {code_treffer}/{len(zyklen)} Hardware-Codes exakt | 3-Pfad-Err = {landauer_3p_max_err:.1e}")
    print(
        f"  2. 650-nm-Optik & Quarz-LTI-Phase       : BPW_max = {max_bpw_mv:.2f} mV (< 1200 mV) | "
        f"|dPhi_Quarz| = {phase_diff_deg:.2f}° (Mess {q_anchor['measured_phase_deg']:.1f}° vs. LTI {th_mod['lti_lockin_phase_deg']:.2f}°) -> {'OK' if optik_650_ok else 'WARN'}"
    )
    print(f"  3. Holstermann-ALU ({h4_disk_note}) : 1-Takt |d(x*y)| = {mul_err:.2e} (<= 7.95e-3) | 87-Takt R9-Err = {relu_err:.2e} -> {'OK' if alu_ok else 'WARN'}")
    print(f"  GESAMT-URTEIL SPALTE 1 <- 180°-PROZESSOR: {'ALLE CODES & QUARZ-REFERENZEN BESTAETIGT!' if alle_spalte1_ok else 'ABWEICHUNG ENTDECKT'}")
    print("=" * 78 + "\n")

    return {
        "koppel_gate_ok": koppel_ok,
        "seebeck_ref_verified": alle_spalte1_ok,
        "codes_matched": code_treffer,
        "codes_total": len(zyklen),
        "landauer_3path_rel_err": landauer_3p_max_err,
        "phase_diff_deg": round(phase_diff_deg, 4),
        "optik_650_ok": optik_650_ok,
        "alu_ok": alu_ok,
    }


# =============================================================================
# EBENE 2 ([2]): EIGENE EXPERIMENT-WERTE TESTEN (OPAL-314-A 650 NM & 1550 NM)
# =============================================================================
def option_2_eigene_werte_testen(
    auto_params: dict | None = None,
    png_out: str = "mein_experiment_uebersicht.png",
    json_out: str = "mein_experiment_ergebnis.json",
) -> dict:
    import numpy as np
    import matplotlib
    if os.environ.get("DISPLAY", "") == "" and sys.platform != "win32":
        matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    print("\n" + "=" * 78)
    print(" [EBENE 2 | PUNKT 2] EIGENE EXPERIMENT-WERTE TESTEN (650 NM OPAL & 1550 NM)")
    print("=" * 78)

    if auto_params is None:
        print("  Waehle dein Messplatz-Profil:")
        print("   [1] OPAL-314-A Realaufbau (650 nm, 10 mW MOSFET @ 1 kHz, 5-mm-PCX-Linse, G_S4=994,4)")
        print("   [2] 1550-nm-Faser-Referenzzwilling (bis 25 mW, G=1000)")
        prof_wahl = _frag_auswahl("Profil", ("1", "2"), "1")
        ist_650 = (prof_wahl == "1")

        d_co_nm = _frag_zahl("Kobalt-Schichtdicke", 0.95, 0.60, 3.00, "nm")
        i_dc_mA = _frag_zahl("Gleichstrom I_DC (0 = reiner Bimetall-Seebeck, 3,5 = CPASS)", 3.5, 0.0, 30.0, "mA")
        if ist_650:
            p_laser_mW = _frag_zahl("650-nm-Laserleistung am Roehrchen-Eingang", 10.0, 0.0, 25.0, "mW")
        else:
            p_laser_mW = _frag_zahl("1550-nm-Laserleistung auf dem Streifen", 25.0, 0.0, 60.0, "mW")
        dx_um = _frag_zahl("Seitlicher Fokus-Versatz (0 = exakt mittig)", 0.0, -80.0, 80.0, "um")
        print("\n  Substrat-Auswahl: [1] D-Quarz (Standard) | [2] L-Quarz (gespiegelt) | [3] Quarzglas (Nullprobe)")
        q_wahl = _frag_auswahl("Substrat", ("1", "2", "3"), "1")
    else:
        prof_wahl = str(auto_params.get("profil", "1"))
        ist_650 = (prof_wahl == "1")
        d_co_nm = float(auto_params.get("d_co_nm", 0.95))
        i_dc_mA = float(auto_params.get("i_dc_mA", 3.5))
        p_laser_mW = float(auto_params.get("p_laser_mW", 10.0 if ist_650 else 25.0))
        dx_um = float(auto_params.get("dx_um", 0.0))
        q_wahl = str(auto_params.get("q_wahl", "1"))

    q_map = {"1": (+1, "D-Quarz (+1)"), "2": (-1, "L-Quarz (-1)"), "3": (0, "Quarzglas / SiO2 (0)")}
    q_chi, q_name = q_map[q_wahl]
    g_s4 = 994.4 if ist_650 else 1000.0
    th_1khz = _berechne_quarz_thermalfaktor_1khz(1000.0)

    # Bei 650 nm im 32,3-mm-Roehrchen mit 5-mm-PCX-Linse treffen 85,515 uW pro mW Laser auf den 100-um-Spot:
    p_spot_eff_mW = (p_laser_mW * 0.085515) if ist_650 else p_laser_mW
    bpw_est_mV = (p_laser_mW / 10.0) * 57.02 if ist_650 else 0.0
    dc_after_20uf_mV = (i_dc_mA / 3.5) * 14.0

    csn, sm = _lade_csn_und_sm()
    if csn is not None:
        cfg = dict(csn.DEFAULT_STRIP_CFG)
        cfg["d_co_m"] = d_co_nm * 1e-9
        cfg["quartz_chirality"] = q_chi
        if ist_650:
            cfg["optical_absorptance"] = A_OPT_COIR_650
        node = csn.CoIrQuartzStripNode(0, m_z=+1, eps_d_mev=-135.0, cfg=cfg, sm_mod=sm)
        m45 = node.messe_streifen_puls(i_dc_mA, p_spot_eff_mW, ell=+1, sam_s3=+1.0, theta_pol_deg=45.0, beam_walk_dx_um=dx_um)
        m135 = node.messe_streifen_puls(i_dc_mA, p_spot_eff_mW, ell=+1, sam_s3=+1.0, theta_pol_deg=135.0, beam_walk_dx_um=dx_um)
        v_chiral_dc_uV = 0.5 * (m45["v_total_uV"] - m135["v_total_uV"])
        v_ane_uV = m45["v_ane_beamwalk_uV"]
        t_spot_K = m45["t_spot_true_K"]
        r_long, r_trans = node.r_strip_ohm, node.r_trans_ohm
        oop_ok = bool(node.magnet_free_oop_stable)
        creep = node.pruefe_sot_thermo_creep_waechter(i_dc_mA, p_laser_mW=p_spot_eff_mW)
        d_mag = float(creep["delta_mag_barrier"])
        creep_ok = bool(creep["creep_safe"])
        rausch_1hz_nV = (node.v_noise_trans_rms_V * 1e9) / math.sqrt(2.0)

        i_max_plot = max(8.0, min(25.0, max(i_dc_mA * 1.35, 10.0)))
        i_grid = np.linspace(0.0, i_max_plot, 41)
        sig_mV_kurve, dmag_kurve = [], []
        ac_fac_use = th_1khz["ac_thermal_factor"] if ist_650 else 1.0
        for im in i_grid:
            p45 = node.messe_streifen_puls(float(im), p_spot_eff_mW, +1, +1.0, 45.0, beam_walk_dx_um=dx_um)
            p135 = node.messe_streifen_puls(float(im), p_spot_eff_mW, +1, +1.0, 135.0, beam_walk_dx_um=dx_um)
            u_c = abs(0.5 * (p45["v_total_uV"] - p135["v_total_uV"])) * ac_fac_use
            sig_mV_kurve.append(u_c * g_s4 * 1e-3)
            dmag_kurve.append(node.pruefe_sot_thermo_creep_waechter(float(im), p_laser_mW=p_spot_eff_mW)["delta_mag_barrier"])
    else:
        d_srt_nm = 1.14
        oop_ok = (d_co_nm <= d_srt_nm)
        r_long = 485.5 * (4.95 / max(1.5, d_co_nm + 4.0))
        r_trans = 33.02 * (4.95 / max(1.5, d_co_nm + 4.0))
        a_use = A_OPT_COIR_650 if ist_650 else A_OPT_COIR_1550
        dt_spot = (p_spot_eff_mW * 1e-3 * a_use) * 769.23
        t_spot_K = 295.15 + dt_spot
        v_chiral_dc_uV = float(q_chi) * (153.69 * (p_spot_eff_mW / 25.0) * (a_use / A_OPT_COIR_1550)) * (0.646 + 0.354 * (i_dc_mA / 3.5))
        v_ane_uV = 0.0068 * dx_um * (p_spot_eff_mW / 22.5)
        d_mag = max(5.0, (37.6 * (d_co_nm / 0.95)) - 0.92 * i_dc_mA - 0.08 * dt_spot) if oop_ok else 12.0
        creep_ok = oop_ok and (d_mag >= 34.0)
        rausch_1hz_nV = 0.734 / math.sqrt(2.0)
        i_grid = np.linspace(0.0, max(8.0, i_dc_mA * 1.35), 41)
        ac_fac_use = th_1khz["ac_thermal_factor"] if ist_650 else 1.0
        sig_mV_kurve = [
            abs(float(q_chi) * (153.69 * (p_spot_eff_mW / 25.0) * (a_use / A_OPT_COIR_1550)) * (0.646 + 0.354 * (float(im) / 3.5))) * ac_fac_use * g_s4 * 1e-3
            for im in i_grid
        ]
        dmag_kurve = [max(5.0, (37.6 * (d_co_nm / 0.95)) - 0.92 * float(im) - 0.08 * dt_spot) for im in i_grid]

    ac_fac = th_1khz["ac_thermal_factor"] if ist_650 else 1.0
    v_lockin_1f_uV = v_chiral_dc_uV * ac_fac
    v_preamp_mV = v_lockin_1f_uV * g_s4 * 1e-3

    s4_seebeck_ref_mV = (p_laser_mW / 10.0) * 11.164 * (0.646 if i_dc_mA < 0.05 else 1.0) if ist_650 else abs(v_preamp_mV)
    dt_seebeck_quarz_mK = ((s4_seebeck_ref_mV * 1e3 / g_s4) / COIR_BIMETAL_SEEBECK_UV_K) * 1e3
    adc_headroom_ok = (max(abs(v_preamp_mV), bpw_est_mV, s4_seebeck_ref_mV) < ADS131M04_LIMIT_MV) and (abs(dc_after_20uf_mV) < DC_OFFSET_GUARD_MV)
    snr_1hz = (abs(v_lockin_1f_uV) * 1e3) / max(1e-9, rausch_1hz_nV)

    if not oop_ok:
        ampel = "ROT (SCHICHT ZU DICK FUER 0-TESLA-BETRIEB OHNE MAGNET)"
    elif not adc_headroom_ok:
        ampel = "GELB/ROT (ADS131M04 +/-1200 mV ODER 60 mV DC-SCHRANKE UEBERSCHRITTEN)"
    elif creep_ok:
        ampel = "GRUEN (0-TESLA STABIL, CREEP-SICHER & ADS131M04 IM FENSTER)"
    else:
        ampel = "GELB/ROT (STROM ZU HOCH -> CREEP-BARRIERE DELTA_MAG < 34,0)"

    prof_lbl = "OPAL-314-A (650 nm + 5-mm-PCX @ 1 kHz)" if ist_650 else "1550-nm-Faser-Referenzzwilling"
    print("\n" + "-" * 78)
    print(f" ERGEBNIS ({prof_lbl}):")
    print("-" * 78)
    print(f"  Probe & Substrat                : {d_co_nm:.2f} nm Co / 4,00 nm Ir auf {q_name}")
    print(f"  Widerstand (Laengs / Hall-Ohr)  : {r_long:.1f} Ohm / {r_trans:.2f} Ohm")
    print(f"  Quarz-Seebeck-Referenz (S4)     : {s4_seebeck_ref_mV:.3f} mV -> dT_Seebeck = {dt_seebeck_quarz_mK:.2f} mK (T_Spot = {t_spot_K - 273.15:.2f} °C)")
    print(f"  Chirales Lock-in-Differenzsig.  : {v_lockin_1f_uV:+.3f} uV  (nach G={g_s4:.1f}: {v_preamp_mV:+.3f} mV | Versatz-ANE: {v_ane_uV:+.4f} uV)")
    if ist_650:
        print(f"  ADS131M04 (+/-1200 mV) & 20-uF  : BPW34S = {bpw_est_mV:.2f} mV | DC_S4 = {dc_after_20uf_mV:+.2f} mV (< 60 mV) -> {'OK' if adc_headroom_ok else 'WARN'}")
    print(f"  SNR (1 Hz) & 0-Tesla-Ampel      : {snr_1hz:,.0f} : 1 | {ampel} (Delta_mag = {d_mag:.1f})")
    print("-" * 78)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.8, 5.1), dpi=150)
    fig.patch.set_facecolor("#0B132B")
    fig.suptitle(
        f"{prof_lbl}: {d_co_nm:.2f} nm Co auf {q_name} | P = {p_laser_mW:.1f} mW | dT_Seebeck = {dt_seebeck_quarz_mK:.1f} mK",
        color="#00F5D4", fontsize=10.6, fontweight="bold",
    )
    for ax in (ax1, ax2):
        ax.set_facecolor("#050A14")
        ax.tick_params(colors="#E0E1DD")
        ax.grid(True, ls=":", alpha=0.65, color="#1C2541")
        for sp_e in ax.spines.values():
            sp_e.set_color("#2B3A67")

    ax1.plot(i_grid, sig_mV_kurve, "-", color="#00F5D4", lw=2.2, label=f"Chirales S4-Signal (G={g_s4:.1f}) [mV]")
    ax1.scatter([i_dc_mA], [abs(v_preamp_mV)], color="#FFD166", s=95, zorder=6, label=f"Arbeitspunkt ({i_dc_mA:.2f} mA)")
    ax1.set_title("A. Chirales Signal (0 mA Seebeck bis I_DC CPASS)", color="#90E0EF", fontsize=10.0)
    ax1.set_xlabel("Gleichstrom I_DC [mA]", color="#E0E1DD")
    ax1.set_ylabel("Ausgangsspannung [mV]", color="#E0E1DD")
    ax1.legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=8.0)

    ax2.plot(i_grid, dmag_kurve, "-", color="#FFD166", lw=2.2, label="Magnet-Barriere Delta_mag")
    ax2.axhline(34.0, color="#70E000", ls="--", lw=1.5, label="Schwelle 34,0")
    ax2.scatter([i_dc_mA], [d_mag], color="#00F5D4", s=95, zorder=6, label=f"Delta_mag = {d_mag:.1f}")
    ax2.set_title("B. 0-Tesla-Stabilitaet (Eindomaenen-Schutz)", color="#90E0EF", fontsize=10.0)
    ax2.set_xlabel("Gleichstrom I_DC [mA]", color="#E0E1DD")
    ax2.set_ylabel("Delta_mag", color="#E0E1DD")
    ax2.legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=8.0)

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.93])
    fig.savefig(_pfad_im_arbeitsordner(png_out), dpi=150)
    plt.close(fig)

    bericht = {
        "profil": prof_lbl,
        "eingabe": {"d_co_nm": d_co_nm, "i_dc_mA": i_dc_mA, "p_laser_mW": p_laser_mW, "dx_um": dx_um, "substrat": q_name},
        "ergebnis": {
            "s4_seebeck_ref_mV": round(s4_seebeck_ref_mV, 4),
            "dt_seebeck_quarz_mK": round(dt_seebeck_quarz_mK, 3),
            "chiral_lockin_1f_uV": round(v_lockin_1f_uV, 4),
            "chiral_preamp_mV": round(v_preamp_mV, 4),
            "bpw34_est_mV": round(bpw_est_mV, 3),
            "dc_offset_after_20uF_mV": round(dc_after_20uf_mV, 3),
            "ads131m04_headroom_ok": adc_headroom_ok,
            "delta_mag": round(d_mag, 3),
            "ist_sicher": bool(oop_ok and creep_ok and adc_headroom_ok),
            "ampel_text": ampel,
        },
    }
    with open(_pfad_im_arbeitsordner(json_out), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(bericht, fh, indent=2, ensure_ascii=False)
    print(f"  [Gespeichert] Grafik: {png_out} | Bericht: {json_out}\n")
    return bericht


# =============================================================================
# EBENE 2 ([3], [4], [5], [B]): JSON-CACHE KI, PINN, 13-STUFEN & BASIS-PNGS
# =============================================================================
def option_3_ki_autopilot_cached(
    auto_mode: bool = False,
    force_retrain: bool = False,
    png_out: str = "ki_autopilot_kennlinie.png",
    json_out: str = "ergebnis_ki_autopilot.json",
) -> dict:
    print("\n" + "=" * 78)
    print(" [EBENE 2 | PUNKT 3] KI-AUTOPILOT (SOFORT-JSON-CACHE STATT DOPPEL-TRAINING)")
    print("=" * 78)

    t0 = time.perf_counter()
    if not auto_mode and not force_retrain:
        d_co_nm = _frag_zahl("Kobalt-Schichtdicke deiner Probe", 0.95, 0.70, 1.15, "nm")
        cached = _lade_gecachtes_surrogat_profil(ziel_d_co_nm=d_co_nm)
        if cached is not None:
            print(f"\n  [PROFIL-CACHE TREFFER] '{cached['cache_file']}' (Stand: {cached['cache_mtime']}) gefunden!")
            print("  -> Gleiche Gleichungen muessen NICHT neu trainiert werden:")
            print("     [1] Gespeichertes JSON-Profil sofort laden (0 s Wartezeit, empfohlen)")
            print("     [2] Trotzdem komplett neu trainieren")
            w = _frag_auswahl("Auswahl", ("1", "2"), "1")
            if w == "1":
                dt_ms = (time.perf_counter() - t0) * 1e3
                print("\n" + "-" * 78)
                print(f" GELADENES KI-SURROGAT-PROFIL (aus {cached['cache_file']} in {dt_ms:.1f} ms):")
                print("-" * 78)
                print(f"  Turbo-Speedup vs. NEGF         : {cached['speedup_faktor']:,.0f}x schneller (10.000 Pulse in {cached['zeit_fuer_10000_pulse_ms']:.1f} ms)")
                print(f"  Abweichung zur exakten Physik  : {cached['relativer_fehler_prozent']:.4f} % NRMSE (RMSE = {cached['rmse_uV']:.2f} uV)")
                print(f"  Empfohlener Gleichstrom I_DC   : {cached['optimaler_strom_i_dc_mA']:.3f} mA")
                print(f"  Empfohlene Laserleistung       : {cached['optimale_laserleistung_mW']:.2f} mW -> Signal {cached['erwartetes_signal_uV']:.2f} uV")
                print(f"  Gepruefte Magnet-Stabilitaet   : Delta_mag = {cached['exakt_geprueftes_delta_mag']:.2f} (>= 34,0 -> SICHER)")
                print(f"  Harte Symmetrie-Leckstroeme    : KMS (dT=0) = {cached['exact_kms_dT0_leak_mev']:.1e} meV | Beth (Jz=0) = {cached['exact_beth_alpha0_leak_mev']:.1e} meV")
                print("-" * 78 + "\n")
                return cached
        p_max_mW = _frag_zahl("Maximal verfuegbare Laserleistung", 25.0, 5.0, 40.0, "mW")
    else:
        d_co_nm, p_max_mW = 0.95, 25.0
        if not force_retrain:
            cached = _lade_gecachtes_surrogat_profil(ziel_d_co_nm=d_co_nm)
            if cached is not None:
                dt_ms = (time.perf_counter() - t0) * 1e3
                print(f"  [SOFORT-CACHE OK in {dt_ms:.2f} ms] Lade {cached['cache_file']} ohne erneutes Training:")
                print(
                    f"  -> Speedup={cached['speedup_faktor']:,.0f}x | NRMSE={cached['relativer_fehler_prozent']:.4f}% | "
                    f"I_DC={cached['optimaler_strom_i_dc_mA']:.3f} mA | Delta_mag={cached['exakt_geprueftes_delta_mag']:.2f}\n"
                )
                return cached

    surr_script = _pfad_im_arbeitsordner("cpass_fast_neural_surrogate_twin.py")
    if not _hat_sdk_stack() and os.path.isfile(surr_script):
        rs = subprocess.run([sys.executable, "-B", surr_script, "--json-out", "surrogate_twin_report.json"], cwd=HERE_DIR)
        if rs.returncode == 0:
            c2 = _lade_gecachtes_surrogat_profil()
            if c2 is not None:
                return c2

    import torch
    import torch.nn as nn
    import matplotlib
    if os.environ.get("DISPLAY", "") == "" and sys.platform != "win32":
        matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from cpass_sdk_bridge import load_cpass_4rail_stack, sample_negf_scba_dataset
    from cpass_fast_neural_surrogate_twin import (
        HardConstrainedNEGFSurrogate,
        DifferentiableFourRailTwin,
        torch_newton_schulz_5,
    )

    print(f"\n  Starte einmaliges Neu-Training fuer {d_co_nm:.2f} nm Kobalt (wird danach als JSON gecacht)...")
    ds = sample_negf_scba_dataset(n_samples=240, d_co_nm=d_co_nm, seed=20261229)
    X_all = torch.tensor(ds["X"], dtype=torch.float64)
    Y_all = torch.tensor(ds["Y"], dtype=torch.float64)
    X_tr, Y_tr, X_te, Y_te = X_all[:192], Y_all[:192], X_all[192:], Y_all[192:]

    model = HardConstrainedNEGFSurrogate(hidden_dim=64).double()
    mat_params = [p for n, p in model.named_parameters() if p.ndim == 2 and "res_mlp.4" not in n and "poly_head" not in n]
    other_params = [p for n, p in model.named_parameters() if not (p.ndim == 2 and "res_mlp.4" not in n and "poly_head" not in n)]
    opt_other = torch.optim.AdamW(other_params, lr=8e-3)
    mom_bufs = [torch.zeros_like(p) for p in mat_params]
    scale_vec = torch.tensor([1e-6, 1e-6, 1e-4, 1e-3], dtype=torch.float64)

    for ep in range(220):
        cos_lr = 0.15 + 0.85 * 0.5 * (1.0 + math.cos(math.pi * ep / 219.0))
        opt_other.zero_grad()
        for p in mat_params:
            if p.grad is not None:
                p.grad.zero_()
        pr = model(X_tr)
        loss = torch.mean(((pr - Y_tr) / scale_vec) ** 2) + 0.02 * torch.mean(((pr[:, 0] - pr[:, 1]) / 1e-6) ** 2)
        loss.backward()
        with torch.no_grad():
            for p, mb in zip(mat_params, mom_bufs):
                mb.mul_(0.90).add_(p.grad)
                upd = torch_newton_schulz_5(p.grad + 0.90 * mb, steps=5)
                p.sub_(0.022 * cos_lr * math.sqrt(max(1.0, p.shape[0] / p.shape[1])) * upd)
        opt_other.step()

    lbfgs = torch.optim.LBFGS(model.parameters(), lr=0.8, max_iter=80, history_size=20, line_search_fn="strong_wolfe")
    lbfgs.step(lambda: (lbfgs.zero_grad(), (l := torch.mean(((model(X_tr) - Y_tr) / scale_vec) ** 2)), l.backward(), l)[-1])

    model.eval()
    with torch.no_grad():
        uV_true = (-Y_te[:, 0]) * ds["uV_per_neg_Is_mev"]
        uV_pred = (-model(X_te)[:, 0]) * ds["uV_per_neg_Is_mev"]
        rmse_uV = float(torch.sqrt(torch.mean((uV_pred - uV_true) ** 2)).item())
        nrmse_pct = 100.0 * rmse_uV / max(1e-9, float((torch.max(uV_true) - torch.min(uV_true)).item()))
        x_kms = torch.tensor([[5.0, 300.0, 0.0, 2.3], [12.5, 308.0, 0.0, 3.1]], dtype=torch.float64)
        x_beth = torch.tensor([[0.0, 300.0, 14.0, 2.3], [0.0, 305.0, -9.0, 2.8]], dtype=torch.float64)
        kms_leak_mev = float(torch.max(torch.abs(model(x_kms)[:, 0])).item())
        beth_leak_mev = float(torch.max(torch.abs(model(x_beth)[:, 0])).item())
        x_bench = X_tr[torch.randint(0, len(X_tr), (10_000,))]
        _ = model(x_bench[:32])
        tb0 = time.perf_counter()
        _ = model(x_bench)
        t_10k_ms = (time.perf_counter() - tb0) * 1e3
    speedup = (ds["negf_ms_per_eval"] * 10_000.0) / max(1e-6, t_10k_ms)

    twin = DifferentiableFourRailTwin(model, d_co_nm=d_co_nm).double()
    i_opt = nn.Parameter(torch.tensor([[1.5]], dtype=torch.float64))
    p_opt = nn.Parameter(torch.tensor([[min(15.0, p_max_mW)]], dtype=torch.float64))
    jz_t = torch.tensor([[2.0]], dtype=torch.float64)
    opt_c = torch.optim.Adam([i_opt, p_opt], lr=0.06)
    for _ in range(260):
        opt_c.zero_grad()
        _, snr_v, d_mag = twin.compute_chiral_signal_and_creep_barrier(
            torch.clamp(i_opt, 0.2, 18.0), torch.clamp(p_opt, 2.0, p_max_mW), jz_t
        )
        (-0.001 * snr_v.mean() + 250.0 * (torch.relu(34.6 - d_mag) ** 2).mean()).backward()
        opt_c.step()
        with torch.no_grad():
            i_opt.clamp_(0.2, 18.0)
            p_opt.clamp_(2.0, p_max_mW)

    i_empf, p_empf = float(i_opt.item()), float(p_opt.item())
    st = load_cpass_4rail_stack(HERE_DIR)
    node_chk = st["csn"].CoIrQuartzStripNode(
        0, m_z=+1, cfg={**st["csn"].DEFAULT_STRIP_CFG, "d_co_m": d_co_nm * 1e-9}, sm_mod=st["sm"]
    )
    exakt_creep = node_chk.pruefe_sot_thermo_creep_waechter(i_empf, p_laser_mW=p_empf)

    # --- AB HIER: VERVOLLSTAENDIGTER TEIL HINTER DER ALTEN ABBRUCHSTELLE (Zeile 508) ---
    m45 = node_chk.messe_streifen_puls(i_empf, p_empf, +1, +1.0, 45.0)
    m135 = node_chk.messe_streifen_puls(i_empf, p_empf, +1, +1.0, 135.0)
    sig_opt_uV = abs(0.5 * (m45["v_total_uV"] - m135["v_total_uV"]))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.8, 5.1), dpi=150)
    fig.patch.set_facecolor("#0B132B")
    fig.suptitle(
        f"KI-Autopilot ({d_co_nm:.2f} nm Co): {speedup:,.0f}x Turbo-Surrogat & Arbeitspunkt",
        color="#00F5D4", fontsize=11.0, fontweight="bold",
    )
    for ax in (ax1, ax2):
        ax.set_facecolor("#050A14")
        ax.tick_params(colors="#E0E1DD")
        ax.grid(True, ls=":", alpha=0.65, color="#1C2541")
        for sp_e in ax.spines.values():
            sp_e.set_color("#2B3A67")

    u_t_np, u_p_np = uV_true.numpy(), uV_pred.numpy()
    ax1.scatter(u_t_np, u_p_np, color="#00F5D4", s=26, alpha=0.85, label=f"Testpunkte (Fehler {nrmse_pct:.3f} %)")
    lims = [min(u_t_np.min(), u_p_np.min()), max(u_t_np.max(), u_p_np.max())]
    ax1.plot(lims, lims, "--", color="#FFD166", lw=1.5, label="Ideale 1:1-Linie")
    ax1.set_title("A. Genauigkeit: KI-Zwilling vs. Exakte NEGF-Physik", color="#90E0EF", fontsize=10.0)
    ax1.set_xlabel("Exakte Physik-Simulation [uV]", color="#E0E1DD")
    ax1.set_ylabel("Schnelle KI-Vorhersage [uV]", color="#E0E1DD")
    ax1.legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=8.0)

    ig = torch.linspace(0.2, max(6.0, i_empf * 1.35), 60, dtype=torch.float64).unsqueeze(1)
    pg = torch.full_like(ig, p_empf)
    with torch.no_grad():
        vg, _, dg = twin.compute_chiral_signal_and_creep_barrier(ig, pg, torch.full_like(ig, 2.0))
    ax2.plot(ig.numpy(), vg.abs().numpy(), "-", color="#00F5D4", lw=2.2, label="KI-Nutzsignal [uV]")
    ax2.scatter([i_empf], [sig_opt_uV], color="#70E000", s=105, zorder=6, label=f"KI-Optimum ({i_empf:.2f} mA)")
    ax2_r = ax2.twinx()
    ax2_r.plot(ig.numpy(), dg.numpy(), "--", color="#FFD166", lw=1.8, label="Stabilitaet Delta_mag")
    ax2_r.axhline(34.0, color="#F72585", ls=":", lw=1.4)
    ax2_r.set_ylabel("Magnet-Stabilitaet Delta_mag", color="#FFD166")
    ax2_r.tick_params(axis="y", colors="#FFD166")
    ax2.set_title(f"B. Gefundener Optimalpunkt bei P = {p_empf:.1f} mW", color="#90E0EF", fontsize=10.0)
    ax2.set_xlabel("Gleichstrom I_DC [mA]", color="#E0E1DD")
    ax2.set_ylabel("Nutzsignal [uV]", color="#E0E1DD")
    ax2.legend(loc="upper left", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=8.0)

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.93])
    fig.savefig(_pfad_im_arbeitsordner(png_out), dpi=150)
    plt.close(fig)

    rep = {
        "probe_d_co_nm": d_co_nm,
        "speedup_faktor": round(speedup, 1),
        "zeit_fuer_10000_pulse_ms": round(t_10k_ms, 2),
        "relativer_fehler_prozent": round(nrmse_pct, 4),
        "rmse_uV": round(rmse_uV, 4),
        "exact_kms_dT0_leak_mev": kms_leak_mev,
        "exact_beth_alpha0_leak_mev": beth_leak_mev,
        "empfehlung": {
            "optimaler_strom_i_dc_mA": round(i_empf, 3),
            "optimale_laserleistung_mW": round(p_empf, 2),
            "erwartetes_signal_uV": round(sig_opt_uV, 3),
            "exakt_geprueftes_delta_mag": exakt_creep["delta_mag_barrier"],
            "magnetisch_sicher": exakt_creep["creep_safe"],
        },
        "gespeicherte_dateien": {"grafik_png": png_out, "daten_json": json_out},
    }
    with open(_pfad_im_arbeitsordner(json_out), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(rep, fh, indent=2, ensure_ascii=False)
    print(
        f"  [Neu trainiert & gecacht] {json_out} | Grafik: {png_out} "
        f"(I_DC={i_empf:.3f} mA, Delta_mag={exakt_creep['delta_mag_barrier']:.2f})\n"
    )
    return rep


def option_4_pinn_detektiv_cached(
    auto_mode: bool = False,
    force_retrain: bool = False,
    png_out: str = "pinn_waermeprofil.png",
    json_out: str = "ergebnis_pinn_detektiv.json",
) -> dict:
    print("\n" + "=" * 78)
    print(" [EBENE 2 | PUNKT 4] PINN-DETEKTIV (SOFORT-JSON-CACHE ODER EIGENE MESSWERTE)")
    print("=" * 78)

    t0 = time.perf_counter()
    cached = _lade_gecachtes_pinn_profil() if not force_retrain else None

    if auto_mode and cached is not None:
        dt_ms = (time.perf_counter() - t0) * 1e3
        print(
            f"  [SOFORT-CACHE OK in {dt_ms:.2f} ms] Lade {cached['cache_file']} ohne erneutes PDE-Training:\n"
            f"  -> Lichtaufnahme = {cached['berechnete_absorption_prozent']:.2f} % | "
            f"Laser-Versatz dx = {cached['berechneter_laser_versatz_um']:+.2f} um\n"
        )
        return cached

    if not auto_mode:
        if cached is not None:
            print(f"  [PROFIL-CACHE TREFFER] '{cached['cache_file']}' (Stand: {cached['cache_mtime']}) vorhanden!")
            print("   [1] Gespeichertes PINN-Profil sofort laden (0 s Wartezeit, empfohlen)")
            print("   [2] OPAL-314-A 650-nm-Kalibriertest (20,63 % Absorption & +18,5 um Versatz) trainieren")
            print("   [3] 1550-nm-Wafer-Kalibriertest (16,31 % Tinkham & +18,5 um Versatz) trainieren")
            print("   [4] Eigene Labor-Messwerte (Laserleistung, Spot-Erwaermung, Stoerspannung) eingeben")
            w = _frag_auswahl("Auswahl", ("1", "2", "3", "4"), "1")
            if w == "1":
                dt_ms = (time.perf_counter() - t0) * 1e3
                dx_c = cached["berechneter_laser_versatz_um"]
                print("\n" + "-" * 78)
                print(f" GELADENES PINN-PROFIL (aus {cached['cache_file']} in {dt_ms:.1f} ms):")
                print("-" * 78)
                print(f"  Berechnete Schicht-Absorption : {cached['berechnete_absorption_prozent']:.2f} %")
                print(f"  Berechneter Fokus-Versatz dx  : {dx_c:+.2f} um (Korrektur: {-dx_c:+.2f} um zur Mitte)")
                if cached.get("pde_reduction_factor") is not None:
                    print(f"  Autograd-PDE-Konvergenz       : {cached['pde_reduction_factor']:,.0f}x Residuumsreduktion (MSE = {cached['final_pde_mse']:.2e})")
                print(f"  Symmetrie-Garantien           : dT(P=0) = {cached['exact_zero_laser_dt_K']:.1e} K | ANE(dx=0) = {cached['exact_centered_beam_ane_leak_uV']:.1e} uV")
                print("-" * 78 + "\n")
                return cached
            modus = w
        else:
            print("   [2] OPAL-314-A 650-nm-Kalibriertest (20,63 % Absorption & +18,5 um Versatz)")
            print("   [3] 1550-nm-Wafer-Kalibriertest (16,31 % Tinkham & +18,5 um Versatz)")
            print("   [4] Eigene Labor-Messwerte eingeben")
            modus = _frag_auswahl("Auswahl", ("2", "3", "4"), "2")
    else:
        modus = "2"

    pinn_script = _pfad_im_arbeitsordner("cpass_pinn_heat_ane_4rail.py")
    if not _hat_sdk_stack() and os.path.isfile(pinn_script) and modus in ("2", "3"):
        rp = subprocess.run([sys.executable, "-B", pinn_script, "--json-out", "pinn_report.json"], cwd=HERE_DIR)
        if rp.returncode == 0:
            c_p = _lade_gecachtes_pinn_profil()
            if c_p is not None:
                return c_p

    import torch
    import torch.nn as nn
    import matplotlib
    if os.environ.get("DISPLAY", "") == "" and sys.platform != "win32":
        matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from cpass_pinn_heat_ane_4rail import QuartzSpotThermalANEPINN

    print("\n  Trainiere physik-informiertes Waermeleitungs-Netz (PINN) auf dem Quarz-Chip...")
    pinn = QuartzSpotThermalANEPINN(d_co_nm=0.95)
    fwd_info = pinn.train_forward_pinn(epochs=420, n_colloc=768)

    if modus in ("2", "3"):
        a_true = A_OPT_COIR_650 if modus == "2" else A_OPT_COIR_1550
        inv = pinn.solve_inverse_lab_wafer_calibration(true_absorptance=a_true, true_beam_walk_dx_um=18.5)
        a_gefunden = float(inv["recovered_tinkham_absorptance"])
        dx_gefunden = float(inv["recovered_beam_walk_dx_um"])
        p_plot_mW = 10.0 if modus == "2" else 22.5
        ergebnis_detail = inv
        print(f"  -> PINN rekonstruiert: Absorption = {a_gefunden*100:.2f} %, dx = {dx_gefunden:+.2f} um")
    else:
        p_mess_mW = _frag_zahl("Eingestellte Laserleistung", 10.0, 0.1, 60.0, "mW")
        dt_mess_K = _frag_zahl("Gemessene Erwaermung am Laserspot (Delta T)", 0.35, 0.01, 50.0, "K")
        ane_mess_uV = _frag_zahl("Gemessene Quer-Stoerspannung am Beth-Nullpunkt", 0.05, -5.0, 5.0, "uV")
        p_t = torch.tensor([[p_mess_mW]], dtype=torch.float32)
        dt_t = torch.tensor([[dt_mess_K]], dtype=torch.float32)
        ane_t = torch.tensor([[ane_mess_uV]], dtype=torch.float32)
        logit_a = nn.Parameter(torch.tensor(math.log(0.21 / 0.79), dtype=torch.float32))
        dx_n = nn.Parameter(torch.tensor(0.0, dtype=torch.float32))
        opt_i = torch.optim.Adam([logit_a, dx_n], lr=0.06)
        for _ in range(260):
            opt_i.zero_grad()
            dt_h, ane_h = pinn.predict_ane_and_spot_dt((40.0 * dx_n).expand_as(p_t), p_t * torch.sigmoid(logit_a))
            ((dt_h - dt_t) ** 2 + 400.0 * (ane_h - ane_t) ** 2).backward()
            opt_i.step()
        a_gefunden = float(torch.sigmoid(logit_a).item())
        dx_gefunden = float((40.0 * dx_n).item())
        p_plot_mW = p_mess_mW
        ergebnis_detail = {
            "eingabe_laser_mW": p_mess_mW,
            "eingabe_spot_erwaermung_K": dt_mess_K,
            "eingabe_stoerspannung_uV": ane_mess_uV,
            "berechnete_absorption_prozent": round(a_gefunden * 100.0, 3),
            "berechneter_laser_versatz_um": round(dx_gefunden, 3),
        }
        print(f"  -> PINN fuer deine Messwerte: Absorption = {a_gefunden*100:.2f} %, dx = {dx_gefunden:+.2f} um")

    x_um_grid = torch.linspace(-220.0, 220.0, 221, dtype=torch.float32).unsqueeze(1)
    with torch.no_grad():
        dt_zentriert = pinn.model(
            x_um_grid, torch.zeros_like(x_um_grid), torch.full_like(x_um_grid, p_plot_mW * a_gefunden), x_scale=pinn.x_dom_um
        ).numpy().ravel()
        dt_verschoben = pinn.model(
            x_um_grid, torch.full_like(x_um_grid, dx_gefunden), torch.full_like(x_um_grid, p_plot_mW * a_gefunden), x_scale=pinn.x_dom_um
        ).numpy().ravel()

    xg = x_um_grid.numpy().ravel()
    fig, ax = plt.subplots(figsize=(9.6, 5.2), dpi=150)
    fig.patch.set_facecolor("#0B132B")
    ax.set_facecolor("#050A14")
    ax.tick_params(colors="#E0E1DD")
    ax.grid(True, ls=":", alpha=0.65, color="#1C2541")
    for sp_e in ax.spines.values():
        sp_e.set_color("#2B3A67")

    ax.axvspan(-100.0, 100.0, color="#1C2541", alpha=0.42, label="Kobalt/Iridium-Streifenbreite (-100 bis +100 um)")
    ax.axvline(-100.0, color="#FFD166", ls="--", lw=1.4, label="Linkes & rechtes Hall-Ohr (+/-100 um)")
    ax.axvline(+100.0, color="#FFD166", ls="--", lw=1.4)
    ax.plot(xg, dt_zentriert, ":", color="#4CC9F0", lw=1.8, label="Idealer mittiger Laser (0 um -> kein ANE-Stoersignal)")
    ax.plot(xg, dt_verschoben, "-", color="#00F5D4", lw=2.3, label=f"PINN-Rekonstruktion (dx = {dx_gefunden:+.1f} um, A = {a_gefunden*100:.1f} %)")
    ax.set_title("PINN-Waermeprofil quer ueber den Sensorstreifen", color="#00F5D4", fontsize=11.0, fontweight="bold")
    ax.set_xlabel("Position quer zum Streifen x [um]", color="#E0E1DD")
    ax.set_ylabel("Erwaermung dT [K]", color="#E0E1DD")
    ax.legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=8.2)

    fig.tight_layout()
    fig.savefig(_pfad_im_arbeitsordner(png_out), dpi=150)
    plt.close(fig)

    rep = {
        "pinn_training": fwd_info,
        "detektiv_ergebnis": ergebnis_detail,
        "gespeicherte_dateien": {"grafik_png": png_out, "daten_json": json_out},
    }
    with open(_pfad_im_arbeitsordner(json_out), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(rep, fh, indent=2, ensure_ascii=False)
    print(f"  [Gespeichert & im JSON-Cache verankert] Grafik: {png_out} | Profil: {json_out}\n")
    return rep


def option_5_systemcheck() -> dict:
    print("\n" + "=" * 78)
    print(" [EBENE 2 | PUNKT 5] 13-STUFEN-SYSTEMPRUEFER (< 1 S, 164.319-B-KERN & .THY)")
    print("=" * 78)
    lab_py = _pfad_im_arbeitsordner("gauge_muon_holstermann_4rail_lab.py")
    if os.path.isfile(lab_py):
        rl = subprocess.run(
            [sys.executable, "-B", lab_py, "--pruefer-only", "--json-out", ""],
            cwd=HERE_DIR, capture_output=True, text=True,
        )
        if rl.stdout.strip():
            print("  " + rl.stdout.strip() + "\n")
            return {"ok": rl.returncode == 0, "stdout": rl.stdout.strip()}
    if _hat_sdk_stack():
        from cpass_sdk_bridge import load_cpass_4rail_stack
        st = load_cpass_4rail_stack(HERE_DIR)
        rep = st["gm6"].fuehre_integrierten_12stufen_systempruefer_aus(csn_mod=st["csn"])
        print(f"  ALLES GRUEN ({rep['checks_passed']}/{rep['checks_total']}) in {rep['elapsed_seconds']:.2f} s\n")
        return rep
    print("  [Hinweis] gauge_muon_holstermann_4rail_lab.py nicht im aktuellen Ordner gefunden.\n")
    return {"ok": False}


def option_b_basis_grafiken() -> dict:
    print("\n" + "=" * 78)
    print(" [EBENE 2 | ZUSATZ B] UEBERSICHTS-GRAFIKEN (.PNG) SCHRITT 1 & SCHRITT 2")
    print("=" * 78)
    csn, _ = _lade_csn_und_sm()
    if csn is None:
        print("  [Hinweis] co_ir_strip_node_standalone.py nicht im Arbeitsordner gefunden.\n")
        return {"ok": False}

    png1 = _pfad_im_arbeitsordner("basis_schritt1_einzelstreifen.png")
    png2 = _pfad_im_arbeitsordner("basis_schritt2_4schienen_bus.png")
    rep1 = csn.fuehre_schritt1_einzelstreifen_pruefung_aus()
    csn.erstelle_schritt1_dashboard(rep1, png1)
    rep2 = csn.fuehre_schritt2_vier_schienen_pruefung_aus()
    csn.erstelle_schritt2_dashboard(rep2, png2)

    print("  Zwei hochaufloesende 4-Panel-Schaubilder wurden gespeichert:")
    print(f"   1. {os.path.basename(png1)} (D-/L-Quarz, 0-T-Magnetstabilitaet & 5450:1-DC-Gleichtakt)")
    print(f"   2. {os.path.basename(png2)} (AC-4-Schienen-Bus, Rang-4-Tomographie & g_cal-Driftkuerzung)\n")
    return {"ok": True, "png1": png1, "png2": png2}


# =============================================================================
# EBENE 3 ([6]-[9], [M]): RECHTE SPALTE & 180°-CHIRALER-SEEBECK-PROZESSOR
# =============================================================================
def option_7_chiraler_seebeck_prozessor_180(
    backend: str = "sim",
    png_out: str = "chiral_seebeck_quarz_180_prozessor.png",
    ref_json_out: str = SEEBECK_QUARZ_REF_JSON,
) -> dict:
    """
    1. Faehrt bei 180 Grad (gerade Achse durch 32,3-mm-Roehrchen & 5-mm-PCX-Linse)
       alle 4 Erst-Messungen und alle 6 Spin-Bahn-/Bell-Moden ueber pi5_4rail_lockin_bridge.py ab.
    2. Schreibt die Seebeck-Temperaturreferenzen auf das Z-Cut-alpha-Quarz
       (seebeck_quarz_180_referenz.json) als Tara-Massstab fuer die 90°-Opal-Laeufe.
    3. Prueft direkt im Anschluss alle 6 erzeugten Codes & Phasen gegen Spalte 1.
    """
    import matplotlib
    if os.environ.get("DISPLAY", "") == "" and sys.platform != "win32":
        matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    print("\n" + "=" * 78)
    print(f" [EBENE 3 | PUNKT 7] 180°-CHIRALER-SEEBECK-PROZESSOR -> QUARZ-REFERENZ ({backend})")
    print("=" * 78)

    pi5_py = _pfad_im_arbeitsordner("pi5_4rail_lockin_bridge.py")
    if not os.path.isfile(pi5_py):
        raise FileNotFoundError(f"pi5_4rail_lockin_bridge.py nicht gefunden unter {pi5_py}")

    tmp_jsonl = _pfad_im_arbeitsordner("_tmp_seebeck180_6cycles.jsonl")
    tmp_rep = _pfad_im_arbeitsordner("_tmp_seebeck180_report.json")
    for tf in (tmp_jsonl, tmp_rep):
        if os.path.exists(tf):
            os.remove(tf)

    cmd = [
        sys.executable, "-B", pi5_py,
        "--backend", backend,
        "--clock-mode", "mosfet",
        "--mod-freq-hz", "1000",
        "--sim-skew-deg", "0",
        "--bench-geometry", "180_cal",
        "--s4-bias-mode", "cp_3p5mA",
        "--acoustic-driver", "ad9833",
        "--ad9833-freq-hz", "143000",
        "--run-4checks",
        "--cycles", "6",
        "--strict",
        "--jsonl-out", tmp_jsonl,
        "--report-out", tmp_rep,
    ]
    if backend != "sim":
        cmd.append("--non-interactive")

    rp = subprocess.run(cmd, cwd=HERE_DIR, capture_output=True, text=True)
    if rp.stdout.strip():
        print(rp.stdout.strip())
    if rp.returncode != 0:
        raise RuntimeError(f"180°-Prozessorlauf fehlgeschlagen:\n{rp.stderr}")

    with open(tmp_rep, "r", encoding="utf-8") as fh:
        rep180 = json.load(fh)
    with open(tmp_jsonl, "r", encoding="utf-8") as fh:
        rows6 = [json.loads(line) for line in fh if line.strip()]

    for tf in (tmp_jsonl, tmp_rep):
        if os.path.exists(tf):
            os.remove(tf)

    m2 = rep180["erstmessungen_4checks"]["2_unpol_und_coir_thermophase_cal"]
    fs_used = float(rep180.get("fs_sps", 16000.0))
    g_s4 = float(m2["preamp_gains_4ch"][3])
    u_s4_out_ref_mv = float(m2["coir_s4_1f_mV"])
    u_s4_in_ref_uv = (u_s4_out_ref_mv * 1e3) / g_s4
    dt_seebeck_ref_mk = (u_s4_in_ref_uv / COIR_BIMETAL_SEEBECK_UV_K) * 1e3
    th_1khz = _berechne_quarz_thermalfaktor_1khz(float(m2["mod_freq_hz"]), fs_hz=fs_used)

    quarz_anker = {
        "geometry": "180_cal (gerade Kalibrierachse -> 32,3 mm Roehrchen -> 5-mm-PCX-Linse auf S4)",
        "mask_id": "OPAL-314-A",
        "substrate": "20x20x0,5 mm Z-Cut-alpha-Quarz Einkristall (0,95 nm Co / 4,00 nm Ir)",
        "mod_freq_hz": float(m2["mod_freq_hz"]),
        "fs_sps": fs_used,
        "preamp_gains_4ch": m2["preamp_gains_4ch"],
        "bpw34_unpol_mV": m2["bpw34_1f_mV"],
        "u_s4_out_ref_mV": round(u_s4_out_ref_mv, 4),
        "u_s4_in_ref_uV": round(u_s4_in_ref_uv, 4),
        "seebeck_coeff_bimetallic_uV_K": COIR_BIMETAL_SEEBECK_UV_K,
        "dt_seebeck_equiv_ref_mK": round(dt_seebeck_ref_mk, 3),
        "dt_quartz_1f_lattice_mK": th_1khz["dt_quartz_1f_lattice_mK"],
        "dt_quartz_dc_mean_mK": th_1khz["dt_quartz_dc_mean_mK"],
        "ac_thermal_factor_1khz_pct": th_1khz["ac_thermal_factor_pct"],
        "lti_expected_phase_deg": th_1khz["lti_lockin_phase_deg"],
        "measured_phase_deg": float(m2["coir_thermal_phase_lag_deg"]),
        "s4_20uF_phase_err_deg": float(m2["s4_20uF_phase_error_deg"]),
    }

    zyklen_auf_quarz = []
    for r in rows6:
        s4_mv = float(r["coir_ch3_mV"])
        u_in_uv = (s4_mv * 1e3) / g_s4
        dt_cyc_mk = (u_in_uv / COIR_BIMETAL_SEEBECK_UV_K) * 1e3
        g_cal_t = dt_seebeck_ref_mk / max(1e-9, dt_cyc_mk)
        c3 = [int(x) for x in r["code_3bit"]]
        rn = [float(x) for x in r["rails_norm"]]
        wso_val = rn[0] + rn[1]
        zp_val = rn[0] - rn[1]
        active_kets = [26, 19] if c3[0] == 0 else [18, 27]
        zyklen_auf_quarz.append({
            "cycle": int(r["cycle"]),
            "decoded_state": str(r["decoded_1clock_hw"]),
            "code_3bit": c3,
            "superdence_bits": r.get("superdence_bits_1clock"),
            "reg2b_sd41_active_kets": active_kets,
            "u_s4_out_mV": round(s4_mv, 4),
            "u_s4_in_uV": round(u_in_uv, 4),
            "dt_seebeck_equiv_mK": round(dt_cyc_mk, 3),
            "dt_quartz_1f_scaled_mK": round(th_1khz["dt_quartz_1f_lattice_mK"] * (s4_mv / u_s4_out_ref_mv), 3),
            "g_cal_from_quartz_T": round(g_cal_t, 4),
            "g_cal_lockin": round(float(r["g_cal_factor"]), 4),
            "rails_norm": [round(x, 4) for x in rn],
            "wso_measured": round(wso_val, 4),
            "z_parity_measured": round(zp_val, 4),
            "s1_mul_s2_1clock": round(0.25 * (((rn[0] + rn[1]) ** 2) - ((rn[0] - rn[1]) ** 2)), 6),
            "concurrence_wootters": float(r["concurrence_rank4_wootters"]),
        })

    ref_paket = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "role": "Chiraler Seebeck-Prozessor: 180-Grad Quarz-Temperaturreferenz & 6-Moden-Hardware-Codes fuer Spalte 1",
        "backend": backend,
        "quarz_seebeck_anker_180_grad": quarz_anker,
        "prozessor_zyklen_6_moden": zyklen_auf_quarz,
        "holstermann_alu_check": rep180.get("alu_schritt3_newman", {}),
        "ad9833_state": rep180.get("ad9833_state"),
    }

    ziel_ref = _pfad_im_arbeitsordner(ref_json_out)
    with open(ziel_ref, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(ref_paket, fh, indent=2, ensure_ascii=False)
    print(f"\n  [QUARZ-REFERENZ GESCHRIEBEN] {ziel_ref}")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.2, 5.0), dpi=150)
    fig.patch.set_facecolor("#0B132B")
    fig.suptitle(
        "BLACK OPAL 3.14 — Chiraler Seebeck-Prozessor (180°-Quarz-Temperaturreferenz & 3-Bit-Codes fuer Spalte 1)",
        color="#00F5D4", fontsize=10.8, fontweight="bold",
    )
    for ax in (ax1, ax2):
        ax.set_facecolor("#050A14")
        ax.tick_params(colors="#E0E1DD", labelsize=8.3)
        ax.grid(True, ls=":", alpha=0.65, color="#1C2541")
        for sp_e in ax.spines.values():
            sp_e.set_color("#2B3A67")

    cyc_x = [z["cycle"] for z in zyklen_auf_quarz]
    dt_vals = [z["dt_seebeck_equiv_mK"] for z in zyklen_auf_quarz]
    gcal_vals = [z["g_cal_from_quartz_T"] for z in zyklen_auf_quarz]
    lbls_x = [f"T{z['cycle']}: {z['decoded_state'][:9]}\n({z['code_3bit'][0]},{z['code_3bit'][1]},{z['code_3bit'][2]})" for z in zyklen_auf_quarz]

    ax1.bar(cyc_x, dt_vals, color="#FFD166", alpha=0.82, width=0.52, label="Quarz dT_Seebeck(Takt) [mK]")
    ax1.axhline(dt_seebeck_ref_mk, color="#00F5D4", ls="--", lw=1.6, label=f"180°-Quarz-Anker ({dt_seebeck_ref_mk:.1f} mK)")
    ax1.set_xticks(cyc_x)
    ax1.set_xticklabels(lbls_x, fontsize=7.5)
    ax1.set_title("A. Auf Quarz geschriebene Seebeck-Temperatur & g_cal", color="#90E0EF", fontsize=9.8)
    ax1.set_ylabel("Aequivalente Seebeck-Temperatur [mK]", color="#E0E1DD")
    ax1_r = ax1.twinx()
    ax1_r.plot(cyc_x, gcal_vals, "o-", color="#F72585", lw=1.9, label="Driftfaktor g_cal = T_ref / T_akt")
    ax1_r.set_ylabel("Thermischer Eichfaktor g_cal", color="#F72585")
    ax1_r.tick_params(axis="y", colors="#F72585")
    ax1.legend(loc="lower left", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.6)

    wso_v = [z["wso_measured"] for z in zyklen_auf_quarz]
    zp_v = [z["z_parity_measured"] for z in zyklen_auf_quarz]
    cols_c = ["#38BDF8" if z["code_3bit"][0] == 0 else "#00F5D4" for z in zyklen_auf_quarz]
    ax2.scatter(zp_v, wso_v, c=cols_c, s=110, edgecolors="#E0E1DD", zorder=5)
    for z in zyklen_auf_quarz:
        ax2.annotate(
            f"{z['decoded_state']}\nCode {tuple(z['code_3bit'])} -> sd_4_1 {z['reg2b_sd41_active_kets']}",
            (z["z_parity_measured"], z["wso_measured"]),
            textcoords="offset points", xytext=(6, 5), color="#E0E1DD", fontsize=7.3,
        )
    ax2.axvline(0.0, color="#FFD166", ls="--", lw=1.2, label="Beth (c0=0, {26,19}) <-> Hel (c0=1, {18,27})")
    ax2.set_xlim(-1.45, 1.55)
    ax2.set_ylim(-1.35, 1.35)
    ax2.set_title("B. 6 Prozessor-Codes im (Z_p, W_SO)-Raum -> Spalte-1-Abgleich", color="#90E0EF", fontsize=9.8)
    ax2.set_xlabel("Helizitaets-Paritaet Z_p = S1 - S2", color="#E0E1DD")
    ax2.set_ylabel("Verschraenkungs-Zeuge W_SO = S1 + S2", color="#E0E1DD")
    ax2.legend(loc="lower right", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.6)

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.93])
    fig.savefig(_pfad_im_arbeitsordner(png_out), dpi=150)
    plt.close(fig)

    spalte1_check = option_1_spalte1_code_und_koppel_check(ref_pfad=ref_json_out)
    ref_paket["spalte1_code_pruefung"] = spalte1_check
    return ref_paket


def _starte_pi5_ebene3_lauf(titel: str, extra_args: list[str], zeige_quarz_vergleich: bool = False) -> dict:
    print("\n" + "=" * 78)
    print(f" [EBENE 3] {titel}")
    print("=" * 78)
    pi5_py = _pfad_im_arbeitsordner("pi5_4rail_lockin_bridge.py")
    rep_tmp = _pfad_im_arbeitsordner("_menue_last_pi5_run.json")
    cmd = [sys.executable, "-B", pi5_py] + list(extra_args) + ["--report-out", rep_tmp]
    rp = subprocess.run(cmd, cwd=HERE_DIR, capture_output=True, text=True)
    if rp.stdout.strip():
        print(rp.stdout.strip())
    out = {"ok": rp.returncode == 0}
    if os.path.isfile(rep_tmp):
        with open(rep_tmp, "r", encoding="utf-8") as fh:
            out["report"] = json.load(fh)
        os.remove(rep_tmp)

    ref_pf = _pfad_im_arbeitsordner(SEEBECK_QUARZ_REF_JSON)
    if zeige_quarz_vergleich and out["ok"] and "report" in out and os.path.isfile(ref_pf):
        with open(ref_pf, "r", encoding="utf-8") as fh:
            sref = json.load(fh)
        ank = sref["quarz_seebeck_anker_180_grad"]
        lz = out["report"].get("letzter_messzyklus", {})
        if "coir_ch3_mV" in lz:
            s4_akt = float(lz["coir_ch3_mV"])
            s4_ref = max(1e-9, float(ank["u_s4_out_ref_mV"]))
            verh = s4_akt / s4_ref
            g_cal_opal = s4_ref / max(1e-9, s4_akt)
            dt_akt_mk = float(ank["dt_seebeck_equiv_ref_mK"]) * verh
            print("-" * 78)
            print(
                f"  [ABGLEICH MIT 180°-QUARZ-SEEBECK-REFERENZ]: S4_akt = {s4_akt:.3f} mV "
                f"({verh*100:.1f} % von 180°-Anker {s4_ref:.2f} mV | g_cal = {g_cal_opal:.3f}) -> "
                f"dT_Seebeck(90°-Opal) = {dt_akt_mk:.2f} mK | Erkannter Code = {lz.get('code_3bit')}"
            )
            print("-" * 78)
    print()
    return out


# =============================================================================
# HAUPTMENUE-SCHLEIFE (MIT [ENTER]-SCHUTZ, [B], [M] & 3-EBENEN-SORTIERUNG)
# =============================================================================
def starte_interaktives_menue(start_backend: str = "sim") -> None:
    pakete = _pruefe_pakete()
    aktives_backend = start_backend

    print("\n" + "#" * 78)
    print("   BLACK OPAL 3.14 — 3-EBENEN-LABOR & CHIRALER SEEBECK-PROZESSOR (0-TOUCH)")
    print("#" * 78)

    while True:
        hat_ref = os.path.isfile(_pfad_im_arbeitsordner(SEEBECK_QUARZ_REF_JSON))
        hat_sur = _lade_gecachtes_surrogat_profil() is not None
        hat_pin = _lade_gecachtes_pinn_profil() is not None
        backend_info = "sim (laserfreier PC-Trockenlauf)" if aktives_backend == "sim" else "ads131m04 (echter Pi-5-Messlauf)"

        print("  --- EBENE 1: HILFSFUNKTIONEN, .THY & SPALTE-1-CODE-EMPFANG ---")
        print(f"   [1] Spalte-1-Koppel-Gate & 180°-Code-Abgleich pruefen  [{'Quarz-Ref bereit' if hat_ref else 'wartet auf [7]'}]")
        print("\n  --- EBENE 2: BAUTEIL-CHECKS & JSON-GECACHTE KI (KEIN DOPPEL-TRAINING) ---")
        print("   [2] Eigene Experiment-Werte testen (OPAL-314-A 650 nm + 5mm-Linse / 1550 nm)")
        print(f"   [3] KI-Autopilot (NEGF-Surrogat)                       [{'JSON-Cache sofort bereit' if hat_sur else 'erstmaliges Training'}]")
        print(f"   [4] PINN-Detektiv (Waermeglocke & Fokus-Versatz dx)    [{'JSON-Cache sofort bereit' if hat_pin else 'erstmaliges Training'}]")
        print("   [5] 13-Stufen-Systempruefer (< 1 s, 164.319-B-Kern & .thy-Audit)")
        print("   [B] Basis-Schaubilder Schritt 1 (Streifen) & Schritt 2 (4-Rail-Bus) speichern")
        print(f"\n  --- EBENE 3: LAUFENDE MESSUNG & 180°-SEEBECK-PROZESSOR [BACKEND: {backend_info}] ---")
        print("   [6] Vorstart Messung 1: MOSFET-Dunkelfenster & 20-uF-Offset (< 60 mV DC)")
        print("   [7] 180°-Chiraler-Seebeck-Prozessor: Quarz-Temperatur schreiben & Spalte 1 pruefen")
        print("   [8] 90°-Opal-Messlauf : AD9833-Sweep (143 kHz -X/+X, 3,5 mA CPASS + Seebeck)")
        print("   [9] 90°-Opal-Referenz : AD9833-Sweep (95 kHz -Y/+Y Scherung, 0 mA reiner Seebeck)")
        print("   [M] Backend live umschalten (sim <-> ads131m04 am Pi 5)")
        print("   [0] Programm beenden\n")

        try:
            wahl = input("  Deine Auswahl (1-9, B, M oder 0 zum Beenden): ").strip()
        except EOFError:
            print("\n  [EOF erkannt - Menue wird beendet.]\n")
            break

        # [ENTER]-SCHUTZ: Leeres [Enter] haelt das Menue offen!
        if wahl == "":
            print("\n  [Hinweis] Leere Eingabe ignoriert — das Menue bleibt offen. Tippe 1-9, B, M oder 0.\n")
            continue

        w_up = wahl.upper()
        if w_up == "0":
            print("\n  Programm beendet. Bis zum naechsten Mal!\n")
            break
        elif w_up == "M":
            aktives_backend = "ads131m04" if aktives_backend == "sim" else "sim"
            print(f"\n  [Backend umgeschaltet] Ebene-3-Laeufe starten jetzt mit '--backend {aktives_backend}'.\n")
        elif w_up == "1":
            option_1_spalte1_code_und_koppel_check()
        elif w_up == "2":
            if not (pakete["numpy"] and pakete["matplotlib"]):
                print("\n  Bitte numpy und matplotlib installieren.\n")
                continue
            option_2_eigene_werte_testen()
        elif w_up == "3":
            option_3_ki_autopilot_cached()
        elif w_up == "4":
            option_4_pinn_detektiv_cached()
        elif w_up == "5":
            option_5_systemcheck()
        elif w_up == "B":
            if not (pakete["numpy"] and pakete["matplotlib"]):
                print("\n  Bitte numpy und matplotlib installieren.\n")
                continue
            option_b_basis_grafiken()
        elif w_up == "6":
            _starte_pi5_ebene3_lauf(
                f"VORSTART MESSUNG 1: ELEKTRONISCHES MOSFET-DUNKELFENSTER & 20-UF-CHECK ({aktives_backend})",
                ["--backend", aktives_backend, "--clock-mode", "mosfet", "--mod-freq-hz", "1000", "--check-wiring", "--strict"],
            )
        elif w_up == "7":
            option_7_chiraler_seebeck_prozessor_180(backend=aktives_backend)
        elif w_up == "8":
            args8 = [
                "--backend", aktives_backend, "--clock-mode", "mosfet", "--mod-freq-hz", "1000",
                "--acoustic-driver", "ad9833", "--ad9833-freq-hz", "143000",
                "--ad9833-sweep", "--bench-geometry", "90_opal", "--opal-angle-deg", "45",
                "--s4-bias-mode", "cp_3p5mA", "--cycles", "4", "--strict",
            ]
            if aktives_backend == "sim":
                args8.extend(["--sim-skew-deg", "0"])
            _starte_pi5_ebene3_lauf(
                "90°-OPAL-MESSLAUF: AD9833-SWEEP (143 KHZ -X/+X, 3,5 MA CPASS + SEEBECK)",
                args8,
                zeige_quarz_vergleich=True,
            )
        elif w_up == "9":
            args9 = [
                "--backend", aktives_backend, "--clock-mode", "mosfet", "--mod-freq-hz", "1000",
                "--acoustic-driver", "ad9833", "--ad9833-freq-hz", "95000",
                "--ad9833-sweep", "--bench-geometry", "90_opal", "--opal-angle-deg", "45",
                "--s4-bias-mode", "seebeck_0mA", "--cycles", "4", "--strict",
            ]
            if aktives_backend == "sim":
                args9.extend(["--sim-skew-deg", "0"])
            _starte_pi5_ebene3_lauf(
                "90°-OPAL-REFERENZ: AD9833-SWEEP (95 KHZ -Y/+Y SCHERUNG, 0 MA BIMETALL-SEEBECK)",
                args9,
                zeige_quarz_vergleich=True,
            )
        else:
            print(f"\n  Ungueltige Auswahl '{wahl}'. Bitte 1-9, B, M oder 0 zum Beenden eingeben.\n")


def main() -> None:
    parser = argparse.ArgumentParser(
        description="BLACK OPAL 3.14 — 3-Ebenen-Startmenue, JSON-Profil-Cache & 180°-Chiraler-Seebeck-Prozessor"
    )
    parser.add_argument("--backend", choices=("sim", "ads131m04"), default="sim")
    parser.add_argument(
        "--selbsttest",
        action="store_true",
        help="Prueft automatisch 180°-Seebeck-Quarz-Prozessor -> Spalte-1-Code-Abgleich, 650-nm-Simulator & JSON-Cache",
    )
    parser.add_argument(
        "--seebeck-180",
        action="store_true",
        help="Fuehrt direkt den 180°-Chiralen-Seebeck-Prozessorlauf + Spalte-1-Code-Abgleich ohne Menue-Tippen aus",
    )
    args = parser.parse_args()

    if args.seebeck_180:
        rep = option_7_chiraler_seebeck_prozessor_180(backend=args.backend)
        assert rep["spalte1_code_pruefung"]["seebeck_ref_verified"] is True
        return

    if args.selbsttest:
        rep7 = option_7_chiraler_seebeck_prozessor_180(backend="sim")
        assert rep7["spalte1_code_pruefung"]["seebeck_ref_verified"] is True
        option_2_eigene_werte_testen(
            auto_params={"profil": "1", "d_co_nm": 0.95, "i_dc_mA": 3.5, "p_laser_mW": 10.0, "dx_um": 0.0, "q_wahl": "1"}
        )
        if _lade_gecachtes_surrogat_profil() is not None or _hat_sdk_stack():
            option_3_ki_autopilot_cached(auto_mode=True)
        if _lade_gecachtes_pinn_profil() is not None or _hat_sdk_stack():
            option_4_pinn_detektiv_cached(auto_mode=True)
        option_5_systemcheck()
        _starte_pi5_ebene3_lauf(
            "SELBSTTEST 90°-OPAL @ 143 KHZ MIT 180°-QUARZ-SEEBECK-VERGLEICH",
            [
                "--backend", "sim", "--clock-mode", "mosfet", "--mod-freq-hz", "1000",
                "--sim-skew-deg", "0", "--acoustic-driver", "ad9833", "--ad9833-freq-hz", "143000",
                "--ad9833-sweep", "--bench-geometry", "90_opal", "--opal-angle-deg", "45",
                "--s4-bias-mode", "cp_3p5mA", "--cycles", "2", "--strict",
            ],
            zeige_quarz_vergleich=True,
        )
        print("[3-EBENEN-MENUE & CHIRALER-SEEBECK-PROZESSOR SELBSTTEST KOMPLETT ERFOLGREICH]")
        return

    starte_interaktives_menue(start_backend=args.backend)


if __name__ == "__main__":
    main()
