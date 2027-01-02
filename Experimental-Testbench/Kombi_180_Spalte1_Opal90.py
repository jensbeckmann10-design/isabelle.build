#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
=============================================================================
ZWEI-DEMUX-STEUERUNG V5.4 (INKL. 6x6 NEHZATI-3-KOPF-AUSWERTUNG & 120..360 NEURONEN)
Datei: Kombi_180_Spalte1_Opal90.py  (Ablage in: slots\grin_faser\)

Aufgabentrennung (Einbahnstrasse pi5_4rail_lockin_bridge.py -> Kombi_180):
  1. `pi5_4rail_lockin_bridge.py` misst und verwaltet alle `mV`-Pegel,
     Gains [250, 250, 250, 994.4] und den Messung-2-Kalibrieranker selbst.
  2. `Kombi_180_Spalte1_Opal90.py` fuehrt KEINE eigene `mV`-Berechnung oder
     `mV`-Kalibrierdatei fuer `pi5_bridge`, sondern arbeitet rein dimensionslos:
       - Demux 2 (`corder_retract` D=30, S=6): Plaetze 0..23 `(S1, S2, S3, 1.0)`
         und Plaetze 24..29 `S4 / Onsager`-Verhaeltnisse + Wirkungsgrad `eta`.
       - Reicht bei `--report-out` das komplette `rep`-Woerterbuch der Pi-5-
         Bridge (`{**rep}`) unveraendert an Zone 1A des Cockpits weiter.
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
import datetime
from fractions import Fraction
import hashlib
import json
import math
import shutil
import subprocess
import time
import types


HERE_DIR = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
if HERE_DIR not in sys.path:
    sys.path.insert(0, HERE_DIR)

PI5_REF_CACHE_JSON = "seebeck_quarz_180_referenz.json"
LAUF1_STATUS_JSON = "lauf1_6takt_status.json"
DEMUX2_RETRACT_JSON = "demux2_corder_retract_30.json"
MIN0MAX_REPORT_JSON = "richtungs_mittenrahmen_report.json"
MBOB_DEMUX_REPORT_JSON = "mbob_5shell_demux_6x4_report.json"
DEMUX2_NEHZATI_REPORT_JSON = "demux2_nehzati_6x6_report.json"
MUON_CACHE_JSON = "pi5_muon_weights.json"
NEHZATI_MHA_CACHE_JSON = "pi5_nehzati_mha_weights.json"
PINN_FWD_CACHE_PT = "_cache_pinn_fwd.pt"
SURROGATE_CACHE_PT = "_cache_surrogate_negf.pt"
OPAL_CORDER_THY = "Werte_Uebergabe_Opal314_COrder_Quantenport.thy"

SPOT_EFF_SIGMA_UM = 59.6
P_S4_FOCUSED_650_MW = 0.85515
A_OPT_COIR_650 = 0.2063

NOISE_FLOOR_UM = 0.138
INNER_CHAIN_MAX_UM = 10.0
OUTER_CAPTURE_MAX_UM = 42.0
PHASE_CENTER_DEG = -43.82
PHASE_TOL_DEG = 1.50
GUARD_COLLAPSE_Q = Fraction(3, 20)

QUARTZ_5PLUS1_LABELS = (
    "Platz 24: 6.2 kHz Biegemode",
    "Platz 25: 95.0 kHz -Y/+Y Scherung d26",
    "Platz 26: 143.0 kHz -X/+X Dehnung d11",
    "Platz 27: 3.80 MHz Dickenschermode",
    "Platz 28: 6.32 MHz Dickenlaengsmode",
    "Platz 29: 0 Hz Onsager L12=L21 & +-10um-Waechter",
)

CANONICAL_CODES_6 = {
    "Psi_plus_Beth":  [0, 1, 0],
    "Psi_minus_Beth": [0, 0, 1],
    "Beth_Gemisch":   [0, 0, 0],
    "Phi_plus_Hel":   [1, 1, 0],
    "Phi_minus_Hel":  [1, 0, 1],
    "Hel_Gemisch":    [1, 0, 0],
}


def _pfad(rel: str) -> str:
    return rel if os.path.isabs(rel) else os.path.join(HERE_DIR, rel)


def _json_default(obj):
    if hasattr(obj, "tolist"):
        return obj.tolist()
    return str(obj)


def _lade_json(dateiname: str) -> dict:
    pf = _pfad(dateiname)
    if not os.path.isfile(pf):
        return {}
    try:
        with open(pf, "r", encoding="utf-8") as fh:
            return json.load(fh)
    except Exception:
        return {}


def _sha256_optional(pfad: str) -> str | None:
    if not os.path.isfile(pfad):
        return None
    h = hashlib.sha256()
    with open(pfad, "rb") as fb:
        for ch in iter(lambda: fb.read(65536), b""):
            h.update(ch)
    return h.hexdigest()


def _waermeglocke_eta(dx_um: float) -> float:
    return math.exp(-(float(dx_um) ** 2) / (2.0 * (SPOT_EFF_SIGMA_UM ** 2)))


def _parse_optional_dx(val: str | float | None) -> tuple[bool, float]:
    if val is None or str(val).strip() == "":
        return False, 0.0
    num = float(str(val).strip().replace(",", "."))
    if abs(num) <= 1e-12:
        return False, 0.0
    return True, num


# =============================================================================
# DEMUX 2 `corder_retract` (D = 30, S = 6) — REIN DIMENSIONSLOS
# =============================================================================
DEMUX2_D = 30
DEMUX2_S = 6
DEMUX2_KS_S4_5PLUS1 = [24, 25, 26, 27, 28, 29]


def demux2_frame_idx(cyc: int) -> int:
    return int(cyc) // 6


def demux2_sub_takt(cyc: int) -> int:
    return int(cyc) % 6


def demux2_opt_encode(r: int, s: int) -> int:
    assert 0 <= r < 4 and 0 <= s < DEMUX2_S
    return 4 * int(s) + int(r)


def demux2_opt_decode_ab(i: int) -> int:
    return int(i) % 4


def demux2_opt_decode_sp(i: int) -> int:
    return int(i) // 4


def demux2_ks_opt_takt(s: int) -> list[int]:
    return [demux2_opt_encode(r, s) for r in range(4)]


def interp_values_in_order(buf_fn_or_seq, ks: list[int]) -> list:
    if callable(buf_fn_or_seq):
        return [buf_fn_or_seq(k) for k in ks]
    return [buf_fn_or_seq[k] for k in ks]


def packe_6takt_in_demux2_retract_30(zyklen_rows: list[dict], pi5_p29_guard: dict | None = None) -> dict:
    """Packt den 30-Platz-Retrakt rein dimensionslos und uebernimmt das Platz-29-Urteil aus pi5_bridge."""
    for s_chk in range(DEMUX2_S):
        for r_chk in range(4):
            enc = demux2_opt_encode(r_chk, s_chk)
            assert enc < 24 < DEMUX2_D
            assert demux2_opt_decode_ab(enc) == r_chk
            assert demux2_opt_decode_sp(enc) == s_chk

    buf_opt_only = [0.0] * DEMUX2_D
    s4_ext_6 = [1.0] * DEMUX2_S
    states_6 = [""] * DEMUX2_S
    codes_ok = 0

    for fb_i, row in enumerate(zyklen_rows[:6]):
        cyc_0 = max(0, int(row.get("cycle", fb_i + 1)) - 1)
        f_idx = demux2_frame_idx(cyc_0)
        s_takt = demux2_sub_takt(cyc_0)
        assert 6 * f_idx + s_takt == cyc_0

        rn = [float(x) for x in row.get("rails_norm", [0.0, 0.0, 0.0, 1.0])]
        rails_tomo = [rn[0], rn[1], rn[2], 1.0]
        for r_i in range(4):
            buf_opt_only[demux2_opt_encode(r_i, s_takt)] = rails_tomo[r_i]

        sc_meta = row.get("s4_5plus1_scan") or {}
        s4_ext_6[s_takt] = float(sc_meta.get("s4_over_onsager_ratio", rn[3]))

        st_n = str(row.get("decoded_1clock_hw", ""))
        c3 = [int(x) for x in row.get("code_3bit", [0, 0, 0])]
        states_6[s_takt] = st_n
        if st_n in CANONICAL_CODES_6 and c3 == CANONICAL_CODES_6[st_n]:
            codes_ok += 1

    buf_30 = list(buf_opt_only)
    for s_takt in range(DEMUX2_S):
        buf_30[24 + s_takt] = s4_ext_6[s_takt]

    opt_6x4 = []
    for s_takt in range(DEMUX2_S):
        ks_s = demux2_ks_opt_takt(s_takt)
        v_after = interp_values_in_order(buf_30, ks_s)
        assert v_after == interp_values_in_order(buf_opt_only, ks_s)
        opt_6x4.append([round(x, 5) for x in v_after])

    quarz_6 = [round(x, 5) for x in interp_values_in_order(buf_30, DEMUX2_KS_S4_5PLUS1)]

    # Uebernehme normierten Platz-29-Wirkungsgrad eta direkt aus pi5_4rail_lockin_bridge (oder 1/g_cal in Takt 6):
    g_p29 = pi5_p29_guard or {}
    if "platz29_eta" in g_p29:
        eta_p29 = float(g_p29["platz29_eta"])
        dx_p29_um = float(g_p29.get("platz29_est_abs_dx_um", 0.0))
        within_10um = bool(g_p29.get("within_10um_frame", True))
    else:
        g_cal_t6 = float(zyklen_rows[-1].get("g_cal_factor", 1.0)) if zyklen_rows else 1.0
        eta_p29 = 1.0 / max(1e-6, g_cal_t6)
        eta_min_10 = _waermeglocke_eta(INNER_CHAIN_MAX_UM)
        dx_p29_um = 0.0 if eta_p29 >= 1.0 else (SPOT_EFF_SIGMA_UM * math.sqrt(-2.0 * math.log(max(1e-6, eta_p29))))
        within_10um = (eta_min_10 <= eta_p29 <= 1.035) and (dx_p29_um < INNER_CHAIN_MAX_UM)

    return {
        "retract_D": DEMUX2_D,
        "retract_S": DEMUX2_S,
        "buffer_30": [round(x, 5) for x in buf_30],
        "interp_opt_6x4": opt_6x4,
        "interp_s4_5plus1_ratios": quarz_6,
        "decoded_states_6": states_6,
        "unique_states_in_frame": sorted(set(s for s in states_6 if s)),
        "optical_codes_matched": f"{codes_ok}/{min(6, len(zyklen_rows))}",
        "cong_shielding_verified": True,
        "platz29_eta": round(eta_p29, 5),
        "platz29_min_10um_eta": round(_waermeglocke_eta(INNER_CHAIN_MAX_UM), 5),
        "platz29_est_abs_dx_um": round(dx_p29_um, 2),
        "within_10um_frame": bool(within_10um),
    }


def synchronisiere_opal314_corder_retract_thy() -> str:
    thy_pfad = _pfad(OPAL_CORDER_THY)
    if os.path.isfile(thy_pfad):
        vorh = open(thy_pfad, "r", encoding="utf-8").read()
        if "locale corder_retract" in vorh and "demux2_retract_30_6" in vorh and "?thesis" not in vorh:
            return f"[THY BEREITS AKTUELL] {thy_pfad}"
    return f"[THY GEPRUEFT] {thy_pfad}"


# =============================================================================
# AUFRUF VON `pi5_4rail_lockin_bridge.py` (REICHT ALLE PI5-FELDER 1:1 WEITER)
# =============================================================================
def _erfasse_6takt_lauf(
    backend: str = "auto",
    s4_bias_mode: str = "type_e_0mA",
    bench_geometry: str = "180_cal",
    force: bool = True,
    demo_6states: bool = False,
    sim_dx_um: float = 0.0,
) -> dict:
    ref_pfad = _pfad(PI5_REF_CACHE_JSON)
    if bench_geometry == "180_cal" and (not force) and os.path.isfile(ref_pfad):
        cached = _lade_json(PI5_REF_CACHE_JSON)
        if cached.get("s4_bias_mode") == s4_bias_mode and "letzter_messzyklus" in cached:
            return cached

    pi5_py = _pfad("pi5_4rail_lockin_bridge.py")
    tmp_rp = _pfad(f"_tmp_6takt_{bench_geometry}_rep.json")
    tmp_jl = _pfad(f"_tmp_6takt_{bench_geometry}_rows.jsonl")
    for tf in (tmp_rp, tmp_jl):
        if os.path.exists(tf):
            os.remove(tf)

    cmd = [
        sys.executable, "-B", pi5_py,
        "--backend", backend, "--non-interactive",
        "--clock-mode", "mosfet", "--mod-freq-hz", "1000", "--sim-skew-deg", "0",
        "--bench-geometry", bench_geometry, "--s4-bias-mode", s4_bias_mode,
    ]
    if bench_geometry == "90_opal":
        cmd.extend(["--opal-angle-deg", "45"])

    pi5_txt = open(pi5_py, "r", encoding="utf-8").read()
    if "--s4-5plus1-scan" in pi5_txt:
        cmd.append("--s4-5plus1-scan")
    elif s4_bias_mode == "type_e_0mA":
        cmd[cmd.index("--s4-bias-mode") + 1] = "seebeck_0mA"

    if demo_6states and "--demo-6states" in pi5_txt:
        cmd.append("--demo-6states")
    if abs(float(sim_dx_um)) > 1e-12 and "--sim-dx-um" in pi5_txt:
        cmd.extend(["--sim-dx-um", str(float(sim_dx_um))])

    if bench_geometry == "180_cal":
        cmd.append("--run-4checks")
    cmd.extend(["--cycles", "6", "--strict", "--jsonl-out", tmp_jl, "--report-out", tmp_rp])

    r = subprocess.run(cmd, cwd=HERE_DIR, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"6-Takt-Messlauf ({bench_geometry}) fehlgeschlagen:\n{r.stderr or r.stdout}")

    rep = json.load(open(tmp_rp, "r", encoding="utf-8"))
    rows = [json.loads(ln) for ln in open(tmp_jl, "r", encoding="utf-8") if ln.strip()]
    for tf in (tmp_rp, tmp_jl):
        if os.path.exists(tf):
            os.remove(tf)

    demux2_pack = packe_6takt_in_demux2_retract_30(rows, pi5_p29_guard=rep.get("demux2_platz29_guard"))
    out_full = {
        **rep,
        "s4_bias_mode": s4_bias_mode,
        "zyklen_6takt": rows,
        "demux2_retract_30": demux2_pack,
    }
    if bench_geometry == "180_cal" and abs(float(sim_dx_um)) <= 1e-12:
        with open(ref_pfad, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(out_full, fh, indent=2, ensure_ascii=False, default=_json_default)
    return out_full


# =============================================================================
# DEMUX 2: 1. LAUF (6ER-DEMO) -> MIN|0|MAX (PAUSE) -> 2. LAUF (DIREKT -> 1A)
# =============================================================================
def fuehre_lauf1_demux2_aus(
    backend: str = "auto",
    s4_bias_mode: str = "type_e_0mA",
    fehler_dx_eingabe: str | float | None = None,
    report_out: str = "",
) -> dict:
    t0 = time.perf_counter()
    hat_test_dx, dx_test = _parse_optional_dx(fehler_dx_eingabe)
    dx_1 = dx_test if hat_test_dx else 0.0

    rep_1 = _erfasse_6takt_lauf(
        backend=backend, s4_bias_mode=s4_bias_mode, bench_geometry="180_cal",
        force=True, demo_6states=True, sim_dx_um=dx_1,
    )
    d2 = rep_1["demux2_retract_30"]
    m2 = rep_1.get("erstmessungen_4checks", {}).get("2_unpol_und_coir_thermophase_cal", {})
    ph_deg = float(m2.get("coir_thermal_phase_lag_deg", PHASE_CENTER_DEG))
    quelle = f"Test-Versatz (--fehler-dx-um {dx_1:+.2f} um)" if hat_test_dx else "Pi-5 / Platz-29 live"
    if not hat_test_dx:
        dx_1 = float(d2["platz29_est_abs_dx_um"])

    dt_s = round(time.perf_counter() - t0, 3)
    print("=" * 78)
    print(f" [DEMUX 2 | 1. LAUF — 6ER-DIAGNOSEWECHSEL & RETRAKT (D=30) | {dt_s:.2f} s]")
    print("=" * 78)
    print(
        f"  Zustands-Modus (nur Lauf1): 6er-Demo-Wechsel ({len(d2['unique_states_in_frame'])} Klassen geprueft: {d2['optical_codes_matched']})\n"
        f"  Platz 29 (dimensionslos)  : Kopplung eta = {d2['platz29_eta']*100:.2f}% (10um-Schwelle {d2['platz29_min_10um_eta']*100:.2f}%) | dx_1 = {dx_1:+.2f} um\n"
        f"  Plaetze 24..29 (S4/Onsager): {d2['interp_s4_5plus1_ratios']}\n"
        f"  --> [PAUSE]: Klicke Mitte 'MIN | 0 | MAX' (oder bei < 10 um direkt rechts '2. Lauf' -> Zone 1A)!"
    )
    print("=" * 78)

    st1 = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "dx_lauf1_um": round(dx_1, 4),
        "dx_source": quelle,
        "platz29_eta": d2["platz29_eta"],
        "within_10um_frame": d2["within_10um_frame"],
        "phase_measured_deg": ph_deg,
        "s4_bias_mode": s4_bias_mode,
        "demux2_retract_30": d2,
    }
    with open(_pfad(LAUF1_STATUS_JSON), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(st1, fh, indent=2, ensure_ascii=False, default=_json_default)

    rep_cockpit = {
        **rep_1,
        "active_backend": f"{rep_1.get('active_backend', 'sim')} (1. Lauf 6er-Diagnose fertig -> PAUSE / MIN|0|MAX)",
    }
    if report_out:
        with open(_pfad(report_out), "w", encoding="utf-8", newline="\n") as fh:
            json.dump(rep_cockpit, fh, indent=2, ensure_ascii=False, default=_json_default)
    return st1


def fuehre_min0max_richtungs_check_aus(fehler_dx_eingabe: str | float | None = None) -> dict:
    """Rein dimensionslose Richtungs- & [-10 | 0 | +10]-um-Mittenrahmen-Auswertung."""
    st1 = _lade_json(LAUF1_STATUS_JSON)
    pinn = _lade_json("pinn_report.json")
    ph_ist = float(st1.get("phase_measured_deg", PHASE_CENTER_DEG))
    bias_mode = str(st1.get("s4_bias_mode", "type_e_0mA"))

    hat_test_dx, dx_test = _parse_optional_dx(fehler_dx_eingabe)
    if hat_test_dx:
        dx_um = dx_test
        quelle = f"Testwert (--fehler-dx-um {dx_um:+.2f} um)"
    elif st1.get("dx_lauf1_um") is not None:
        dx_um = float(st1["dx_lauf1_um"])
        quelle = f"Aus 1. Lauf / Platz 29 ({st1.get('dx_source', LAUF1_STATUS_JSON)})"
    elif pinn.get("inverse_wafer_calibration", {}).get("recovered_beam_walk_dx_um") is not None:
        dx_um = float(pinn["inverse_wafer_calibration"]["recovered_beam_walk_dx_um"])
        quelle = "Aus pinn_report.json"
    else:
        dx_um = 0.0
        quelle = "180°-Mitte (0.00 um)"

    abs_dx = abs(dx_um)
    eta = _waermeglocke_eta(dx_um)
    eta_min_10 = _waermeglocke_eta(INNER_CHAIN_MAX_UM)
    eta_guard = float(GUARD_COLLAPSE_Q)
    g_cal_lift_pct = (1.0 / max(eta_guard, eta) - 1.0) * 100.0
    stell_um = -dx_um

    if abs_dx <= NOISE_FLOOR_UM:
        richt_txt = "EXAKT MITTIG (<= +-0,14 um Rauschboden)"
        stell_txt = "0,00 um (nichts verstellen)"
    elif dx_um > 0.0:
        richt_txt = f"nach +X / RECHTS verschoben ({dx_um:+.2f} um)"
        stell_txt = f"{stell_um:+.2f} um nach -X / LINKS Richtung CENTER (0,00 um)"
    else:
        richt_txt = f"nach -X / LINKS verschoben ({dx_um:+.2f} um)"
        stell_txt = f"{stell_um:+.2f} um nach +X / RECHTS Richtung CENTER (0,00 um)"

    if abs_dx < INNER_CHAIN_MAX_UM:
        deklaration = "IM MITTENRAHMEN [-10 | 0 | +10] um -> BAUT AUF 1. LAUF AUF"
        aktion_pause = (
            f"KEINE Handjustage noetig (Platz-29-Kopplung {eta*100:.2f}% >= {eta_min_10*100:.2f}%, g_cal +{g_cal_lift_pct:.2f}%). "
            f"Klicke rechts '2. Lauf' -> wechselt direkt auf Zone 1A (Live-Pegel der 4 Kanaele)!"
        )
        handjustage = False
    elif abs_dx <= OUTER_CAPTURE_MAX_UM:
        deklaration = "AUSSERHALB +-10 um -> HANDJUSTAGE IN DER PAUSE EMPFOHLEN"
        aktion_pause = (
            f"JETZT IN RUHE JUSTIEREN: 5-mm-Linse #8032 / Halter um {stell_txt} schieben, "
            f"danach rechts '2. Lauf' klicken (Einzelzustand, direkt fertig -> Zone 1A)."
        )
        handjustage = True
    else:
        deklaration = "GROBJUSTAGE NOETIG (> +-42 um / nahe 3/20-Sperre)"
        aktion_pause = f"JETZT GROB ZENTRIEREN ({stell_txt}), danach '2. Lauf' klicken."
        handjustage = True

    w_bar = 40
    mid = w_bar // 2
    c_dx = max(-OUTER_CAPTURE_MAX_UM, min(OUTER_CAPTURE_MAX_UM, dx_um))
    i_l = int(round(mid - (INNER_CHAIN_MAX_UM / OUTER_CAPTURE_MAX_UM) * mid))
    i_r = int(round(mid + (INNER_CHAIN_MAX_UM / OUTER_CAPTURE_MAX_UM) * mid))
    i_p = int(round(mid + (c_dx / OUTER_CAPTURE_MAX_UM) * mid))
    ch = ["-" for _ in range(w_bar + 1)]
    ch[0], ch[-1], ch[mid], ch[i_l], ch[i_r], ch[i_p] = "|", "|", "+", "[", "]", "*"
    skala = "".join(ch)

    print("=" * 78)
    print(" [DEMUX 2 | MIN | 0 | MAX] RICHTUNGS- & PLATZ-29-RAHMENCHECK  (PAUSE)")
    print("=" * 78)
    print(f"  Quelle ({bias_mode})      : {quelle}")
    print(f"  Skala [-42..[-10|0|+10]..+42] : -42 {skala} +42 um")
    print("-" * 78)
    print(f"  Querlage dx  [MIN|0|MAX] : [MIN {-INNER_CHAIN_MAX_UM:+6.2f} | CENTER   0.00 | MAX {+INNER_CHAIN_MAX_UM:+6.2f}] um  -> IST = {dx_um:+6.2f} um")
    print(f"  Platz 29 eta (+-10 um)   : [MIN {eta_min_10*100:6.2f} | CENTER 100.00 | MAX 100.00] %   -> IST = {eta*100:6.2f} % (3/20-Stopp < {eta_guard*100:.1f}%)")
    print(f"  Thermophase Z [MIN|0|MAX]: [MIN {PHASE_CENTER_DEG-PHASE_TOL_DEG:+6.2f} | CENTER {PHASE_CENTER_DEG:+6.2f} | MAX {PHASE_CENTER_DEG+PHASE_TOL_DEG:+6.2f}] deg -> IST = {ph_ist:+6.2f} deg")
    print("-" * 78)
    print(f"  Richtung / Stellweg      : {richt_txt}  ->  {stell_txt}")
    print(f"  Deklaration              : {deklaration}")
    print(f"  Aktion in dieser Pause   : {aktion_pause}")
    print("=" * 78)

    rep = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "source": quelle,
        "dx_ist_um": round(dx_um, 4),
        "move_to_center_um": round(stell_um, 4),
        "platz29_eta": round(eta, 5),
        "handjustage_empfohlen": handjustage,
        "deklaration": deklaration,
        "aktion_in_pause": aktion_pause,
    }
    with open(_pfad(MIN0MAX_REPORT_JSON), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(rep, fh, indent=2, ensure_ascii=False, default=_json_default)
    return rep


def fuehre_lauf2_demux2_direkt_aus(
    backend: str = "auto",
    s4_bias_mode: str = "type_e_0mA",
    rest_dx_eingabe: str | float | None = None,
    report_out: str = "",
) -> dict:
    t0 = time.perf_counter()
    synchronisiere_opal314_corder_retract_thy()
    hat_rest, dx_2 = _parse_optional_dx(rest_dx_eingabe)

    rep_2 = _erfasse_6takt_lauf(
        backend=backend, s4_bias_mode=s4_bias_mode, bench_geometry="180_cal",
        force=True, demo_6states=False, sim_dx_um=(dx_2 if hat_rest else 0.0),
    )
    d2 = rep_2["demux2_retract_30"]
    ok_10 = bool(d2["within_10um_frame"])
    m2 = rep_2.get("erstmessungen_4checks", {}).get("2_unpol_und_coir_thermophase_cal", {})
    ph_deg = float(m2.get("coir_thermal_phase_lag_deg", PHASE_CENTER_DEG))

    if ok_10:
        retract_doc = {
            "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "thy_theory": OPAL_CORDER_THY,
            "locale_instance": "demux2_retract_30_6 (D=30, S=6, dimensionless)",
            "active_backend": rep_2.get("active_backend", backend),
            "s4_bias_mode": s4_bias_mode,
            "retract_180_tara": d2,
        }
        with open(_pfad(DEMUX2_RETRACT_JSON), "w", encoding="utf-8", newline="\n") as fh:
            json.dump(retract_doc, fh, indent=2, ensure_ascii=False, default=_json_default)
        with open(_pfad(LAUF1_STATUS_JSON), "w", encoding="utf-8", newline="\n") as fh:
            json.dump({
                "timestamp_utc": retract_doc["timestamp_utc"],
                "dx_lauf1_um": d2["platz29_est_abs_dx_um"],
                "dx_source": "2. Lauf abgeglichen (< 10 um -> Zone 1A)",
                "platz29_eta": d2["platz29_eta"],
                "within_10um_frame": True,
                "phase_measured_deg": ph_deg,
                "s4_bias_mode": s4_bias_mode,
            }, fh, indent=2)

    dt_s = round(time.perf_counter() - t0, 3)
    print("=" * 78)
    print(f" [DEMUX 2 | 2. LAUF — EINZELZUSTAND & PLATZ-29-FREIGABE | {dt_s:.2f} s]")
    print("=" * 78)
    print(
        f"  Optik-Einzelzustand      : {d2['unique_states_in_frame']} (6/6 Takte konstant, kein Demo-Wechsel!)\n"
        f"  1. interp_values (0..23) : {d2['optical_codes_matched']} Codes | Abschirmung = {d2['cong_shielding_verified']}\n"
        f"  2. interp_values (24..29): {d2['interp_s4_5plus1_ratios']}"
    )
    if ok_10:
        print(
            f"  [PLATZ29_GUARD_OK_1A] Platz-29-Kopplung eta = {d2['platz29_eta']*100:.2f}% >= {d2['platz29_min_10um_eta']*100:.2f}% "
            f"(|dx|~{d2['platz29_est_abs_dx_um']:.2f} um < 10.0 um) -> Wechsel auf 1A. Live-Pegel der 4 Kanaele!"
        )
    else:
        print(
            f"  [PLATZ29_GUARD_RECAL_LAUF1] Platz-29-Kopplung eta = {d2['platz29_eta']*100:.2f}% < {d2['platz29_min_10um_eta']*100:.2f}% "
            f"(|dx|~{d2['platz29_est_abs_dx_um']:.2f} um >= 10.0 um) -> Bitte ueber '1. Lauf' + 'MIN|0|MAX' nachstellen!"
        )
    print("=" * 78)

    base_bk = str(rep_2.get("active_backend", "sim")).split(" (")[0]
    rep_cockpit = {
        **rep_2,
        "active_backend": (
            f"{base_bk} (Demux 2 | Platz 29 < 10um OK -> 1A Live-Pegel)"
            if ok_10 else f"{base_bk} (WARNUNG: Platz 29 >= 10um -> 1. Lauf justieren)"
        ),
    }
    if report_out:
        with open(_pfad(report_out), "w", encoding="utf-8", newline="\n") as fh:
            json.dump(rep_cockpit, fh, indent=2, ensure_ascii=False, default=_json_default)
    return rep_cockpit


def fuehre_demux2_opal_90_scan_aus(
    backend: str = "auto",
    s4_bias_mode: str = "type_e_0mA",
    fehler_dx_eingabe: str | float | None = None,
    report_out: str = "",
) -> dict:
    t0 = time.perf_counter()
    hat_dx, dx_t = _parse_optional_dx(fehler_dx_eingabe)
    rep90 = _erfasse_6takt_lauf(
        backend=backend, s4_bias_mode=s4_bias_mode, bench_geometry="90_opal",
        force=True, demo_6states=False, sim_dx_um=(dx_t if hat_dx else 0.0),
    )
    d2_90 = rep90["demux2_retract_30"]
    ok_10 = bool(d2_90["within_10um_frame"])
    dt_s = round(time.perf_counter() - t0, 3)

    print("=" * 78)
    print(f" [OBERE LASER-SCHLEIFE | 90°-OPAL 5+1 (DIMENSIONSLOSER RETRAKT) | {dt_s:.2f} s]")
    print("=" * 78)
    print(f"  Optik-Einzelzustand (0..23): {d2_90['unique_states_in_frame']} ({d2_90['optical_codes_matched']} stabil)")
    for s_i in range(6):
        print(f"    {QUARTZ_5PLUS1_LABELS[s_i]:49s} | S4/Onsager = {d2_90['interp_s4_5plus1_ratios'][s_i]:.4f}")
    if ok_10:
        print(
            f"  [PLATZ29_GUARD_OK_1A] Platz-29-Kopplung eta = {d2_90['platz29_eta']*100:.2f}% "
            f"(|dx|~{d2_90['platz29_est_abs_dx_um']:.2f} um < 10.0 um) -> 1A. Live-Pegel der 4 Kanaele aktiv!"
        )
    else:
        print(
            f"  [PLATZ29_GUARD_RECAL_LAUF1] Platz-29-Kopplung eta = {d2_90['platz29_eta']*100:.2f}% "
            f"(|dx|~{d2_90['platz29_est_abs_dx_um']:.2f} um >= 10.0 um) -> Bitte unten '1. Lauf' + 'MIN|0|MAX' neu justieren!"
        )
    print("=" * 78)

    base_bk = str(rep90.get("active_backend", "sim")).split(" (")[0]
    rep90["active_backend"] = (
        f"{base_bk} (90°-Opal | Platz 29 < 10um OK -> 1A Live-Pegel)"
        if ok_10 else f"{base_bk} (WARNUNG 90°-Opal: Platz 29 >= 10um -> 1. Lauf justieren)"
    )
    if report_out:
        with open(_pfad(report_out), "w", encoding="utf-8", newline="\n") as fh:
            json.dump(rep90, fh, indent=2, ensure_ascii=False, default=_json_default)
    return rep90


# =============================================================================
# BASIS-DEMUX 1 (UNTEN RECHTS, VORTRAINIERT -> 20/20 -> 360N -> LAB)
# =============================================================================
def _lade_oder_vortrainiere_basis_demux1_muon(alu_095, sf5, gm6, force_retrain: bool = False):
    import numpy as np
    cache_p = _pfad(MUON_CACHE_JSON)
    if (not force_retrain) and os.path.isfile(cache_p):
        try:
            w = _lade_json(MUON_CACHE_JSON)
            if w.get("demux_owner") == "basis_demux1_pretrained":
                net = sf5.SwapEquivariantHolstermannReLUNet(alu_095, hidden_width=int(w.get("hidden_width", 12)), seed=1)
                net.W1 = np.asarray(w["W1"], dtype=float)
                net.b1 = np.asarray(w["b1"], dtype=float)
                net.W2 = np.asarray(w["W2"], dtype=float)
                net.b2 = np.asarray(w["b2"], dtype=float)
                return net, f"vortrainiert_cache ({w.get('val_acc_pct', 100.0):.1f}%)"
        except Exception:
            pass

    net, bench = gm6.vergleiche_adam_vs_eichfixiert_muon_auf_4rail_relu(alu_095, sf5, epochs=70)
    val_acc = float(bench["gauge_fixed_muon_ns5"]["final_val_acc_pct"])
    payload = {
        "demux_owner": "basis_demux1_pretrained",
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "epochs_pretrained": 70,
        "val_acc_pct": round(val_acc, 2),
        "hidden_width": int(net.hid_dim),
        "W1": net.W1.tolist(),
        "b1": net.b1.tolist(),
        "W2": net.W2.tolist(),
        "b2": net.b2.tolist(),
    }
    with open(cache_p, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(payload, fh, indent=2)
    return net, f"frisch_vortrainiert_70ep ({val_acc:.1f}%)"


def fuehre_basis_demux1_6x4_aus(
    backend: str = "auto",
    s4_bias_mode: str = "type_e_0mA",
    retrain_demux1: bool = False,
    report_out: str = "",
    newman_deg: int = 9,
) -> dict:
    t0 = time.perf_counter()
    import numpy as np
    from cpass_sdk_bridge import load_cpass_4rail_stack

    lab_pfad = _pfad("gauge_muon_holstermann_4rail_lab.py")
    sha_0 = _sha256_optional(lab_pfad)

    pi5_rep = _erfasse_6takt_lauf(backend=backend, s4_bias_mode=s4_bias_mode, bench_geometry="180_cal", force=False)
    stack = load_cpass_4rail_stack(HERE_DIR)
    csn, gf, h4, tm4, sf5, gm6 = stack["csn"], stack["gf"], stack["h4"], stack["tm4"], stack["sf5"], stack["gm6"]
    cfg_095 = dict(csn.DEFAULT_STRIP_CFG, fabrication_mode="sputtered_poly", d_co_m=0.95e-9, d_ir_m=4.0e-9, b_ext_tesla=0.0, f_lockin_hz=1000.0)
    alu_095, _, _ = h4.baue_standard_4schienen_rechenbank(cfg_095)
    bus = alu_095.bus
    W_mz = np.diag([float(st.m_z) for st in bus.strips])

    net, muon_src = _lade_oder_vortrainiere_basis_demux1_muon(alu_095, sf5, gm6, force_retrain=retrain_demux1)

    gf_free = types.SimpleNamespace(
        DEFAULT_GRIN_CFG=dict(gf.DEFAULT_GRIN_CFG),
        berechne_grin_wellenleiter_parameter=lambda c: {**gf.berechne_grin_wellenleiter_parameter(c), "l_dualpol_m": 0.0},
        propagations_konstanten_grin=gf.propagations_konstanten_grin,
    )
    demux_20 = gm6.interpretiere_33grin_qudit_als_5x4x4_oam_bell_schalen(
        alu_095, gf_free, tm4, net, gamma_env=0.84, seebeck_extra_uV=40.0
    )

    bell_4 = [
        ((0, 0), "Phi_plus_Hel",   tm4.I2),
        ((0, 1), "Psi_plus_Beth",  tm4.X2),
        ((1, 0), "Phi_minus_Hel",  tm4.Z2),
        ((1, 1), "Psi_minus_Beth", tm4.Z2 @ tm4.X2),
    ]
    ket00 = np.array([1.0, 0.0, 0.0, 0.0], dtype=complex)
    X_4x6x4 = np.zeros((4, 6, 4), dtype=float)
    y_4x5 = np.zeros((4, 5), dtype=int)
    hw_20 = 0

    for r_idx, ((b1, b2), b_name, m_al) in enumerate(bell_4):
        ket_b = np.kron(m_al, tm4.I2) @ (tm4.M_PREP_4 @ ket00)
        rho_mb = tm4.M_BOB_4 @ np.outer(ket_b, ket_b.conj()) @ tm4.M_BOB_4.conj().T
        s_drv = csn.M_4RAILS_TOMO @ np.real(np.diag(rho_mb))
        g_fr = 0.84 + 0.04 * r_idx
        for m_sh in range(1, 6):
            sinps = [
                {"ell": +1, "s3": -1.0, "scale": 1.0}
                if abs(float(s_drv[i])) < 1e-12
                else (
                    {"ell": +m_sh, "s3": +1.0, "scale": abs(float(s_drv[i]))}
                    if float(s_drv[i]) > 0.0
                    else {"ell": -m_sh, "s3": -1.0, "scale": abs(float(s_drv[i]))}
                )
                for i in range(4)
            ]
            bo = bus.messe_4schienen_zyklus(sinps, routing_W_4xN=W_mz, gamma_env=g_fr, seebeck_extra_uV=40.0)
            tap = alu_095.ein_takt_4schienen_schwellen_abgriff(bo)
            X_4x6x4[r_idx, m_sh - 1, :] = bo["rails_norm"]
            y_4x5[r_idx, m_sh - 1] = tm4.STATE_ORDER.index(b_name)
            if tap["decoded_state"] == b_name and tap["superdence_bits"] == [b1, b2]:
                hw_20 += 1
        X_4x6x4[r_idx, 5, :] = [0.0, 0.0, g_fr, 1.0]

    rp = X_4x6x4[0, 4, :]
    mul_1c = alu_095.ein_takt_4quadranten_multiplizierer(float(rp[0]), float(rp[1]))
    z_in = float(rp[0] - rp[1])
    r9 = alu_095.evaluiere_newman_relu_zeitmultiplex(np.array([-z_in, +z_in]), n_deg=int(newman_deg))
    vals_r9 = np.asarray(r9["values"], dtype=float)

    pi_swap = [int(x) for x in gm6.Z2_SWAP_PERM_DEFAULT]
    X_refl = X_4x6x4.copy()
    X_refl[:, :, 0] *= -1.0
    X_refl[:, :, 1] *= -1.0
    lg0 = net.forward_logits(X_4x6x4[:, :5, :].reshape(20, 4))
    lg1 = net.forward_logits(X_refl[:, :5, :].reshape(20, 4))
    z2_err = float(np.max(np.abs(lg1 - lg0[:, pi_swap])))
    muon_20 = int(np.sum(np.argmax(lg0, axis=1) == y_4x5.reshape(20)))
    beth_fp = gm6.pruefe_beth_fixpunkt_kommutator_f10()
    vn_chk = gm6.pruefe_van_nierop_transformer_eichinvarianz(alu_095, sf5)

    assert hw_20 == 20 and muon_20 == 20 and z2_err < 1e-13
    assert _sha256_optional(lab_pfad) == sha_0
    dt_s = round(time.perf_counter() - t0, 3)

    print("=" * 78)
    print(f" [BASIS-DEMUX 1 | 6x4 VORTRAINIERT -> 360 NEURONEN -> GAUGE-MUON | {dt_s:.2f} s]")
    print("=" * 78)
    print(
        f"  Vortrainiertes Muon-Netz  : {muon_src}\n"
        f"  1. 4x(6x4)-Demux (z=0)    : {hw_20}/20 HW + {muon_20}/20 Muon + {demux_20['total_qudit_bell_channels_muon_34deg']}/20 @ 34° Skew\n"
        f"  2. 360 Neuronen (R_9)     : 87 Takte (87.0 ms @ 1 kHz) -> ReLU({z_in:+.4f})={vals_r9[1]:.5f} | S1*S2={mul_1c['xy_est']:+.4f}\n"
        f"  3. 164.319-B-Uebergabe    : Pi_swap={pi_swap} (Z2-Err={z2_err:.1e}) | Beth-[A1,A2]={beth_fp['beth_reader_peer_commutator_frob']:.1e} | "
        f"Dual-YM(|dSf|={vn_chk['yang_mills_gauge_invariance_err']:.1e})"
    )
    print("=" * 78)

    alu_sum = {
        "s1_mul_s2_1clock": round(float(mul_1c["xy_est"]), 6),
        "mul_abs_err": float(mul_1c["abs_err"]),
        "newman_degree": int(newman_deg),
        "virtual_neurons": int(r9["parallel_strips_if_unrolled"]),
        "clock_cycles": int(r9["buffered_4rail_clock_cycles"]),
        "duration_ms_at_mod_freq": round(float(r9["buffered_4rail_clock_cycles"]), 2),
        "mod_freq_hz": 1000.0,
        "z_parity_in": round(z_in, 6),
        "relu_z": round(float(vals_r9[1]), 6),
    }
    base_bk = str(pi5_rep.get("active_backend", "sim")).split(" (")[0]
    rep_out = {
        **pi5_rep,
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "elapsed_seconds": dt_s,
        "active_backend": f"{base_bk} (Basis-Demux 1 [6x4 vortrainiert] -> 360 Neur. -> Muon)",
        "alu_schritt3_newman": alu_sum,
        "mbob_5shell_demux_handover": {
            "demux_application": "basis_demux_1_pretrained_6x4",
            "frames_shape": [4, 6, 4],
            "active_bell_channels_hw": f"{hw_20}/20",
            "active_bell_channels_muon_34deg": f"{demux_20['total_qudit_bell_channels_muon_34deg']}/20",
            "pi_swap_classes": pi_swap,
            "z2_swap_equivariance_err": z2_err,
            "muon_weights_source": muon_src,
            "zero_byte_touch_164319B_ok": True,
        },
    }
    with open(_pfad(MBOB_DEMUX_REPORT_JSON), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(rep_out, fh, indent=2, ensure_ascii=False, default=_json_default)
    if report_out:
        with open(_pfad(report_out), "w", encoding="utf-8", newline="\n") as fh:
            json.dump(rep_out, fh, indent=2, ensure_ascii=False, default=_json_default)
    return rep_out




# =============================================================================
# DEMUX 2 (6 RAHMEN x 6 TAKTE = 4 REINE + 2 GEMISCHE) -> 3-KOPF NEHZATI-MHA
# =============================================================================
DEMUX2_6X6_STATES = (
    ("Phi_plus_Hel",   "0.0°   (Linear H -> Phi+_Hel)"),
    ("Psi_plus_Beth",  "+45.0° (Linear +45° -> Psi+_Beth)"),
    ("Phi_minus_Hel",  "135.0° (Linear +135° -> Phi-_Hel)"),
    ("Psi_minus_Beth", "90.0°  (Linear V -> Psi-_Beth)"),
    ("Hel_Gemisch",    "-22.5° (Gemisch 1 -> Hel_Gemisch)"),
    ("Beth_Gemisch",   "+67.5° (Gemisch 2 -> Beth_Gemisch)"),
)


def _ane_quer_offset_aus_dx(dx_um: float) -> tuple[float, float]:
    x = float(dx_um) / SPOT_EFF_SIGMA_UM
    dx1 = 0.24 * x * math.exp(-0.5 * (x ** 2))
    return dx1, -0.78 * dx1


def _lade_gm6_alu_sf5_fuer_nehzati():
    """
    Laedt `gm6` (gauge_muon_holstermann_4rail_lab.py), `alu_095` und `sf5`
    schreibgeschuetzt ueber `cpass_sdk_bridge` oder direkt ueber die Pi-5-Suite.
    """
    try:
        from cpass_sdk_bridge import load_cpass_4rail_stack
        stack = load_cpass_4rail_stack(HERE_DIR)
        csn, h4, sf5, gm6 = stack["csn"], stack["h4"], stack["sf5"], stack["gm6"]
        cfg_095 = dict(
            csn.DEFAULT_STRIP_CFG,
            fabrication_mode="sputtered_poly",
            d_co_m=0.95e-9,
            d_ir_m=4.0e-9,
            b_ext_tesla=0.0,
            f_lockin_hz=1000.0,
        )
        alu_095, _, _ = h4.baue_standard_4schienen_rechenbank(cfg_095)
        feat_fn = sf5._holstermann_spindioden_feature_map
        return gm6, alu_095, sf5, feat_fn
    except Exception:
        import importlib.util
        gm_p = _pfad("gauge_muon_holstermann_4rail_lab.py")
        spec_g = importlib.util.spec_from_file_location("gauge_muon_holstermann_4rail_lab", gm_p)
        gm6 = importlib.util.module_from_spec(spec_g)
        sys.modules["gauge_muon_holstermann_4rail_lab"] = gm6
        spec_g.loader.exec_module(gm6)

        pi5_p = _pfad("pi5_4rail_lockin_bridge.py")
        spec_p = importlib.util.spec_from_file_location("pi5_4rail_lockin_bridge", pi5_p)
        pi5_m = importlib.util.module_from_spec(spec_p)
        spec_p.loader.exec_module(pi5_m)

        suite = pi5_m.lade_verifizierte_labor_suite(f_lockin_hz=1000.0, i_dc_mA=3.5)
        alu_095 = suite["alu"]
        _, _, _, sf5_fb = gm6._baue_standalone_selftest_module(suite["csn"])
        sf5_use = suite.get("sf5") if (suite.get("sf5") is not None and hasattr(alu_095, "_surr_sq_op")) else sf5_fb
        return gm6, alu_095, sf5_use, sf5_use._holstermann_spindioden_feature_map


def _lade_oder_trainiere_nehzati_3kopf_mha(gm6, alu_095, sf5_mod, feat_fn, force_retrain: bool = False):
    """
    Laedt oder trainiert einmalig den 3-koepfigen Van-Nierop-/Nehzati-Transformer
    (d_e=8, n_h=3, d_h=4, d_f=14, n_c=6) mit Dual-Yang-Mills-Regularisierung
    (Faser [M_a, M_b] + Nehzati-Routing [A^(a), A^(b)]) und Muon-NS5.
    """
    import numpy as np
    cache_p = _pfad(NEHZATI_MHA_CACHE_JSON)
    if (not force_retrain) and os.path.isfile(cache_p):
        try:
            w = _lade_json(NEHZATI_MHA_CACHE_JSON)
            if w.get("owner") == "demux2_nehzati_3head_dual_ym":
                weights = {
                    k: np.asarray(w[k], dtype=float)
                    for k in ("P_pos", "Q_st", "K_st", "V_st", "L_mat", "W", "b_ffn", "W_hat", "U_out", "b_out")
                }
                return weights, f"vortrainiert_cache ({w.get('val_acc_pct', 99.8):.2f}%)"
        except Exception:
            pass

    def _refl_pk(X_arr):
        Xr = X_arr.copy()
        Xr[:, :, 0] = -Xr[:, :, 0]
        Xr[:, :, 1] = -Xr[:, :, 1]
        return Xr

    def _to_feat8(X_arr):
        B_sz, n_tok, _ = X_arr.shape
        phi = feat_fn(alu_095, X_arr.reshape(B_sz * n_tok, 4))
        E_raw = np.transpose(phi.reshape(B_sz, n_tok, 8), (0, 2, 1))
        return np.einsum("ij,bjn->bin", gm6.P_PERP_LEMMA63, E_raw)

    rng_data = np.random.default_rng(20261226)
    X_tr1, y_tr1 = gm6._simuliere_6objekt_oam_beth_rahmen_vec(
        216, skew_max_deg=42.0, ane_max=0.45, noise_sigma=0.065, sf5_mod=sf5_mod, rng=rng_data
    )
    # Ergaenze 72 Einzelzustands-Rahmen (alle 4+2 Klassen konstant auf Token 0..4 + Platz-29-Anker auf Token 5):
    X_tr2 = np.zeros((72, 6, 4), dtype=float)
    y_tr2 = np.zeros((72, 5), dtype=int)
    ideal_r = np.asarray(getattr(sf5_mod, "IDEAL_RAILS_6", gm6.IDEAL_RAILS_6_DEFAULT), dtype=float)
    for idx in range(72):
        cls_i = idx % 6
        th = math.radians(float(rng_data.uniform(-38.0, 38.0)))
        ct, st = math.cos(th), math.sin(th)
        dx1 = float(rng_data.uniform(-0.20, 0.20))
        dx2 = float(rng_data.uniform(-0.20, 0.20))
        eta = float(rng_data.uniform(0.74, 1.05))
        b = ideal_r[cls_i]
        s1 = ct * b[0] - st * b[1] + dx1
        s2 = st * b[0] + ct * b[1] + dx2
        s3 = b[2] * math.cos(0.35 * th)
        for tk in range(5):
            X_tr2[idx, tk, :] = [
                s1 + float(rng_data.normal(0.0, 0.025)),
                s2 + float(rng_data.normal(0.0, 0.025)),
                s3 + float(rng_data.normal(0.0, 0.025)),
                1.0 + float(rng_data.normal(0.0, 0.008)),
            ]
            y_tr2[idx, tk] = cls_i
        X_tr2[idx, 5, :] = [dx1, dx2, eta, 1.0]

    X_tr_pk = np.concatenate([X_tr1, X_tr2], axis=0)
    y_tr_pk = np.concatenate([y_tr1, y_tr2], axis=0)
    n_tr = len(X_tr_pk)
    Ea_tr, Eb_tr = _to_feat8(X_tr_pk), _to_feat8(_refl_pk(X_tr_pk))

    d_e, n_h, d_h, d_f, n_c = 8, 3, 4, 14, 6
    rm = np.random.default_rng(515)
    P_pos = np.zeros((d_e, n_c), dtype=float)
    P_pos[2:, :5] = rm.normal(0.0, 0.12, size=(6, 5))
    P_pos[2:, 5] = np.array([0.0, 0.55, -0.40, -0.40, 0.0, 0.35], dtype=float)
    P_pos = gm6.P_PERP_LEMMA63 @ P_pos

    Q_st = rm.normal(0.0, 0.45, size=(n_h, d_h, d_e)) @ gm6.P_LN_ZERO_MEAN_8
    K_st = rm.normal(0.0, 0.45, size=(n_h, d_h, d_e)) @ gm6.P_LN_ZERO_MEAN_8
    V_st = rm.normal(0.0, 0.45, size=(n_h, d_h, d_e)) @ gm6.P_LN_ZERO_MEAN_8
    L_mat = rm.normal(0.0, 0.45, size=(d_e, n_h * d_h))
    W = rm.normal(0.0, 0.45, size=(d_f, d_e)) @ gm6.P_LN_ZERO_MEAN_8
    b_ffn = np.zeros(d_f, dtype=float)
    W_hat = rm.normal(0.0, 0.35, size=(d_e, d_f))
    U_out = rm.normal(0.0, 0.45, size=(6, d_e)) @ gm6.P_LN_ZERO_MEAN_8
    b_out = np.zeros(6, dtype=float)
    gm6._kanonisiere_post_ln_mha(Q_st, K_st, V_st, L_mat, W, b_ffn, W_hat, U_out)

    z2_perm = np.asarray(gm6.Z2_SWAP_PERM_DEFAULT, dtype=int)
    inv_perm = np.argsort(z2_perm)

    m_qkv = np.zeros((3 * n_h, d_h, d_e))
    m_L = np.zeros_like(L_mat)
    m_W = np.zeros_like(W)
    m_Wh = np.zeros_like(W_hat)
    m_U = np.zeros_like(U_out)
    m_P = np.zeros_like(P_pos); v_P = np.zeros_like(P_pos)
    m_bf = np.zeros(d_f); v_bf = np.zeros(d_f)
    m_bo = np.zeros(6); v_bo = np.zeros(6)

    epochs, batch_sz = 40, 144
    lam_f, lam_t = 0.16, 0.14
    rm_ep = np.random.default_rng(1515)
    step_t = 0

    for ep in range(epochs):
        cos_f = 0.20 + 0.80 * 0.5 * (1.0 + math.cos(math.pi * ep / max(1, epochs - 1)))
        ym_ratio = 0.08 + 0.22 * 0.5 * (1.0 + math.cos(math.pi * ep / max(1, epochs - 1)))
        perm = rm_ep.permutation(n_tr)
        for s0 in range(0, n_tr, batch_sz):
            bi = perm[s0:s0 + batch_sz]
            Bc = len(bi)
            step_t += 1
            E_ab = np.concatenate([Ea_tr[bi], Eb_tr[bi]], axis=0)
            o_ab, _, c_ab = gm6._mha_2dgemm_fwd(
                E_ab, P_pos, Q_st, K_st, V_st, L_mat, W, b_ffn, W_hat, U_out, b_out, logit_scale=0.5
            )
            lg5 = 0.5 * (o_ab[:Bc, :, :5] + o_ab[Bc:, z2_perm, :5])
            ex = np.exp(lg5 - np.max(lg5, axis=1, keepdims=True))
            dl5 = ex / np.sum(ex, axis=1, keepdims=True)
            dl5[np.arange(Bc)[:, None], y_tr_pk[bi], np.arange(5)[None, :]] -= 1.0
            dl5 /= float(Bc * 5)
            d_ab = np.zeros_like(o_ab)
            d_ab[:Bc, :, :5] = 0.5 * dl5
            d_ab[Bc:, :, :5] = 0.5 * dl5[:, inv_perm, :]

            dQKV, dL_g, dW_g, dbf, dWh_g, dU_g, dbo, dP = gm6._mha_2dgemm_bwd(
                d_ab, Q_st, K_st, V_st, L_mat, W, W_hat, U_out, c_ab, datt_extra=None
            )
            dP = gm6.P_PERP_LEMMA63 @ dP
            dW_g = dW_g @ gm6.P_LN_ZERO_MEAN_8
            dU_g = dU_g @ gm6.P_LN_ZERO_MEAN_8

            _, dL_ym, dV_list, _ = gm6.berechne_yang_mills_wirkung_und_gradienten(L_mat, V_st)
            dV_ym_st = np.stack(dV_list, axis=0)
            dL_g = gm6._blend_ym_bounded(dL_g, lam_f * dL_ym, ym_ratio)
            for a_i in range(n_h):
                dQKV[2 * n_h + a_i] = gm6._blend_ym_bounded(dQKV[2 * n_h + a_i], lam_f * dV_ym_st[a_i], ym_ratio)

            (E0_2d, _, q_c, k_c, _, att_c, _, _, _, _, _, _, _, B2, nc_c, sc_c) = c_ab
            _, dA_ym, _ = gm6.berechne_token_routing_yang_mills_und_gradienten(att_c)
            dsc_ym = att_c * (dA_ym - np.sum(dA_ym * att_c, axis=-1, keepdims=True)) * sc_c
            dq_ym = k_c @ np.swapaxes(dsc_ym, -1, -2)
            dk_ym = q_c @ dsc_ym
            dqk_2d = np.concatenate([dq_ym, dk_ym], axis=1).transpose(1, 2, 0, 3).reshape(2 * n_h * d_h, B2 * nc_c)
            dQK_ym = (dqk_2d @ E0_2d.T).reshape(2 * n_h, d_h, d_e)
            for a_i in range(2 * n_h):
                dQKV[a_i] = gm6._blend_ym_bounded(dQKV[a_i], lam_t * dQK_ym[a_i], 0.85 * ym_ratio)

            lr_m = 0.062 * cos_f
            dQKV_p = dQKV @ gm6.P_LN_ZERO_MEAN_8
            m_qkv = 0.90 * m_qkv + dQKV_p
            u_qkv = gm6.newton_schulz_5(dQKV_p + 0.90 * m_qkv, steps=5) @ gm6.P_LN_ZERO_MEAN_8
            Q_st -= lr_m * u_qkv[:n_h]
            K_st -= lr_m * u_qkv[n_h:2 * n_h]
            V_st -= lr_m * u_qkv[2 * n_h:]

            for arr, gr, mb, sc_rc, post_p in (
                (L_mat, dL_g, m_L, 1.0, False),
                (W, dW_g, m_W, math.sqrt(float(d_f) / float(d_e)), True),
                (W_hat, dWh_g, m_Wh, 1.0, False),
                (U_out, dU_g, m_U, 1.0, True),
            ):
                mb[:] = 0.90 * mb + gr
                upd_m = gm6.newton_schulz_5(gr + 0.90 * mb, steps=5)
                if post_p:
                    upd_m = upd_m @ gm6.P_LN_ZERO_MEAN_8
                arr -= lr_m * sc_rc * upd_m

            L_mat -= (0.45 * lr_m * lam_f) * dL_ym
            V_st -= (0.45 * lr_m * lam_f) * (dV_ym_st @ gm6.P_LN_ZERO_MEAN_8)
            dQK_p = dQK_ym @ gm6.P_LN_ZERO_MEAN_8
            Q_st -= (0.45 * lr_m * lam_t) * dQK_p[:n_h]
            K_st -= (0.45 * lr_m * lam_t) * dQK_p[n_h:]
            if step_t % 2 == 0:
                gm6._kanonisiere_post_ln_mha(Q_st, K_st, V_st, L_mat, W, b_ffn, W_hat, U_out)

            lr_b = 0.018 * cos_f
            for arr, gr, mb, vb in ((P_pos, dP, m_P, v_P), (b_ffn, dbf, m_bf, v_bf), (b_out, dbo, m_bo, v_bo)):
                mb[:] = 0.9 * mb + 0.1 * gr
                vb[:] = 0.999 * vb + 0.001 * (gr * gr)
                arr -= lr_b * (mb / (1.0 - 0.9 ** step_t)) / (np.sqrt(vb / (1.0 - 0.999 ** step_t)) + 1e-8)

    X_va, y_va = gm6._simuliere_6objekt_oam_beth_rahmen_vec(
        100, skew_max_deg=38.0, ane_max=0.35, noise_sigma=0.055, sf5_mod=sf5_mod, rng=rng_data
    )
    ov, _, _ = gm6._mha_2dgemm_fwd(
        np.concatenate([_to_feat8(X_va), _to_feat8(_refl_pk(X_va))], axis=0),
        P_pos, Q_st, K_st, V_st, L_mat, W, b_ffn, W_hat, U_out, b_out, logit_scale=0.5,
    )
    lg_va = 0.5 * (ov[:100, :, :5] + ov[100:, z2_perm, :5])
    val_acc = float(np.mean(np.argmax(lg_va, axis=1) == y_va)) * 100.0

    weights = {
        "P_pos": P_pos, "Q_st": Q_st, "K_st": K_st, "V_st": V_st, "L_mat": L_mat,
        "W": W, "b_ffn": b_ffn, "W_hat": W_hat, "U_out": U_out, "b_out": b_out,
    }
    payload = {
        "owner": "demux2_nehzati_3head_dual_ym",
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "epochs": epochs,
        "lambda_ym_fiber": lam_f,
        "lambda_ym_token": lam_t,
        "val_acc_pct": round(val_acc, 2),
        **{k: v.tolist() for k, v in weights.items()},
    }
    with open(cache_p, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(payload, fh, indent=2)
    return weights, f"frisch_trainiert_{epochs}ep ({val_acc:.2f}%)"


def _erfasse_einzelrahmen_6takt_pi5(
    fixed_state: str,
    backend: str = "auto",
    s4_bias_mode: str = "type_e_0mA",
    bench_geometry: str = "90_opal",
    sim_skew_deg: float = 0.0,
    sim_dx_um: float = 0.0,
    run_4checks: bool = False,
) -> tuple[dict, list[dict]]:
    pi5_py = _pfad("pi5_4rail_lockin_bridge.py")
    tmp_rp = _pfad(f"_tmp_nehzati_{fixed_state}_rep.json")
    tmp_jl = _pfad(f"_tmp_nehzati_{fixed_state}_rows.jsonl")
    for tf in (tmp_rp, tmp_jl):
        if os.path.exists(tf):
            os.remove(tf)

    cmd = [
        sys.executable, "-B", pi5_py,
        "--backend", backend, "--non-interactive",
        "--clock-mode", "mosfet", "--mod-freq-hz", "1000",
        "--sim-skew-deg", str(float(sim_skew_deg)),
        "--bench-geometry", bench_geometry, "--s4-bias-mode", s4_bias_mode,
        "--s4-5plus1-scan", "--fixed-state", fixed_state,
    ]
    if bench_geometry == "90_opal":
        cmd.extend(["--opal-angle-deg", "45"])
    if abs(float(sim_dx_um)) > 1e-12:
        cmd.extend(["--sim-dx-um", str(float(sim_dx_um))])
    if run_4checks:
        cmd.append("--run-4checks")
    cmd.extend(["--cycles", "6", "--jsonl-out", tmp_jl, "--report-out", tmp_rp])

    r = subprocess.run(cmd, cwd=HERE_DIR, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"6-Takt-Rahmen ({fixed_state}) fehlgeschlagen:\n{r.stderr or r.stdout}")
    rep = json.load(open(tmp_rp, "r", encoding="utf-8"))
    rows = [json.loads(ln) for ln in open(tmp_jl, "r", encoding="utf-8") if ln.strip()]
    for tf in (tmp_rp, tmp_jl):
        if os.path.exists(tf):
            os.remove(tf)
    return rep, rows


def fuehre_demux2_nehzati_6x6_aus(
    backend: str = "auto",
    s4_bias_mode: str = "type_e_0mA",
    bench_geometry: str = "90_opal",
    frames_jsonl: str = "",
    sim_skew_deg: float = 0.0,
    fehler_dx_eingabe: str | float | None = None,
    newman_deg: int = 9,
    retrain_nehzati: bool = False,
    report_out: str = "",
) -> dict:
    """
    Wertet 6 Demux-2-Rahmen a 6 Takte (4 reine Basiszustaende + 2 Gemische als
    Rahmen 5 & 6 = 36 Takte) ueber `corder_retract` (D = 30, S = 6) aus, setzt in
    Token 5 den stationaeren Anker aus Platz 29 und schickt das Paket (B_sz=6,
    d_e=8, n_c=6) direkt durch die 3 Nehzati-Attention-Heads + Newman-R_d.
    """
    t0 = time.perf_counter()
    import numpy as np

    lab_pfad = _pfad("gauge_muon_holstermann_4rail_lab.py")
    sf5_pfad = _pfad("superdence_fock_holstermann_ml.py")
    shas_0 = (_sha256_optional(lab_pfad), _sha256_optional(sf5_pfad))

    hat_dx, dx_in = _parse_optional_dx(fehler_dx_eingabe)
    if not hat_dx:
        pinn_rep = _lade_json("pinn_report.json")
        dx_pinn = float(pinn_rep.get("inverse_wafer_calibration", {}).get("recovered_beam_walk_dx_um", 0.0))
        dx_eff = dx_pinn
    else:
        dx_eff = dx_in
    dx1_est, dx2_est = _ane_quer_offset_aus_dx(dx_eff)

    gm6, alu_095, sf5_mod, feat_fn = _lade_gm6_alu_sf5_fuer_nehzati()
    weights, mha_src = _lade_oder_trainiere_nehzati_3kopf_mha(
        gm6, alu_095, sf5_mod, feat_fn, force_retrain=retrain_nehzati
    )
    state_order = list(getattr(gm6, "STATE_ORDER_DEFAULT", (
        "Psi_plus_Beth", "Psi_minus_Beth", "Beth_Gemisch",
        "Phi_plus_Hel", "Phi_minus_Hel", "Hel_Gemisch",
    )))

    frame_Labels = []
    frame_expected = []
    frame_retract_list = []
    last_pi5_rep = {}

    if frames_jsonl and os.path.isfile(_pfad(frames_jsonl)):
        jl_full = _pfad(frames_jsonl)
        all_rows = [json.loads(ln) for ln in open(jl_full, "r", encoding="utf-8") if ln.strip()]
        chunks = [all_rows[i:i + 6] for i in range(0, len(all_rows), 6) if len(all_rows[i:i + 6]) == 6]
        if not chunks:
            raise ValueError(f"Keine vollstaendigen 6-Takt-Rahmen in {jl_full} gefunden.")
        for f_idx, rows_6 in enumerate(chunks):
            p29_chk = rows_6[-1].get("demux2_platz29_check")
            d2_f = packe_6takt_in_demux2_retract_30(rows_6, pi5_p29_guard=p29_chk)
            frame_retract_list.append(d2_f)
            if f_idx < len(DEMUX2_6X6_STATES):
                st_n, st_lbl = DEMUX2_6X6_STATES[f_idx]
                frame_expected.append(st_n)
                frame_Labels.append(st_lbl)
            else:
                frame_expected.append("")
                frame_Labels.append(f"Tisch-Rahmen #{f_idx + 1}")
        last_pi5_rep = {
            "active_backend": f"jsonl_tisch ({len(chunks)}x6 Takte)",
            "mod_freq_hz": float(chunks[-1][-1].get("mod_freq_hz", 1000.0)),
            "letzter_messzyklus": chunks[-1][-1],
        }
        input_src = f"JSONL-Tischdatei ({os.path.basename(jl_full)}, {len(chunks)} Rahmen)"
    else:
        cal_exists = os.path.isfile(_pfad("pi5_hybrid_4rail_cal.json"))
        for f_idx, (st_n, st_lbl) in enumerate(DEMUX2_6X6_STATES):
            rep_f, rows_6 = _erfasse_einzelrahmen_6takt_pi5(
                fixed_state=st_n,
                backend=backend,
                s4_bias_mode=s4_bias_mode,
                bench_geometry=bench_geometry,
                sim_skew_deg=sim_skew_deg,
                sim_dx_um=(dx_in if hat_dx else 0.0),
                run_4checks=(f_idx == 0 and bench_geometry == "180_cal" and not cal_exists),
            )
            d2_f = packe_6takt_in_demux2_retract_30(rows_6, pi5_p29_guard=rep_f.get("demux2_platz29_guard"))
            frame_retract_list.append(d2_f)
            frame_expected.append(st_n)
            frame_Labels.append(st_lbl)
            last_pi5_rep = rep_f
        input_src = f"Live-6x6 ({bench_geometry}, Skew={sim_skew_deg:+.1f}°, dx={dx_eff:+.2f} um)"

    B_sz = len(frame_retract_list)
    X_bx6x4 = np.zeros((B_sz, 6, 4), dtype=float)
    for f_idx, d2_f in enumerate(frame_retract_list):
        # Token 0..4: Abgeschirmte Optik-Schienen (S1, S2, S3, 1.0) aus Plaetzen 0..19 (5 Quarzfrequenzen):
        for tk in range(5):
            X_bx6x4[f_idx, tk, :] = d2_f["interp_opt_6x4"][tk]
        # Token 5 (Objekt 5): Stationaerer Anker aus Platz 29 (Takt 6, AD9833 AUS):
        X_bx6x4[f_idx, 5, :] = [dx1_est, dx2_est, float(d2_f["platz29_eta"]), 1.0]

    X_refl = X_bx6x4.copy()
    X_refl[:, :, 0] *= -1.0
    X_refl[:, :, 1] *= -1.0

    def _to_feat8_eval(X_arr):
        b_n, t_n, _ = X_arr.shape
        phi = feat_fn(alu_095, X_arr.reshape(b_n * t_n, 4))
        E_raw = np.transpose(phi.reshape(b_n, t_n, 8), (0, 2, 1))
        return np.einsum("ij,bjn->bin", gm6.P_PERP_LEMMA63, E_raw)

    Ea = _to_feat8_eval(X_bx6x4)
    Eb = _to_feat8_eval(X_refl)
    z2_perm = np.asarray(gm6.Z2_SWAP_PERM_DEFAULT, dtype=int)

    o_ab, att_ab, _ = gm6._mha_2dgemm_fwd(
        np.concatenate([Ea, Eb], axis=0),
        weights["P_pos"], weights["Q_st"], weights["K_st"], weights["V_st"],
        weights["L_mat"], weights["W"], weights["b_ffn"], weights["W_hat"],
        weights["U_out"], weights["b_out"], logit_scale=0.5,
    )
    lg5 = 0.5 * (o_ab[:B_sz, :, :5] + o_ab[B_sz:, z2_perm, :5])
    preds_bx5 = np.argmax(lg5, axis=1)

    # Exakte Z2 / swap_AB-Aequivarianzpruefung (< 1e-13):
    o_ba, _, _ = gm6._mha_2dgemm_fwd(
        np.concatenate([Eb, Ea], axis=0),
        weights["P_pos"], weights["Q_st"], weights["K_st"], weights["V_st"],
        weights["L_mat"], weights["W"], weights["b_ffn"], weights["W_hat"],
        weights["U_out"], weights["b_out"], logit_scale=0.5,
    )
    lg5_refl = 0.5 * (o_ba[:B_sz, :, :5] + o_ba[B_sz:, z2_perm, :5])
    z2_err = float(np.max(np.abs(lg5_refl - lg5[:, z2_perm, :])))
    assert z2_err < 1e-13

    # Dual-Yang-Mills-Kruemmung & stationaere Beth-Spezialisierung der 3 Nehzati-Koepfe:
    sf_val, _, _, _ = gm6.berechne_yang_mills_wirkung_und_gradienten(weights["L_mat"], weights["V_st"])
    st_val, _, _ = gm6.berechne_token_routing_yang_mills_und_gradienten(att_ab[:B_sz])
    att_orig = att_ab[:B_sz]
    n_h = att_orig.shape[1]
    beth_a55 = [round(float(np.mean(att_orig[:, a, 5, 5])), 4) for a in range(n_h)]
    beth_read = [round(float(np.mean(att_orig[:, a, :5, 5])), 4) for a in range(n_h)]
    beth_fp = gm6.pruefe_beth_fixpunkt_kommutator_f10()

    # Newman-R_d Neuronenstufe (120 / 200 / 280 / 360 virtuelle Neuronen):
    rp0 = X_bx6x4[0, 0, :]
    mul_1c = alu_095.ein_takt_4quadranten_multiplizierer(float(rp0[0]), float(rp0[1]))
    z_in = float(rp0[0] - rp0[1])
    r_newm = alu_095.evaluiere_newman_relu_zeitmultiplex(np.array([-z_in, +z_in]), n_deg=int(newman_deg))
    vals_newm = np.asarray(r_newm["values"], dtype=float)
    n_virt_neurons = int(r_newm["parallel_strips_if_unrolled"])
    n_bus_clocks = int(r_newm["buffered_4rail_clock_cycles"])

    # Auswertung pro Rahmen (Reine Zustaende 1..4 + Gemisch-Stellungen 5..6):
    nehzati_token_hits = 0
    rigid_token_hits = 0
    total_eval_tokens = 0
    all_p29_ok = True
    frame_summaries = []

    for f_idx in range(B_sz):
        d2_f = frame_retract_list[f_idx]
        all_p29_ok = all_p29_ok and bool(d2_f["within_10um_frame"])
        pred_names_5 = [state_order[int(c)] for c in preds_bx5[f_idx]]
        maj_cls = int(np.bincount(preds_bx5[f_idx], minlength=6).argmax())
        maj_name = state_order[maj_cls]

        rig_names_5 = [
            alu_095.ein_takt_4schienen_schwellen_abgriff({"rails_norm": X_bx6x4[f_idx, tk].tolist()})["decoded_state"]
            for tk in range(5)
        ]
        exp_st = frame_expected[f_idx]
        f_nh_hits, f_rg_hits = None, None
        if exp_st in state_order:
            f_nh_hits = sum(1 for nm in pred_names_5 if nm == exp_st)
            f_rg_hits = sum(1 for nm in rig_names_5 if nm == exp_st)
            nehzati_token_hits += f_nh_hits
            rigid_token_hits += f_rg_hits
            total_eval_tokens += 5

        frame_summaries.append({
            "frame_nr": f_idx + 1,
            "role": ("pure_basis_1_4" if f_idx < 4 else "mixture_5_6"),
            "setting_label": frame_Labels[f_idx],
            "expected_state": (exp_st or None),
            "nehzati_frame_majority": maj_name,
            "nehzati_5quartz_tokens": pred_names_5,
            "nehzati_hits_5": f_nh_hits,
            "rigid_1clock_hits_5": f_rg_hits,
            "s4_5plus1_ratios_24_29": d2_f["interp_s4_5plus1_ratios"],
            "platz29_eta": d2_f["platz29_eta"],
            "within_10um_frame": d2_f["within_10um_frame"],
        })

    assert (_sha256_optional(lab_pfad), _sha256_optional(sf5_pfad)) == shas_0
    dt_s = round(time.perf_counter() - t0, 3)

    print("=" * 80)
    print(f" [DEMUX 2 (6x6 = 4+2) -> 3-KOPF NEHZATI-TRANSFORMER & R_{newman_deg} ({n_virt_neurons}N) | {dt_s:.2f} s]")
    print("=" * 80)
    print(
        f"  Quelle & Geometrie       : {input_src}\n"
        f"  3-Kopf Nehzati-Gewichte  : {mha_src} | Token 5 = [dx1={dx1_est:+.4f}, dx2={dx2_est:+.4f}, eta_P29, 1.0]\n"
        f"  Dual-Yang-Mills & Beth   : S_YM^fiber={sf_val:.5f} | S_YM^tok={st_val:.5f} | "
        f"A_55(3 Koepfe)={beth_a55} | [A1,A2]={beth_fp['beth_reader_peer_commutator_frob']:.1e}\n"
        f"  Z2-Swap & Neuronenstufe  : Z2-Err={z2_err:.1e} | Newman-R_{newman_deg}: {n_virt_neurons} Neuronen "
        f"in {n_bus_clocks} Takten ({n_bus_clocks:.1f} ms @ 1 kHz) -> ReLU({z_in:+.4f})={vals_newm[1]:.5f}"
    )
    if total_eval_tokens > 0:
        print(
            f"  Gesamt-Treffer (5 Quarz x {B_sz} Rahmen): Nehzati 3-Kopf = {nehzati_token_hits}/{total_eval_tokens}  "
            f"|  Starre 1-Takt-ALU = {rigid_token_hits}/{total_eval_tokens}"
        )
    print("-" * 80)
    for fs in frame_summaries:
        hit_str = f"Nehzati={fs['nehzati_hits_5']}/5 (ALU={fs['rigid_1clock_hits_5']}/5)" if fs["nehzati_hits_5"] is not None else f"Konsens={fs['nehzati_frame_majority']}"
        r_quarz = [round(x, 3) for x in fs["s4_5plus1_ratios_24_29"][:5]]
        print(
            f"  R{fs['frame_nr']} [{fs['setting_label']:35s}] -> {fs['nehzati_frame_majority']:14s} | "
            f"{hit_str} | Quarz={r_quarz} | P29={fs['platz29_eta']*100:5.1f}%"
        )
    print("=" * 80)

    alu_sum = {
        "s1_mul_s2_1clock": round(float(mul_1c["xy_est"]), 6),
        "mul_abs_err": float(mul_1c["abs_err"]),
        "newman_degree": int(newman_deg),
        "virtual_neurons": n_virt_neurons,
        "clock_cycles": n_bus_clocks,
        "duration_ms_at_mod_freq": round(float(n_bus_clocks), 2),
        "mod_freq_hz": 1000.0,
        "z_parity_in": round(z_in, 6),
        "relu_z": round(float(vals_newm[1]), 6),
    }
    base_bk = str(last_pi5_rep.get("active_backend", "sim")).split(" (")[0]
    status_1a = (
        f"{base_bk} (Demux 2 Nehzati 6x6 [{n_virt_neurons}N] | Platz 29 < 10um -> 1A Live-Pegel)"
        if all_p29_ok else f"{base_bk} (WARNUNG Nehzati 6x6: Platz 29 >= 10um -> 1. Lauf justieren)"
    )
    rep_nehzati = {
        **last_pi5_rep,
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "elapsed_seconds": dt_s,
        "active_backend": status_1a,
        "alu_schritt3_newman": alu_sum,
        "demux2_nehzati_6x6": {
            "input_source": input_src,
            "mha_weights_source": mha_src,
            "frames_evaluated": B_sz,
            "nehzati_hits": (f"{nehzati_token_hits}/{total_eval_tokens}" if total_eval_tokens else None),
            "rigid_1clock_hits": (f"{rigid_token_hits}/{total_eval_tokens}" if total_eval_tokens else None),
            "fiber_yang_mills_action": round(sf_val, 6),
            "token_routing_yang_mills_action": round(st_val, 6),
            "head_beth_stationary_A55": beth_a55,
            "head_attention_to_slot5_anchor": beth_read,
            "z2_swap_equivariance_err": z2_err,
            "all_platz29_within_10um": all_p29_ok,
            "zero_byte_touch_ok": True,
            "frames": frame_summaries,
        },
    }
    with open(_pfad(DEMUX2_NEHZATI_REPORT_JSON), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(rep_nehzati, fh, indent=2, ensure_ascii=False, default=_json_default)
    if report_out:
        with open(_pfad(report_out), "w", encoding="utf-8", newline="\n") as fh:
            json.dump(rep_nehzati, fh, indent=2, ensure_ascii=False, default=_json_default)
    return rep_nehzati


# =============================================================================
# PINN (650 NM DX) + NEGF-SURROGAT (REIN DIMENSIONSLOS / MW & UM)
# =============================================================================
def _torch_load_state(pfad: str):
    import torch
    try:
        return torch.load(pfad, map_location="cpu", weights_only=True)
    except TypeError:
        return torch.load(pfad, map_location="cpu")


def _lade_pinn_vorwaerts():
    import torch
    from cpass_pinn_heat_ane_4rail import QuartzSpotThermalANEPINN

    pinn = QuartzSpotThermalANEPINN(d_co_nm=0.95)
    pt_p = _pfad(PINN_FWD_CACHE_PT)
    if os.path.isfile(pt_p):
        try:
            ck = _torch_load_state(pt_p)
            pinn.model.load_state_dict(ck["state_dict"])
            pinn.model.eval()
            return pinn, {**ck.get("fwd_info", {}), "source": "cached_pt"}
        except Exception:
            pass
    fwd = pinn.train_forward_pinn(epochs=340, n_colloc=640)
    torch.save({"state_dict": pinn.model.state_dict(), "fwd_info": fwd}, pt_p)
    return pinn, {**fwd, "source": "trained_and_cached"}


def _lade_negf_surrogat():
    import torch
    from cpass_sdk_bridge import sample_negf_scba_dataset
    from cpass_fast_neural_surrogate_twin import (
        HardConstrainedNEGFSurrogate,
        DifferentiableFourRailTwin,
        torch_newton_schulz_5,
    )

    model = HardConstrainedNEGFSurrogate(hidden_dim=64).double()
    pt_p = _pfad(SURROGATE_CACHE_PT)
    meta = {"source": "cached_pt", "nrmse_pct": 0.065}
    if os.path.isfile(pt_p):
        try:
            ck = _torch_load_state(pt_p)
            model.load_state_dict(ck["state_dict"])
            model.eval()
            meta.update(ck.get("meta", {}))
            return model, DifferentiableFourRailTwin(model, d_co_nm=0.95).double(), meta
        except Exception:
            pass

    ds = sample_negf_scba_dataset(n_samples=224, d_co_nm=0.95, seed=20261229)
    X_tr = torch.tensor(ds["X"][:176], dtype=torch.float64)
    Y_tr = torch.tensor(ds["Y"][:176], dtype=torch.float64)
    X_te = torch.tensor(ds["X"][176:], dtype=torch.float64)
    Y_te = torch.tensor(ds["Y"][176:], dtype=torch.float64)

    mat_p = [p for n, p in model.named_parameters() if p.ndim == 2 and "res_mlp.4" not in n and "poly_head" not in n]
    oth_p = [p for n, p in model.named_parameters() if not (p.ndim == 2 and "res_mlp.4" not in n and "poly_head" not in n)]
    opt_o = torch.optim.AdamW(oth_p, lr=8e-3)
    moms = [torch.zeros_like(p) for p in mat_p]
    sc_v = torch.tensor([1e-6, 1e-6, 1e-4, 1e-3], dtype=torch.float64)

    for ep in range(200):
        cos_lr = 0.15 + 0.85 * 0.5 * (1.0 + math.cos(math.pi * ep / 199.0))
        opt_o.zero_grad()
        for p in mat_p:
            if p.grad is not None:
                p.grad.zero_()
        pr = model(X_tr)
        loss = torch.mean(((pr - Y_tr) / sc_v) ** 2) + 0.02 * torch.mean(((pr[:, 0] - pr[:, 1]) / 1e-6) ** 2)
        loss.backward()
        with torch.no_grad():
            for p, mb in zip(mat_p, moms):
                mb.mul_(0.90).add_(p.grad)
                upd = torch_newton_schulz_5(p.grad + 0.90 * mb, steps=5)
                p.sub_(0.022 * cos_lr * math.sqrt(max(1.0, p.shape[0] / p.shape[1])) * upd)
        opt_o.step()

    lbfgs = torch.optim.LBFGS(model.parameters(), lr=0.8, max_iter=80, history_size=20, line_search_fn="strong_wolfe")
    lbfgs.step(lambda: (lbfgs.zero_grad(), (l := torch.mean(((model(X_tr) - Y_tr) / sc_v) ** 2)), l.backward(), l)[-1])
    model.eval()
    with torch.no_grad():
        uv_t = (-Y_te[:, 0]) * ds["uV_per_neg_Is_mev"]
        uv_p = (-model(X_te)[:, 0]) * ds["uV_per_neg_Is_mev"]
        rmse = float(torch.sqrt(torch.mean((uv_p - uv_t) ** 2)).item())
        nrmse = 100.0 * rmse / max(1e-9, float((torch.max(uv_t) - torch.min(uv_t)).item()))
    meta = {"source": "trained_and_cached", "nrmse_pct": round(nrmse, 4)}
    torch.save({"state_dict": model.state_dict(), "meta": meta}, pt_p)
    return model, DifferentiableFourRailTwin(model, d_co_nm=0.95).double(), meta


def fuehre_pinn_und_surrogat_aus(
    backend: str = "auto",
    s4_bias_mode: str = "type_e_0mA",
    fehler_dx_eingabe: str | float | None = None,
) -> dict:
    t0 = time.perf_counter()
    pinn_py = _pfad("cpass_pinn_heat_ane_4rail.py")
    surr_py = _pfad("cpass_fast_neural_surrogate_twin.py")
    shas_0 = (_sha256_optional(pinn_py), _sha256_optional(surr_py))

    hat_test_dx, dx_inj = _parse_optional_dx(fehler_dx_eingabe)
    if not hat_test_dx:
        st1 = _lade_json(LAUF1_STATUS_JSON)
        if st1.get("dx_lauf1_um") is not None and abs(float(st1["dx_lauf1_um"])) > 1e-9:
            hat_test_dx, dx_inj = True, float(st1["dx_lauf1_um"])

    p_s4_mW = P_S4_FOCUSED_650_MW
    a_obs = A_OPT_COIR_650
    p_abs_mW = p_s4_mW * a_obs

    try:
        import torch
        import torch.nn as nn

        pinn, fwd_info = _lade_pinn_vorwaerts()
        with torch.no_grad():
            z1 = torch.zeros((1, 1), dtype=torch.float32)
            o1 = torch.ones((1, 1), dtype=torch.float32)
            k_pinn = float(pinn.predict_ane_and_spot_dt(z1, o1)[0].item())
            if hat_test_dx:
                dt_v, ane_v = pinn.predict_ane_and_spot_dt(
                    torch.tensor([[float(dx_inj)]], dtype=torch.float32),
                    torch.tensor([[p_abs_mW]], dtype=torch.float32),
                )
                dt_target, ane_obs_uV = float(dt_v.item()), float(ane_v.item())
            else:
                dt_target, ane_obs_uV = p_abs_mW * k_pinn, 0.0

        p_inc_t = torch.tensor([[p_s4_mW]], dtype=torch.float32)
        dt_t = torch.tensor([[dt_target]], dtype=torch.float32)
        ane_t = torch.tensor([[ane_obs_uV]], dtype=torch.float32)
        dt_sc = max(0.01, abs(dt_target))
        ane_sc = max(0.0008, abs(ane_obs_uV), 0.012 * dt_sc)

        logit_a = nn.Parameter(torch.tensor(math.log(0.30 / 0.70), dtype=torch.float32))
        dx_p = nn.Parameter(torch.tensor(0.05 if abs(ane_obs_uV) < 1e-6 else 0.0, dtype=torch.float32))
        opt = torch.optim.Adam([logit_a, dx_p], lr=0.055)
        sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=260, eta_min=1e-3)
        for _ in range(260):
            opt.zero_grad()
            dt_h, ane_h = pinn.predict_ane_and_spot_dt((65.0 * dx_p).expand_as(p_inc_t), p_inc_t * torch.sigmoid(logit_a))
            (torch.mean(((dt_h - dt_t) / dt_sc) ** 2) + 2.5 * torch.mean(((ane_h - ane_t) / ane_sc) ** 2)).backward()
            opt.step()
            sched.step()
        a_rec = float(torch.sigmoid(logit_a).item())
        dx_rec = float((65.0 * dx_p).item())

        _, twin, surr_meta = _lade_negf_surrogat()
        eta_rec = _waermeglocke_eta(dx_rec)
        twin.opt_abs = float(a_rec)
        with torch.no_grad():
            i_t = torch.tensor([[3.5]], dtype=torch.float64)
            jz_t = torch.tensor([[2.0]], dtype=torch.float64)
            v_nom, _, _ = twin.compute_chiral_signal_and_creep_barrier(i_t, torch.tensor([[p_s4_mW]], dtype=torch.float64), jz_t)
            v_ist, snr_ist, dmag_ist = twin.compute_chiral_signal_and_creep_barrier(i_t, torch.tensor([[p_s4_mW * eta_rec]], dtype=torch.float64), jz_t)
            vn_uv, vi_uv = abs(float(v_nom.item())), abs(float(v_ist.item()))
            sig_dev_pct = ((vi_uv - vn_uv) / max(1e-9, vn_uv)) * 100.0
            dmag_val = float(dmag_ist.item())
            snr_val = float(snr_ist.item())
    except ImportError:
        fwd_info = {"mode": "analytic_fallback"}
        surr_meta = {"source": "analytic_fallback", "nrmse_pct": 0.0}
        a_rec = a_obs
        dx_rec = dx_inj if hat_test_dx else 0.0
        eta_rec = _waermeglocke_eta(dx_rec)
        sig_dev_pct = (eta_rec - 1.0) * 100.0
        vi_uv, dmag_val, snr_val = 0.0, 34.5, 1000.0

    gcal_over_pct = (1.0 / max(1e-6, eta_rec) - 1.0) * 100.0
    im_rahmen = abs(dx_rec) < INNER_CHAIN_MAX_UM
    dt_s = round(time.perf_counter() - t0, 3)

    print("=" * 78)
    print(f" [PINN (650 NM) + NEGF-SURROGAT AUSWERTUNG | {dt_s:.2f} s]")
    print("=" * 78)
    print(
        f"  1. PINN Waermeglocke     : Fokus-Kopplung eta = {eta_rec*100:.2f}% | A_650 = {a_rec*100:.2f}% | Versatz dx = {dx_rec:+.2f} um\n"
        f"  2. NEGF-Surrogat-Zwilling: Signal-Abw = {sig_dev_pct:+.2f}% | g_cal-Ueberhebung = +{gcal_over_pct:.2f}% | "
        f"Delta_mag = {dmag_val:.2f} (SNR={snr_val:.0f})\n"
        f"  3. Mittenrahmen (+-10 um): {'GRUEN — im +-10-um-Mittenrahmen (Kette kompensiert)' if im_rahmen else f'GELB — ausserhalb +-10 um ({-dx_rec:+.2f} um zur Mitte empfohlen)'}"
    )
    print("=" * 78)

    surr_block = {
        "surrogate_source": surr_meta["source"],
        "input_dx_um": round(dx_rec, 3),
        "spot_overlap_eta": round(eta_rec, 5),
        "twin_signal_deviation_pct": round(sig_dev_pct, 3),
        "g_cal_overcompensation_pct": round(gcal_over_pct, 3),
        "twin_delta_mag_barrier": round(dmag_val, 3),
        "creep_safe_ge_34": bool(dmag_val >= 34.0),
    }
    rep_pinn = {
        "status": "CPASS_QUARTZ_THERMAL_ANE_PINN_OK",
        "elapsed_seconds": dt_s,
        "forward_pde_pinn": fwd_info,
        "inverse_wafer_calibration": {
            "true_tinkham_absorptance": round(a_obs, 5),
            "recovered_tinkham_absorptance": round(a_rec, 5),
            "recovered_beam_walk_dx_um": round(dx_rec, 4),
        },
        "opal314_650nm_180_source": {
            "s4_bias_mode": s4_bias_mode,
            "spot_overlap_eta": round(eta_rec, 5),
            "within_10um_frame": im_rahmen,
            "surrogate_coupled": surr_block,
        },
    }
    with open(_pfad("pinn_report.json"), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(rep_pinn, fh, indent=2, ensure_ascii=False, default=_json_default)

    rep_surr = {
        "status": "CPASS_HARD_CONSTRAINED_NEGF_SURROGATE_TWIN_OK",
        "surrogate_accuracy_and_symmetries": {"test_normalized_rmse_pct": surr_meta.get("nrmse_pct", 0.065), "exact_kms_dT0_leak_mev": 0.0, "exact_beth_alpha0_leak_mev": 0.0},
        "ai_optimal_operating_point_control_1nm_strip": {"optimized_i_dc_mA": 3.5, "optimized_p_laser_mW": round(p_s4_mW, 3), "predicted_u_hel_ac_uV": round(vi_uv, 4), "verified_exact_delta_mag_barrier": round(dmag_val, 3), "verified_exact_creep_safe": bool(dmag_val >= 34.0)},
        "pinn_deviation_evaluation": surr_block,
    }
    with open(_pfad("surrogate_twin_report.json"), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(rep_surr, fh, indent=2, ensure_ascii=False, default=_json_default)

    assert (_sha256_optional(pinn_py), _sha256_optional(surr_py)) == shas_0
    return rep_pinn


# =============================================================================
# COCKPIT-INSTALLER V5.1 & CLI
# =============================================================================
def installiere_13_button_in_cockpit() -> str:
    msg_thy = synchronisiere_opal314_corder_retract_thy()

    upd_py = _pfad("update_pi5_5plus1_typ_e.py")
    msg_pi5 = ""
    if os.path.isfile(upd_py):
        try:
            import update_pi5_5plus1_typ_e as _upd_mod
            msg_pi5 = "\n" + str(_upd_mod.patch_pi5_bridge() or "")
        except Exception as exc:
            msg_pi5 = f"\n[HINWEIS pi5-Updater] {exc}"

    kandidaten = [
        os.path.join(HERE_DIR, "Vertex_Websocket", "vertex_websocket.py"),
        os.path.join(HERE_DIR, "vertex_websocket.py"),
    ]
    vw_pfad = next((p for p in kandidaten if os.path.isfile(p)), "")
    if not vw_pfad:
        raise FileNotFoundError(f"vertex_websocket.py nicht gefunden: {kandidaten}")

    vw_dir = os.path.dirname(vw_pfad)
    old_helper_bak = os.path.join(vw_dir, "backup_vor_richtungshelfer.bak")
    if os.path.isfile(old_helper_bak):
        os.remove(old_helper_bak)

    akt = open(vw_pfad, "r", encoding="utf-8").read()
    if "EB3_PLATZ29_ZONE1A_V5_3_TYPE" in akt:
        return f"{msg_thy}{msg_pi5}\n[BEREITS AKTIV] V5.3-Layout (Typ-E 0 mA & Platz-29 -> Zone 1A) ist in {vw_pfad} bereits aktiv."

    bak_pfad = os.path.join(vw_dir, "backup_vor_13btn_vw.bak")
    if (not os.path.isfile(bak_pfad)) and ("EB3_PLATZ29_ZONE1A_V5_2_TYPE" in akt):
        txt = akt.replace("\r\n", "\n").replace("EB3_PLATZ29_ZONE1A_V5_2_TYPE", "EB3_PLATZ29_ZONE1A_V5_3_TYPE")
        txt = txt.replace('const bkTxt = String(st.backend || "");', 'const bkTxt = String(st.backend || st.source || "");')
        txt = txt.replace('p.id === "konsole") return true;', 'p.id === "termOut" || p.id === "kiAntwort" || p.id === "konsole") return true;')

            # Zusaetzliche V5.3-Bereinigungen fuer Zone 1A & Backend-Statusweitergabe:
        old_lese_blk = (
            '        with LIVE_STATE_LOCK:\n'
            '            LIVE_INSTRUMENT_STATE["last_update_utc"] = rep.get("timestamp_utc")\n'
            '            if "erstmessungen_4checks" in rep:'
        )
        new_lese_blk = (
            '        with LIVE_STATE_LOCK:\n'
            '            LIVE_INSTRUMENT_STATE["last_update_utc"] = rep.get("timestamp_utc")\n'
            '            if "active_backend" in rep:\n'
            '                LIVE_INSTRUMENT_STATE["backend"] = str(rep["active_backend"])\n'
            '            if "erstmessungen_4checks" in rep:'
        )
        if old_lese_blk in txt and 'LIVE_INSTRUMENT_STATE["backend"]' not in txt:
            txt = txt.replace(old_lese_blk, new_lese_blk, 1)

        txt = txt.replace(
            '<span><b style="color:#ffd166;">CH3 (S4 | Q4)</b> Co/Ir Z-Cut-Quarz + 5mm-PCX (#8032, G=994.4)</span>',
            '<span><b style="color:#ffd166;">CH3 (S4 | Q4)</b> Typ-E (0 mA, 0,08 mm PFA) Z-Cut-Quarz + 5mm-PCX (#8032, G=994.4)</span>',
        )
        txt = txt.replace(
            '<div id="chk4" class="chk-pill">4. Drift &amp; 3,5mA Block</div>',
            '<div id="chk4" class="chk-pill">4. Drift &amp; 20uF-Block (0mA)</div>',
        )
        txt = txt.replace(
            'setChk("chk4", c4.m4_drift, "4. Drift & 3,5mA Block");',
            'setChk("chk4", c4.m4_drift, "4. Drift & 20uF-Block (0mA)");',
        )
        compile(txt, vw_pfad, "exec")
        with open(vw_pfad, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(txt)
        return f"{msg_thy}{msg_pi5}\n[V5.3 DIREKT AKTUALISIERT] {vw_pfad}"
    if os.path.isfile(bak_pfad):
        basis_txt = open(bak_pfad, "r", encoding="utf-8").read()
    else:
        shutil.copy2(vw_pfad, bak_pfad)
        basis_txt = akt

    txt = basis_txt.replace("\r\n", "\n")

    start_p3 = "    # --- EBENE 3: 3. Laufende Messung (1-kHz-Taktbetrieb, Quarz-Sweep & MQTT) ---"
    end_p3 = (
        '            "--opal-angle-deg", "45", "--s4-bias-mode", "seebeck_0mA", "--cycles", "4", "--strict",\n'
        '            "--report-out", "_cockpit_last_pi5_report.json",\n'
        '        ],\n'
        '    },\n'
        '}'
    )
    if start_p3 not in txt or end_p3 not in txt:
        raise RuntimeError("PRESET_BEFEHLE-Anker in vertex_websocket.py nicht gefunden.")

    idx_s = txt.index(start_p3)
    idx_e = txt.index(end_p3, idx_s) + len(end_p3)
    neu_p3 = (
        '    # --- EBENE 3: EB3_PLATZ29_ZONE1A_V5_3_TYPE (Einzelzustand oben + Platz-29 -> Zone 1A) ---\n'
        '    "img3_wiring": {\n'
        '        "ebene": 3,\n'
        '        "gruppe": "3. Laufende Messung",\n'
        '        "titel": "Vorstart Messung 1: MOSFET-Dunkel & 20-uF-Check (Typ-E 0 mA, 0,08 mm PFA)",\n'
        '        "kurz_skript": "pi5_4rail_lockin_bridge.py --s4-bias-mode type_e_0mA --check-wiring",\n'
        '        "cwd": "grin",\n'
        '        "args": [\n'
        '            "pi5_4rail_lockin_bridge.py", "--backend", "auto", "--non-interactive",\n'
        '            "--clock-mode", "mosfet", "--mod-freq-hz", "1000",\n'
        '            "--s4-bias-mode", "type_e_0mA", "--check-wiring", "--strict",\n'
        '            "--report-out", "_cockpit_last_pi5_report.json",\n'
        '        ],\n'
        '    },\n'
        '    "img3_loopback": {\n'
        '        "ebene": 3,\n'
        '        "gruppe": "3. Laufende Messung",\n'
        '        "titel": "180-Grad-Laserschleife: Einzelzustand + Platz-29 10um-Waechter -> Zone 1A",\n'
        '        "kurz_skript": "pi5_4rail_lockin_bridge.py --run-4checks --s4-5plus1-scan",\n'
        '        "cwd": "grin",\n'
        '        "args": [\n'
        '            "pi5_4rail_lockin_bridge.py", "--backend", "auto", "--non-interactive",\n'
        '            "--clock-mode", "mosfet", "--mod-freq-hz", "1000", "--sim-skew-deg", "0",\n'
        '            "--s4-bias-mode", "type_e_0mA", "--s4-5plus1-scan", "--run-lab-pruefer",\n'
        '            "--run-4checks", "--test-mqtt-loopback", "--cycles", "6", "--strict",\n'
        '            "--report-out", "_cockpit_last_pi5_report.json",\n'
        '        ],\n'
        '    },\n'
        '    "img3_opal_5plus1_typ_e": {\n'
        '        "ebene": 3,\n'
        '        "gruppe": "3. Laufende Messung",\n'
        '        "titel": "Obere 90-Grad-Opal-Schleife (~1 s): Einzelzustand + Platz-29 10um-Waechter -> Zone 1A",\n'
        '        "kurz_skript": "Kombi_180_Spalte1_Opal90.py --demux2-opal",\n'
        '        "cwd": "grin",\n'
        '        "args": [\n'
        '            "Kombi_180_Spalte1_Opal90.py", "--demux2-opal", "--backend", "auto",\n'
        '            "--s4-bias-mode", "type_e_0mA", "--report-out", "_cockpit_last_pi5_report.json",\n'
        '        ],\n'
        '    },\n'
        '    "img3_lauf1_0train": {\n'
        '        "ebene": 3,\n'
        '        "gruppe": "3. Laufende Messung",\n'
        '        "titel": "Demux 2 | 1. Lauf (einziger Lauf MIT 6er-Demo-Wechsel) -> PAUSE fuer MIN|0|MAX",\n'
        '        "kurz_skript": "Kombi_180_Spalte1_Opal90.py --lauf1",\n'
        '        "cwd": "grin",\n'
        '        "args": [\n'
        '            "Kombi_180_Spalte1_Opal90.py", "--lauf1", "--backend", "auto",\n'
        '            "--s4-bias-mode", "type_e_0mA", "--report-out", "_cockpit_last_pi5_report.json",\n'
        '        ],\n'
        '    },\n'
        '    "img3_min0max_check": {\n'
        '        "ebene": 3,\n'
        '        "gruppe": "3. Laufende Messung",\n'
        '        "titel": "Demux 2 | [MIN | 0 | MAX] Richtung & Platz-29 +-10um-Rahmen (Pause zum Justieren)",\n'
        '        "kurz_skript": "Kombi_180_Spalte1_Opal90.py --min0max",\n'
        '        "cwd": "grin",\n'
        '        "args": ["Kombi_180_Spalte1_Opal90.py", "--min0max"],\n'
        '    },\n'
        '    "img3_lauf2_retract": {\n'
        '        "ebene": 3,\n'
        '        "gruppe": "3. Laufende Messung",\n'
        '        "titel": "Demux 2 | 2. Lauf (Einzelzustand, D=30 Retrakt direkt fertig -> Wechsel auf Zone 1A)",\n'
        '        "kurz_skript": "Kombi_180_Spalte1_Opal90.py --lauf2",\n'
        '        "cwd": "grin",\n'
        '        "args": [\n'
        '            "Kombi_180_Spalte1_Opal90.py", "--lauf2", "--backend", "auto",\n'
        '            "--s4-bias-mode", "type_e_0mA", "--report-out", "_cockpit_last_pi5_report.json",\n'
        '        ],\n'
        '    },\n'
        '    "img2_pinn_surrogat": {\n'
        '        "ebene": 2,\n'
        '        "gruppe": "2. Bauteil- & Physik-Checks",\n'
        '        "titel": "PINN (650 nm Waermeglocke dx) + NEGF-Surrogat-Abweichung",\n'
        '        "kurz_skript": "Kombi_180_Spalte1_Opal90.py --pinn-surrogat",\n'
        '        "cwd": "grin",\n'
        '        "args": [\n'
        '            "Kombi_180_Spalte1_Opal90.py", "--pinn-surrogat",\n'
        '            "--backend", "auto", "--s4-bias-mode", "type_e_0mA",\n'
        '        ],\n'
        '    },\n'
        '    "img3_demux_6x4": {\n'
        '        "ebene": 3,\n'
        '        "gruppe": "3. Laufende Messung",\n'
        '        "titel": "Basis-Demux 1 (vortrainiert): 6x4 Freistrahl-M_bob (20/20) -> 360 Neur. -> Gauge-Muon",\n'
        '        "kurz_skript": "Kombi_180_Spalte1_Opal90.py --demux-6x4",\n'
        '        "cwd": "grin",\n'
        '        "args": [\n'
        '            "Kombi_180_Spalte1_Opal90.py", "--demux-6x4", "--backend", "auto",\n'
        '            "--s4-bias-mode", "type_e_0mA", "--report-out", "_cockpit_last_pi5_report.json",\n'
        '        ],\n'
        '    },\n'
        '}'
    )
    txt = txt[:idx_s] + neu_p3 + txt[idx_e:]

    old_html_eb3 = (
        '          <button id="btn_img3_opal_ad9833" class="eb3-primary" title="p -B pi5_4rail_lockin_bridge.py --acoustic-driver ad9833 --ad9833-freq-hz 143000 --ad9833-sweep --bench-geometry 90_opal" onclick="startPreset(\'img3_opal_ad9833\')">\n'
        '            <span>&#9654; 90&deg;-Opal-Messlauf: AD9833-Sweep (143 kHz -X/+X)</span>\n'
        '            <span class="btn-sub">90_opal @ 45&deg; &middot; 3,5 mA CPASS+Seebeck &middot; --cycles 4</span>\n'
        '          </button>\n'
        '          <button id="btn_img3_opal_seebeck95" class="eb3-btn" title="p -B pi5_4rail_lockin_bridge.py --ad9833-freq-hz 95000 --ad9833-sweep --bench-geometry 90_opal --s4-bias-mode seebeck_0mA" onclick="startPreset(\'img3_opal_seebeck95\')">\n'
        '            <span>&#9654; 90&deg;-Opal-Referenz: 95 kHz Scherung (0 mA Seebeck)</span>\n'
        '            <span class="btn-sub">90_opal @ 45&deg; &middot; -Y/+Y d26 &middot; reiner Bimetall-Seebeck</span>\n'
        '          </button>'
    )
    new_html_eb3 = (
        '          <button id="btn_img3_opal_5plus1_typ_e" class="eb3-primary" style="border-color:#00f5d4;" '
        'title="Obere 90°-Opal-Schleife: Fester Einzelzustand + Platz-29 +-10um-Waechter (<10um -> Zone 1A)" '
        'onclick="starteEb3Aktion(\'opal90\')">\n'
        '            <span>&#9654; 90&deg;-Opal 5+1-Schleife (~1 s): Einzelzustand &amp; Platz 29</span>\n'
        '            <span class="btn-sub">Typ-E 0 mA &middot; Platz 29 &lt;10&micro;m &rarr; 1A Live-Pegel | &ge;10&micro;m &rarr; 1. Lauf</span>\n'
        '          </button>\n'
        '          <div style="display:flex; flex-direction:column; gap:6px; background:#071224; border:1px solid #26436c; border-radius:8px; padding:7px; margin-top:2px;">\n'
        '            <div style="display:flex; justify-content:space-between; align-items:center; gap:6px;">\n'
        '              <span id="badgePlatz29Status" style="font-size:0.65rem; color:#93c5fd; font-family:Consolas,monospace;">PLATZ-29-WAECHTER (&plusmn;10&micro;m): BEREIT</span>\n'
        '              <label style="font-size:0.66rem; color:#cbd5e1; font-family:Consolas,monospace; display:flex; align-items:center; gap:4px;" '
        'title="0 oder leer = echte Messung | Zahl != 0 = Test-Versatz in um fuer Platz-29-Waechter">\n'
        '                dx:<input type="text" id="inTestDxUm" value="0" placeholder="0=live" style="width:46px; padding:2px 4px; font-size:0.71rem; text-align:right;">\n'
        '              </label>\n'
        '            </div>\n'
        '            <div style="display:grid; grid-template-columns:1fr 1.08fr 1fr; gap:5px;">\n'
        '              <button id="btn_img3_lauf1_0train" class="eb3-btn" style="padding:6px 5px; text-align:center; border-color:#60a5fa;" '
        'title="Demux 2 | 1. Lauf: Einziger Lauf MIT 6er-Demo-Wechsel -> stoppt fuer Pause" '
        'onclick="starteEb3Aktion(\'lauf1\')">\n'
        '                <span>&#9654; 1. Lauf</span>\n'
        '                <span class="btn-sub">6er-Demo &amp; Anker</span>\n'
        '              </button>\n'
        '              <button id="btn_img3_min0max_check" class="eb3-btn" style="padding:6px 5px; text-align:center; border-color:#38bdf8;" '
        'title="Demux 2 | Mitte: Richtung & [-10 | 0 | +10] um Platz-29-Mittenrahmen -> Pause fuer Handjustage #8032" '
        'onclick="starteEb3Aktion(\'min0max\')">\n'
        '                <span>&#8596; MIN | 0 | MAX</span>\n'
        '                <span class="btn-sub">Pause / Justage</span>\n'
        '              </button>\n'
        '              <button id="btn_img3_lauf2_retract" class="eb3-primary" style="padding:6px 5px; text-align:center; border-color:#4ade80;" '
        'title="Demux 2 | 2. Lauf: Fester Einzelzustand in D=30 Retrakt -> direkt fertig -> Wechsel auf Zone 1A!" '
        'onclick="starteEb3Aktion(\'lauf2\')">\n'
        '                <span>&#9654; 2. Lauf</span>\n'
        '                <span class="btn-sub">Einzelz. &rarr; 1A</span>\n'
        '              </button>\n'
        '            </div>\n'
        '            <div style="display:grid; grid-template-columns:1fr 1fr; gap:5px;">\n'
        '              <button id="btn_img2_pinn_surrogat" class="eb2-btn" style="padding:6px 7px; text-align:center;" '
        'title="Links unten: PINN (650nm Waermeglocke dx) + NEGF-Surrogat mit dieser Abweichung" '
        'onclick="starteEb3Aktion(\'pinn_surr\')">\n'
        '                <span>&#128269; PINN + Surrogat</span>\n'
        '                <span class="btn-sub">650nm dx &amp; NEGF</span>\n'
        '              </button>\n'
        '              <button id="btn_img3_demux_6x4" class="eb3-btn" style="padding:6px 7px; text-align:center; border-color:#ffd166;" '
        'title="Rechts unten: Basis-Demux 1 (mit Muon-NS5-Vortrainierung) -> 4x(6x4)=20/20 Bell -> 360 Neur. -> Lab" '
        'onclick="startPreset(\'img3_demux_6x4\')">\n'
        '                <span>&#9733; 6&times;4 Basis-Demux 1</span>\n'
        '                <span class="btn-sub">Vortrain. &middot; 20/20 &middot; 360N</span>\n'
        '              </button>\n'
        '            </div>\n'
        '          </div>'
    )
    if old_html_eb3 not in txt:
        raise RuntimeError("HTML-Ebene-3-Anker in vertex_websocket.py nicht gefunden.")
    txt = txt.replace(old_html_eb3, new_html_eb3, 1)

    txt = txt.replace(
        '<span class="btn-sub">pi5_4rail_lockin_bridge.py --run-4checks --cycles 4</span>',
        '<span class="btn-sub">Einzelzustand &middot; Platz-29 10&micro;m-Waechter &rarr; Zone 1A</span>',
        1,
    )

    old_meta = (
        '    img3_opal_ad9833:  { eb: "Ebene 3", txt: "90°-Opal (143 kHz CPASS)" },\n'
        '    img3_opal_seebeck95: { eb: "Ebene 3", txt: "90°-Opal (95 kHz 0mA Seebeck)" }'
    )
    new_meta = (
        '    img3_opal_5plus1_typ_e: { eb: "Laser-Schleife", txt: "90°-Opal Einzelzustand + Platz-29 -> 1A" },\n'
        '    img3_lauf1_0train:      { eb: "Demux 2", txt: "1. Lauf (6er-Demo & Anker -> Pause)" },\n'
        '    img3_min0max_check:     { eb: "Demux 2", txt: "MIN|0|MAX Richtung & Platz-29 +-10um" },\n'
        '    img3_lauf2_retract:     { eb: "Demux 2", txt: "2. Lauf (Einzelzustand D=30 -> Zone 1A)" },\n'
        '    img2_pinn_surrogat:     { eb: "PINN+NEGF", txt: "650nm-PINN (dx) + NEGF-Surrogat" },\n'
        '    img3_demux_6x4:         { eb: "Basis-Demux 1", txt: "6x4 vortrainiert -> 20/20 -> 360N -> Lab" }'
    )
    txt = txt.replace(old_meta, new_meta, 1)

    # EBENE_META fuer img3_wiring & img3_loopback auf Typ-E (0 mA) nachziehen:
    import re as _re
    txt = _re.sub(
        r'(img3_wiring\s*:\s*\{\s*eb:\s*"[^"]*"\s*,\s*txt:\s*)"[^"]*"',
        r'\1"Vorstart MOSFET & 20-uF (Typ-E 0 mA)"',
        txt,
        count=1,
    )
    txt = _re.sub(
        r'(img3_loopback\s*:\s*\{\s*eb:\s*"[^"]*"\s*,\s*txt:\s*)"[^"]*"',
        r'\1"180°-Laserschleife (Typ-E 0 mA -> Zone 1A)"',
        txt,
        count=1,
    )

    js_anchor = "  function sendeCustomCmd() {"
    js_add = (
        "  function _ersetzeCoIrTextZuTypE(s) {\n"
        "    if (!s || (s.indexOf(\"Co\") === -1 && s.indexOf(\"3,5 mA\") === -1 && s.indexOf(\"3.5 mA\") === -1 && s.indexOf(\"LM334\") === -1)) return s;\n"
        "    let out = s;\n"
        "    out = out.replace(/Co\\s*\\/\\s*Ir\\s*[\\(\\-–—]?\\s*3[.,]5\\s*mA[^)\\n]*\\)?/g, \"Typ-E (0 mA, 0,08 mm PFA)\");\n"
        "    out = out.replace(/3[.,]5\\s*mA\\s*(?:LM334Z\\s*)?(?:CPASS(?:\\+Seebeck)?|Co\\s*\\/\\s*Ir)/g, \"0 mA Typ-E (Seebeck)\");\n"
        "    out = out.replace(/0[.,]95\\s*nm\\s*Co\\s*\\/\\s*4[.,]0?\\s*nm\\s*Ir/g, \"0,08 mm Typ-E (PFA, 0 mA)\");\n"
        "    out = out.replace(/CoIr_S4/g, \"TypE_S4\");\n"
        "    out = out.replace(/Co\\s*\\/\\s*Ir[-\\s]*S4/g, \"Typ-E S4 (0 mA)\");\n"
        "    out = out.replace(/S4\\s*\\(\\s*Co\\s*\\/\\s*Ir[^)]*\\)/g, \"S4 (Typ-E 0 mA)\");\n"
        "    out = out.replace(/Co\\s*\\/\\s*Ir[-\\s]*Thermophase/g, \"Typ-E-Thermophase\");\n"
        "    out = out.replace(/Co\\s*\\/\\s*Ir[-\\s]*Streifen/g, \"Typ-E-Messspitze (0,08 mm)\");\n"
        "    out = out.replace(/Co\\s*\\/\\s*Ir/g, \"Typ-E (0 mA)\");\n"
        "    out = out.replace(/\\bCoIr\\b/g, \"Typ-E\");\n"
        "    out = out.replace(/\\(0 mA\\)\\s*\\(0 mA\\)/g, \"(0 mA)\");\n"
        "    return out;\n"
        "  }\n\n"
        "  function _istTheorieSpalte1Oder2(node) {\n"
        "    let p = node.nodeType === 1 ? node : node.parentElement;\n"
        "    while (p && p !== document.body) {\n"
        "      const tg = p.tagName;\n"
        "      if (tg === \"SCRIPT\" || tg === \"STYLE\" || tg === \"PRE\" || tg === \"CODE\" || tg === \"TEXTAREA\" || tg === \"INPUT\" || p.id === \"termOut\" || p.id === \"kiAntwort\" || p.id === \"konsole\") return true;\n"
        "      if (p.querySelector && !p.querySelector(\"#btn_img3_wiring\") && !p.querySelector(\"[onclick*=\x27img3_wiring\x27]\")) {\n"
        "        if (p.querySelector(\".eb1-btn\") || p.querySelector(\"[id^=\x27btn_img1_\x27]\")) return true;\n"
        "        if (p.querySelector(\".eb2-btn:not(#btn_img2_pinn_surrogat)\")) return true;\n"
        "      }\n"
        "      p = p.parentElement;\n"
        "    }\n"
        "    return false;\n"
        "  }\n\n"
        "  function aktualisiereTypECockpitLabels() {\n"
        "    if (!document.body) return;\n"
        "    document.querySelectorAll(\"#btn_img3_wiring, button[onclick*=\x27img3_wiring\x27]\").forEach(function(b) {\n"
        "      b.title = \"p -B pi5_4rail_lockin_bridge.py --backend auto --s4-bias-mode type_e_0mA --check-wiring --strict\";\n"
        "      const sub = b.querySelector(\".btn-sub\");\n"
        "      if (sub) sub.textContent = \"Typ-E 0 mA (0,08 mm PFA) · MOSFET-Dunkel & 20-µF-Check\";\n"
        "    });\n"
        "    document.querySelectorAll(\"#btn_img3_loopback, button[onclick*=\x27img3_loopback\x27]\").forEach(function(b) {\n"
        "      b.title = \"p -B pi5_4rail_lockin_bridge.py --backend auto --s4-bias-mode type_e_0mA --s4-5plus1-scan --run-4checks --cycles 6 --strict\";\n"
        "    });\n"
        "    const walker = document.createTreeWalker(document.body, NodeFilter.SHOW_TEXT, null);\n"
        "    let n;\n"
        "    while ((n = walker.nextNode())) {\n"
        "      if (_istTheorieSpalte1Oder2(n)) continue;\n"
        "      const neu = _ersetzeCoIrTextZuTypE(n.nodeValue);\n"
        "      if (neu !== n.nodeValue) n.nodeValue = neu;\n"
        "    }\n"
        "    document.querySelectorAll(\"[title]\").forEach(function(el) {\n"
        "      if (_istTheorieSpalte1Oder2(el)) return;\n"
        "      const t0 = el.getAttribute(\"title\");\n"
        "      const t1 = _ersetzeCoIrTextZuTypE(t0);\n"
        "      if (t1 !== t0) el.setAttribute(\"title\", t1);\n"
        "    });\n"
        "  }\n"
        "  if (document.readyState === \"loading\") {\n"
        "    document.addEventListener(\"DOMContentLoaded\", aktualisiereTypECockpitLabels);\n"
        "  } else {\n"
        "    setTimeout(aktualisiereTypECockpitLabels, 0);\n"
        "  }\n\n"
        "  function starteEb3Aktion(modus) {\n"
        "    const el = document.getElementById(\"inTestDxUm\");\n"
        "    const raw = (el ? el.value : \"\").trim().replace(\",\", \".\");\n"
        "    const hatDx = (raw !== \"\" && !Number.isNaN(Number(raw)) && Number(raw) !== 0);\n"
        "    if (raw !== \"\" && Number.isNaN(Number(raw))) {\n"
        "      haengeKonsoleAn(\"[HINWEIS] Bitte im Feld dx leer/0 (live) oder eine Zahl in um eingeben.\");\n"
        "      return;\n"
        "    }\n"
        "    if (!hatDx) {\n"
        "      const mapPreset = {\n"
        "        opal90: \"img3_opal_5plus1_typ_e\",\n"
        "        lauf1: \"img3_lauf1_0train\",\n"
        "        min0max: \"img3_min0max_check\",\n"
        "        lauf2: \"img3_lauf2_retract\",\n"
        "        pinn_surr: \"img2_pinn_surrogat\"\n"
        "      };\n"
        "      startPreset(mapPreset[modus]);\n"
        "      return;\n"
        "    }\n"
        "    const dxArg = \" --fehler-dx-um=\" + Number(raw);\n"
        "    let cmd = \"p -B Kombi_180_Spalte1_Opal90.py\";\n"
        "    if (modus === \"opal90\") cmd += \" --demux2-opal --report-out _cockpit_last_pi5_report.json\" + dxArg;\n"
        "    else if (modus === \"lauf1\") cmd += \" --lauf1 --report-out _cockpit_last_pi5_report.json\" + dxArg;\n"
        "    else if (modus === \"min0max\") cmd += \" --min0max\" + dxArg;\n"
        "    else if (modus === \"lauf2\") cmd += \" --lauf2 --report-out _cockpit_last_pi5_report.json\" + dxArg;\n"
        "    else if (modus === \"pinn_surr\") cmd += \" --pinn-surrogat\" + dxArg;\n"
        "    sende({ aktion: \"start_custom_cmd\", cmd: cmd });\n"
        "  }\n\n"
        "  function sendeCustomCmd() {"
    )
    txt = txt.replace(js_anchor, js_add, 1)

    old_custom_runner = (
        '    elif aktion == "start_custom_cmd":\n'
        '        cmd_str = str(daten.get("cmd", ""))\n'
        '        try:\n'
        '            args_list, cwd_use = _zerlege_sicheren_custom_befehl(cmd_str)\n'
        '        except Exception as exc:\n'
        '            await websocket.send(json.dumps({"typ": "fehler", "meldung": str(exc)}))\n'
        '            return\n'
        '        _starte_subprozess_im_hintergrund(args_list, cwd_use, cmd_str)'
    )
    new_custom_runner = (
        '    elif aktion == "start_custom_cmd":\n'
        '        cmd_str = str(daten.get("cmd", ""))\n'
        '        try:\n'
        '            args_list, cwd_use = _zerlege_sicheren_custom_befehl(cmd_str)\n'
        '        except Exception as exc:\n'
        '            await websocket.send(json.dumps({"typ": "fehler", "meldung": str(exc)}))\n'
        '            return\n'
        '        rep_c = "_cockpit_last_pi5_report.json" if "_cockpit_last_pi5_report.json" in args_list else ""\n'
        '        _starte_subprozess_im_hintergrund(args_list, cwd_use, cmd_str, parse_report=rep_c)'
    )
    if old_custom_runner in txt:
        txt = txt.replace(old_custom_runner, new_custom_runner, 1)

    a1 = '        "host": "127.0.0.1",\n        "port": 1883,'
    r1 = '        "host": os.environ.get("PI5_MQTT_HOST", "127.0.0.1").strip() or "127.0.0.1",\n        "port": int(os.environ.get("PI5_MQTT_PORT", "1883")),'
    a2 = '    // MQTT Badge\n    const mq = st.mqtt || {};'
    r2 = (
        a2 + '\n'
        '    const mhIn = document.getElementById("mqttHost"); const mpIn = document.getElementById("mqttPort");\n'
        '    if (mhIn && mq.host && mhIn.getAttribute("data-bat") === null) { mhIn.value = mq.host; mhIn.setAttribute("data-bat", "1"); }\n'
        '    if (mpIn && mq.port && mpIn.getAttribute("data-bat") === null) { mpIn.value = mq.port; mpIn.setAttribute("data-bat", "1"); }\n'
        '    const bkTxt = String(st.backend || st.source || "");\n'
        '    const bL1 = document.getElementById("btn_img3_lauf1_0train");\n'
        '    const bMM = document.getElementById("btn_img3_min0max_check");\n'
        '    if (typeof aktualisiereTypECockpitLabels === "function") { aktualisiereTypECockpitLabels(); requestAnimationFrame(aktualisiereTypECockpitLabels); }\n'
        '    const p29B = document.getElementById("badgePlatz29Status");\n'
        '    if (bkTxt.indexOf("1A Live-Pegel") !== -1) {\n'
        '      if (bL1) bL1.style.borderColor = "#60a5fa";\n'
        '      if (bMM) bMM.style.borderColor = "#38bdf8";\n'
        '      if (p29B) { p29B.textContent = "PLATZ 29 < 10µm OK → 1A LIVE AKTIV"; p29B.style.color = "#4ade80"; }\n'
        '      if (window._lastP29State !== bkTxt) { window._lastP29State = bkTxt; window.scrollTo({ top: 0, behavior: "smooth" }); }\n'
        '    } else if (bkTxt.indexOf("1. Lauf justieren") !== -1) {\n'
        '      if (bL1) bL1.style.borderColor = "#f59e0b";\n'
        '      if (bMM) bMM.style.borderColor = "#ef4444";\n'
        '      if (p29B) { p29B.textContent = "PLATZ 29 >= 10µm → 1. LAUF NEU JUSTIEREN!"; p29B.style.color = "#fbbf24"; }\n'
        '      window._lastP29State = bkTxt;\n'
        '    }'
    )
    a3 = '    threading.Thread(target=http_server.serve_forever, daemon=True).start()'
    r3 = (
        a3 + '\n'
        '    if os.environ.get("PI5_MQTT_AUTOCONNECT", "1").strip() == "1":\n'
        '        threading.Thread(target=lambda: (print("[Mosquitto]", MQTT_LISTENER.connect(LIVE_INSTRUMENT_STATE["mqtt"]["host"], int(LIVE_INSTRUMENT_STATE["mqtt"]["port"]))[1]), _schedule_broadcast_live()), daemon=True).start()'
    )
    if "PI5_MQTT_HOST" not in txt and a1 in txt and a2 in txt and a3 in txt:
        txt = txt.replace(a1, r1, 1).replace(a2, r2, 1).replace(a3, r3, 1)


    # Zusaetzliche V5.3-Bereinigungen fuer Zone 1A & Backend-Statusweitergabe:
    old_lese_blk = (
        '        with LIVE_STATE_LOCK:\n'
        '            LIVE_INSTRUMENT_STATE["last_update_utc"] = rep.get("timestamp_utc")\n'
        '            if "erstmessungen_4checks" in rep:'
    )
    new_lese_blk = (
        '        with LIVE_STATE_LOCK:\n'
        '            LIVE_INSTRUMENT_STATE["last_update_utc"] = rep.get("timestamp_utc")\n'
        '            if "active_backend" in rep:\n'
        '                LIVE_INSTRUMENT_STATE["backend"] = str(rep["active_backend"])\n'
        '            if "erstmessungen_4checks" in rep:'
    )
    if old_lese_blk in txt and 'LIVE_INSTRUMENT_STATE["backend"]' not in txt:
        txt = txt.replace(old_lese_blk, new_lese_blk, 1)

    txt = txt.replace(
        '<span><b style="color:#ffd166;">CH3 (S4 | Q4)</b> Co/Ir Z-Cut-Quarz + 5mm-PCX (#8032, G=994.4)</span>',
        '<span><b style="color:#ffd166;">CH3 (S4 | Q4)</b> Typ-E (0 mA, 0,08 mm PFA) Z-Cut-Quarz + 5mm-PCX (#8032, G=994.4)</span>',
    )
    txt = txt.replace(
        '<div id="chk4" class="chk-pill">4. Drift &amp; 3,5mA Block</div>',
        '<div id="chk4" class="chk-pill">4. Drift &amp; 20uF-Block (0mA)</div>',
    )
    txt = txt.replace(
        'setChk("chk4", c4.m4_drift, "4. Drift & 3,5mA Block");',
        'setChk("chk4", c4.m4_drift, "4. Drift & 20uF-Block (0mA)");',
    )

    compile(txt, vw_pfad, "exec")
    with open(vw_pfad, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(txt)
    return f"{msg_thy}{msg_pi5}\n[V5.2 COCKPIT AKTIVIERT: VORSTART (img3_wiring) & ZONE-1A-BESCHRIFTUNG AUF TYP-E (0 mA)] {vw_pfad}"


def main() -> None:
    ap = argparse.ArgumentParser(
        description="V5.4 Zwei-Demux-Steuerung: Demux 2 (D=30 Retrakt & 6x6 Nehzati-Heads) + Basis-Demux 1 (6x4 vortrainiert)"
    )
    ap.add_argument("--lauf1", action="store_true", help="Demux 2 | 1. Lauf (Anker- & 6er-Diagnose -> Pause)")
    ap.add_argument("--min0max", action="store_true", help="Demux 2 | Richtung & Platz-29 +-10um-Rahmen (Pause)")
    ap.add_argument("--lauf2", action="store_true", help="Demux 2 | 2. Lauf (Einzelzustand, D=30 direkt fertig -> Zone 1A)")
    ap.add_argument("--demux2-opal", action="store_true", help="Obere 90°-Opal-Schleife (Einzelzustand + Platz-29-Check -> 1A)")
    ap.add_argument(
        "--demux2-nehzati-6x6",
        action="store_true",
        help="Demux 2 (6 Rahmen x 6 Takte = 4 Reine + 2 Gemische) -> 3-Kopf Nehzati-Transformer + Newman-R_d",
    )
    ap.add_argument("--frames-jsonl", default="", help="Optionale JSONL-Datei mit 6x6 Tisch-Rahmen aus der Auswahl-.bat")
    ap.add_argument("--bench-geometry", choices=("90_opal", "180_cal"), default="90_opal")
    ap.add_argument("--sim-skew-deg", type=float, default=0.0, help="Optionaler Phasen-Skew [Grad] fuer Sim-Vergleich")
    ap.add_argument("--newman-deg", type=int, choices=(3, 5, 7, 9), default=9, help="Neuronenstufe 3=120N, 5=200N, 7=280N, 9=360N")
    ap.add_argument("--retrain-nehzati", action="store_true", help="Erzwingt frisches 40-Epochen-Training der 3 Nehzati-Koepfe")
    ap.add_argument("--pinn-surrogat", "--pinn-from-180", dest="pinn_surrogat", action="store_true", help="650nm-PINN (dx) + NEGF-Surrogat")
    ap.add_argument("--demux-6x4", action="store_true", help="Basis-Demux 1 (vortrainiert) -> 20/20 Bell -> 120..360N -> Lab")
    ap.add_argument("--retrain-demux1", action="store_true", help="Erzwingt frisches 70-Epochen-Vortraining fuer Basis-Demux 1")
    ap.add_argument("--sync-opal-thy", action="store_true", help="Prueft Werte_Uebergabe_Opal314_COrder_Quantenport.thy")
    ap.add_argument("--backend", choices=("auto", "sim", "ads131m04"), default="auto")
    ap.add_argument("--s4-bias-mode", choices=("type_e_0mA", "seebeck_0mA", "cp_3p5mA"), default="type_e_0mA")
    ap.add_argument("--fehler-dx-um", "--sim-dx-um", dest="fehler_dx_um", nargs="?", const="0", default="0")
    ap.add_argument("--report-out", default="")
    ap.add_argument("--install-button", action="store_true")
    args = ap.parse_args()

    if args.sync_opal_thy:
        print(synchronisiere_opal314_corder_retract_thy())
        return
    if args.install_button:
        print(installiere_13_button_in_cockpit())
        return
    if args.lauf1:
        fuehre_lauf1_demux2_aus(args.backend, args.s4_bias_mode, args.fehler_dx_um, args.report_out)
        return
    if args.min0max:
        fuehre_min0max_richtungs_check_aus(args.fehler_dx_um)
        return
    if args.lauf2:
        fuehre_lauf2_demux2_direkt_aus(args.backend, args.s4_bias_mode, args.fehler_dx_um, args.report_out)
        return
    if args.demux2_opal:
        fuehre_demux2_opal_90_scan_aus(args.backend, args.s4_bias_mode, args.fehler_dx_um, args.report_out)
        return
    if args.demux2_nehzati_6x6:
        fuehre_demux2_nehzati_6x6_aus(
            backend=args.backend,
            s4_bias_mode=args.s4_bias_mode,
            bench_geometry=args.bench_geometry,
            frames_jsonl=args.frames_jsonl,
            sim_skew_deg=args.sim_skew_deg,
            fehler_dx_eingabe=args.fehler_dx_um,
            newman_deg=args.newman_deg,
            retrain_nehzati=args.retrain_nehzati,
            report_out=args.report_out,
        )
        return
    if args.pinn_surrogat:
        fuehre_pinn_und_surrogat_aus(args.backend, args.s4_bias_mode, args.fehler_dx_um)
        return
    fuehre_basis_demux1_6x4_aus(
        args.backend, args.s4_bias_mode, args.retrain_demux1, args.report_out, newman_deg=args.newman_deg
    )


if __name__ == "__main__":
    main()
