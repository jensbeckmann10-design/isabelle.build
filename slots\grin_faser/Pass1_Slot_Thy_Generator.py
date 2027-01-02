#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
PASS-1 ISABELLE-.THY-GENERATOR (AUSGELAGERT AUS TENSOR_RAHMEN_CHECK.PY)
Datei: Pass1_Slot_Thy_Generator.py

Nutzt direkt Planck.loese_exaktes_farkas_zertifikat (ohne Solver-Duplikation)
auf den gecachten Pass-1-Läufen aus Spintronic.py:
  1. Heydemann-Steckplätze (kobalt_50c, kryo_80k, dunkelfenster) in reinem ASCII
  2. Exakte rationale Fidelity-Gate-Koeffizienten (e_cpass_raw [uV/m]) aus Pass 1
=============================================================================
"""

import argparse
import importlib.util
import os
import sys
from fractions import Fraction
import numpy as np


SLOT_PROFILES = {
    "kobalt_50c": {
        "sp_slot": "kobalt_50c",
        "suffix": "Kobalt_50C",
        "tool_id": "vertex_heydemann_kobalt_50c",
        "window": "pulse",
    },
    "kryo_80k": {
        "sp_slot": "kryo_80K",
        "suffix": "Kryo_80K",
        "tool_id": "vertex_heydemann_kryo_80k",
        "window": "pulse",
    },
    "dunkelfenster": {
        "sp_slot": "dunkelfenster",
        "suffix": "Dunkelfenster",
        "tool_id": "vertex_heydemann_dunkelfenster",
        "window": "dark",
    },
}


def _lade_modul(name, datei):
    basis = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    for d in (basis, os.getcwd(), os.path.dirname(basis)):
        pfad = os.path.join(os.path.abspath(d), datei)
        if os.path.isfile(pfad):
            if name in sys.modules:
                return sys.modules[name]
            spec = importlib.util.spec_from_file_location(name, pfad)
            mod = importlib.util.module_from_spec(spec)
            sys.modules[name] = mod
            spec.loader.exec_module(mod)
            return mod
    raise FileNotFoundError(f"{datei} nicht im Suchpfad gefunden.")


def _fmt_isa_frac(f: Fraction, atom: bool = False) -> str:
    if f.denominator == 1:
        if f.numerator < 0:
            return f"(- {abs(f.numerator)})" if atom else f"- {abs(f.numerator)}"
        return f"{f.numerator}"
    if f.numerator < 0:
        s = f"- ({abs(f.numerator)} / {f.denominator})"
        return f"({s})" if atom else s
    s = f"{f.numerator} / {f.denominator}"
    return f"({s})" if atom else s


def _fmt_fid_atom(f: Fraction) -> str:
    if f.denominator == 1:
        return f"(- {abs(f.numerator)})" if f.numerator < 0 else f"{f.numerator}"
    if f.numerator < 0:
        return f"(- {abs(f.numerator)} / {f.denominator})"
    return f"({f.numerator} / {f.denominator})"


def _fmt_fid_rhs(f: Fraction) -> str:
    if f.denominator == 1:
        return f"- {abs(f.numerator)}" if f.numerator < 0 else f"{f.numerator}"
    if f.numerator < 0:
        return f"- ({abs(f.numerator)} / {f.denominator})"
    return f"{f.numerator} / {f.denominator}"


def berechne_fidelity_ec_raw_farkas_q(slot_key="kobalt_50c"):
    """Löst das exakte 4-Punkt-Farkas-LP auf u = tau - 5 in [-3/2, +3/2] (du = 3/20)."""
    sp_mod = _lade_modul("Spintronic", "Spintronic.py")
    pl_mod = _lade_modul("Planck", "Planck.py")
    cfg = sp_mod.hole_slot_regler(SLOT_PROFILES.get(slot_key, {}).get("sp_slot", slot_key))
    res = sp_mod.lade_oder_berechne_simulation(cfg, use_cache=True)
    sig = res["signals"]
    tf = float(sig["T_FRONT"])
    idx_21 = [int(round((tf + 3.50 + k * 0.15) / 0.01)) for k in range(21)]

    # Exakte Zeitskala u = -3/2 + k*(3/20) passend zu Werte_Uebergabe_Fidelity_Gate.thy
    u_grid = [Fraction(-3, 2) + k * Fraction(3, 20) for k in range(21)]
    ys = [Fraction(int(round(float(sig["e_cpass_raw"][i]) * 1e9)), 1000) for i in idx_21]

    M_rows, rhs_vals, meta = [], [], []
    for k, (uf, yf) in enumerate(zip(u_grid, ys)):
        M_rows.append([Fraction(1), uf, uf * uf]); rhs_vals.append(yf); meta.append((k, +1, uf, yf))
        M_rows.append([Fraction(-1), -uf, -(uf * uf)]); rhs_vals.append(-yf); meta.append((k, -1, uf, yf))

    c_opt, eps_opt, wit = pl_mod.loese_exaktes_farkas_zertifikat(M_rows, rhs_vals)
    witnesses = sorted(
        [(y_w, meta[r_i]) for r_i, y_w in wit],
        key=lambda it: (it[1][0], -it[1][1]),
    )
    return {
        "slot": slot_key,
        "c0": c_opt[0],
        "c1": c_opt[1],
        "c2": c_opt[2],
        "eps": eps_opt,
        "u_21": u_grid,
        "ys_21": ys,
        "witnesses": witnesses,
    }


def aktualisiere_fidelity_gate_thy(subslot_dir=os.path.join("slots", "fidelity_gate")):
    """
    Aktualisiert chirurgisch NUR Abschnitt 1 in Werte_Uebergabe_Fidelity_Gate.thy
    (Abschnitte 2-6 bleiben im Original erhalten) und zieht die 2 eps-Zeilen in
    Vertex_Slot_Fidelity_Gate.thy synchron nach (reines 7-Bit-ASCII).
    """
    import re

    fid = berechne_fidelity_ec_raw_farkas_q("kobalt_50c")
    c0, c1, c2, eps = fid["c0"], fid["c1"], fid["c2"], fid["eps"]
    witnesses = fid["witnesses"]

    assert len(witnesses) == 4, f"Erwartet 4 Farkas-Zeugen, erhalten: {len(witnesses)}"
    assert c0 > 6 and c2 < 0 and Fraction(0, 1) < eps < Fraction(1, 10), (
        f"Scheitel-Schranken verletzt: c0={c0}, c2={c2}, eps={eps}"
    )

    pfad_ueb = os.path.join(subslot_dir, "Werte_Uebergabe_Fidelity_Gate.thy")
    pfad_vtx = os.path.join(subslot_dir, "Vertex_Slot_Fidelity_Gate.thy")
    with open(pfad_ueb, "r", encoding="utf-8") as fh:
        ueb_orig = fh.read()

    m_start = "(* --- 1. 4-Punkt-Farkas-Minimax-Zertifikat auf e_cpass_raw [uV/m] ---"
    m_end = "(* --- 2. Rohkanal- vs. Boxcar-9-Signaltreue"
    i0 = ueb_orig.find(m_start)
    i1 = ueb_orig.find(m_end)
    if i0 < 0 or i1 < 0 or i1 <= i0:
        raise RuntimeError("Abschnitts-Marker 1/2 in Werte_Uebergabe_Fidelity_Gate.thy nicht gefunden!")

    primal_lines = []
    for k, (uf, yf) in enumerate(zip(fid["u_21"], fid["ys_21"])):
        u_s, y_s = _fmt_fid_atom(uf), _fmt_fid_atom(yf)
        kw_hi = "shows" if k == 0 else "    and"
        primal_lines.append(
            f'  {kw_hi} "{y_s} - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c {u_s} \\<le> eps_fg_kobalt_50c"'
        )
        primal_lines.append(
            f'    and "- eps_fg_kobalt_50c \\<le> {y_s} - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c {u_s}"'
        )

    assm_lines, y_lets, f_lines = [], [], []
    a0_t, a1_t, a2_t, rhs_t, wit_kommentar = [], [], [], [], []
    for j, (y_w, (k_i, sgn, uf, yf)) in enumerate(witnesses):
        u_s, y_s = _fmt_fid_atom(uf), _fmt_fid_atom(yf)
        kw = "assumes" if j == 0 else "    and"
        y_lets.append(f'  let ?y{j} = "{_fmt_fid_rhs(y_w)} :: real"')
        if sgn == 1:
            lbl, Pol = f"h_k{k_i}_ober", "ober "
            assm_lines.append(f'  {kw} {lbl}: "{y_s} - drift_poly c0 c1 c2 {u_s} \\<le> eps"')
            a0_s, a1_s, a2_s, r_s = "1", u_s, f"({u_s} ^ 2)", y_s
            iff_rule = "dark_upper_slack_iff[symmetric]"
        else:
            lbl, Pol = f"h_k{k_i}_unter", "unter"
            assm_lines.append(f'  {kw} {lbl}: "- eps \\<le> {y_s} - drift_poly c0 c1 c2 {u_s}"')
            a0_s, a1_s, a2_s, r_s = "(- 1)", f"(- {u_s})", f"(- ({u_s} ^ 2))", f"(- {y_s})"
            iff_rule = "dark_lower_slack_iff[symmetric]"
        a0_t.append(a0_s); a1_t.append(a1_s); a2_t.append(a2_s); rhs_t.append(r_s)
        f_lines.append(
            f'  have f{j}: "0 \\<le> lp_row_slack {a0_s} {a1_s} {a2_s} {r_s} c0 c1 c2 eps"\n'
            f'    using {lbl} unfolding {iff_rule} .'
        )
        wit_kommentar.append(
            f"     j={j} | k={k_i:2d} | u={_fmt_fid_rhs(uf):6s} | {Pol} | y_dat={_fmt_fid_rhs(yf):9s} | y{j} = {_fmt_fid_rhs(y_w)}"
        )

    hm0_s = " + ".join(f"?y{j} * {a0_t[j]}" for j in range(4))
    hm1_s = " + ".join(f"?y{j} * {a1_t[j]}" for j in range(4))
    hm2_s = f"?y0 * {a2_t[0]} + ?y1 * {a2_t[1]}\n     + ?y2 * {a2_t[2]} + ?y3 * {a2_t[3]}"
    dual_s = f"?y0 * {rhs_t[0]} + ?y1 * {rhs_t[1]}\n     + ?y2 * {rhs_t[2]} + ?y3 * {rhs_t[3]}"

    sec1_neu = "\n".join([
        "(* --- 1. 4-Punkt-Farkas-Minimax-Zertifikat auf e_cpass_raw [uV/m] ---",
        "   21 Scheitel-Stuetzstellen tau in [3.50, 6.50] s (u = tau - 5 in [-3/2, 3/2],",
        "   du = 3/20 s) des leckfreien ISHE-Rohkanals e_cpass_raw aus Spintronic.py:",
        f"     c0 = {_fmt_fid_rhs(c0)}, c1 = {_fmt_fid_rhs(c1)}, c2 = {_fmt_fid_rhs(c2)},",
        f"     eps = {_fmt_fid_rhs(eps)} (~ {float(eps):.6f} uV/m).",
        "   Aktive 4-Punkt-Farkas-Alternante:",
        *wit_kommentar[:-1],
        wit_kommentar[-1] + " *)",
        "",
        f'definition c0_fg_kobalt_50c :: real where "c0_fg_kobalt_50c = {_fmt_fid_rhs(c0)}"',
        f'definition c1_fg_kobalt_50c :: real where "c1_fg_kobalt_50c = {_fmt_fid_rhs(c1)}"',
        f'definition c2_fg_kobalt_50c :: real where "c2_fg_kobalt_50c = {_fmt_fid_rhs(c2)}"',
        f'definition eps_fg_kobalt_50c :: real where "eps_fg_kobalt_50c = {_fmt_fid_rhs(eps)}"',
        "",
        "definition reg_fg_lp_kobalt_50c :: lp_kalib_register where",
        '  "reg_fg_lp_kobalt_50c = \\<lparr>',
        "     reg_c0  = c0_fg_kobalt_50c,",
        "     reg_c1  = c1_fg_kobalt_50c,",
        "     reg_c2  = c2_fg_kobalt_50c,",
        '     reg_eps = eps_fg_kobalt_50c \\<rparr>"',
        "",
        "lemma fg_kobalt_50c_ecpass_primal_42rows:",
        *primal_lines,
        "  unfolding drift_poly_def c0_fg_kobalt_50c_def c1_fg_kobalt_50c_def",
        "            c2_fg_kobalt_50c_def eps_fg_kobalt_50c_def",
        "  by (simp_all add: power2_eq_square)",
        "",
        "lemma fg_kobalt_50c_ecpass_farkas_optimal:",
        "  fixes c0 c1 c2 eps :: real",
        *assm_lines,
        '  shows "eps_fg_kobalt_50c \\<le> eps"',
        "proof -",
        *y_lets,
        "",
        *f_lines,
        "",
        '  have hy0: "0 \\<le> ?y0" by simp',
        '  have hy1: "0 \\<le> ?y1" by simp',
        '  have hy2: "0 \\<le> ?y2" by simp',
        '  have hy3: "0 \\<le> ?y3" by simp',
        "",
        f'  have hm0: "{hm0_s} = 0"\n    by simp',
        f'  have hm1: "{hm1_s} = 0"\n    by simp',
        f'  have hm2:\n    "{hm2_s} = 0"\n    by (simp add: power2_eq_square)',
        '  have hnorm: "?y0 + ?y1 + ?y2 + ?y3 = 1"\n    by simp',
        "",
        f'  have dual_bound:\n    "{dual_s} \\<le> eps"\n'
        "    by (rule farkas_4pt_weak_duality[OF hy0 hy1 hy2 hy3 hm0 hm1 hm2 hnorm f0 f1 f2 f3])",
        f'  have rhs_eq:\n    "{dual_s} = eps_fg_kobalt_50c"\n'
        "    unfolding eps_fg_kobalt_50c_def by simp",
        '  show "eps_fg_kobalt_50c \\<le> eps"',
        "    using dual_bound unfolding rhs_eq .",
        "qed",
        "",
        "lemma fg_kobalt_50c_scheitel_bounds:",
        '  shows "6 < c0_fg_kobalt_50c"',
        '    and "c2_fg_kobalt_50c < 0"',
        '    and "0 < eps_fg_kobalt_50c"',
        '    and "eps_fg_kobalt_50c < 1 / 10"',
        "  unfolding c0_fg_kobalt_50c_def c2_fg_kobalt_50c_def eps_fg_kobalt_50c_def",
        "  by simp_all",
        "",
        "",
    ])

    ueb_neu = ueb_orig[:i0] + sec1_neu + ueb_orig[i1:]
    assert all(ord(ch) < 128 for ch in ueb_neu), "Nicht-ASCII in Werte_Uebergabe_Fidelity_Gate.thy!"
    with open(pfad_ueb, "w", encoding="utf-8") as fh:
        fh.write(ueb_neu)

    if os.path.isfile(pfad_vtx):
        with open(pfad_vtx, "r", encoding="utf-8") as fh:
            vtx_orig = fh.read()
        vtx_neu, n_rep = re.subn(
            r"out_fg_lp_eps OUTPUT_CERT = \d+\s*/\s*\d+",
            f"out_fg_lp_eps OUTPUT_CERT = {_fmt_fid_rhs(eps)}",
            vtx_orig,
        )
        assert n_rep == 2 and all(ord(ch) < 128 for ch in vtx_neu)
        with open(pfad_vtx, "w", encoding="utf-8") as fh:
            fh.write(vtx_neu)

    return {
        "c0": _fmt_fid_rhs(c0),
        "c1": _fmt_fid_rhs(c1),
        "c2": _fmt_fid_rhs(c2),
        "eps": _fmt_fid_rhs(eps),
        "files": (pfad_ueb, pfad_vtx),
    }

def generiere_heydemann_slot_thy(slot_key, slots_dir="slots", scale=100, write_vertex=False):
    key = slot_key.lower()
    if key not in SLOT_PROFILES:
        raise ValueError(f"Unbekannter Slot '{slot_key}'. Verfuegbar: {sorted(SLOT_PROFILES.keys())}")

    sp_mod = _lade_modul("Spintronic", "Spintronic.py")
    pl_mod = _lade_modul("Planck", "Planck.py")
    prof = SLOT_PROFILES[key]
    cfg = sp_mod.hole_slot_regler(prof["sp_slot"])
    mat_props = sp_mod.MATERIAL_PROPERTIES[cfg["material_typ"]]

    res_sim = sp_mod.lade_oder_berechne_simulation(cfg, use_cache=True)
    res_135 = sp_mod.lade_oder_berechne_simulation({**cfg, "theta_pol_deg": 135.0}, use_cache=True)
    sig, sig_135 = res_sim["signals"], res_135["signals"]

    assert res_sim["temperatur"] < mat_props["t_melt"]
    if cfg["material_typ"] == "Supraleiter" and cfg["ambient_temp"] + 273.15 < 92.0:
        assert res_sim["temperatur"] + 273.15 < 92.0
    assert float(np.max(np.abs(sig["u_cpass_sig"] + sig_135["u_cpass_sig"]))) < 1e-15

    t_front = float(sig["T_FRONT"])
    if prof["window"] == "pulse":
        idxs = [int(round((t_front + 3.50 + k * 0.15) / 0.01)) for k in range(21)]
    else:
        idxs = [int(round((t_front + 10.10 + k * 0.09) / 0.01)) for k in range(21)]

    fit_float = sp_mod.kalibriere_heydemann_ellipse(
        np.array([sig["lissajous_I"][i] for i in idxs], dtype=float),
        np.array([sig["lissajous_Q"][i] for i in idxs], dtype=float),
    )
    uv_fracs = [
        (Fraction(int(round(sig["lissajous_I"][i] * scale)), scale),
         Fraction(int(round(sig["lissajous_Q"][i] * scale)), scale))
        for i in idxs
    ]
    ist_kreis = (
        abs(-fit_float["coeffs"][1] - 1.0) < 1e-9
        and all(abs(fit_float["coeffs"][m]) < 1e-9 for m in (2, 3, 4))
    )

    suf = prof["suffix"]
    thy_ueb = f"Werte_Uebergabe_{suf}"
    thy_vtx = f"Vertex_Heydemann_Slot_{suf}"

    if ist_kreis:
        radii_sq = [u * u + v * v for u, v in uv_fracs]
        c0 = (max(radii_sq) + min(radii_sq)) / 2
        c1, c2, c3, c4 = Fraction(-1), Fraction(0), Fraction(0), Fraction(0)
        eps = (max(radii_sq) - min(radii_sq)) / 2
        witnesses, disc_floor = None, 4
    else:
        M_rows, rhs_vals, exact_rows = [], [], []
        for k_i, (u, v) in enumerate(uv_fracs):
            for sgn in (+1, -1):
                row = [Fraction(sgn), sgn * v * v, sgn * u * v, sgn * u, sgn * v]
                rhs = sgn * u * u
                M_rows.append(row); rhs_vals.append(rhs)
                exact_rows.append((sgn, k_i, *row, rhs))
        c_sol, eps, wit_raw = pl_mod.loese_exaktes_farkas_zertifikat(M_rows, rhs_vals)
        c0, c1, c2, c3, c4 = c_sol
        assert len(wit_raw) == 6
        witnesses = sorted(
            [(y_w, exact_rows[r_i]) for r_i, y_w in wit_raw],
            key=lambda item: (item[1][1], -item[1][0]),
        )
        disc_exact = 4 * (-c1) - (c2 ** 2)
        disc_floor = int(disc_exact.numerator // disc_exact.denominator)
        assert c0 > 0 and disc_exact > 0 and (-c1) > 1 and c2 != 0

    pt_lines = [
        f'  {"shows" if i == 0 else "  and"} "heyd_pt_ok reg_{key} {_fmt_isa_frac(u_f, True)} {_fmt_isa_frac(v_f, True)}"'
        for i, (u_f, v_f) in enumerate(uv_fracs)
    ]

    if not ist_kreis:
        assm_lines, y_args, dual_terms = [], [], []
        for j, (y_w, row_w) in enumerate(witnesses):
            _, _, a0, a1, a2, a3, a4, rhs = row_w
            kw = "assumes" if j == 0 else "    and"
            assm_lines.append(
                f'  {kw} hf{j}: "0 \\<le> heyd_lin_slack {_fmt_isa_frac(a0, True)} {_fmt_isa_frac(a1, True)} '
                f'{_fmt_isa_frac(a2, True)} {_fmt_isa_frac(a3, True)} {_fmt_isa_frac(a4, True)} '
                f'{_fmt_isa_frac(rhs, True)} c0 c1 c2 c3 c4 eps"'
            )
            y_args.append(f'"{_fmt_isa_frac(y_w, False)}"')
            dual_terms.append(f"{_fmt_isa_frac(y_w, True)} * {_fmt_isa_frac(rhs, True)}")
        dual_sum_str = "\n     + ".join(dual_terms)
        tail_block = (
            f"lemma {key}_farkas_minimax_optimal:\n  fixes c0 c1 c2 c3 c4 eps :: real\n"
            f"{chr(10).join(assm_lines)}\n  shows \"eps_{key} \\<le> eps\"\nproof -\n"
            f"  have h_dual:\n    \"{dual_sum_str} \\<le> eps\"\n"
            f"    by (rule farkas_6pt_heydemann_weak_duality[\n          of {' '.join(y_args)},\n"
            f"          OF _ _ _ _ _ _ _ _ _ _ _ _ hf0 hf1 hf2 hf3 hf4 hf5],\n        simp_all)\n"
            f"  have h_eq:\n    \"{dual_sum_str} = eps_{key}\"\n    unfolding eps_{key}_def by simp\n"
            f"  show ?thesis\n    using h_dual unfolding h_eq .\nqed\n\n"
            f"lemma {key}_bridge_guards:\n  shows \"0 < reg_enc_c0 reg_{key}\"\n"
            f"    and \"0 < heyd_disc reg_{key}\"\n    and \"{disc_floor} < heyd_disc reg_{key}\"\n"
            f"    and \"1 < - reg_enc_c1 reg_{key}\"\n    and \"reg_enc_c2 reg_{key} \\<noteq> 0\"\n"
            f"  unfolding reg_{key}_def heyd_disc_def c0_{key}_def c1_{key}_def c2_{key}_def\n"
            f"  by (simp_all add: power2_eq_square)"
        )
    else:
        tail_block = (
            f"lemma {key}_circle_identities:\n  shows \"0 < reg_enc_c0 reg_{key}\"\n"
            f"    and \"- reg_enc_c1 reg_{key} = 1\"\n    and \"reg_enc_c2 reg_{key} = 0\"\n"
            f"    and \"reg_enc_c3 reg_{key} = 0\"\n    and \"reg_enc_c4 reg_{key} = 0\"\n"
            f"  unfolding reg_{key}_def c0_{key}_def c1_{key}_def c2_{key}_def c3_{key}_def c4_{key}_def\n"
            f"  by simp_all"
        )

    ueb_lines = [
        f"theory {thy_ueb}",
        "  imports Chiral_Magneto_Suite.Heydemann_Inversion_Bridge",
        "begin",
        "",
        f'definition c0_{key} :: real where "c0_{key} = {_fmt_isa_frac(c0, False)}"',
        f'definition c1_{key} :: real where "c1_{key} = {_fmt_isa_frac(c1, False)}"',
        f'definition c2_{key} :: real where "c2_{key} = {_fmt_isa_frac(c2, False)}"',
        f'definition c3_{key} :: real where "c3_{key} = {_fmt_isa_frac(c3, False)}"',
        f'definition c4_{key} :: real where "c4_{key} = {_fmt_isa_frac(c4, False)}"',
        f'definition eps_{key} :: real where "eps_{key} = {_fmt_isa_frac(eps, False)}"',
        "",
        f"definition reg_{key} :: enc_kalib_register where",
        f'  "reg_{key} = \\<lparr>',
        f"     reg_enc_c0  = c0_{key}, reg_enc_c1 = c1_{key}, reg_enc_c2 = c2_{key},",
        f'     reg_enc_c3  = c3_{key}, reg_enc_c4 = c4_{key}, reg_enc_eps = eps_{key} \\<rparr>"',
        "",
        'definition heyd_pt_ok :: "enc_kalib_register \\<Rightarrow> real \\<Rightarrow> real \\<Rightarrow> bool" where',
        '  "heyd_pt_ok reg u v =',
        "     (abs (u ^ 2 - (reg_enc_c0 reg + (reg_enc_c1 reg) * (v ^ 2)",
        "                    + (reg_enc_c2 reg) * u * v + (reg_enc_c3 reg) * u + (reg_enc_c4 reg) * v))",
        '      \\<le> reg_enc_eps reg)"',
        "",
        f"lemma {key}_primal_21pts:",
        *pt_lines,
        f"  unfolding heyd_pt_ok_def reg_{key}_def c0_{key}_def c1_{key}_def c2_{key}_def c3_{key}_def c4_{key}_def eps_{key}_def",
        "  by (simp_all add: power2_eq_square)",
        "",
        tail_block,
        "",
        "end",
        "",
    ]
    ueb_src = "\n".join(ueb_lines)
    assert all(ord(ch) < 128 for ch in ueb_src), "Nicht-ASCII in Schicht 2 entdeckt!"

    os.makedirs(slots_dir, exist_ok=True)
    pfad_ueb = os.path.join(slots_dir, f"{thy_ueb}.thy")
    pfad_vtx = os.path.join(slots_dir, f"{thy_vtx}.thy")
    with open(pfad_ueb, "w", encoding="utf-8") as fh:
        fh.write(ueb_src)

    return {
        "slot": key,
        "regime": "Referenzkreis" if ist_kreis else "Aktive Bilayer-Ellipse",
        "c0": f"{c0.numerator}/{c0.denominator}",
        "c1": f"{c1.numerator}/{c1.denominator}",
        "eps": f"{eps.numerator}/{eps.denominator}",
        "files": (pfad_ueb, pfad_vtx if write_vertex else "(Schicht 3 statisch geschuetzt)"),
    }


def main():
    parser = argparse.ArgumentParser(description="Ausgelagerter Pass-1-Schicht-2-.thy-Generator")
    parser.add_argument("--slot", default="", help="kobalt_50c | kryo_80k | dunkelfenster")
    parser.add_argument("--all-slots", action="store_true", help="Schreibt Schicht-2-Uebergaben fuer alle 3 Heydemann-Slots")
    parser.add_argument("--slots-dir", default="slots", help="Zielverzeichnis fuer Schicht-2-.thy")
    parser.add_argument("--show-fidelity", action="store_true", help="Gibt das aktuelle 4-Punkt-Farkas-Zertifikat fuer Fidelity_Gate aus")
    parser.add_argument("--update-fidelity", action="store_true", help="Synchronisiert Abschnitt 1 in Fidelity_Gate (.thy)")
    args = parser.parse_args()

    if args.update_fidelity:
        f_info = aktualisiere_fidelity_gate_thy()
        print(f"[FIDELITY THY SYNC OK] eps={f_info['eps']} uV/m -> {f_info['files'][0]}, {f_info['files'][1]}")

    if args.show_fidelity:
        fid = berechne_fidelity_ec_raw_farkas_q("kobalt_50c")
        print(
            f"[FIDELITY PASS 1] c0={fid['c0']} | c1={fid['c1']} | c2={fid['c2']} | "
            f"eps={fid['eps']} uV/m ({float(fid['eps']):.5f} uV/m)"
        )

    ziel = list(SLOT_PROFILES.keys()) if args.all_slots else ([args.slot] if args.slot else [])
    for sk in ziel:
        info = generiere_heydemann_slot_thy(sk, slots_dir=args.slots_dir)
        print(f"[PASS-1 THY OK] {info['slot']:14s} | eps={info['eps']} -> {info['files'][0]}")


if __name__ == "__main__":
    main()
