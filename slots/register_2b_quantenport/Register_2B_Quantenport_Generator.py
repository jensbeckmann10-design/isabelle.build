#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
32x32-REGISTER <-> CPASS-TEIL-2B <-> DREHIMPULS-QUANTENPORT GENERATOR & GATE
Datei: Register_2B_Quantenport_Generator.py

Kompakter Schicht-2-Generator & Schicht-3-Python-Vertex ohne Code-Duplikation:
  - CarbonSymnqubits.py : 5-Qubit-Einbettung sd_4_1 (32x32 <-> 4x4 + 3 Zuschauer)
  - Planck.py & Spinmodul.py : CPASS Teil 2B (polfreie 1D-Dyson-Resolvente fuer
    +-zeeman) & Baustein 1 (Phononendrehimpuls I_ph = I_s -> J_L,ph = J_L,s)
  - Zertifikats-Loeser.py (Fallback Planck.py) : Exaktes Farkas-LP mit eps_col
    (e_i=0 Beth-Nullpunkt + e_i=1 Minimax) fuer die SAM/OAM-Portaufteilung
  - Werte_Uebergabe_Fidelity_Gate.thy : Synchronisierte Kobalt-50C-Anker (T_L, T_R)
=============================================================================
"""

import argparse
import contextlib
from fractions import Fraction
import hashlib
import importlib.util
import io
import os
import re
import sys
import sympy as sp_sym


def _sha256(pfad: str) -> str:
    h = hashlib.sha256()
    with open(pfad, "rb") as fb:
        for chunk in iter(lambda: fb.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _lade_modul(name: str, kandidaten: tuple, silent: bool = False):
    basis = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    suchpfade = (basis, os.getcwd(), os.path.dirname(basis), os.path.join(basis, "slots"))
    for d in suchpfade:
        for datei in kandidaten:
            pfad = os.path.join(os.path.abspath(d), datei)
            if os.path.isfile(pfad):
                if name in sys.modules:
                    return sys.modules[name], os.path.abspath(pfad)
                spec = importlib.util.spec_from_file_location(name, pfad)
                mod = importlib.util.module_from_spec(spec)
                sys.modules[name] = mod
                with (contextlib.redirect_stdout(io.StringIO()) if silent else contextlib.nullcontext()):
                    spec.loader.exec_module(mod)
                return mod, os.path.abspath(pfad)
    raise FileNotFoundError(f"Keines der Module {kandidaten} in {suchpfade} gefunden.")


def _fmt_q(f: Fraction, atom: bool = False) -> str:
    if f.denominator == 1:
        s = f"- {abs(f.numerator)}" if f.numerator < 0 else f"{f.numerator}"
        return f"({s})" if (atom and f.numerator < 0) else s
    s = f"- ({abs(f.numerator)} / {f.denominator})" if f.numerator < 0 else f"{f.numerator} / {f.denominator}"
    return f"({s})" if atom else s


def _lese_fidelity_anker() -> dict:
    anker = {"T_L": Fraction(6463, 20), "T_R": Fraction(8863, 20), "eps_fg": Fraction(1299, 14000)}
    basis = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    for p in (
        os.path.join(basis, "slots", "fidelity_gate", "Werte_Uebergabe_Fidelity_Gate.thy"),
        os.path.join(os.path.dirname(basis), "slots", "fidelity_gate", "Werte_Uebergabe_Fidelity_Gate.thy"),
        os.path.join(basis, "Werte_Uebergabe_Fidelity_Gate.thy"),
    ):
        if os.path.isfile(p):
            m = re.search(r"eps_fg_kobalt_50c\s*=\s*(\d+)\s*/\s*(\d+)", open(p, encoding="utf-8").read())
            if m:
                anker["eps_fg"] = Fraction(int(m.group(1)), int(m.group(2)))
            break
    return anker


def pruefe_und_berechne_register_2b_port() -> dict:
    sm, sm_pfad = _lade_modul("Spinmodul", ("Spinmodul.py",))
    pl, pl_pfad = _lade_modul("Planck", ("Planck.py",))
    zl, _ = _lade_modul("Zertifikats_Loeser", ("Zertifikats-Löser.py", "Planck.py"))
    cs, _ = _lade_modul("CarbonSymnqubits", ("CarbonSymnqubits.py",), silent=True)
    sm_sha0, pl_sha0 = _sha256(sm_pfad), _sha256(pl_pfad)

    # 1. CarbonSymnqubits (sd_4_1): 32x32 <-> 4x4 Bijektion & Protokoll-Zeuge 18 -> 26
    loc_5q = cs.SuperdenseTensorLocaleN(axis_A=4, axis_B=1, nqubits=5)
    ab_idx = lambda i: 2 * (int(i) & 1) + ((int(i) >> 3) & 1)
    sp_idx = lambda i: 4 * ((int(i) >> 4) & 1) + 2 * ((int(i) >> 2) & 1) + ((int(i) >> 1) & 1)
    comp = lambda r, s: (((s >> 2) & 1) << 4) | ((r & 1) << 3) | (((s >> 1) & 1) << 2) | ((s & 1) << 1) | ((r >> 1) & 1)
    assert all(comp(ab_idx(i), sp_idx(i)) == i for i in range(32))
    assert comp(0, 5) == 18 and comp(1, 5) == 26
    M4 = sp_sym.Matrix(4, 4, lambda r, c: 5 * int(r) - 3 * int(c) + 2)
    assert loc_5q.AB(M4) == sp_sym.Matrix(32, 32, lambda i, j: M4[ab_idx(i), ab_idx(j)] if sp_idx(i) == sp_idx(j) else 0)
    ket18 = sp_sym.zeros(32, 1); ket18[18] = 1
    assert (sp_sym.simplify(loc_5q.protocol_op(0, 1)) * ket18)[26] == 1

    # 2. CPASS Teil 2B: Polfreie 1D-Dyson-Resolvente fuer Spin-Zuschauer q0 in {0, 1} (+-zeeman)
    t_hop_q, ed_q, dz_q = Fraction(23023, 25), Fraction(-135, 1), Fraction(7, 80)
    ceil_up = Fraction(1, 1) / ((t_hop_q - abs(ed_q - Fraction(1, 2) * dz_q)) ** 2)
    ceil_dn = Fraction(1, 1) / ((t_hop_q - abs(ed_q + Fraction(1, 2) * dz_q)) ** 2)
    assert ceil_up == Fraction(800, 628701) ** 2 and ceil_dn == Fraction(800, 628771) ** 2
    g2_in_vals, g2_out_vals = {}, {}
    for sgn, cq in ((+1, ceil_up), (-1, ceil_dn)):
        im_in = pl.im_sigma_ph_born(20.0, 15.0, 36.2, 323.15, 443.15, W_mev=5.0, t_hop_mev=float(t_hop_q))
        _, gam_in, g2_in = pl.tight_binding_1d_lead_and_dyson(20.0, float(t_hop_q), float(ed_q), float(dz_q), im_in, spin=sgn)
        _, gam_o, g2_o = pl.tight_binding_1d_lead_and_dyson(-144.8, float(t_hop_q), float(ed_q), float(dz_q), 0.0, spin=sgn)
        assert gam_in > 0.0 and g2_in > 0.0
        assert gam_o == 0.0 and 0.0 < g2_o <= float(cq) * (1.0 + 1e-15)
        g2_in_vals[sgn], g2_out_vals[sgn] = g2_in, g2_o

    # 3. Phononendrehimpuls (I_ph = I_s) -> Landauer-Quantenport & SAM/OAM-Farkas-LP (eps_col)
    fid = _lese_fidelity_anker()
    kobalt = pl.KOBALT_BILAYER_REFERENZ
    T_back, T_front = float(fid["T_L"]), float(fid["T_R"])
    _, l_sd = sm.berechne_spin_diffusions_skalierung(kobalt, 0.1, sigma_aktuell=1.2e7, d_film=10e-9, cluster_coverage=0.5)
    T_L_j, T_R_j, _ = sm.berechne_kapitza_grenzflaechen_temperaturen(
        T_front, T_back, 0.1, l_sd, kobalt, ist_iridium_staub=True, cluster_coverage=0.5,
        d_ci=500e-9, k_sub_solid=1.2e7 * T_back * 2.44e-8,
    )
    base_reg = {
        "d1_val": 0.1, "diam_val": 0.3, "lambda_val": 0.1, "theta_deg": 45.0,
        "theta_pol_deg": 45.0, "oam_ell": 1, "ambient_temp": 50.0,
        "gas_typ": "Iridium-Staub", "gas_pressure_pa": 2.0, "d_film_nm": 10.0, "d_ci_nm": 500.0,
    }
    al_oam = sm.berechne_effektives_alpha_aus_reglern({**base_reg, "oam_ell": 1, "sam_sigma": 0.0}, kobalt)
    al_sam = sm.berechne_effektives_alpha_aus_reglern({**base_reg, "oam_ell": 0, "sam_sigma": 1.0}, kobalt)
    al_par = sm.berechne_effektives_alpha_aus_reglern({**base_reg, "oam_ell": 1, "sam_sigma": 1.0}, kobalt)
    assert abs(al_oam - al_sam) < 1e-14 and abs((al_oam + al_sam) - al_par) < 1e-14

    sol = sm.CPASS_NEGF_Solver(
        kobalt, alpha_kopplung=1.0, b_field_tesla=1.5, temp_celsius=0.5 * (T_L_j + T_R_j) - 273.15,
        aspect_ratio=10e-9 / 0.3, n_grid=201, d_film_m=10e-9, d_ci_m=500e-9, cluster_coverage=0.5,
    )
    s3_grid = [Fraction(-1) + k * Fraction(1, 4) for k in range(9)]
    ys_ka, max_ph_spin_err = [], 0.0
    for s3 in s3_grid:
        al = sm.berechne_effektives_alpha_aus_reglern({**base_reg, "sam_sigma": float(s3)}, kobalt)
        sol.aktualisiere_betriebspunkt(b_field_tesla=1.5, temp_celsius=0.5 * (T_L_j + T_R_j) - 273.15, alpha_neu=al, cluster_coverage=0.5)
        res = sol.loese_selbstkonsistentes_system(T_L=T_L_j, T_R=T_R_j, mu_L=15.0, ed_shift=-135.0)
        hel = 0.0 if (1.0 + float(s3)) == 0.0 else 1.0
        p_ph = sm.berechne_quantenport_landauer_bruecke(res["I_ph_mev"], sol.d_atomic, 1.0, hel, True)
        p_el = sm.berechne_quantenport_landauer_bruecke(res["I_s_mev"], sol.d_atomic, 1.0, hel, True)
        assert hel == 0.0 or p_ph["rel_port_abw"] < 1e-15
        max_ph_spin_err = max(max_ph_spin_err, abs(p_ph["J_L_py"] - p_el["J_L_py"]), res["conservation_res"])
        ys_ka.append(Fraction(int(round(p_ph["j_spin_landauer_G0"])), 1000))
    assert max_ph_spin_err < 1e-17

    M_rows = [[Fraction(1), Fraction(-1)], [Fraction(-1), Fraction(1)]]
    rhs_vals, eps_col = [Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]
    meta = [("beth", Fraction(-1), Fraction(0)), ("beth", Fraction(-1), Fraction(0))]
    for s3f, yf in zip(s3_grid, ys_ka):
        M_rows += [[Fraction(1), s3f], [Fraction(-1), -s3f]]
        rhs_vals += [yf, -yf]
        eps_col += [Fraction(1), Fraction(1)]
        meta += [("upper", s3f, yf), ("lower", s3f, yf)]

    c_opt, eps_opt, wit = zl.loese_exaktes_farkas_zertifikat(M_rows, rhs_vals, eps_col=eps_col)
    assert c_opt[0] == c_opt[1] and len(wit) == 3 and Fraction(0) < eps_opt < Fraction(1, 10)

    # 4. Schicht-3-Python-Vertex-Spiegelung (OUTPUT_CERT & execute_task auf 32x32)
    j_par_q = 2 * c_opt[0]
    U4 = sp_sym.diag(j_par_q, 0, 0, -j_par_q)
    W4 = sp_sym.Matrix([[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]])
    U32, W32 = loc_5q.AB(U4), loc_5q.AB(W4)
    Spec8 = sp_sym.eye(8) * sp_sym.Rational(1, 8)
    mk_rho32 = lambda r4: sp_sym.Matrix(32, 32, lambda i, j: r4[ab_idx(i), ab_idx(j)] * Spec8[sp_idx(i), sp_idx(j)])
    rho_psi_p = mk_rho32(sp_sym.Matrix([[0, 0, 0, 0], [0, 1, 1, 0], [0, 1, 1, 0], [0, 0, 0, 0]]) * sp_sym.Rational(1, 2))
    rho_psi_m = mk_rho32(sp_sym.Matrix([[0, 0, 0, 0], [0, 1, -1, 0], [0, -1, 1, 0], [0, 0, 0, 0]]) * sp_sym.Rational(1, 2))
    rho_phi_p = mk_rho32(sp_sym.Matrix([[1, 0, 0, 1], [0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 1]]) * sp_sym.Rational(1, 2))
    rho_mix_b = mk_rho32(sp_sym.diag(0, sp_sym.Rational(1, 2), sp_sym.Rational(1, 2), 0))
    assert (rho_psi_p * U32 * U32).trace() == 0
    assert (rho_phi_p * U32 * U32).trace() == sp_sym.Rational(j_par_q.numerator, j_par_q.denominator) ** 2 > 1_000_000
    assert (rho_psi_p * W32).trace() == 1 and (rho_psi_m * W32).trace() == -1 and (rho_mix_b * W32).trace() == 0
    assert _sha256(sm_pfad) == sm_sha0 and _sha256(pl_pfad) == pl_sha0

    return {
        "tool_id": "vertex_register_2b_quantenport_kobalt_50c",
        "spinmodul_sha256": sm_sha0, "fidelity_anker": fid,
        "t_hop_q": t_hop_q, "ed_q": ed_q, "dz_q": dz_q,
        "g2_in_vals": g2_in_vals, "g2_out_vals": g2_out_vals,
        "s3_grid": s3_grid, "ys_ka": ys_ka,
        "c0_oam": c_opt[0], "c1_sam": c_opt[1], "eps_so": eps_opt,
        "M_rows": M_rows, "rhs_vals": rhs_vals, "eps_col": eps_col,
        "witnesses": wit, "meta": meta, "max_ph_spin_err": max_ph_spin_err,
    }


def schreibe_register_2b_quantenport_thy(
    ziel_pfad: str = os.path.join("slots", "register_2b_quantenport", "Werte_Uebergabe_Register_2B_Quantenport.thy")
) -> dict:
    d = pruefe_und_berechne_register_2b_port()
    c0_s, c1_s, eps_s = _fmt_q(d["c0_oam"]), _fmt_q(d["c1_sam"]), _fmt_q(d["eps_so"])

    primal = ['  shows "c0_so_oam_ka - c1_so_sam_ka = 0"']
    for s3f, yf in zip(d["s3_grid"], d["ys_ka"]):
        s3_a, y_a = _fmt_q(s3f, True), _fmt_q(yf, True)
        primal.append(f'    and "{y_a} - so_port_lin c0_so_oam_ka c1_so_sam_ka {s3_a} \\<le> eps_so_port_ka"')
        primal.append(f'    and "- eps_so_port_ka \\<le> {y_a} - so_port_lin c0_so_oam_ka c1_so_sam_ka {s3_a}"')

    assms, y_lets, y_nn, hfs = [], [], [], []
    a0_t, a1_t, ei_t, rh_t = [], [], [], []
    for j, (r_i, y_w) in enumerate(d["witnesses"]):
        kw = "assumes" if j == 0 else "    and"
        a0_s, a1_s = _fmt_q(d["M_rows"][r_i][0], True), _fmt_q(d["M_rows"][r_i][1], True)
        ei_s, rh_s = _fmt_q(d["eps_col"][r_i], True), _fmt_q(d["rhs_vals"][r_i], True)
        kind, s3f, yf = d["meta"][r_i]
        a0_t.append(a0_s); a1_t.append(a1_s); ei_t.append(ei_s); rh_t.append(rh_s)
        y_lets.append(f'  let ?y{j} = "{_fmt_q(y_w)} :: real"')
        y_nn.append(f'  have hy{j}: "0 \\<le> ?y{j}" by simp')
        if kind == "beth":
            assms.append(f'  {kw} hw{j}: "c0 - c1 = 0"')
            beth_rhs = "c0 - c1" if d["M_rows"][r_i][0] > 0 else "- (c0 - c1)"
            hfs.append(
                f'  have hf{j}_eq: "so_lp_slack {a0_s} {a1_s} {ei_s} {rh_s} c0 c1 eps = {beth_rhs}"\n'
                f'    unfolding so_lp_slack_def by (simp add: algebra_simps)\n'
                f'  have hf{j}: "0 \\<le> so_lp_slack {a0_s} {a1_s} {ei_s} {rh_s} c0 c1 eps"\n'
                f'    using hw{j} unfolding hf{j}_eq by linarith'
            )
        else:
            s3_a, y_a = _fmt_q(s3f, True), _fmt_q(yf, True)
            if kind == "upper":
                cond = f"{y_a} - so_port_lin c0 c1 {s3_a} \\<le> eps"
                slack_rhs = f"eps - ({y_a} - so_port_lin c0 c1 {s3_a})"
            else:
                cond = f"- eps \\<le> {y_a} - so_port_lin c0 c1 {s3_a}"
                slack_rhs = f"({y_a} - so_port_lin c0 c1 {s3_a}) + eps"
            assms.append(f'  {kw} hw{j}: "{cond}"')
            hfs.append(
                f'  have hf{j}_eq: "so_lp_slack {a0_s} {a1_s} {ei_s} {rh_s} c0 c1 eps = {slack_rhs}"\n'
                f'    unfolding so_lp_slack_def so_port_lin_def by (simp add: algebra_simps)\n'
                f'  have hf{j}: "0 \\<le> so_lp_slack {a0_s} {a1_s} {ei_s} {rh_s} c0 c1 eps"\n'
                f'    using hw{j} unfolding hf{j}_eq by linarith'
            )

    hm0_s = " + ".join(f"?y{j} * {a0_t[j]}" for j in range(3))
    hm1_s = " + ".join(f"?y{j} * {a1_t[j]}" for j in range(3))
    he_s = " + ".join(f"?y{j} * {ei_t[j]}" for j in range(3))
    dual_s = " + ".join(f"?y{j} * {rh_t[j]}" for j in range(3))
    sum32_s = " + ".join(f"f {k}" for k in range(32))

    thy_src = f"""theory Werte_Uebergabe_Register_2B_Quantenport
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Werte_Uebergabe_Fidelity_Gate
    Drehimpuls_Quantenport_Bridge
    Beth_Qudit_Tomographie_Bridge
begin

(* =========================================================================
   SCHICHT 2: 32x32-REGISTER (CARBONSYMNQUBITS sd_4_1) <-> CPASS TEIL 2B
   <-> PHONONEN-/LANDAUER-DREHIMPULSPORT & SAM/OAM-AUFTEILUNG
   Generiert durch Register_2B_Quantenport_Generator.py (reines 7-Bit-ASCII).
   ========================================================================= *)

(* --- 1. 32x32 <-> 4x4 Register-Reduktion (sd_4_1: Alice=q4/OAM, Bob=q1/SAM) --- *)

type_synonym mat8_real = "nat \\<Rightarrow> nat \\<Rightarrow> real"
type_synonym mat32_real = "nat \\<Rightarrow> nat \\<Rightarrow> real"

definition sum8_idx :: "(nat \\<Rightarrow> real) \\<Rightarrow> real" where
  "sum8_idx f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7"

definition sum32_idx :: "(nat \\<Rightarrow> real) \\<Rightarrow> real" where
  "sum32_idx f = {sum32_s}"

lemma sum32_idx_zero:
  fixes f :: "nat \\<Rightarrow> real"
  assumes "\\<And>k. f k = 0"
  shows "sum32_idx f = 0"
  unfolding sum32_idx_def using assms by simp

definition mat8_trace :: "mat8_real \\<Rightarrow> real" where
  "mat8_trace S = sum8_idx (\\<lambda>s. S s s)"

definition sd41_spec8_uniform :: mat8_real where
  "sd41_spec8_uniform s1 s2 = (if s1 < 8 \\<and> s1 = s2 then 1 / 8 else 0)"

lemma sd41_spec8_uniform_trace_one:
  "mat8_trace sd41_spec8_uniform = 1"
  unfolding sd41_spec8_uniform_def mat8_trace_def sum8_idx_def by simp

definition mat32_mul :: "mat32_real \\<Rightarrow> mat32_real \\<Rightarrow> mat32_real" where
  "mat32_mul A B i j = sum32_idx (\\<lambda>k. A i k * B k j)"

definition mat32_trace :: "mat32_real \\<Rightarrow> real" where
  "mat32_trace A = sum32_idx (\\<lambda>i. A i i)"

definition mat32_expect :: "mat32_real \\<Rightarrow> mat32_real \\<Rightarrow> real" where
  "mat32_expect R32 Op32 = mat32_trace (mat32_mul R32 Op32)"

definition mat32_variance :: "mat32_real \\<Rightarrow> mat32_real \\<Rightarrow> real" where
  "mat32_variance R32 Op32 = mat32_expect R32 (mat32_mul Op32 Op32) - (mat32_expect R32 Op32) ^ 2"

definition sd41_ab_idx :: "nat \\<Rightarrow> nat" where
  "sd41_ab_idx i = 2 * (i mod 2) + ((i div 8) mod 2)"

definition sd41_spec_idx :: "nat \\<Rightarrow> nat" where
  "sd41_spec_idx i = 4 * (i div 16) + 2 * ((i div 4) mod 2) + ((i div 2) mod 2)"

definition sd41_compose_idx :: "nat \\<Rightarrow> nat \\<Rightarrow> nat" where
  "sd41_compose_idx r s = 16 * (s div 4) + 8 * (r mod 2) + 4 * ((s div 2) mod 2) + 2 * (s mod 2) + (r div 2)"

definition sd41_AB :: "mat4_real \\<Rightarrow> mat32_real" where
  "sd41_AB M i j = (if i < 32 \\<and> j < 32 \\<and> sd41_spec_idx i = sd41_spec_idx j
                    then M (sd41_ab_idx i) (sd41_ab_idx j) else 0)"

definition sd41_prod_state :: "mat4_real \\<Rightarrow> mat8_real \\<Rightarrow> mat32_real" where
  "sd41_prod_state Rho4 Spec8 i j =
     (if i < 32 \\<and> j < 32
      then Rho4 (sd41_ab_idx i) (sd41_ab_idx j) * Spec8 (sd41_spec_idx i) (sd41_spec_idx j)
      else 0)"

definition sd41_ptrace :: "mat32_real \\<Rightarrow> mat4_real" where
  "sd41_ptrace R32 r c =
     (if r < 4 \\<and> c < 4
      then sum8_idx (\\<lambda>s. R32 (sd41_compose_idx r s) (sd41_compose_idx c s))
      else 0)"

lemma sd41_index_bijection_and_ket_step:
  fixes i r s :: nat
  shows "i < 32 \\<Longrightarrow> sd41_ab_idx i < 4 \\<and> sd41_spec_idx i < 8
                    \\<and> sd41_compose_idx (sd41_ab_idx i) (sd41_spec_idx i) = i"
    and "\\<lbrakk>r < 4; s < 8\\<rbrakk> \\<Longrightarrow> sd41_compose_idx r s < 32
                          \\<and> sd41_ab_idx (sd41_compose_idx r s) = r
                          \\<and> sd41_spec_idx (sd41_compose_idx r s) = s"
    and "sd41_compose_idx 0 5 = 18 \\<and> sd41_compose_idx 1 5 = 26"
proof -
  show "i < 32 \\<Longrightarrow> sd41_ab_idx i < 4 \\<and> sd41_spec_idx i < 8
                   \\<and> sd41_compose_idx (sd41_ab_idx i) (sd41_spec_idx i) = i"
  proof -
    assume hi: "i < 32"
    have h_16: "i < 16 \\<or> 16 \\<le> i" by linarith
    show ?thesis
    proof (rule disjE[OF h_16])
      assume h_lt16: "i < 16"
      have h_08: "i < 8 \\<or> 8 \\<le> i" by linarith
      show ?thesis
      proof (rule disjE[OF h_08])
        assume "i < 8"
        then have "i = 0 \\<or> i = 1 \\<or> i = 2 \\<or> i = 3 \\<or> i = 4 \\<or> i = 5 \\<or> i = 6 \\<or> i = 7"
          by linarith
        then show ?thesis
          by (elim disjE) (simp_all add: sd41_ab_idx_def sd41_spec_idx_def sd41_compose_idx_def)
      next
        assume "8 \\<le> i"
        then have "i = 8 \\<or> i = 9 \\<or> i = 10 \\<or> i = 11 \\<or> i = 12 \\<or> i = 13 \\<or> i = 14 \\<or> i = 15"
          using h_lt16 by linarith
        then show ?thesis
          by (elim disjE) (simp_all add: sd41_ab_idx_def sd41_spec_idx_def sd41_compose_idx_def)
      qed
    next
      assume h_ge16: "16 \\<le> i"
      have h_24: "i < 24 \\<or> 24 \\<le> i" by linarith
      show ?thesis
      proof (rule disjE[OF h_24])
        assume "i < 24"
        then have "i = 16 \\<or> i = 17 \\<or> i = 18 \\<or> i = 19 \\<or> i = 20 \\<or> i = 21 \\<or> i = 22 \\<or> i = 23"
          using h_ge16 by linarith
        then show ?thesis
          by (elim disjE) (simp_all add: sd41_ab_idx_def sd41_spec_idx_def sd41_compose_idx_def)
      next
        assume "24 \\<le> i"
        then have "i = 24 \\<or> i = 25 \\<or> i = 26 \\<or> i = 27 \\<or> i = 28 \\<or> i = 29 \\<or> i = 30 \\<or> i = 31"
          using hi by linarith
        then show ?thesis
          by (elim disjE) (simp_all add: sd41_ab_idx_def sd41_spec_idx_def sd41_compose_idx_def)
      qed
    qed
  qed
  show "\\<lbrakk>r < 4; s < 8\\<rbrakk> \\<Longrightarrow> sd41_compose_idx r s < 32
                         \\<and> sd41_ab_idx (sd41_compose_idx r s) = r
                         \\<and> sd41_spec_idx (sd41_compose_idx r s) = s"
  proof -
    assume hr: "r < 4" and hs: "s < 8"
    have hr_c: "r = 0 \\<or> r = 1 \\<or> r = 2 \\<or> r = 3" using hr by linarith
    have hs_c: "s = 0 \\<or> s = 1 \\<or> s = 2 \\<or> s = 3 \\<or> s = 4 \\<or> s = 5 \\<or> s = 6 \\<or> s = 7" using hs by linarith
    show ?thesis
      using hr_c hs_c
      by (elim disjE) (simp_all add: sd41_compose_idx_def sd41_ab_idx_def sd41_spec_idx_def)
  qed
  show "sd41_compose_idx 0 5 = 18 \\<and> sd41_compose_idx 1 5 = 26"
    unfolding sd41_compose_idx_def by simp
qed

lemma sum4_idx_cong_lt:
  fixes f g :: "nat \\<Rightarrow> real"
  assumes "\\<And>r. r < 4 \\<Longrightarrow> f r = g r"
  shows "sum4_idx f = sum4_idx g"
  unfolding sum4_idx_def using assms by simp

lemma sum8_idx_cong_lt:
  fixes f g :: "nat \\<Rightarrow> real"
  assumes "\\<And>s. s < 8 \\<Longrightarrow> f s = g s"
  shows "sum8_idx f = sum8_idx g"
  unfolding sum8_idx_def using assms by simp

lemma sum8_idx_delta_left:
  fixes s0 :: nat and val :: real
  assumes hs0: "s0 < 8"
  shows "sum8_idx (\\<lambda>s. if s0 = s then val else 0) = val"
proof -
  have hs_c: "s0 = 0 \\<or> s0 = 1 \\<or> s0 = 2 \\<or> s0 = 3 \\<or> s0 = 4 \\<or> s0 = 5 \\<or> s0 = 6 \\<or> s0 = 7"
    using hs0 by linarith
  show ?thesis
    using hs_c by (elim disjE) (simp_all add: sum8_idx_def)
qed

lemma sum8_idx_delta_right:
  fixes s0 :: nat and val :: real
  assumes hs0: "s0 < 8"
  shows "sum8_idx (\\<lambda>s. if s = s0 then val else 0) = val"
proof -
  have hs_c: "s0 = 0 \\<or> s0 = 1 \\<or> s0 = 2 \\<or> s0 = 3 \\<or> s0 = 4 \\<or> s0 = 5 \\<or> s0 = 6 \\<or> s0 = 7"
    using hs0 by linarith
  show ?thesis
    using hs_c by (elim disjE) (simp_all add: sum8_idx_def)
qed

lemma sum32_idx_sd41_rearrange:
  fixes f :: "nat \\<Rightarrow> real"
  shows "sum32_idx f = sum4_idx (\\<lambda>r. sum8_idx (\\<lambda>s. f (sd41_compose_idx r s)))"
proof -
  have e2: "Suc (Suc 0) = (2 :: nat)" by simp
  have e3: "Suc (Suc (Suc 0)) = (3 :: nat)" by simp
  have h2: "f (Suc (Suc 0)) = f 2" unfolding e2 ..
  have h3: "f (Suc (Suc (Suc 0))) = f 3" unfolding e3 ..
  show ?thesis
    unfolding sum32_idx_def sum4_idx_def sum8_idx_def sd41_compose_idx_def
    by (simp add: h2 h3 ac_simps)
qed

lemma sum8_distrib_right:
  fixes f :: "nat \\<Rightarrow> real" and x :: real
  shows "sum8_idx f * x = sum8_idx (\\<lambda>s. f s * x)"
  unfolding sum8_idx_def by (simp only: distrib_right)

lemma sum8_sum4_swap:
  fixes H :: "nat \\<Rightarrow> nat \\<Rightarrow> real"
  shows "sum8_idx (\\<lambda>s. sum4_idx (\\<lambda>c. H c s)) = sum4_idx (\\<lambda>c. sum8_idx (\\<lambda>s. H c s))"
  unfolding sum8_idx_def sum4_idx_def
  by (simp only: add.assoc add.commute add.left_commute)

lemma sum4_sum8_fubini_right:
  fixes G :: "nat \\<Rightarrow> nat \\<Rightarrow> nat \\<Rightarrow> real" and Op :: "nat \\<Rightarrow> nat \\<Rightarrow> real"
  shows "sum4_idx (\\<lambda>r. sum8_idx (\\<lambda>s. sum4_idx (\\<lambda>c. G r c s * Op c r)))
         = sum4_idx (\\<lambda>r. sum4_idx (\\<lambda>c. sum8_idx (\\<lambda>s. G r c s) * Op c r))"
  by (simp add: sum8_distrib_right sum8_sum4_swap)

lemma sd41_row_dot_AB:
  fixes R32 :: mat32_real and Op4 :: mat4_real and r s :: nat
  assumes hr: "r < 4" and hs: "s < 8"
  shows "sum32_idx (\\<lambda>j. R32 (sd41_compose_idx r s) j * sd41_AB Op4 j (sd41_compose_idx r s))
         = sum4_idx (\\<lambda>c. R32 (sd41_compose_idx r s) (sd41_compose_idx c s) * Op4 c r)"
proof -
  have hi: "sd41_compose_idx r s < 32 \\<and> sd41_ab_idx (sd41_compose_idx r s) = r
            \\<and> sd41_spec_idx (sd41_compose_idx r s) = s"
    by (rule sd41_index_bijection_and_ket_step(2)[OF hr hs])
  have h_prod: "\\<And>c sc. \\<lbrakk>c < 4; sc < 8\\<rbrakk> \\<Longrightarrow>
    R32 (sd41_compose_idx r s) (sd41_compose_idx c sc)
    * sd41_AB Op4 (sd41_compose_idx c sc) (sd41_compose_idx r s)
    = (if sc = s then R32 (sd41_compose_idx r s) (sd41_compose_idx c s) * Op4 c r else 0)"
  proof -
    fix c sc :: nat
    assume hc: "c < 4" and hsc: "sc < 8"
    have hj: "sd41_compose_idx c sc < 32 \\<and> sd41_ab_idx (sd41_compose_idx c sc) = c
              \\<and> sd41_spec_idx (sd41_compose_idx c sc) = sc"
      by (rule sd41_index_bijection_and_ket_step(2)[OF hc hsc])
    show "R32 (sd41_compose_idx r s) (sd41_compose_idx c sc)
          * sd41_AB Op4 (sd41_compose_idx c sc) (sd41_compose_idx r s)
          = (if sc = s then R32 (sd41_compose_idx r s) (sd41_compose_idx c s) * Op4 c r else 0)"
    proof (cases "sc = s")
      case True
      then show ?thesis unfolding sd41_AB_def using hi hj by simp
    next
      case False
      then show ?thesis unfolding sd41_AB_def using hi hj by simp
    qed
  qed
  have "sum32_idx (\\<lambda>j. R32 (sd41_compose_idx r s) j * sd41_AB Op4 j (sd41_compose_idx r s))
        = sum4_idx (\\<lambda>c. sum8_idx (\\<lambda>sc. R32 (sd41_compose_idx r s) (sd41_compose_idx c sc)
                                       * sd41_AB Op4 (sd41_compose_idx c sc) (sd41_compose_idx r s)))"
    by (rule sum32_idx_sd41_rearrange)
  also have "... = sum4_idx (\\<lambda>c. sum8_idx (\\<lambda>sc.
                     if sc = s then R32 (sd41_compose_idx r s) (sd41_compose_idx c s) * Op4 c r else 0))"
    by (intro sum4_idx_cong_lt sum8_idx_cong_lt h_prod)
  also have "... = sum4_idx (\\<lambda>c. R32 (sd41_compose_idx r s) (sd41_compose_idx c s) * Op4 c r)"
    unfolding sum8_idx_delta_right[OF hs] ..
  finally show ?thesis .
qed

lemma sd41_AB_mul:
  fixes M N :: mat4_real
  shows "mat32_mul (sd41_AB M) (sd41_AB N) = sd41_AB (mat4_mul M N)"
proof (rule ext, rule ext)
    fix i j :: nat
    have h_out0: "\\<And>k. \\<not> (i < 32 \\<and> j < 32) \\<Longrightarrow> sd41_AB M i k * sd41_AB N k j = 0"
      unfolding sd41_AB_def by auto
    have h_ort0: "\\<And>k. sd41_spec_idx i \\<noteq> sd41_spec_idx j \\<Longrightarrow> sd41_AB M i k * sd41_AB N k j = 0"
      unfolding sd41_AB_def by auto
    show "mat32_mul (sd41_AB M) (sd41_AB N) i j = sd41_AB (mat4_mul M N) i j"
    proof (cases "i < 32 \\<and> j < 32")
      case True
      have hi: "i < 32" and hj: "j < 32" using True by simp_all
      have hbi: "sd41_ab_idx i < 4 \\<and> sd41_spec_idx i < 8
                 \\<and> sd41_compose_idx (sd41_ab_idx i) (sd41_spec_idx i) = i"
        by (rule sd41_index_bijection_and_ket_step(1)[OF hi])
      have hsi: "sd41_spec_idx i < 8" using hbi by simp
      show ?thesis
      proof (cases "sd41_spec_idx i = sd41_spec_idx j")
        case True
        have h_spec_ij: "sd41_spec_idx i = sd41_spec_idx j" by (rule True)
        have hk_eval: "\\<And>m s. \\<lbrakk>m < 4; s < 8\\<rbrakk> \\<Longrightarrow>
          sd41_AB M i (sd41_compose_idx m s) * sd41_AB N (sd41_compose_idx m s) j
          = (if sd41_spec_idx i = s then M (sd41_ab_idx i) m * N m (sd41_ab_idx j) else 0)"
        proof -
          fix m s :: nat
          assume hm: "m < 4" and hs: "s < 8"
          have hms: "sd41_compose_idx m s < 32 \\<and> sd41_ab_idx (sd41_compose_idx m s) = m
                     \\<and> sd41_spec_idx (sd41_compose_idx m s) = s"
            by (rule sd41_index_bijection_and_ket_step(2)[OF hm hs])
          show "sd41_AB M i (sd41_compose_idx m s) * sd41_AB N (sd41_compose_idx m s) j
                = (if sd41_spec_idx i = s then M (sd41_ab_idx i) m * N m (sd41_ab_idx j) else 0)"
          proof (cases "sd41_spec_idx i = s")
            case True
            then show ?thesis unfolding sd41_AB_def using hi hj h_spec_ij hms by simp
          next
            case False
            then show ?thesis unfolding sd41_AB_def using hi hj h_spec_ij hms by simp
          qed
        qed
        have h_rhs: "sd41_AB (mat4_mul M N) i j = mat4_mul M N (sd41_ab_idx i) (sd41_ab_idx j)"
          unfolding sd41_AB_def using hi hj h_spec_ij by simp
        have "mat32_mul (sd41_AB M) (sd41_AB N) i j
              = sum4_idx (\\<lambda>m. sum8_idx (\\<lambda>s. sd41_AB M i (sd41_compose_idx m s)
                                            * sd41_AB N (sd41_compose_idx m s) j))"
          unfolding mat32_mul_def by (rule sum32_idx_sd41_rearrange)
        also have "... = sum4_idx (\\<lambda>m. sum8_idx (\\<lambda>s.
                           if sd41_spec_idx i = s then M (sd41_ab_idx i) m * N m (sd41_ab_idx j) else 0))"
          by (intro sum4_idx_cong_lt sum8_idx_cong_lt hk_eval)
        also have "... = sum4_idx (\\<lambda>m. M (sd41_ab_idx i) m * N m (sd41_ab_idx j))"
          unfolding sum8_idx_delta_left[OF hsi] ..
        also have "... = sd41_AB (mat4_mul M N) i j"
          unfolding h_rhs mat4_mul_def ..
        finally show ?thesis .
      next
        case False
        have h_ort_k: "\\<And>k. sd41_AB M i k * sd41_AB N k j = 0"
          using False h_ort0 by blast
        have h_lhs0: "mat32_mul (sd41_AB M) (sd41_AB N) i j = 0"
          unfolding mat32_mul_def by (rule sum32_idx_zero[OF h_ort_k])
        have h_not_cond: "\\<not> (i < 32 \\<and> j < 32 \\<and> sd41_spec_idx i = sd41_spec_idx j)"
          using False by blast
        have h_rhs0: "sd41_AB (mat4_mul M N) i j = 0"
          unfolding sd41_AB_def by (rule if_not_P[OF h_not_cond])
        show ?thesis unfolding h_lhs0 h_rhs0 ..
      qed
    next
      case False
      have h_out_k: "\\<And>k. sd41_AB M i k * sd41_AB N k j = 0"
        using False h_out0 by blast
      have h_lhs0: "mat32_mul (sd41_AB M) (sd41_AB N) i j = 0"
        unfolding mat32_mul_def by (rule sum32_idx_zero[OF h_out_k])
      have h_not_cond: "\\<not> (i < 32 \\<and> j < 32 \\<and> sd41_spec_idx i = sd41_spec_idx j)"
        using False by blast
      have h_rhs0: "sd41_AB (mat4_mul M N) i j = 0"
        unfolding sd41_AB_def by (rule if_not_P[OF h_not_cond])
      show ?thesis unfolding h_lhs0 h_rhs0 ..
    qed
qed

theorem sd41_AB_mul_and_trace_reduction:
  fixes R32 :: mat32_real and Rho4 M N :: mat4_real and Spec8 :: mat8_real
  shows "mat32_mul (sd41_AB M) (sd41_AB N) = sd41_AB (mat4_mul M N)"
    and "mat32_expect R32 (sd41_AB M) = mat4_expect (sd41_ptrace R32) M"
    and "mat32_variance R32 (sd41_AB M) = mat4_variance (sd41_ptrace R32) M"
    and "\\<lbrakk>mat8_trace Spec8 = 1; \\<And>r c. \\<not> (r < 4 \\<and> c < 4) \\<Longrightarrow> Rho4 r c = 0\\<rbrakk>
         \\<Longrightarrow> sd41_ptrace (sd41_prod_state Rho4 Spec8) = Rho4"
proof -
  show "mat32_mul (sd41_AB M) (sd41_AB N) = sd41_AB (mat4_mul M N)"
    by (rule sd41_AB_mul)

  have h_exp_any: "\\<And>Op :: mat4_real. mat32_expect R32 (sd41_AB Op) = mat4_expect (sd41_ptrace R32) Op"
  proof -
    fix Op :: mat4_real
    have "mat32_expect R32 (sd41_AB Op)
          = sum4_idx (\\<lambda>r. sum8_idx (\\<lambda>s. sum32_idx (\\<lambda>j. R32 (sd41_compose_idx r s) j
                                                         * sd41_AB Op j (sd41_compose_idx r s))))"
      unfolding mat32_expect_def mat32_trace_def mat32_mul_def
      by (rule sum32_idx_sd41_rearrange)
    also have "... = sum4_idx (\\<lambda>r. sum8_idx (\\<lambda>s. sum4_idx (\\<lambda>c.
                       R32 (sd41_compose_idx r s) (sd41_compose_idx c s) * Op c r)))"
      by (intro sum4_idx_cong_lt sum8_idx_cong_lt sd41_row_dot_AB)
    also have "... = sum4_idx (\\<lambda>r. sum4_idx (\\<lambda>c.
                       sum8_idx (\\<lambda>s. R32 (sd41_compose_idx r s) (sd41_compose_idx c s)) * Op c r))"
      by (rule sum4_sum8_fubini_right)
    also have "... = mat4_expect (sd41_ptrace R32) Op"
      unfolding mat4_expect_def mat4_trace_def mat4_mul_def sd41_ptrace_def sum4_idx_def by simp
    finally show "mat32_expect R32 (sd41_AB Op) = mat4_expect (sd41_ptrace R32) Op" .
  qed

  show "mat32_expect R32 (sd41_AB M) = mat4_expect (sd41_ptrace R32) M"
    by (rule h_exp_any)

  show "mat32_variance R32 (sd41_AB M) = mat4_variance (sd41_ptrace R32) M"
    unfolding mat32_variance_def mat4_variance_def sd41_AB_mul h_exp_any ..

  show "\\<lbrakk>mat8_trace Spec8 = 1; \\<And>r c. \\<not> (r < 4 \\<and> c < 4) \\<Longrightarrow> Rho4 r c = 0\\<rbrakk>
        \\<Longrightarrow> sd41_ptrace (sd41_prod_state Rho4 Spec8) = Rho4"
  proof (rule ext, rule ext)
    fix r c :: nat
    assume h_tr1: "mat8_trace Spec8 = 1"
      and h_out: "\\<And>ra ca. \\<not> (ra < 4 \\<and> ca < 4) \\<Longrightarrow> Rho4 ra ca = 0"
    show "sd41_ptrace (sd41_prod_state Rho4 Spec8) r c = Rho4 r c"
    proof (cases "r < 4 \\<and> c < 4")
      case True
      have hr: "r < 4" and hc: "c < 4" using True by simp_all
      have h_cell: "\\<And>s. s < 8 \\<Longrightarrow>
        sd41_prod_state Rho4 Spec8 (sd41_compose_idx r s) (sd41_compose_idx c s) = Rho4 r c * Spec8 s s"
      proof -
        fix s :: nat
        assume hs: "s < 8"
        have hrs: "sd41_compose_idx r s < 32 \\<and> sd41_ab_idx (sd41_compose_idx r s) = r
                   \\<and> sd41_spec_idx (sd41_compose_idx r s) = s"
          by (rule sd41_index_bijection_and_ket_step(2)[OF hr hs])
        have hcs: "sd41_compose_idx c s < 32 \\<and> sd41_ab_idx (sd41_compose_idx c s) = c
                   \\<and> sd41_spec_idx (sd41_compose_idx c s) = s"
          by (rule sd41_index_bijection_and_ket_step(2)[OF hc hs])
        show "sd41_prod_state Rho4 Spec8 (sd41_compose_idx r s) (sd41_compose_idx c s)
              = Rho4 r c * Spec8 s s"
          unfolding sd41_prod_state_def using hrs hcs by simp
      qed
      have h_fac: "sum8_idx (\\<lambda>s. Rho4 r c * Spec8 s s) = Rho4 r c * mat8_trace Spec8"
        unfolding mat8_trace_def sum8_idx_def by (simp only: distrib_left)
      have h_ev: "sd41_ptrace (sd41_prod_state Rho4 Spec8) r c = sum8_idx (\\<lambda>s. Rho4 r c * Spec8 s s)"
        unfolding sd41_ptrace_def sum8_idx_def using True by (simp add: h_cell)
      show ?thesis unfolding h_ev h_fac h_tr1 by simp
    next
      case False
      have h_lhs: "sd41_ptrace (sd41_prod_state Rho4 Spec8) r c = 0"
        unfolding sd41_ptrace_def by (rule if_not_P[OF False])
      have h_z: "Rho4 r c = 0" by (rule h_out[OF False])
      show ?thesis unfolding h_lhs h_z ..
    qed
  qed
qed

(* --- 2. CPASS Teil 2B auf dem 32er-Register (Spin-Zuschauer q0 <-> +-zeeman) --- *)

definition sd41_oam_val :: "nat \\<Rightarrow> real" where
  "sd41_oam_val r = (if r < 2 then 1 else - 1)"

definition sd41_sam_val :: "nat \\<Rightarrow> real" where
  "sd41_sam_val r = (if r mod 2 = 0 then 1 else - 1)"

definition sd41_jz_val :: "nat \\<Rightarrow> real" where
  "sd41_jz_val r = beth_jz_hbar (sd41_oam_val r) (sd41_sam_val r)"

definition sd41_zeeman_branch :: "real \\<Rightarrow> nat \\<Rightarrow> real" where
  "sd41_zeeman_branch zeeman i32 = (if (i32 div 16) = 0 then zeeman else - zeeman)"

definition sd41_W_2b :: "real \\<Rightarrow> nat \\<Rightarrow> real" where
  "sd41_W_2b W_base i32 = W_base * ((1 / 2) * abs (sd41_jz_val (sd41_ab_idx i32)))"

definition sd41_dyson_abs_G_sq_2b ::
  "real \\<Rightarrow> real \\<Rightarrow> real \\<Rightarrow> real \\<Rightarrow> real \\<Rightarrow> real \\<Rightarrow> real \\<Rightarrow> real \\<Rightarrow> real \\<Rightarrow> nat \\<Rightarrow> real"
where
  "sd41_dyson_abs_G_sq_2b E t_hop ed_shift zeeman W_base omega mu_e kT_L kT_R_in i32 =
     (let z_eff = sd41_zeeman_branch zeeman i32;
          w_eff = sd41_W_2b W_base i32;
          sig_r = kb_sigma_ph_born_guarded E t_hop 0 0 0 w_eff omega mu_e kT_L kT_R_in
      in (cmod (dyson_G_up_r E (H_dot_up t_hop ed_shift z_eff)
                  (Re_Sigma_L_1d_full E t_hop) (Gamma_L_1d_full E t_hop) sig_r)) ^ 2)"

theorem sd41_cpass_2b_dyson_pos_and_beth_silence:
  fixes E t_hop ed_shift zeeman W_base omega mu_e kT_L kT_R_in :: real and i32 :: nat
  assumes ht: "0 < t_hop"
    and h_gap: "abs ed_shift + (1 / 2) * abs zeeman < t_hop"
  shows "0 < sd41_dyson_abs_G_sq_2b E t_hop ed_shift zeeman W_base omega mu_e kT_L kT_R_in i32"
    and "sd41_ab_idx i32 \\<in> {{1, 2}} \\<Longrightarrow> sd41_W_2b W_base i32 = 0"
    and "sd41_ab_idx i32 \\<in> {{0, 3}} \\<Longrightarrow> sd41_W_2b W_base i32 = W_base"
proof -
  let ?z = "sd41_zeeman_branch zeeman i32"
  have hz_abs: "abs ?z = abs zeeman" unfolding sd41_zeeman_branch_def by simp
  have h_tri: "abs (ed_shift - (1 / 2) * ?z) \\<le> abs ed_shift + (1 / 2) * abs ?z" by linarith
  have h_nb: "abs (ed_shift - (1 / 2) * ?z) < t_hop"
    using h_tri h_gap unfolding hz_abs by linarith
  show "0 < sd41_dyson_abs_G_sq_2b E t_hop ed_shift zeeman W_base omega mu_e kT_L kT_R_in i32"
    unfolding sd41_dyson_abs_G_sq_2b_def Let_def
    by (rule cpass_dyson_full_axis_abs_G_sq_positive[OF ht h_nb])
  show "sd41_ab_idx i32 \\<in> {{1, 2}} \\<Longrightarrow> sd41_W_2b W_base i32 = 0"
    unfolding sd41_W_2b_def sd41_jz_val_def beth_jz_hbar_def sd41_oam_val_def sd41_sam_val_def by auto
  show "sd41_ab_idx i32 \\<in> {{0, 3}} \\<Longrightarrow> sd41_W_2b W_base i32 = W_base"
    unfolding sd41_W_2b_def sd41_jz_val_def beth_jz_hbar_def sd41_oam_val_def sd41_sam_val_def by auto
qed

lemma kobalt_50c_2b_both_spin_branches_out_of_band_ceilings:
  shows "cmod (dyson_G_up_r (- 724 / 5) (H_dot_up (23023 / 25) (- 135) (7 / 80))
               (Re_Sigma_L_1d_full (- 724 / 5) (23023 / 25))
               (Gamma_L_1d_full (- 724 / 5) (23023 / 25)) 0) ^ 2 \\<le> (800 / 628701) ^ 2"
    and "cmod (dyson_G_up_r (- 724 / 5) (H_dot_up (23023 / 25) (- 135) (- (7 / 80)))
               (Re_Sigma_L_1d_full (- 724 / 5) (23023 / 25))
               (Gamma_L_1d_full (- 724 / 5) (23023 / 25)) 0) ^ 2 \\<le> (800 / 628771) ^ 2"
proof -
  have ht: "(0 :: real) < 23023 / 25" by simp
  have hout: "\\<not> in_open_band_1d (- 724 / 5) (23023 / 25)"
    unfolding in_open_band_1d_def by simp
  have hnb_up: "abs ((- 135 :: real) - (1 / 2) * (7 / 80)) < 23023 / 25" by simp
  have hnb_dn: "abs ((- 135 :: real) - (1 / 2) * (- (7 / 80))) < 23023 / 25" by simp
  have h_sig0: "kb_sigma_ph_born_guarded (- 724 / 5) (23023 / 25) 0 0 0 0 (181 / 5) 15 1 1 = 0"
    by (rule cpass_dyson_out_of_band_bounded(1)[OF ht hout hnb_up])
  have b_up:
    "cmod (dyson_G_up_r (- 724 / 5) (H_dot_up (23023 / 25) (- 135) (7 / 80))
           (Re_Sigma_L_1d_full (- 724 / 5) (23023 / 25))
           (Gamma_L_1d_full (- 724 / 5) (23023 / 25))
           (kb_sigma_ph_born_guarded (- 724 / 5) (23023 / 25) 0 0 0 0 (181 / 5) 15 1 1)) ^ 2
     \\<le> 1 / ((23023 / 25 :: real) - abs ((- 135) - (1 / 2) * (7 / 80))) ^ 2"
    by (rule cpass_dyson_out_of_band_bounded(4)[OF ht hout hnb_up])
  show "cmod (dyson_G_up_r (- 724 / 5) (H_dot_up (23023 / 25) (- 135) (7 / 80))
              (Re_Sigma_L_1d_full (- 724 / 5) (23023 / 25))
              (Gamma_L_1d_full (- 724 / 5) (23023 / 25)) 0) ^ 2 \\<le> (800 / 628701) ^ 2"
    using b_up unfolding h_sig0 by (simp add: power_divide)
  have b_dn:
    "cmod (dyson_G_up_r (- 724 / 5) (H_dot_up (23023 / 25) (- 135) (- (7 / 80)))
           (Re_Sigma_L_1d_full (- 724 / 5) (23023 / 25))
           (Gamma_L_1d_full (- 724 / 5) (23023 / 25))
           (kb_sigma_ph_born_guarded (- 724 / 5) (23023 / 25) 0 0 0 0 (181 / 5) 15 1 1)) ^ 2
     \\<le> 1 / ((23023 / 25 :: real) - abs ((- 135) - (1 / 2) * (- (7 / 80)))) ^ 2"
    by (rule cpass_dyson_out_of_band_bounded(4)[OF ht hout hnb_dn])
  show "cmod (dyson_G_up_r (- 724 / 5) (H_dot_up (23023 / 25) (- 135) (- (7 / 80)))
              (Re_Sigma_L_1d_full (- 724 / 5) (23023 / 25))
              (Gamma_L_1d_full (- 724 / 5) (23023 / 25)) 0) ^ 2 \\<le> (800 / 628771) ^ 2"
    using b_dn unfolding h_sig0 by (simp add: power_divide)
qed

(* --- 3. Phononendrehimpuls <-> Landauer-Quantenport & SAM/OAM-Aufteilung --- *)

definition port_I_V_oam :: "real \\<Rightarrow> real \\<Rightarrow> real \\<Rightarrow> real" where
  "port_I_V_oam I_V1 chi_pol ell = (I_V1 * chi_pol) * ell"

definition port_I_V_sam :: "real \\<Rightarrow> real \\<Rightarrow> real \\<Rightarrow> real" where
  "port_I_V_sam I_V1 chi_pol sigma_sam = (I_V1 * chi_pol) * sigma_sam"

definition port_I_V_spin_orbit :: "real \\<Rightarrow> real \\<Rightarrow> real \\<Rightarrow> real \\<Rightarrow> real" where
  "port_I_V_spin_orbit I_V1 chi_pol ell sigma_sam = (I_V1 * chi_pol) * beth_jz_hbar ell sigma_sam"

theorem phonon_drehimpuls_landauer_sam_oam_split:
  fixes abs_G_sq Gamma_L f_L re_part :: real
    and Sigma_lt Sigma_gt :: complex
    and I_V1 chi_pol ell sigma_sam e_ch hbar A_chan :: real
  assumes hhb: "0 < hbar" and he: "0 < e_ch" and hA: "0 < A_chan"
  defines "I_V_tot \\<equiv> port_I_V_spin_orbit I_V1 chi_pol ell sigma_sam"
    and "I_V_ell \\<equiv> port_I_V_oam I_V1 chi_pol ell"
    and "I_V_sig \\<equiv> port_I_V_sam I_V1 chi_pol sigma_sam"
  shows "drehimpuls_stromdichte_explizit
           (kb_J_ph_spec abs_G_sq Gamma_L f_L (kb_sigma_retarded re_part Sigma_lt Sigma_gt) Sigma_lt)
           e_ch hbar A_chan
         = drehimpuls_stromdichte_py (kb_J_s_spec abs_G_sq Gamma_L f_L Sigma_lt Sigma_gt) e_ch A_chan"
    and "ishe_stromdichte_explizit I_V_tot e_ch hbar A_chan
         = ishe_stromdichte_landauer_G0 I_V_tot e_ch hbar A_chan"
    and "drehimpuls_stromdichte_py I_V_tot e_ch A_chan
         = drehimpuls_stromdichte_py I_V_ell e_ch A_chan
           + drehimpuls_stromdichte_py I_V_sig e_ch A_chan"
    and "ishe_stromdichte_landauer_G0 I_V_tot e_ch hbar A_chan
         = ishe_stromdichte_landauer_G0 I_V_ell e_ch hbar A_chan
           + ishe_stromdichte_landauer_G0 I_V_sig e_ch hbar A_chan"
    and "ishe_stromdichte_landauer_G0 (port_I_V_spin_orbit I_V1 chi_pol 1 (- 1)) e_ch hbar A_chan = 0
         \\<and> ishe_stromdichte_landauer_G0 (port_I_V_spin_orbit I_V1 chi_pol (- 1) 1) e_ch hbar A_chan = 0"
proof -
  have h_kb:
    "kb_J_ph_spec abs_G_sq Gamma_L f_L (kb_sigma_retarded re_part Sigma_lt Sigma_gt) Sigma_lt
     = kb_J_s_spec abs_G_sq Gamma_L f_L Sigma_lt Sigma_gt"
    by (rule kadanoff_baym_spin_phonon_conservation)
  show "drehimpuls_stromdichte_explizit
          (kb_J_ph_spec abs_G_sq Gamma_L f_L (kb_sigma_retarded re_part Sigma_lt Sigma_gt) Sigma_lt)
          e_ch hbar A_chan
        = drehimpuls_stromdichte_py (kb_J_s_spec abs_G_sq Gamma_L f_L Sigma_lt Sigma_gt) e_ch A_chan"
    unfolding h_kb by (rule cpass_drehimpuls_landauer_port_isomorphism(1)[OF hhb he hA])

  have h12: "ishe_stromdichte_explizit I_V_tot e_ch hbar A_chan = ishe_stromdichte_py I_V_tot e_ch hbar A_chan"
    by (rule cpass_drehimpuls_landauer_port_isomorphism(2)[OF hhb he hA])
  have h23: "ishe_stromdichte_py I_V_tot e_ch hbar A_chan = ishe_stromdichte_landauer_G0 I_V_tot e_ch hbar A_chan"
    by (rule cpass_drehimpuls_landauer_port_isomorphism(3)[OF hhb he hA])
  show "ishe_stromdichte_explizit I_V_tot e_ch hbar A_chan
        = ishe_stromdichte_landauer_G0 I_V_tot e_ch hbar A_chan"
    by (rule trans[OF h12 h23])

  have h_iv_sum: "I_V_tot = I_V_ell + I_V_sig"
    unfolding I_V_tot_def I_V_ell_def I_V_sig_def
              port_I_V_spin_orbit_def port_I_V_oam_def port_I_V_sam_def beth_jz_hbar_def
    by (simp add: distrib_left)
  show "drehimpuls_stromdichte_py I_V_tot e_ch A_chan
        = drehimpuls_stromdichte_py I_V_ell e_ch A_chan
          + drehimpuls_stromdichte_py I_V_sig e_ch A_chan"
    unfolding h_iv_sum drehimpuls_stromdichte_py_def i_s_kanal_drehmoment_py_def
    by (simp add: add_divide_distrib distrib_right)
  show "ishe_stromdichte_landauer_G0 I_V_tot e_ch hbar A_chan
        = ishe_stromdichte_landauer_G0 I_V_ell e_ch hbar A_chan
          + ishe_stromdichte_landauer_G0 I_V_sig e_ch hbar A_chan"
    unfolding h_iv_sum ishe_stromdichte_landauer_G0_def
    by (simp add: add_divide_distrib distrib_left)
  show "ishe_stromdichte_landauer_G0 (port_I_V_spin_orbit I_V1 chi_pol 1 (- 1)) e_ch hbar A_chan = 0
        \\<and> ishe_stromdichte_landauer_G0 (port_I_V_spin_orbit I_V1 chi_pol (- 1) 1) e_ch hbar A_chan = 0"
    unfolding port_I_V_spin_orbit_def beth_jz_hbar_def ishe_stromdichte_landauer_G0_def by simp
qed

(* --- 4. Exaktes Farkas-LP (eps_col mit e_0=0 Beth-Nullpunkt) & 32x32-Bell-Invarianz --- *)

definition c0_so_oam_ka :: real where "c0_so_oam_ka = {c0_s}"
definition c1_so_sam_ka :: real where "c1_so_sam_ka = {c1_s}"
definition eps_so_port_ka :: real where "eps_so_port_ka = {eps_s}"

definition so_port_lin :: "real \\<Rightarrow> real \\<Rightarrow> real \\<Rightarrow> real" where
  "so_port_lin c0 c1 s3 = c0 + c1 * s3"

definition so_lp_slack :: "real \\<Rightarrow> real \\<Rightarrow> real \\<Rightarrow> real \\<Rightarrow> real \\<Rightarrow> real \\<Rightarrow> real \\<Rightarrow> real" where
  "so_lp_slack a0 a1 e_i rhs c0 c1 eps = a0 * c0 + a1 * c1 + e_i * eps - rhs"

lemma weight_so_lp_slack:
  fixes y a0 a1 e_i rhs c0 c1 eps :: real
  shows "y * so_lp_slack a0 a1 e_i rhs c0 c1 eps
         = (y * a0) * c0 + (y * a1) * c1 + (y * e_i) * eps - y * rhs"
  unfolding so_lp_slack_def
  by (simp add: distrib_left right_diff_distrib mult.assoc)

lemma so_farkas_3pt_epscol_weak_duality:
  fixes y0 y1 y2 a0_0 a1_0 e0 r0 a0_1 a1_1 e1 r1 a0_2 a1_2 e2 r2 c0 c1 eps :: real
  assumes hy: "0 \\<le> y0" "0 \\<le> y1" "0 \\<le> y2"
    and hm0: "y0 * a0_0 + y1 * a0_1 + y2 * a0_2 = 0"
    and hm1: "y0 * a1_0 + y1 * a1_1 + y2 * a1_2 = 0"
    and he:  "y0 * e0 + y1 * e1 + y2 * e2 = 1"
    and hf:  "0 \\<le> so_lp_slack a0_0 a1_0 e0 r0 c0 c1 eps"
             "0 \\<le> so_lp_slack a0_1 a1_1 e1 r1 c0 c1 eps"
             "0 \\<le> so_lp_slack a0_2 a1_2 e2 r2 c0 c1 eps"
  shows "y0 * r0 + y1 * r1 + y2 * r2 \\<le> eps"
proof -
  have p0: "0 \\<le> y0 * so_lp_slack a0_0 a1_0 e0 r0 c0 c1 eps" by (rule mult_nonneg_nonneg[OF hy(1) hf(1)])
  have p1: "0 \\<le> y1 * so_lp_slack a0_1 a1_1 e1 r1 c0 c1 eps" by (rule mult_nonneg_nonneg[OF hy(2) hf(2)])
  have p2: "0 \\<le> y2 * so_lp_slack a0_2 a1_2 e2 r2 c0 c1 eps" by (rule mult_nonneg_nonneg[OF hy(3) hf(3)])
  have hc0: "(y0 * a0_0) * c0 + (y1 * a0_1) * c0 + (y2 * a0_2) * c0 = 0"
  proof -
    have "(y0 * a0_0) * c0 + (y1 * a0_1) * c0 + (y2 * a0_2) * c0
          = (y0 * a0_0 + y1 * a0_1 + y2 * a0_2) * c0"
      by (simp add: distrib_right)
    also have "... = 0" unfolding hm0 by simp
    finally show ?thesis .
  qed
  have hc1: "(y0 * a1_0) * c1 + (y1 * a1_1) * c1 + (y2 * a1_2) * c1 = 0"
  proof -
    have "(y0 * a1_0) * c1 + (y1 * a1_1) * c1 + (y2 * a1_2) * c1
          = (y0 * a1_0 + y1 * a1_1 + y2 * a1_2) * c1"
      by (simp add: distrib_right)
    also have "... = 0" unfolding hm1 by simp
    finally show ?thesis .
  qed
  have hep: "(y0 * e0) * eps + (y1 * e1) * eps + (y2 * e2) * eps = eps"
  proof -
    have "(y0 * e0) * eps + (y1 * e1) * eps + (y2 * e2) * eps
          = (y0 * e0 + y1 * e1 + y2 * e2) * eps"
      by (simp add: distrib_right)
    also have "... = eps" unfolding he by simp
    finally show ?thesis .
  qed
  have h_id:
    "y0 * so_lp_slack a0_0 a1_0 e0 r0 c0 c1 eps
     + y1 * so_lp_slack a0_1 a1_1 e1 r1 c0 c1 eps
     + y2 * so_lp_slack a0_2 a1_2 e2 r2 c0 c1 eps
     = eps - (y0 * r0 + y1 * r1 + y2 * r2)"
    unfolding weight_so_lp_slack using hc0 hc1 hep by linarith
  show ?thesis using p0 p1 p2 h_id by linarith
qed

lemma kobalt_50c_so_port_primal_19rows:
{chr(10).join(primal)}
  unfolding so_port_lin_def c0_so_oam_ka_def c1_so_sam_ka_def eps_so_port_ka_def
  by simp_all

lemma kobalt_50c_so_port_farkas_optimal:
  fixes c0 c1 eps :: real
{chr(10).join(assms)}
  shows "eps_so_port_ka \\<le> eps"
proof -
{chr(10).join(y_lets)}
{chr(10).join(y_nn)}
{chr(10).join(hfs)}
  have hm0: "{hm0_s} = 0" by simp
  have hm1: "{hm1_s} = 0" by simp
  have he1: "{he_s} = 1" by simp
  have h_dual: "{dual_s} \\<le> eps"
    by (rule so_farkas_3pt_epscol_weak_duality[OF hy0 hy1 hy2 hm0 hm1 he1 hf0 hf1 hf2])
  have h_eq: "{dual_s} = eps_so_port_ka"
    unfolding eps_so_port_ka_def by simp
  show ?thesis using h_dual unfolding h_eq .
qed

definition sd41_bell_signature_32 :: "real \\<Rightarrow> mat32_real \\<Rightarrow> real \\<times> real" where
  "sd41_bell_signature_32 j_sp R32 =
     (mat32_variance R32 (sd41_AB (bell_U_op j_sp)), mat32_expect R32 (sd41_AB bell_W_so))"

lemma rho4_bell_outside_zero:
  fixes r c :: nat
  assumes "\\<not> (r < 4 \\<and> c < 4)"
  shows "rho_psi_plus_beth r c = 0"
    and "rho_psi_minus_beth r c = 0"
    and "rho_mix_beth r c = 0"
    and "rho_phi_plus_hel r c = 0"
    and "rho_phi_minus_hel r c = 0"
    and "rho_mix_hel r c = 0"
  using assms
  unfolding rho_psi_plus_beth_def rho_psi_minus_beth_def rho_mix_beth_def
            rho_phi_plus_hel_def rho_phi_minus_hel_def rho_mix_hel_def
            mat4_half_outer_def mat4_diag_def vec4_at_def
  by auto

lemma sd41_bell_moments_32_eq_4:
  fixes Spec8 :: mat8_real and j_sp :: real
  assumes h_spec: "mat8_trace Spec8 = 1"
  shows "mat32_variance (sd41_prod_state rho_psi_plus_beth Spec8) (sd41_AB (bell_U_op j_sp)) = 0"
    and "mat32_variance (sd41_prod_state rho_phi_plus_hel Spec8) (sd41_AB (bell_U_op j_sp)) = j_sp ^ 2"
    and "mat32_expect (sd41_prod_state rho_psi_plus_beth Spec8) (sd41_AB bell_W_so) = 1"
    and "mat32_expect (sd41_prod_state rho_psi_minus_beth Spec8) (sd41_AB bell_W_so) = - 1"
    and "mat32_expect (sd41_prod_state rho_mix_beth Spec8) (sd41_AB bell_W_so) = 0"
proof -
  have pt_pp: "sd41_ptrace (sd41_prod_state rho_psi_plus_beth Spec8) = rho_psi_plus_beth"
    by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_spec rho4_bell_outside_zero(1)])
  have pt_pm: "sd41_ptrace (sd41_prod_state rho_psi_minus_beth Spec8) = rho_psi_minus_beth"
    by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_spec rho4_bell_outside_zero(2)])
  have pt_mb: "sd41_ptrace (sd41_prod_state rho_mix_beth Spec8) = rho_mix_beth"
    by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_spec rho4_bell_outside_zero(3)])
  have pt_hp: "sd41_ptrace (sd41_prod_state rho_phi_plus_hel Spec8) = rho_phi_plus_hel"
    by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_spec rho4_bell_outside_zero(4)])

  have s_pp: "bell_tomo_signature j_sp rho_psi_plus_beth = (0, 1)"
    by (rule bell_four_states_and_mixtures_complete_separation(2))
  have s_pm: "bell_tomo_signature j_sp rho_psi_minus_beth = (0, - 1)"
    by (rule bell_four_states_and_mixtures_complete_separation(3))
  have s_mb: "bell_tomo_signature j_sp rho_mix_beth = (0, 0)"
    by (rule bell_four_states_and_mixtures_complete_separation(4))
  have s_hp: "bell_tomo_signature j_sp rho_phi_plus_hel = (j_sp ^ 2, 1)"
    by (rule bell_four_states_and_mixtures_complete_separation(5))

  show "mat32_variance (sd41_prod_state rho_psi_plus_beth Spec8) (sd41_AB (bell_U_op j_sp)) = 0"
    unfolding sd41_AB_mul_and_trace_reduction(3) pt_pp
    using s_pp by (simp add: bell_tomo_signature_def)
  show "mat32_variance (sd41_prod_state rho_phi_plus_hel Spec8) (sd41_AB (bell_U_op j_sp)) = j_sp ^ 2"
    unfolding sd41_AB_mul_and_trace_reduction(3) pt_hp
    using s_hp by (simp add: bell_tomo_signature_def)
  show "mat32_expect (sd41_prod_state rho_psi_plus_beth Spec8) (sd41_AB bell_W_so) = 1"
    unfolding sd41_AB_mul_and_trace_reduction(2) pt_pp
    using s_pp by (simp add: bell_tomo_signature_def)
  show "mat32_expect (sd41_prod_state rho_psi_minus_beth Spec8) (sd41_AB bell_W_so) = - 1"
    unfolding sd41_AB_mul_and_trace_reduction(2) pt_pm
    using s_pm by (simp add: bell_tomo_signature_def)
  show "mat32_expect (sd41_prod_state rho_mix_beth Spec8) (sd41_AB bell_W_so) = 0"
    unfolding sd41_AB_mul_and_trace_reduction(2) pt_mb
    using s_mb by (simp add: bell_tomo_signature_def)
qed

theorem sd41_32x32_bell_port_complete_separation:
  fixes Spec8 :: mat8_real and j_sp :: real
  assumes h_spec: "mat8_trace Spec8 = 1"
    and hj_nz: "j_sp \\<noteq> 0"
  shows "distinct
           [sd41_bell_signature_32 j_sp (sd41_prod_state rho_psi_plus_beth Spec8),
            sd41_bell_signature_32 j_sp (sd41_prod_state rho_psi_minus_beth Spec8),
            sd41_bell_signature_32 j_sp (sd41_prod_state rho_mix_beth Spec8),
            sd41_bell_signature_32 j_sp (sd41_prod_state rho_phi_plus_hel Spec8),
            sd41_bell_signature_32 j_sp (sd41_prod_state rho_phi_minus_hel Spec8),
            sd41_bell_signature_32 j_sp (sd41_prod_state rho_mix_hel Spec8)]"
proof -
  have pt1: "sd41_ptrace (sd41_prod_state rho_psi_plus_beth Spec8) = rho_psi_plus_beth"
    by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_spec rho4_bell_outside_zero(1)])
  have pt2: "sd41_ptrace (sd41_prod_state rho_psi_minus_beth Spec8) = rho_psi_minus_beth"
    by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_spec rho4_bell_outside_zero(2)])
  have pt3: "sd41_ptrace (sd41_prod_state rho_mix_beth Spec8) = rho_mix_beth"
    by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_spec rho4_bell_outside_zero(3)])
  have pt4: "sd41_ptrace (sd41_prod_state rho_phi_plus_hel Spec8) = rho_phi_plus_hel"
    by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_spec rho4_bell_outside_zero(4)])
  have pt5: "sd41_ptrace (sd41_prod_state rho_phi_minus_hel Spec8) = rho_phi_minus_hel"
    by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_spec rho4_bell_outside_zero(5)])
  have pt6: "sd41_ptrace (sd41_prod_state rho_mix_hel Spec8) = rho_mix_hel"
    by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_spec rho4_bell_outside_zero(6)])

  have s1: "sd41_bell_signature_32 j_sp (sd41_prod_state rho_psi_plus_beth Spec8)
            = bell_tomo_signature j_sp rho_psi_plus_beth"
    unfolding sd41_bell_signature_32_def bell_tomo_signature_def
              sd41_AB_mul_and_trace_reduction(2) sd41_AB_mul_and_trace_reduction(3) pt1 ..
  have s2: "sd41_bell_signature_32 j_sp (sd41_prod_state rho_psi_minus_beth Spec8)
            = bell_tomo_signature j_sp rho_psi_minus_beth"
    unfolding sd41_bell_signature_32_def bell_tomo_signature_def
              sd41_AB_mul_and_trace_reduction(2) sd41_AB_mul_and_trace_reduction(3) pt2 ..
  have s3: "sd41_bell_signature_32 j_sp (sd41_prod_state rho_mix_beth Spec8)
            = bell_tomo_signature j_sp rho_mix_beth"
    unfolding sd41_bell_signature_32_def bell_tomo_signature_def
              sd41_AB_mul_and_trace_reduction(2) sd41_AB_mul_and_trace_reduction(3) pt3 ..
  have s4: "sd41_bell_signature_32 j_sp (sd41_prod_state rho_phi_plus_hel Spec8)
            = bell_tomo_signature j_sp rho_phi_plus_hel"
    unfolding sd41_bell_signature_32_def bell_tomo_signature_def
              sd41_AB_mul_and_trace_reduction(2) sd41_AB_mul_and_trace_reduction(3) pt4 ..
  have s5: "sd41_bell_signature_32 j_sp (sd41_prod_state rho_phi_minus_hel Spec8)
            = bell_tomo_signature j_sp rho_phi_minus_hel"
    unfolding sd41_bell_signature_32_def bell_tomo_signature_def
              sd41_AB_mul_and_trace_reduction(2) sd41_AB_mul_and_trace_reduction(3) pt5 ..
  have s6: "sd41_bell_signature_32 j_sp (sd41_prod_state rho_mix_hel Spec8)
            = bell_tomo_signature j_sp rho_mix_hel"
    unfolding sd41_bell_signature_32_def bell_tomo_signature_def
              sd41_AB_mul_and_trace_reduction(2) sd41_AB_mul_and_trace_reduction(3) pt6 ..

  show ?thesis
    unfolding s1 s2 s3 s4 s5 s6
    by (rule bell_four_states_and_mixtures_complete_separation(9)[OF hj_nz])
qed

(* --- 5. Rationales Uebergabe-Register (synchron zu Fidelity_Gate) --- *)

record register_2b_quantenport_uebergabe =
  r2b_fidelity_reg  :: fidelity_gate_register
  r2b_t_hop_mev     :: real
  r2b_ed_shift_mev  :: real
  r2b_zeeman_mev    :: real
  r2b_c0_oam_ka     :: real
  r2b_c1_sam_ka     :: real
  r2b_eps_so_ka     :: real

definition reg_2b_quantenport_kobalt_50c :: register_2b_quantenport_uebergabe where
  "reg_2b_quantenport_kobalt_50c = \\<lparr>
     r2b_fidelity_reg = reg_fidelity_kobalt_50c,
     r2b_t_hop_mev    = {_fmt_q(d['t_hop_q'])},
     r2b_ed_shift_mev = {_fmt_q(d['ed_q'])},
     r2b_zeeman_mev   = {_fmt_q(d['dz_q'])},
     r2b_c0_oam_ka    = c0_so_oam_ka,
     r2b_c1_sam_ka    = c1_so_sam_ka,
     r2b_eps_so_ka    = eps_so_port_ka \\<rparr>"

lemma reg_2b_fidelity_anchor_sync:
  shows "reg_eps (fg_lp_ecpass (r2b_fidelity_reg reg_2b_quantenport_kobalt_50c)) = eps_fg_kobalt_50c"
    and "600 < r2b_c0_oam_ka reg_2b_quantenport_kobalt_50c"
    and "r2b_c0_oam_ka reg_2b_quantenport_kobalt_50c = r2b_c1_sam_ka reg_2b_quantenport_kobalt_50c"
    and "0 < r2b_eps_so_ka reg_2b_quantenport_kobalt_50c
         \\<and> r2b_eps_so_ka reg_2b_quantenport_kobalt_50c < 1 / 10"
  unfolding reg_2b_quantenport_kobalt_50c_def reg_fidelity_kobalt_50c_def
            reg_fg_lp_kobalt_50c_def c0_so_oam_ka_def c1_so_sam_ka_def eps_so_port_ka_def
  by simp_all

end
"""
    assert all(ord(ch) < 128 for ch in thy_src), "7-Bit-ASCII-Verletzung!"
    assert "linarith+" not in thy_src
    os.makedirs(os.path.dirname(os.path.abspath(ziel_pfad)), exist_ok=True)
    with open(ziel_pfad, "w", encoding="ascii", newline="\n") as fh:
        fh.write(thy_src)
    return {**d, "thy_pfad": os.path.abspath(ziel_pfad)}



VERTEX_SLOT_THY_SRC = r'''theory Vertex_Slot_Register_2B_Quantenport
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Werte_Uebergabe_Register_2B_Quantenport
begin

(* =========================================================================
   SCHICHT 3 (SUBSLOT REGISTER_2B_QUANTENPORT): ANNAHMENFREIER VERTEX-ENDPUNKT
   Verbindet CarbonSymnqubits (32x32 <-> 4x4 auf sd_4_1) mit CPASS Baustein 2B
   (polfreie 1D-Dyson-Resolvente auf beiden Spin-Zuschauerzweigen +-zeeman)
   sowie Drehimpuls_Quantenport_Bridge & Fidelity_Gate (Phononendrehimpuls
   J_L,ph = J_L,s, Landauer-G0-Port, additive SAM/OAM-Aufteilung & 32x32-Bell).
   Reines 7-Bit-ASCII fuer Session Toolbar_Tests.
   ========================================================================= *)

record vertex_register_2b_quantenport_ausgabe =
  out_r2b_fg_eps         :: real
  out_r2b_ket_in_10010   :: nat
  out_r2b_ket_out_11010  :: nat
  out_r2b_spec8_trace    :: real
  out_r2b_W_hel_r0       :: real
  out_r2b_W_beth_r1      :: real
  out_r2b_W_beth_r2      :: real
  out_r2b_dyson_in_up    :: real
  out_r2b_dyson_in_dn    :: real
  out_r2b_dyson_out_up   :: real
  out_r2b_dyson_out_dn   :: real
  out_r2b_c0_oam_ka      :: real
  out_r2b_c1_sam_ka      :: real
  out_r2b_eps_so_ka      :: real
  out_r2b_port_beth_zero :: real
  out_r2b_port_oam_only  :: real
  out_r2b_port_parallel  :: real
  out_r2b_var32_beth     :: real
  out_r2b_var32_hel      :: real
  out_r2b_w32_psi_p      :: real
  out_r2b_w32_psi_m      :: real
  out_r2b_w32_mix        :: real

definition eval_vertex_register_2b_quantenport ::
  "register_2b_quantenport_uebergabe \<Rightarrow> vertex_register_2b_quantenport_ausgabe"
where
  "eval_vertex_register_2b_quantenport reg =
     (let thop  = r2b_t_hop_mev reg;
          ed    = r2b_ed_shift_mev reg;
          dz    = r2b_zeeman_mev reg;
          c0    = r2b_c0_oam_ka reg;
          c1    = r2b_c1_sam_ka reg;
          j_par = so_port_lin c0 c1 1;
          op_j  = sd41_AB (bell_U_op j_par);
          op_w  = sd41_AB bell_W_so;
          r_pp  = sd41_prod_state rho_psi_plus_beth sd41_spec8_uniform;
          r_pm  = sd41_prod_state rho_psi_minus_beth sd41_spec8_uniform;
          r_hp  = sd41_prod_state rho_phi_plus_hel sd41_spec8_uniform;
          r_mb  = sd41_prod_state rho_mix_beth sd41_spec8_uniform
      in \<lparr>
         out_r2b_fg_eps         = reg_eps (fg_lp_ecpass (r2b_fidelity_reg reg)),
         out_r2b_ket_in_10010   = sd41_compose_idx 0 5,
         out_r2b_ket_out_11010  = sd41_compose_idx 1 5,
         out_r2b_spec8_trace    = mat8_trace sd41_spec8_uniform,
         out_r2b_W_hel_r0       = sd41_W_2b 5 0,
         out_r2b_W_beth_r1      = sd41_W_2b 5 26,
         out_r2b_W_beth_r2      = sd41_W_2b 5 19,
         out_r2b_dyson_in_up    = sd41_dyson_abs_G_sq_2b 20 thop ed dz 5 (181 / 5) 15 27 38 0,
         out_r2b_dyson_in_dn    = sd41_dyson_abs_G_sq_2b 20 thop ed dz 5 (181 / 5) 15 27 38 16,
         out_r2b_dyson_out_up   = sd41_dyson_abs_G_sq_2b (- 724 / 5) thop ed dz 5 (181 / 5) 15 27 38 0,
         out_r2b_dyson_out_dn   = sd41_dyson_abs_G_sq_2b (- 724 / 5) thop ed dz 5 (181 / 5) 15 27 38 16,
         out_r2b_c0_oam_ka      = c0,
         out_r2b_c1_sam_ka      = c1,
         out_r2b_eps_so_ka      = r2b_eps_so_ka reg,
         out_r2b_port_beth_zero = so_port_lin c0 c1 (- 1),
         out_r2b_port_oam_only  = so_port_lin c0 c1 0,
         out_r2b_port_parallel  = j_par,
         out_r2b_var32_beth     = mat32_variance r_pp op_j,
         out_r2b_var32_hel      = mat32_variance r_hp op_j,
         out_r2b_w32_psi_p      = mat32_expect r_pp op_w,
         out_r2b_w32_psi_m      = mat32_expect r_pm op_w,
         out_r2b_w32_mix        = mat32_expect r_mb op_w \<rparr>)"

definition TOOL_ID :: string where
  "TOOL_ID = ''vertex_register_2b_quantenport_kobalt_50c''"

definition INPUT_VARS :: register_2b_quantenport_uebergabe where
  "INPUT_VARS = reg_2b_quantenport_kobalt_50c"

definition OUTPUT_CERT :: vertex_register_2b_quantenport_ausgabe where
  "OUTPUT_CERT = eval_vertex_register_2b_quantenport INPUT_VARS"

theorem execute_task:
  shows "out_r2b_fg_eps OUTPUT_CERT = eps_fg_kobalt_50c"
    and "0 < out_r2b_fg_eps OUTPUT_CERT \<and> out_r2b_fg_eps OUTPUT_CERT < 1 / 10"
    and "out_r2b_ket_in_10010 OUTPUT_CERT = 18 \<and> out_r2b_ket_out_11010 OUTPUT_CERT = 26"
    and "out_r2b_spec8_trace OUTPUT_CERT = 1"
    and "out_r2b_W_hel_r0 OUTPUT_CERT = 5"
    and "out_r2b_W_beth_r1 OUTPUT_CERT = 0 \<and> out_r2b_W_beth_r2 OUTPUT_CERT = 0"
    and "0 < out_r2b_dyson_in_up OUTPUT_CERT \<and> 0 < out_r2b_dyson_in_dn OUTPUT_CERT"
    and "0 < out_r2b_dyson_out_up OUTPUT_CERT
         \<and> out_r2b_dyson_out_up OUTPUT_CERT \<le> (800 / 628701) ^ 2"
    and "0 < out_r2b_dyson_out_dn OUTPUT_CERT
         \<and> out_r2b_dyson_out_dn OUTPUT_CERT \<le> (800 / 628771) ^ 2"
    and "600 < out_r2b_c0_oam_ka OUTPUT_CERT"
    and "out_r2b_c0_oam_ka OUTPUT_CERT = out_r2b_c1_sam_ka OUTPUT_CERT"
    and "out_r2b_eps_so_ka OUTPUT_CERT = 1053 / 11000"
    and "0 < out_r2b_eps_so_ka OUTPUT_CERT \<and> out_r2b_eps_so_ka OUTPUT_CERT < 1 / 10"
    and "out_r2b_port_beth_zero OUTPUT_CERT = 0"
    and "out_r2b_port_oam_only OUTPUT_CERT = out_r2b_c0_oam_ka OUTPUT_CERT"
    and "out_r2b_port_parallel OUTPUT_CERT = 2 * out_r2b_c0_oam_ka OUTPUT_CERT"
    and "out_r2b_var32_beth OUTPUT_CERT = 0 \<and> 1000000 < out_r2b_var32_hel OUTPUT_CERT"
    and "out_r2b_w32_psi_p OUTPUT_CERT = 1
         \<and> out_r2b_w32_psi_m OUTPUT_CERT = - 1
         \<and> out_r2b_w32_mix OUTPUT_CERT = 0"
    and "\<And>abs_G_sq Gamma_L f_L re_part Sigma_lt Sigma_gt I_V1 chi_pol ell sigma_sam e_ch hbar A_chan.
           \<lbrakk>0 < hbar; 0 < e_ch; 0 < A_chan\<rbrakk> \<Longrightarrow>
           drehimpuls_stromdichte_explizit
             (kb_J_ph_spec abs_G_sq Gamma_L f_L (kb_sigma_retarded re_part Sigma_lt Sigma_gt) Sigma_lt)
             e_ch hbar A_chan
           = drehimpuls_stromdichte_py (kb_J_s_spec abs_G_sq Gamma_L f_L Sigma_lt Sigma_gt) e_ch A_chan
           \<and> ishe_stromdichte_landauer_G0 (port_I_V_spin_orbit I_V1 chi_pol ell sigma_sam) e_ch hbar A_chan
             = ishe_stromdichte_landauer_G0 (port_I_V_oam I_V1 chi_pol ell) e_ch hbar A_chan
               + ishe_stromdichte_landauer_G0 (port_I_V_sam I_V1 chi_pol sigma_sam) e_ch hbar A_chan"
    and "\<And>k (w :: real) f g.
           (\<Sum>i < 201. f i * (grid_shift_minus 201 k g i * w))
           = (\<Sum>j < 201. (grid_shift_plus 201 k f j * w) * g j)"
    and "\<And>Spec8. mat8_trace Spec8 = 1 \<Longrightarrow>
           distinct
             [sd41_bell_signature_32 (out_r2b_port_parallel OUTPUT_CERT)
                (sd41_prod_state rho_psi_plus_beth Spec8),
              sd41_bell_signature_32 (out_r2b_port_parallel OUTPUT_CERT)
                (sd41_prod_state rho_psi_minus_beth Spec8),
              sd41_bell_signature_32 (out_r2b_port_parallel OUTPUT_CERT)
                (sd41_prod_state rho_mix_beth Spec8),
              sd41_bell_signature_32 (out_r2b_port_parallel OUTPUT_CERT)
                (sd41_prod_state rho_phi_plus_hel Spec8),
              sd41_bell_signature_32 (out_r2b_port_parallel OUTPUT_CERT)
                (sd41_prod_state rho_phi_minus_hel Spec8),
              sd41_bell_signature_32 (out_r2b_port_parallel OUTPUT_CERT)
                (sd41_prod_state rho_mix_hel Spec8)]"
proof -
  (* 1. Explizite Selektor-Entfaltung aller 22 OUTPUT_CERT-Felder (Regel 3) *)
  have sel_fg_eps: "out_r2b_fg_eps OUTPUT_CERT = eps_fg_kobalt_50c"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def
              reg_2b_quantenport_kobalt_50c_def reg_fidelity_kobalt_50c_def
              reg_fg_lp_kobalt_50c_def Let_def by simp
  have sel_kin: "out_r2b_ket_in_10010 OUTPUT_CERT = sd41_compose_idx 0 5"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def Let_def by simp
  have sel_kout: "out_r2b_ket_out_11010 OUTPUT_CERT = sd41_compose_idx 1 5"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def Let_def by simp
  have sel_tr8: "out_r2b_spec8_trace OUTPUT_CERT = mat8_trace sd41_spec8_uniform"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def Let_def by simp
  have sel_w0: "out_r2b_W_hel_r0 OUTPUT_CERT = sd41_W_2b 5 0"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def Let_def by simp
  have sel_wb1: "out_r2b_W_beth_r1 OUTPUT_CERT = sd41_W_2b 5 26"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def Let_def by simp
  have sel_wb2: "out_r2b_W_beth_r2 OUTPUT_CERT = sd41_W_2b 5 19"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def Let_def by simp

  have sel_din_up:
    "out_r2b_dyson_in_up OUTPUT_CERT
     = sd41_dyson_abs_G_sq_2b 20 (23023 / 25) (- 135) (7 / 80) 5 (181 / 5) 15 27 38 0"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def
              reg_2b_quantenport_kobalt_50c_def Let_def by simp
  have sel_din_dn:
    "out_r2b_dyson_in_dn OUTPUT_CERT
     = sd41_dyson_abs_G_sq_2b 20 (23023 / 25) (- 135) (7 / 80) 5 (181 / 5) 15 27 38 16"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def
              reg_2b_quantenport_kobalt_50c_def Let_def by simp
  have sel_dout_up:
    "out_r2b_dyson_out_up OUTPUT_CERT
     = sd41_dyson_abs_G_sq_2b (- 724 / 5) (23023 / 25) (- 135) (7 / 80) 5 (181 / 5) 15 27 38 0"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def
              reg_2b_quantenport_kobalt_50c_def Let_def by simp
  have sel_dout_dn:
    "out_r2b_dyson_out_dn OUTPUT_CERT
     = sd41_dyson_abs_G_sq_2b (- 724 / 5) (23023 / 25) (- 135) (7 / 80) 5 (181 / 5) 15 27 38 16"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def
              reg_2b_quantenport_kobalt_50c_def Let_def by simp

  have sel_c0: "out_r2b_c0_oam_ka OUTPUT_CERT = c0_so_oam_ka"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def
              reg_2b_quantenport_kobalt_50c_def Let_def by simp
  have sel_c1: "out_r2b_c1_sam_ka OUTPUT_CERT = c1_so_sam_ka"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def
              reg_2b_quantenport_kobalt_50c_def Let_def by simp
  have sel_eps_so: "out_r2b_eps_so_ka OUTPUT_CERT = eps_so_port_ka"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def
              reg_2b_quantenport_kobalt_50c_def Let_def by simp
  have sel_pbeth: "out_r2b_port_beth_zero OUTPUT_CERT = so_port_lin c0_so_oam_ka c1_so_sam_ka (- 1)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def
              reg_2b_quantenport_kobalt_50c_def Let_def by simp
  have sel_poam: "out_r2b_port_oam_only OUTPUT_CERT = so_port_lin c0_so_oam_ka c1_so_sam_ka 0"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def
              reg_2b_quantenport_kobalt_50c_def Let_def by simp
  have sel_ppar: "out_r2b_port_parallel OUTPUT_CERT = so_port_lin c0_so_oam_ka c1_so_sam_ka 1"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def
              reg_2b_quantenport_kobalt_50c_def Let_def by simp

  let ?j_par = "so_port_lin c0_so_oam_ka c1_so_sam_ka 1"
  have sel_vb:
    "out_r2b_var32_beth OUTPUT_CERT
     = mat32_variance (sd41_prod_state rho_psi_plus_beth sd41_spec8_uniform)
         (sd41_AB (bell_U_op ?j_par))"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def
              reg_2b_quantenport_kobalt_50c_def Let_def by simp
  have sel_vh:
    "out_r2b_var32_hel OUTPUT_CERT
     = mat32_variance (sd41_prod_state rho_phi_plus_hel sd41_spec8_uniform)
         (sd41_AB (bell_U_op ?j_par))"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def
              reg_2b_quantenport_kobalt_50c_def Let_def by simp
  have sel_wp:
    "out_r2b_w32_psi_p OUTPUT_CERT
     = mat32_expect (sd41_prod_state rho_psi_plus_beth sd41_spec8_uniform) (sd41_AB bell_W_so)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def Let_def by simp
  have sel_wm:
    "out_r2b_w32_psi_m OUTPUT_CERT
     = mat32_expect (sd41_prod_state rho_psi_minus_beth sd41_spec8_uniform) (sd41_AB bell_W_so)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def Let_def by simp
  have sel_w0_mix:
    "out_r2b_w32_mix OUTPUT_CERT
     = mat32_expect (sd41_prod_state rho_mix_beth sd41_spec8_uniform) (sd41_AB bell_W_so)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_register_2b_quantenport_def Let_def by simp

  (* 2. Fidelity-Gate & 5-Qubit-Register-Bijektion *)
  show "out_r2b_fg_eps OUTPUT_CERT = eps_fg_kobalt_50c"
    by (rule sel_fg_eps)
  show "0 < out_r2b_fg_eps OUTPUT_CERT \<and> out_r2b_fg_eps OUTPUT_CERT < 1 / 10"
    unfolding sel_fg_eps
    by (rule conjI[OF fg_kobalt_50c_scheitel_bounds(3) fg_kobalt_50c_scheitel_bounds(4)])
  show "out_r2b_ket_in_10010 OUTPUT_CERT = 18 \<and> out_r2b_ket_out_11010 OUTPUT_CERT = 26"
    unfolding sel_kin sel_kout by (rule sd41_index_bijection_and_ket_step(3))
  show "out_r2b_spec8_trace OUTPUT_CERT = 1"
    unfolding sel_tr8 by (rule sd41_spec8_uniform_trace_one)

  (* 3. CPASS Teil 2B: Dyson-Polfreiheit & Beth-Stummschaltung auf beiden Spinzweigen *)
  have h_ab0: "sd41_ab_idx 0 = 0" unfolding sd41_ab_idx_def by simp
  have h_ab26: "sd41_ab_idx 26 = 1" unfolding sd41_ab_idx_def by simp
  have h_ab19: "sd41_ab_idx 19 = 2" unfolding sd41_ab_idx_def by simp
  have h_r0: "sd41_ab_idx 0 \<in> {0, 3}" unfolding h_ab0 by simp
  have h_r1: "sd41_ab_idx 26 \<in> {1, 2}" unfolding h_ab26 by simp
  have h_r2: "sd41_ab_idx 19 \<in> {1, 2}" unfolding h_ab19 by simp
  have ht_pos: "(0 :: real) < 23023 / 25" by simp
  have h_gap: "abs (- 135 :: real) + (1 / 2) * abs (7 / 80 :: real) < 23023 / 25" by simp

  show "out_r2b_W_hel_r0 OUTPUT_CERT = 5"
    unfolding sel_w0
    by (rule sd41_cpass_2b_dyson_pos_and_beth_silence(3)[OF ht_pos h_gap h_r0])
  have h_wb1_z: "out_r2b_W_beth_r1 OUTPUT_CERT = 0"
    unfolding sel_wb1
    by (rule sd41_cpass_2b_dyson_pos_and_beth_silence(2)[OF ht_pos h_gap h_r1])
  have h_wb2_z: "out_r2b_W_beth_r2 OUTPUT_CERT = 0"
    unfolding sel_wb2
    by (rule sd41_cpass_2b_dyson_pos_and_beth_silence(2)[OF ht_pos h_gap h_r2])
  show "out_r2b_W_beth_r1 OUTPUT_CERT = 0 \<and> out_r2b_W_beth_r2 OUTPUT_CERT = 0"
    by (rule conjI[OF h_wb1_z h_wb2_z])

  have h_din_up: "0 < out_r2b_dyson_in_up OUTPUT_CERT"
    unfolding sel_din_up
    by (rule sd41_cpass_2b_dyson_pos_and_beth_silence(1)[OF ht_pos h_gap])
  have h_din_dn: "0 < out_r2b_dyson_in_dn OUTPUT_CERT"
    unfolding sel_din_dn
    by (rule sd41_cpass_2b_dyson_pos_and_beth_silence(1)[OF ht_pos h_gap])
  show "0 < out_r2b_dyson_in_up OUTPUT_CERT \<and> 0 < out_r2b_dyson_in_dn OUTPUT_CERT"
    by (rule conjI[OF h_din_up h_din_dn])

  have hout_724: "\<not> in_open_band_1d (- 724 / 5) (23023 / 25)"
    unfolding in_open_band_1d_def by simp
  have hnb_up_724: "abs ((- 135 :: real) - (1 / 2) * (7 / 80)) < 23023 / 25" by simp
  have h_sig_out0:
    "\<And>w. kb_sigma_ph_born_guarded (- 724 / 5) (23023 / 25) 0 0 0 w (181 / 5) 15 27 38 = 0"
    by (rule cpass_dyson_out_of_band_bounded(1)[OF ht_pos hout_724 hnb_up_724])
  have hz_0: "sd41_zeeman_branch (7 / 80) 0 = 7 / 80"
    unfolding sd41_zeeman_branch_def by simp
  have hz_16: "sd41_zeeman_branch (7 / 80) 16 = - (7 / 80)"
    unfolding sd41_zeeman_branch_def by simp

  have h_dout_up_pos: "0 < out_r2b_dyson_out_up OUTPUT_CERT"
    unfolding sel_dout_up
    by (rule sd41_cpass_2b_dyson_pos_and_beth_silence(1)[OF ht_pos h_gap])
  have h_dout_up_eval:
    "out_r2b_dyson_out_up OUTPUT_CERT
     = cmod (dyson_G_up_r (- 724 / 5) (H_dot_up (23023 / 25) (- 135) (7 / 80))
              (Re_Sigma_L_1d_full (- 724 / 5) (23023 / 25))
              (Gamma_L_1d_full (- 724 / 5) (23023 / 25)) 0) ^ 2"
    unfolding sel_dout_up sd41_dyson_abs_G_sq_2b_def Let_def hz_0 h_sig_out0 ..
  have h_dout_up_le: "out_r2b_dyson_out_up OUTPUT_CERT \<le> (800 / 628701) ^ 2"
    unfolding h_dout_up_eval
    by (rule kobalt_50c_2b_both_spin_branches_out_of_band_ceilings(1))
  show "0 < out_r2b_dyson_out_up OUTPUT_CERT
        \<and> out_r2b_dyson_out_up OUTPUT_CERT \<le> (800 / 628701) ^ 2"
    by (rule conjI[OF h_dout_up_pos h_dout_up_le])

  have h_dout_dn_pos: "0 < out_r2b_dyson_out_dn OUTPUT_CERT"
    unfolding sel_dout_dn
    by (rule sd41_cpass_2b_dyson_pos_and_beth_silence(1)[OF ht_pos h_gap])
  have h_dout_dn_eval:
    "out_r2b_dyson_out_dn OUTPUT_CERT
     = cmod (dyson_G_up_r (- 724 / 5) (H_dot_up (23023 / 25) (- 135) (- (7 / 80)))
              (Re_Sigma_L_1d_full (- 724 / 5) (23023 / 25))
              (Gamma_L_1d_full (- 724 / 5) (23023 / 25)) 0) ^ 2"
    unfolding sel_dout_dn sd41_dyson_abs_G_sq_2b_def Let_def hz_16 h_sig_out0 ..
  have h_dout_dn_le: "out_r2b_dyson_out_dn OUTPUT_CERT \<le> (800 / 628771) ^ 2"
    unfolding h_dout_dn_eval
    by (rule kobalt_50c_2b_both_spin_branches_out_of_band_ceilings(2))
  show "0 < out_r2b_dyson_out_dn OUTPUT_CERT
        \<and> out_r2b_dyson_out_dn OUTPUT_CERT \<le> (800 / 628771) ^ 2"
    by (rule conjI[OF h_dout_dn_pos h_dout_dn_le])

  (* 4. SAM/OAM-Port-Farkas-Zertifikat & Beth-Nullpunkt *)
  show "600 < out_r2b_c0_oam_ka OUTPUT_CERT"
    unfolding sel_c0 c0_so_oam_ka_def by simp
  show "out_r2b_c0_oam_ka OUTPUT_CERT = out_r2b_c1_sam_ka OUTPUT_CERT"
    unfolding sel_c0 sel_c1 c0_so_oam_ka_def c1_so_sam_ka_def by simp
  show "out_r2b_eps_so_ka OUTPUT_CERT = 1053 / 11000"
    unfolding sel_eps_so eps_so_port_ka_def ..
  show "0 < out_r2b_eps_so_ka OUTPUT_CERT \<and> out_r2b_eps_so_ka OUTPUT_CERT < 1 / 10"
    unfolding sel_eps_so eps_so_port_ka_def by simp
  show "out_r2b_port_beth_zero OUTPUT_CERT = 0"
    unfolding sel_pbeth so_port_lin_def c0_so_oam_ka_def c1_so_sam_ka_def by simp
  show "out_r2b_port_oam_only OUTPUT_CERT = out_r2b_c0_oam_ka OUTPUT_CERT"
    unfolding sel_poam sel_c0 so_port_lin_def by simp
  show "out_r2b_port_parallel OUTPUT_CERT = 2 * out_r2b_c0_oam_ka OUTPUT_CERT"
    unfolding sel_ppar sel_c0 so_port_lin_def c0_so_oam_ka_def c1_so_sam_ka_def by simp

  (* 5. 32x32-Bell-Port-Trennung ohne 32x32-Summen-Entfaltung *)
  have h_vb0: "out_r2b_var32_beth OUTPUT_CERT = 0"
    unfolding sel_vb
    by (rule sd41_bell_moments_32_eq_4(1)[OF sd41_spec8_uniform_trace_one])
  have h_vh_eq: "out_r2b_var32_hel OUTPUT_CERT = ?j_par ^ 2"
    unfolding sel_vh
    by (rule sd41_bell_moments_32_eq_4(2)[OF sd41_spec8_uniform_trace_one])
  have h_vh_gt: "1000000 < out_r2b_var32_hel OUTPUT_CERT"
    unfolding h_vh_eq so_port_lin_def c0_so_oam_ka_def c1_so_sam_ka_def
    by (simp add: power2_eq_square)
  show "out_r2b_var32_beth OUTPUT_CERT = 0 \<and> 1000000 < out_r2b_var32_hel OUTPUT_CERT"
    by (rule conjI[OF h_vb0 h_vh_gt])

  have h_wp1: "out_r2b_w32_psi_p OUTPUT_CERT = 1"
    unfolding sel_wp by (rule sd41_bell_moments_32_eq_4(3)[OF sd41_spec8_uniform_trace_one])
  have h_wm1: "out_r2b_w32_psi_m OUTPUT_CERT = - 1"
    unfolding sel_wm by (rule sd41_bell_moments_32_eq_4(4)[OF sd41_spec8_uniform_trace_one])
  have h_w0z: "out_r2b_w32_mix OUTPUT_CERT = 0"
    unfolding sel_w0_mix by (rule sd41_bell_moments_32_eq_4(5)[OF sd41_spec8_uniform_trace_one])
  show "out_r2b_w32_psi_p OUTPUT_CERT = 1
        \<and> out_r2b_w32_psi_m OUTPUT_CERT = - 1
        \<and> out_r2b_w32_mix OUTPUT_CERT = 0"
    using h_wp1 h_wm1 h_w0z by simp

  (* 6. Universelle Strukturgarantien (Phononendrehimpuls, 201-Pt-Adjungiertheit, 6-Wege-Bell) *)
  show "\<And>abs_G_sq Gamma_L f_L re_part Sigma_lt Sigma_gt I_V1 chi_pol ell sigma_sam e_ch hbar A_chan.
          \<lbrakk>0 < hbar; 0 < e_ch; 0 < A_chan\<rbrakk> \<Longrightarrow>
          drehimpuls_stromdichte_explizit
            (kb_J_ph_spec abs_G_sq Gamma_L f_L (kb_sigma_retarded re_part Sigma_lt Sigma_gt) Sigma_lt)
            e_ch hbar A_chan
          = drehimpuls_stromdichte_py (kb_J_s_spec abs_G_sq Gamma_L f_L Sigma_lt Sigma_gt) e_ch A_chan
          \<and> ishe_stromdichte_landauer_G0 (port_I_V_spin_orbit I_V1 chi_pol ell sigma_sam) e_ch hbar A_chan
            = ishe_stromdichte_landauer_G0 (port_I_V_oam I_V1 chi_pol ell) e_ch hbar A_chan
              + ishe_stromdichte_landauer_G0 (port_I_V_sam I_V1 chi_pol sigma_sam) e_ch hbar A_chan"
  proof -
    fix abs_G_sq Gamma_L f_L re_part :: real
      and Sigma_lt Sigma_gt :: complex
      and I_V1 chi_pol ell sigma_sam e_ch hbar A_chan :: real
    assume hhb: "0 < hbar" and he: "0 < e_ch" and hA: "0 < A_chan"
    have p1:
      "drehimpuls_stromdichte_explizit
         (kb_J_ph_spec abs_G_sq Gamma_L f_L (kb_sigma_retarded re_part Sigma_lt Sigma_gt) Sigma_lt)
         e_ch hbar A_chan
       = drehimpuls_stromdichte_py (kb_J_s_spec abs_G_sq Gamma_L f_L Sigma_lt Sigma_gt) e_ch A_chan"
      by (rule phonon_drehimpuls_landauer_sam_oam_split(1)[OF hhb he hA])
    have p2:
      "ishe_stromdichte_landauer_G0 (port_I_V_spin_orbit I_V1 chi_pol ell sigma_sam) e_ch hbar A_chan
       = ishe_stromdichte_landauer_G0 (port_I_V_oam I_V1 chi_pol ell) e_ch hbar A_chan
         + ishe_stromdichte_landauer_G0 (port_I_V_sam I_V1 chi_pol sigma_sam) e_ch hbar A_chan"
      by (rule phonon_drehimpuls_landauer_sam_oam_split(4)[OF hhb he hA])
    show "drehimpuls_stromdichte_explizit
            (kb_J_ph_spec abs_G_sq Gamma_L f_L (kb_sigma_retarded re_part Sigma_lt Sigma_gt) Sigma_lt)
            e_ch hbar A_chan
          = drehimpuls_stromdichte_py (kb_J_s_spec abs_G_sq Gamma_L f_L Sigma_lt Sigma_gt) e_ch A_chan
          \<and> ishe_stromdichte_landauer_G0 (port_I_V_spin_orbit I_V1 chi_pol ell sigma_sam) e_ch hbar A_chan
            = ishe_stromdichte_landauer_G0 (port_I_V_oam I_V1 chi_pol ell) e_ch hbar A_chan
              + ishe_stromdichte_landauer_G0 (port_I_V_sam I_V1 chi_pol sigma_sam) e_ch hbar A_chan"
      by (rule conjI[OF p1 p2])
  qed

  show "\<And>k (w :: real) f g.
          (\<Sum>i < 201. f i * (grid_shift_minus 201 k g i * w))
          = (\<Sum>j < 201. (grid_shift_plus 201 k f j * w) * g j)"
    by (rule fg_scba_201pt_shift_adjoint(1))

  have hj_nz: "out_r2b_port_parallel OUTPUT_CERT \<noteq> 0"
    unfolding sel_ppar so_port_lin_def c0_so_oam_ka_def c1_so_sam_ka_def by simp
  show "\<And>Spec8. mat8_trace Spec8 = 1 \<Longrightarrow>
          distinct
            [sd41_bell_signature_32 (out_r2b_port_parallel OUTPUT_CERT)
               (sd41_prod_state rho_psi_plus_beth Spec8),
             sd41_bell_signature_32 (out_r2b_port_parallel OUTPUT_CERT)
               (sd41_prod_state rho_psi_minus_beth Spec8),
             sd41_bell_signature_32 (out_r2b_port_parallel OUTPUT_CERT)
               (sd41_prod_state rho_mix_beth Spec8),
             sd41_bell_signature_32 (out_r2b_port_parallel OUTPUT_CERT)
               (sd41_prod_state rho_phi_plus_hel Spec8),
             sd41_bell_signature_32 (out_r2b_port_parallel OUTPUT_CERT)
               (sd41_prod_state rho_phi_minus_hel Spec8),
             sd41_bell_signature_32 (out_r2b_port_parallel OUTPUT_CERT)
               (sd41_prod_state rho_mix_hel Spec8)]"
  proof -
    fix Spec8 :: mat8_real
    assume h_tr1: "mat8_trace Spec8 = 1"
    show "distinct
            [sd41_bell_signature_32 (out_r2b_port_parallel OUTPUT_CERT)
               (sd41_prod_state rho_psi_plus_beth Spec8),
             sd41_bell_signature_32 (out_r2b_port_parallel OUTPUT_CERT)
               (sd41_prod_state rho_psi_minus_beth Spec8),
             sd41_bell_signature_32 (out_r2b_port_parallel OUTPUT_CERT)
               (sd41_prod_state rho_mix_beth Spec8),
             sd41_bell_signature_32 (out_r2b_port_parallel OUTPUT_CERT)
               (sd41_prod_state rho_phi_plus_hel Spec8),
             sd41_bell_signature_32 (out_r2b_port_parallel OUTPUT_CERT)
               (sd41_prod_state rho_phi_minus_hel Spec8),
             sd41_bell_signature_32 (out_r2b_port_parallel OUTPUT_CERT)
               (sd41_prod_state rho_mix_hel Spec8)]"
      by (rule sd41_32x32_bell_port_complete_separation[OF h_tr1 hj_nz])
  qed
qed

end
'''

def schreibe_vertex_slot_thy(
    ziel_pfad: str = os.path.join('slots', 'register_2b_quantenport', 'Vertex_Slot_Register_2B_Quantenport.thy'),
    overwrite: bool = False,
) -> str:
    assert all(ord(ch) < 128 for ch in VERTEX_SLOT_THY_SRC)
    os.makedirs(os.path.dirname(os.path.abspath(ziel_pfad)), exist_ok=True)
    if (not os.path.isfile(ziel_pfad)) or overwrite:
        with open(ziel_pfad, 'w', encoding='ascii', newline='\n') as fh:
            fh.write(VERTEX_SLOT_THY_SRC)
    return os.path.abspath(ziel_pfad)


def main():
    parser = argparse.ArgumentParser(description="32x32-Register <-> CPASS-2B <-> Drehimpuls-Quantenport Generator")
    parser.add_argument(
        "--out-thy",
        default=os.path.join("slots", "register_2b_quantenport", "Werte_Uebergabe_Register_2B_Quantenport.thy"),
        help="Zielpfad fuer Schicht-2-Uebergabe-.thy",
    )
    parser.add_argument("--check-only", action="store_true", help="Nur Python-/Farkas-/32x32-Checks ohne .thy-Schreiben")
    parser.add_argument("--write-vertex", action="store_true", help="Schreibt/aktualisiert auch Schicht 3 (Vertex_Slot_Register_2B_Quantenport.thy)")
    args = parser.parse_args()

    info = pruefe_und_berechne_register_2b_port() if args.check_only else schreibe_register_2b_quantenport_thy(args.out_thy)
    print(
        f"[REGISTER_2B_QUANTENPORT_OK] {info['tool_id']} | Spinmodul={info['spinmodul_sha256'][:12]} | "
        f"c0_OAM=c1_SAM={info['c0_oam']} kA/m^2 | eps_SO={info['eps_so']} kA/m^2 | "
        f"|J_L,ph-J_L,s|={info['max_ph_spin_err']:.1e} | 32x32-Bell=6/6 getrennt"
    )
    if not args.check_only:
        vtx_default = os.path.join(os.path.dirname(os.path.abspath(args.out_thy)), "Vertex_Slot_Register_2B_Quantenport.thy")
        vtx_pfad = schreibe_vertex_slot_thy(vtx_default, overwrite=args.write_vertex)
        print(f"[Schicht-2 .thy geschrieben] {info['thy_pfad']}")
        print(f"[Schicht-3 .thy bereit]      {vtx_pfad}")


if __name__ == "__main__":
    main()
