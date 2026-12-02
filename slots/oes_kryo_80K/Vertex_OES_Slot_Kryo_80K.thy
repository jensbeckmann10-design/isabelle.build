theory Vertex_OES_Slot_Kryo_80K
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Werte_Uebergabe_OES_Kryo_80K
begin

(* =========================================================================
   SCHICHT 3 (SUBSLOT OES_KRYO_80K): ANNAHMENFREIER LIVE-OES-VERTEX-SLOT
   Betriebspunkt: Supraleiter-Bilayer bei 80 K < Tc = 92 K (d1 = 1/25 m, Bad 77 K)
   Koppelt Zwei-Linien-OES, BP-Phononenleitung, Gorter-Casimir-Zweifluessigkeits-
   Partition (Cooper-Kondensat + normaler ISHE-Quasiteilchenkanal) und Meissner-
   Rueckseitenschutz geschlossen bis zu J_s > 0 und U_cpass > 0 durch.
   ========================================================================= *)

(* 1. Kryogene Black-Phosphorus-Phononenleitung (Wiedemann-Franz unter Tc inaktiv) *)
lemma kryo_80k_bp_phonon_conductivity:
  "kappa_ph_bp 80 92 4 25 (1 / 25) = 40000 / 12167"
  unfolding kappa_ph_bp_def
  by (simp add: power3_eq_cube)

(* 2. Gorter-Casimir-Zweifluessigkeitsmodell & London-ISHE-Quasiteilchenschutz *)
definition gorter_casimir_psi_sq :: "real \<Rightarrow> real \<Rightarrow> real" where
  "gorter_casimir_psi_sq T Tc = 1 - (T / Tc) ^ 4"

definition london_quasiparticle_fn :: "real \<Rightarrow> real \<Rightarrow> real" where
  "london_quasiparticle_fn T Tc = (T / Tc) ^ 4"

lemma real_pow4_eq:
  fixes x :: real
  shows "x ^ 4 = (x * x) * (x * x)"
proof -
  have h4: "(4 :: nat) = 2 + 2" by simp
  have "x ^ 4 = x ^ (2 + 2)" unfolding h4 ..
  also have "... = (x ^ 2) * (x ^ 2)" by (rule power_add)
  also have "... = (x * x) * (x * x)" by (simp add: power2_eq_square)
  finally show ?thesis .
qed

lemma kryo_gorter_casimir_two_fluid_law:
  fixes T1 T2 Tc :: real
  assumes hT1: "0 < T1"
    and h12: "T1 \<le> T2"
    and h2c: "T2 < Tc"
  shows "0 < gorter_casimir_psi_sq T2 Tc"
    and "gorter_casimir_psi_sq T2 Tc < 1"
    and "0 < london_quasiparticle_fn T2 Tc"
    and "gorter_casimir_psi_sq T2 Tc + london_quasiparticle_fn T2 Tc = 1"
    and "(1 / 100 :: real) \<le> max (1 / 100) (1 - gorter_casimir_psi_sq T2 Tc)"
    and "gorter_casimir_psi_sq T2 Tc \<le> gorter_casimir_psi_sq T1 Tc"
proof -
  have hT2: "0 < T2" using hT1 h12 by linarith
  have hTc: "0 < Tc" using hT2 h2c by linarith
  have hT2_nz: "T2 \<noteq> 0" using hT2 by linarith
  have hTc_nz: "Tc \<noteq> 0" using hTc by linarith
  have hTc_nn: "0 \<le> Tc" using hTc by linarith
  have hr1_pos: "0 < T1 / Tc" by (rule divide_pos_pos[OF hT1 hTc])
  have hr2_pos: "0 < T2 / Tc" by (rule divide_pos_pos[OF hT2 hTc])
  have hr1_nn: "0 \<le> T1 / Tc" using hr1_pos by linarith
  have hr2_nn: "0 \<le> T2 / Tc" using hr2_pos by linarith
  have hr2_lt1: "T2 / Tc < 1" using h2c hTc by (simp add: field_simps)
  have hr12_le: "T1 / Tc \<le> T2 / Tc"
    by (rule divide_right_mono, simp_all add: h12 hTc_nn)

  have h_pow4_lt1: "(T2 / Tc) ^ 4 < 1"
  proof -
    have "(T2 / Tc) ^ 4 < 1 ^ 4"
      by (rule power_strict_mono, simp_all add: hr2_lt1 hr2_nn)
    thus ?thesis by simp
  qed
  have h_pow4_pos: "0 < (T2 / Tc) ^ 4"
    using hT2_nz hTc_nz by simp
  have h_pow4_mono: "(T1 / Tc) ^ 4 \<le> (T2 / Tc) ^ 4"
    by (rule power_mono, simp_all add: hr12_le hr1_nn)

  show "0 < gorter_casimir_psi_sq T2 Tc"
    unfolding gorter_casimir_psi_sq_def using h_pow4_lt1 by linarith
  show "gorter_casimir_psi_sq T2 Tc < 1"
    unfolding gorter_casimir_psi_sq_def using h_pow4_pos by linarith
  show "0 < london_quasiparticle_fn T2 Tc"
    unfolding london_quasiparticle_fn_def by (rule h_pow4_pos)
  show "gorter_casimir_psi_sq T2 Tc + london_quasiparticle_fn T2 Tc = 1"
    unfolding gorter_casimir_psi_sq_def london_quasiparticle_fn_def by linarith
  show "(1 / 100 :: real) \<le> max (1 / 100) (1 - gorter_casimir_psi_sq T2 Tc)"
    by simp
  show "gorter_casimir_psi_sq T2 Tc \<le> gorter_casimir_psi_sq T1 Tc"
    unfolding gorter_casimir_psi_sq_def using h_pow4_mono by linarith
qed

lemma kryo_80k_two_fluid_rationals:
  shows "gorter_casimir_psi_sq 80 92 = 119841 / 279841"
    and "london_quasiparticle_fn 80 92 = 160000 / 279841"
    and "gorter_casimir_psi_sq 77 92 = 36486255 / 71639296"
  unfolding gorter_casimir_psi_sq_def london_quasiparticle_fn_def real_pow4_eq
  by simp_all

definition psi_sq_kryo_80k :: real where
  "psi_sq_kryo_80k = gorter_casimir_psi_sq 80 92"

definition qp_fn_kryo_80k :: real where
  "qp_fn_kryo_80k = london_quasiparticle_fn 80 92"

(* 3. Vollstaendige Master-Locale-Instanziierung mit gekuerzten Konstanten *)
interpretation oes_kryo_80k_exp: chiral_magneto_cpass_experiment
  where y0 = "7 / 64" and y1 = "175 / 352" and y2 = "25 / 64" and y3 = "1 / 352"
    and a0_0 = "- 1" and a1_0 = "0" and a2_0 = "0" and rhs0 = "- 593 / 50"
    and a0_1 = "1" and a1_1 = "3 / 2" and a2_1 = "9 / 4" and rhs1 = "53 / 4"
    and a0_2 = "- 1" and a1_2 = "- 2" and a2_2 = "- 4" and rhs2 = "- 66713 / 5000"
    and a0_3 = "1" and a1_3 = "25 / 2" and a2_3 = "625 / 4" and rhs3 = "1589 / 100"
    and c0 = "c0_oes_kryo_80k" and c1 = "c1_oes_kryo_80k"
    and c2 = "c2_oes_kryo_80k" and eps = "eps_oes_kryo_80k"
    and delta_E = "delta_E_ir_kryo"
    and I1_lp = "I1_lp_kryo_80k" and I2_lp = "I2_lp_kryo_80k"
    and I1_min = "I1_min_kryo_80k" and I2_max = "I2_max_kryo_80k"
    and T_amb = "77" and T_center = "80" and T_melt = "25763 / 20"
    and h_sheath = "95" and k_eV_K = "11604" and k_solid = "40000 / 12167" and diff_fac = "1 / 2"
    and d1 = "1 / 25" and ell_k0 = "3 / 40000000" and lambda_sd = "1 / 20000000"
    and Z_ir = "104904000" and Z_sub = "31500000" and cov = "1 / 2"
    and t_hop = "261" and ed_shift = "- 110" and zeeman = "0"
    and W_base = "5" and theta = "pi / 4" and p_gas = "2"
    and re_part = "0" and re_lt = "0" and re_gt = "0"
    and kB = "86173 / 1000000" and omega = "36" and E = "20" and mu = "15"
  by (unfold_locales,
      simp_all add: lp_row_slack_def
                    c0_oes_kryo_80k_def c1_oes_kryo_80k_def
                    c2_oes_kryo_80k_def eps_oes_kryo_80k_def
                    delta_E_ir_kryo_def I1_lp_kryo_80k_def I2_lp_kryo_80k_def
                    I1_min_kryo_80k_def I2_max_kryo_80k_def
                    oes_kryo_80k_live_sheath_hot[simplified]
                    tilt_45deg_bounds)

record vertex_oes_kryo_ausgabe =
  out_oes_eps_star :: real
  out_oes_Te_min   :: real
  out_oes_Te_lp    :: real
  out_oes_k_solid  :: real
  out_oes_psi_sq   :: real
  out_oes_qp_fn    :: real
  out_oes_T_back   :: real
  out_oes_T_R_eff  :: real
  out_oes_J_s      :: real
  out_oes_E_cpass  :: real
  out_oes_U_cpass  :: real

definition TOOL_ID :: string where
  "TOOL_ID = ''vertex_oes_zwei_linien_kryo_80k''"

definition INPUT_VARS :: lp_kalib_register where
  "INPUT_VARS = reg_oes_kryo_80k"

definition kryo_80k_bilayer_E_out :: real where
  "kryo_80k_bilayer_E_out = cpass_port_E_field
     oes_kryo_80k_exp.J_s_forward
     ((191 / 500000000000) ^ 2)
     (1519267 * 1000000)
     (1 / 2) (1 / 50) (3 / 25)
     500000
     (1 / 10)
     psi_sq_kryo_80k"

definition kryo_80k_bilayer_U_out :: real where
  "kryo_80k_bilayer_U_out = cpass_port_U_rim kryo_80k_bilayer_E_out (3 / 10) 0"

definition OUTPUT_CERT :: vertex_oes_kryo_ausgabe where
  "OUTPUT_CERT = \<lparr>
     out_oes_eps_star = oes_kryo_80k_exp.eps_star,
     out_oes_Te_min   = delta_E_ir_kryo / ln (I2_max_kryo_80k / I1_min_kryo_80k),
     out_oes_Te_lp    = oes_kryo_80k_exp.Te_lp,
     out_oes_k_solid  = 40000 / 12167,
     out_oes_psi_sq   = psi_sq_kryo_80k,
     out_oes_qp_fn    = qp_fn_kryo_80k,
     out_oes_T_back   = oes_kryo_80k_exp.T_back_ax,
     out_oes_T_R_eff  = oes_kryo_80k_exp.T_R_eff,
     out_oes_J_s      = oes_kryo_80k_exp.J_s_forward,
     out_oes_E_cpass  = kryo_80k_bilayer_E_out,
     out_oes_U_cpass  = kryo_80k_bilayer_U_out \<rparr>"

theorem execute_task:
  shows "out_oes_eps_star OUTPUT_CERT = reg_eps INPUT_VARS"
    and "I1_min_kryo_80k \<le> I1_lp_kryo_80k - reg_eps INPUT_VARS"
    and "I2_lp_kryo_80k + reg_eps INPUT_VARS \<le> I2_max_kryo_80k"
    and "out_oes_Te_min OUTPUT_CERT \<le> out_oes_Te_lp OUTPUT_CERT"
    and "out_oes_k_solid OUTPUT_CERT = kappa_ph_bp 80 92 4 25 (1 / 25)"
    and "out_oes_psi_sq OUTPUT_CERT = 119841 / 279841"
    and "0 < out_oes_psi_sq OUTPUT_CERT"
    and "out_oes_psi_sq OUTPUT_CERT < 1"
    and "0 < out_oes_qp_fn OUTPUT_CERT"
    and "out_oes_psi_sq OUTPUT_CERT + out_oes_qp_fn OUTPUT_CERT = 1"
    and "out_oes_psi_sq OUTPUT_CERT \<le> gorter_casimir_psi_sq 77 92"
    and "out_oes_T_back OUTPUT_CERT < 92"
    and "out_oes_T_back OUTPUT_CERT < out_oes_T_R_eff OUTPUT_CERT"
    and "out_oes_T_R_eff OUTPUT_CERT < 25763 / 20"
    and "oes_kryo_80k_exp.J_ph_forward = out_oes_J_s OUTPUT_CERT"
    and "0 < out_oes_J_s OUTPUT_CERT"
    and "0 < out_oes_E_cpass OUTPUT_CERT"
    and "0 < out_oes_U_cpass OUTPUT_CERT"
    and "out_oes_E_cpass OUTPUT_CERT * (pi * (3 / 10)) \<le> out_oes_U_cpass OUTPUT_CERT"
proof -
  have sel_eps_in: "reg_eps INPUT_VARS = eps_oes_kryo_80k"
    unfolding INPUT_VARS_def reg_oes_kryo_80k_def by simp
  have sel_eps: "out_oes_eps_star OUTPUT_CERT = oes_kryo_80k_exp.eps_star"
    unfolding OUTPUT_CERT_def by simp
  have sel_Te_min: "out_oes_Te_min OUTPUT_CERT = delta_E_ir_kryo / ln (I2_max_kryo_80k / I1_min_kryo_80k)"
    unfolding OUTPUT_CERT_def by simp
  have sel_Te_lp: "out_oes_Te_lp OUTPUT_CERT = oes_kryo_80k_exp.Te_lp"
    unfolding OUTPUT_CERT_def by simp
  have sel_k_solid: "out_oes_k_solid OUTPUT_CERT = 40000 / 12167"
    unfolding OUTPUT_CERT_def by simp
  have sel_psi: "out_oes_psi_sq OUTPUT_CERT = gorter_casimir_psi_sq 80 92"
    unfolding OUTPUT_CERT_def psi_sq_kryo_80k_def by simp
  have sel_qp: "out_oes_qp_fn OUTPUT_CERT = london_quasiparticle_fn 80 92"
    unfolding OUTPUT_CERT_def qp_fn_kryo_80k_def by simp
  have sel_T_back: "out_oes_T_back OUTPUT_CERT = oes_kryo_80k_exp.T_back_ax"
    unfolding OUTPUT_CERT_def by simp
  have sel_T_R: "out_oes_T_R_eff OUTPUT_CERT = oes_kryo_80k_exp.T_R_eff"
    unfolding OUTPUT_CERT_def by simp
  have sel_J_s: "out_oes_J_s OUTPUT_CERT = oes_kryo_80k_exp.J_s_forward"
    unfolding OUTPUT_CERT_def by simp
  have sel_E: "out_oes_E_cpass OUTPUT_CERT = kryo_80k_bilayer_E_out"
    unfolding OUTPUT_CERT_def by simp
  have sel_U: "out_oes_U_cpass OUTPUT_CERT = kryo_80k_bilayer_U_out"
    unfolding OUTPUT_CERT_def by simp

  have hT77: "(0 :: real) < 77" by simp
  have hT77_80: "(77 :: real) \<le> 80" by simp
  have hT80_92: "(80 :: real) < 92" by simp

  show "out_oes_eps_star OUTPUT_CERT = reg_eps INPUT_VARS"
    unfolding sel_eps sel_eps_in eps_oes_kryo_80k_def oes_kryo_80k_exp.eps_star_def
    by simp

  show "I1_min_kryo_80k \<le> I1_lp_kryo_80k - reg_eps INPUT_VARS"
    unfolding sel_eps_in
    by (rule oes_kryo_80k_boltzmann_interval_guards(3))

  show "I2_lp_kryo_80k + reg_eps INPUT_VARS \<le> I2_max_kryo_80k"
    unfolding sel_eps_in
    by (rule oes_kryo_80k_boltzmann_interval_guards(6))

  show "out_oes_Te_min OUTPUT_CERT \<le> out_oes_Te_lp OUTPUT_CERT"
    unfolding sel_Te_min sel_Te_lp
    by (rule oes_kryo_80k_exp.certified_oes_Te_bound)

  show "out_oes_k_solid OUTPUT_CERT = kappa_ph_bp 80 92 4 25 (1 / 25)"
    unfolding sel_k_solid
    by (rule kryo_80k_bp_phonon_conductivity[symmetric])

  show "out_oes_psi_sq OUTPUT_CERT = 119841 / 279841"
    unfolding sel_psi
    by (rule kryo_80k_two_fluid_rationals(1))

  show "0 < out_oes_psi_sq OUTPUT_CERT"
    unfolding sel_psi
    by (rule kryo_gorter_casimir_two_fluid_law(1)[OF hT77 hT77_80 hT80_92])

  show "out_oes_psi_sq OUTPUT_CERT < 1"
    unfolding sel_psi
    by (rule kryo_gorter_casimir_two_fluid_law(2)[OF hT77 hT77_80 hT80_92])

  show "0 < out_oes_qp_fn OUTPUT_CERT"
    unfolding sel_qp
    by (rule kryo_gorter_casimir_two_fluid_law(3)[OF hT77 hT77_80 hT80_92])

  show "out_oes_psi_sq OUTPUT_CERT + out_oes_qp_fn OUTPUT_CERT = 1"
    unfolding sel_psi sel_qp
    by (rule kryo_gorter_casimir_two_fluid_law(4)[OF hT77 hT77_80 hT80_92])

  show "out_oes_psi_sq OUTPUT_CERT \<le> gorter_casimir_psi_sq 77 92"
    unfolding sel_psi
    by (rule kryo_gorter_casimir_two_fluid_law(6)[OF hT77 hT77_80 hT80_92])

  show "out_oes_T_back OUTPUT_CERT < 92"
    unfolding sel_T_back
    by (rule oes_kryo_80k_exp.certified_meissner_back_sub_Tc, simp_all)

  show "out_oes_T_back OUTPUT_CERT < out_oes_T_R_eff OUTPUT_CERT"
    unfolding sel_T_back sel_T_R
    by (rule oes_kryo_80k_exp.certified_kapitza_gradient)

  show "out_oes_T_R_eff OUTPUT_CERT < 25763 / 20"
    unfolding sel_T_R
    by (rule oes_kryo_80k_exp.certified_lattice_melt_safety)

  show "oes_kryo_80k_exp.J_ph_forward = out_oes_J_s OUTPUT_CERT"
    unfolding sel_J_s
    by (rule oes_kryo_80k_exp.certified_spin_phonon_conservation)

  have hJs_raw: "0 < oes_kryo_80k_exp.J_s_forward"
    by (rule oes_kryo_80k_exp.certified_positive_cpass_current)

  show "0 < out_oes_J_s OUTPUT_CERT"
    unfolding sel_J_s by (rule hJs_raw)

  have hA:  "(0 :: real) < (191 / 500000000000) ^ 2" by simp
  have hsc: "(0 :: real) < 1519267 * 1000000" by simp
  have hc0: "(0 :: real) \<le> 1 / 2" by simp
  have hc1: "(1 / 2 :: real) \<le> 1" by simp
  have hts: "(0 :: real) < 1 / 50" by simp
  have htl: "(1 / 50 :: real) \<le> 3 / 25" by simp
  have hxs: "(0 :: real) \<le> 1 / 10" by simp
  have hdm: "(0 :: real) < 3 / 10" by simp
  have hb1: "(- 1 :: real) < 0" by simp
  have hb2: "(0 :: real) < 1" by simp

  have hE_pos: "0 < kryo_80k_bilayer_E_out"
    unfolding kryo_80k_bilayer_E_out_def
    by (rule cpass_port_U_rim_positive(1)[OF hJs_raw hA hsc hc0 hc1 hts htl hxs hdm hb1 hb2])

  have hU_pos: "0 < kryo_80k_bilayer_U_out"
    unfolding kryo_80k_bilayer_U_out_def kryo_80k_bilayer_E_out_def
    by (rule cpass_port_U_rim_positive(2)[OF hJs_raw hA hsc hc0 hc1 hts htl hxs hdm hb1 hb2])

  have hU_ge: "kryo_80k_bilayer_E_out * (pi * (3 / 10)) \<le> kryo_80k_bilayer_U_out"
    unfolding kryo_80k_bilayer_U_out_def kryo_80k_bilayer_E_out_def
    by (rule cpass_port_U_rim_positive(3)[OF hJs_raw hA hsc hc0 hc1 hts htl hxs hdm hb1 hb2])

  show "0 < out_oes_E_cpass OUTPUT_CERT"
    unfolding sel_E by (rule hE_pos)

  show "0 < out_oes_U_cpass OUTPUT_CERT"
    unfolding sel_U by (rule hU_pos)

  show "out_oes_E_cpass OUTPUT_CERT * (pi * (3 / 10)) \<le> out_oes_U_cpass OUTPUT_CERT"
    unfolding sel_E sel_U by (rule hU_ge)
qed

end
