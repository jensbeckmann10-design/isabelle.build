theory Vertex_OES_Slot_Kobalt_50C
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Werte_Uebergabe_OES_Kobalt_50C
begin

(* =========================================================================
   SCHICHT 3 (SUBSLOT OES_KOBALT_50C): ANNAHMENFREIER LIVE-OES-VERTEX-SLOT
   Koppelt das Zwei-Linien-OES-Zertifikat bis zu J_s > 0 und U_cpass > 0 durch.
   ========================================================================= *)

interpretation oes_kobalt_50c_exp: chiral_magneto_cpass_experiment
  where y0 = "7 / 64" and y1 = "175 / 352" and y2 = "25 / 64" and y3 = "1 / 352"
    and a0_0 = "- 1" and a1_0 = "0" and a2_0 = "0" and rhs0 = "- 593 / 50"
    and a0_1 = "1" and a1_1 = "3 / 2" and a2_1 = "9 / 4" and rhs1 = "53 / 4"
    and a0_2 = "- 1" and a1_2 = "- 2" and a2_2 = "- 4" and rhs2 = "- 66713 / 5000"
    and a0_3 = "1" and a1_3 = "25 / 2" and a2_3 = "625 / 4" and rhs3 = "1589 / 100"
    and c0 = "c0_oes_kobalt_50c" and c1 = "c1_oes_kobalt_50c"
    and c2 = "c2_oes_kobalt_50c" and eps = "eps_oes_kobalt_50c"
    and delta_E = "delta_E_ir_pair"
    and I1_lp = "I1_lp_kobalt_50c" and I2_lp = "I2_lp_kobalt_50c"
    and I1_min = "I1_min_kobalt_50c" and I2_max = "I2_max_kobalt_50c"
    and T_amb = "6463 / 20" and T_center = "350" and T_melt = "35363 / 20"
    and h_sheath = "120" and k_eV_K = "11604" and k_solid = "80" and diff_fac = "1 / 2"
    and d1 = "1 / 10" and ell_k0 = "1 / 20000000" and lambda_sd = "19 / 500000000"
    and Z_ir = "104904000" and Z_sub = "42008000" and cov = "1 / 5"
    and t_hop = "23023 / 25" and ed_shift = "- 135" and zeeman = "7 / 80"
    and W_base = "5" and theta = "pi / 4" and p_gas = "2"
    and re_part = "0" and re_lt = "0" and re_gt = "0"
    and kB = "86173 / 1000000" and omega = "36" and E = "20" and mu = "15"
  by (unfold_locales,
      simp_all add: lp_row_slack_def
                    c0_oes_kobalt_50c_def c1_oes_kobalt_50c_def
                    c2_oes_kobalt_50c_def eps_oes_kobalt_50c_def
                    delta_E_ir_pair_def I1_lp_kobalt_50c_def I2_lp_kobalt_50c_def
                    I1_min_kobalt_50c_def I2_max_kobalt_50c_def
                    oes_kobalt_50c_live_sheath_hot[simplified]
                    tilt_45deg_bounds)

record vertex_oes_ausgabe =
  out_oes_eps_star :: real
  out_oes_Te_min   :: real
  out_oes_Te_lp    :: real
  out_oes_T_back   :: real
  out_oes_T_R_eff  :: real
  out_oes_J_s      :: real
  out_oes_E_cpass  :: real
  out_oes_U_cpass  :: real

definition TOOL_ID :: string where
  "TOOL_ID = ''vertex_oes_zwei_linien_kobalt_50c''"

definition INPUT_VARS :: lp_kalib_register where
  "INPUT_VARS = reg_oes_kobalt_50c"

definition kobalt_50c_bilayer_E_out :: real where
  "kobalt_50c_bilayer_E_out = cpass_port_E_field
     oes_kobalt_50c_exp.J_s_forward
     ((2034 / 10000000000000) ^ 2)
     (1519267 * 1000000)
     (1 / 5) (1 / 50) (3 / 25)
     12000000
     (5 / 38)
     0"

definition kobalt_50c_bilayer_U_out :: real where
  "kobalt_50c_bilayer_U_out = cpass_port_U_rim kobalt_50c_bilayer_E_out (3 / 10) 0"

definition OUTPUT_CERT :: vertex_oes_ausgabe where
  "OUTPUT_CERT = \<lparr>
     out_oes_eps_star = oes_kobalt_50c_exp.eps_star,
     out_oes_Te_min   = delta_E_ir_pair / ln (I2_max_kobalt_50c / I1_min_kobalt_50c),
     out_oes_Te_lp    = oes_kobalt_50c_exp.Te_lp,
     out_oes_T_back   = oes_kobalt_50c_exp.T_back_ax,
     out_oes_T_R_eff  = oes_kobalt_50c_exp.T_R_eff,
     out_oes_J_s      = oes_kobalt_50c_exp.J_s_forward,
     out_oes_E_cpass  = kobalt_50c_bilayer_E_out,
     out_oes_U_cpass  = kobalt_50c_bilayer_U_out \<rparr>"

theorem execute_task:
  shows "out_oes_eps_star OUTPUT_CERT = reg_eps INPUT_VARS"
    and "I1_min_kobalt_50c \<le> I1_lp_kobalt_50c - reg_eps INPUT_VARS"
    and "I2_lp_kobalt_50c + reg_eps INPUT_VARS \<le> I2_max_kobalt_50c"
    and "out_oes_Te_min OUTPUT_CERT \<le> out_oes_Te_lp OUTPUT_CERT"
    and "out_oes_T_back OUTPUT_CERT < out_oes_T_R_eff OUTPUT_CERT"
    and "out_oes_T_R_eff OUTPUT_CERT < 35363 / 20"
    and "oes_kobalt_50c_exp.J_ph_forward = out_oes_J_s OUTPUT_CERT"
    and "0 < out_oes_J_s OUTPUT_CERT"
    and "0 < out_oes_E_cpass OUTPUT_CERT"
    and "0 < out_oes_U_cpass OUTPUT_CERT"
    and "out_oes_E_cpass OUTPUT_CERT * (pi * (3 / 10)) \<le> out_oes_U_cpass OUTPUT_CERT"
proof -
  have sel_eps_in: "reg_eps INPUT_VARS = eps_oes_kobalt_50c"
    unfolding INPUT_VARS_def reg_oes_kobalt_50c_def by simp
  have sel_eps: "out_oes_eps_star OUTPUT_CERT = oes_kobalt_50c_exp.eps_star"
    unfolding OUTPUT_CERT_def by simp
  have sel_Te_min: "out_oes_Te_min OUTPUT_CERT = delta_E_ir_pair / ln (I2_max_kobalt_50c / I1_min_kobalt_50c)"
    unfolding OUTPUT_CERT_def by simp
  have sel_Te_lp: "out_oes_Te_lp OUTPUT_CERT = oes_kobalt_50c_exp.Te_lp"
    unfolding OUTPUT_CERT_def by simp
  have sel_T_back: "out_oes_T_back OUTPUT_CERT = oes_kobalt_50c_exp.T_back_ax"
    unfolding OUTPUT_CERT_def by simp
  have sel_T_R: "out_oes_T_R_eff OUTPUT_CERT = oes_kobalt_50c_exp.T_R_eff"
    unfolding OUTPUT_CERT_def by simp
  have sel_J_s: "out_oes_J_s OUTPUT_CERT = oes_kobalt_50c_exp.J_s_forward"
    unfolding OUTPUT_CERT_def by simp
  have sel_E: "out_oes_E_cpass OUTPUT_CERT = kobalt_50c_bilayer_E_out"
    unfolding OUTPUT_CERT_def by simp
  have sel_U: "out_oes_U_cpass OUTPUT_CERT = kobalt_50c_bilayer_U_out"
    unfolding OUTPUT_CERT_def by simp

  show "out_oes_eps_star OUTPUT_CERT = reg_eps INPUT_VARS"
    unfolding sel_eps sel_eps_in eps_oes_kobalt_50c_def oes_kobalt_50c_exp.eps_star_def
    by simp
  show "I1_min_kobalt_50c \<le> I1_lp_kobalt_50c - reg_eps INPUT_VARS"
    unfolding sel_eps_in
    by (rule oes_kobalt_50c_boltzmann_interval_guards(3))
  show "I2_lp_kobalt_50c + reg_eps INPUT_VARS \<le> I2_max_kobalt_50c"
    unfolding sel_eps_in
    by (rule oes_kobalt_50c_boltzmann_interval_guards(6))
  show "out_oes_Te_min OUTPUT_CERT \<le> out_oes_Te_lp OUTPUT_CERT"
    unfolding sel_Te_min sel_Te_lp
    by (rule oes_kobalt_50c_exp.certified_oes_Te_bound)
  show "out_oes_T_back OUTPUT_CERT < out_oes_T_R_eff OUTPUT_CERT"
    unfolding sel_T_back sel_T_R
    by (rule oes_kobalt_50c_exp.certified_kapitza_gradient)
  show "out_oes_T_R_eff OUTPUT_CERT < 35363 / 20"
    unfolding sel_T_R
    by (rule oes_kobalt_50c_exp.certified_lattice_melt_safety)
  show "oes_kobalt_50c_exp.J_ph_forward = out_oes_J_s OUTPUT_CERT"
    unfolding sel_J_s
    by (rule oes_kobalt_50c_exp.certified_spin_phonon_conservation)

  have hJs_raw: "0 < oes_kobalt_50c_exp.J_s_forward"
    by (rule oes_kobalt_50c_exp.certified_positive_cpass_current)
  show "0 < out_oes_J_s OUTPUT_CERT"
    unfolding sel_J_s by (rule hJs_raw)

  have hA: "(0 :: real) < (2034 / 10000000000000) ^ 2" by simp
  have hsc: "(0 :: real) < 1519267 * 1000000" by simp
  have hc0: "(0 :: real) \<le> 1 / 5" by simp
  have hc1: "(1 / 5 :: real) \<le> 1" by simp
  have hts: "(0 :: real) < 1 / 50" by simp
  have htl: "(1 / 50 :: real) \<le> 3 / 25" by simp
  have hxs: "(0 :: real) \<le> 5 / 38" by simp
  have hdm: "(0 :: real) < 3 / 10" by simp
  have hb1: "(- 1 :: real) < 0" by simp
  have hb2: "(0 :: real) < 1" by simp

  have hE_pos: "0 < kobalt_50c_bilayer_E_out"
    unfolding kobalt_50c_bilayer_E_out_def
    by (rule cpass_port_U_rim_positive(1)[OF hJs_raw hA hsc hc0 hc1 hts htl hxs hdm hb1 hb2])
  have hU_pos: "0 < kobalt_50c_bilayer_U_out"
    unfolding kobalt_50c_bilayer_U_out_def kobalt_50c_bilayer_E_out_def
    by (rule cpass_port_U_rim_positive(2)[OF hJs_raw hA hsc hc0 hc1 hts htl hxs hdm hb1 hb2])
  have hU_ge: "kobalt_50c_bilayer_E_out * (pi * (3 / 10)) \<le> kobalt_50c_bilayer_U_out"
    unfolding kobalt_50c_bilayer_U_out_def kobalt_50c_bilayer_E_out_def
    by (rule cpass_port_U_rim_positive(3)[OF hJs_raw hA hsc hc0 hc1 hts htl hxs hdm hb1 hb2])

  show "0 < out_oes_E_cpass OUTPUT_CERT"
    unfolding sel_E by (rule hE_pos)
  show "0 < out_oes_U_cpass OUTPUT_CERT"
    unfolding sel_U by (rule hU_pos)
  show "out_oes_E_cpass OUTPUT_CERT * (pi * (3 / 10)) \<le> out_oes_U_cpass OUTPUT_CERT"
    unfolding sel_E sel_U by (rule hU_ge)
qed

end
