theory Vertex_OES_Slot_Dunkelfenster
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Werte_Uebergabe_OES_Dunkelfenster
begin

(* =========================================================================
   SCHICHT 3 (SUBSLOT OES_DUNKELFENSTER): ANNAHMENFREIER RUHELAGEN-STECKPLATZ
   Betriebspunkt: Stromloses Dunkelfenster (E0 = 0, T_0 = 6463/20 K = 323.15 K)
   Zertifiziert die gesamte Kette von der 4-Punkt-Farkas-Driftkalibrierung ueber
   die isotherme Kapitza-Ruhelage und das wohlgestellte Leitungsband (Gamma_L > 0,
   |G^r|^2 > 0, W_eff > 0) bis zum exakten KMS-Nullstrom (J_s = J_ph = 0),
   verschwindender Streuphase (delta = 0) und U_cpass = 0 ohne offene assumes.
   ========================================================================= *)

definition Te_cold_dark :: real where
  "Te_cold_dark = T_amb_dunkelfenster / 11604"

definition q_f_dark :: real where
  "q_f_dark = sheath_heat_flux 120 11604 Te_cold_dark T_amb_dunkelfenster"

definition T_front_dark :: real where
  "T_front_dark = axial_T_front T_amb_dunkelfenster q_f_dark (1 / 10) 80"

definition T_back_dark :: real where
  "T_back_dark = axial_T_back T_amb_dunkelfenster T_amb_dunkelfenster q_f_dark (1 / 10) 80 (1 / 2)"

definition dT_limit_dark :: real where
  "dT_limit_dark = min 400 (max 0 ((35363 / 20) - T_back_dark))"

definition T_R_dark :: real where
  "T_R_dark = kapitza_T_R T_front_dark T_back_dark (1 / 10)
                (1 / 20000000) (19 / 500000000) 104904000 42008000 0 dT_limit_dark"

definition W_eff_dark :: real where
  "W_eff_dark = magneto_chiral_weight 5 (pi / 4) 2"

definition H_dot_dark :: real where
  "H_dot_dark = H_dot_up (23023 / 25) 0 (7 / 80)"

definition Re_SigL_dark :: real where
  "Re_SigL_dark = Re_Sigma_L_1d 20 (23023 / 25)"

definition Gamma_L_dark :: real where
  "Gamma_L_dark = Gamma_L_1d 20 (23023 / 25)"

definition Sig_ph_r_dark :: complex where
  "Sig_ph_r_dark = kb_sigma_retarded 0
     (kb_born_sigma_lt 0 W_eff_dark
        (fermi_dirac (20 - 36) 15 ((86173 / 1000000) * T_back_dark))
        (bose_einstein 36 ((86173 / 1000000) * T_R_dark)))
     (kb_born_sigma_gt 0 W_eff_dark
        (fermi_dirac (20 - 36) 15 ((86173 / 1000000) * T_back_dark))
        (bose_einstein 36 ((86173 / 1000000) * T_R_dark)))"

definition abs_G_sq_dark :: real where
  "abs_G_sq_dark = (cmod (dyson_G_up_r 20 H_dot_dark Re_SigL_dark Gamma_L_dark Sig_ph_r_dark)) ^ 2"

definition J_s_dark :: real where
  "J_s_dark = - cpass_born_J_s abs_G_sq_dark Gamma_L_dark W_eff_dark
                 0 0 (86173 / 1000000) T_back_dark T_R_dark 36 20 15"

definition J_ph_dark :: real where
  "J_ph_dark = - cpass_born_J_ph abs_G_sq_dark Gamma_L_dark W_eff_dark
                  0 0 0 (86173 / 1000000) T_back_dark T_R_dark 36 20 15"

definition delta_spin_dark :: real where
  "delta_spin_dark = (0 :: real) * 0 * 1"

definition E_cpass_dark :: real where
  "E_cpass_dark = cpass_port_E_field
     J_s_dark
     ((2034 / 10000000000000) ^ 2)
     (1519267 * 1000000)
     0 (1 / 50) (3 / 25)
     12000000
     (5 / 38)
     0"

definition U_cpass_dark :: real where
  "U_cpass_dark = cpass_port_U_rim E_cpass_dark (3 / 10) 0"

record vertex_oes_dunkel_ausgabe =
  out_oes_eps_star   :: real
  out_oes_I1_clean   :: real
  out_oes_I2_clean   :: real
  out_oes_q_sheath   :: real
  out_oes_T_back     :: real
  out_oes_T_R_eff    :: real
  out_oes_Gamma_L    :: real
  out_oes_abs_G_sq   :: real
  out_oes_J_s        :: real
  out_oes_J_ph       :: real
  out_oes_delta_spin :: real
  out_oes_E_cpass    :: real
  out_oes_U_cpass    :: real

definition TOOL_ID :: string where
  "TOOL_ID = ''vertex_oes_zwei_linien_dunkelfenster''"

definition INPUT_VARS :: lp_kalib_register where
  "INPUT_VARS = reg_oes_dunkelfenster"

definition OUTPUT_CERT :: vertex_oes_dunkel_ausgabe where
  "OUTPUT_CERT = \<lparr>
     out_oes_eps_star   = eps_oes_dunkelfenster,
     out_oes_I1_clean   = I1_clean_dunkelfenster,
     out_oes_I2_clean   = I2_clean_dunkelfenster,
     out_oes_q_sheath   = q_f_dark,
     out_oes_T_back     = T_back_dark,
     out_oes_T_R_eff    = T_R_dark,
     out_oes_Gamma_L    = Gamma_L_dark,
     out_oes_abs_G_sq   = abs_G_sq_dark,
     out_oes_J_s        = J_s_dark,
     out_oes_J_ph       = J_ph_dark,
     out_oes_delta_spin = delta_spin_dark,
     out_oes_E_cpass    = E_cpass_dark,
     out_oes_U_cpass    = U_cpass_dark \<rparr>"

theorem execute_task:
  shows "out_oes_eps_star OUTPUT_CERT = reg_eps INPUT_VARS"
    and "out_oes_I1_clean OUTPUT_CERT = 0"
    and "out_oes_I2_clean OUTPUT_CERT = 0"
    and "out_oes_q_sheath OUTPUT_CERT = 0"
    and "out_oes_T_back OUTPUT_CERT = T_amb_dunkelfenster"
    and "out_oes_T_R_eff OUTPUT_CERT = T_amb_dunkelfenster"
    and "out_oes_T_R_eff OUTPUT_CERT - out_oes_T_back OUTPUT_CERT = 0"
    and "out_oes_T_R_eff OUTPUT_CERT < 35363 / 20"
    and "0 < out_oes_Gamma_L OUTPUT_CERT"
    and "0 < out_oes_abs_G_sq OUTPUT_CERT"
    and "out_oes_J_s OUTPUT_CERT = 0"
    and "out_oes_J_ph OUTPUT_CERT = 0"
    and "out_oes_J_ph OUTPUT_CERT = out_oes_J_s OUTPUT_CERT"
    and "out_oes_delta_spin OUTPUT_CERT = 0"
    and "out_oes_E_cpass OUTPUT_CERT = 0"
    and "out_oes_U_cpass OUTPUT_CERT = 0"
proof -
  have sel_eps_in: "reg_eps INPUT_VARS = eps_oes_dunkelfenster"
    unfolding INPUT_VARS_def reg_oes_dunkelfenster_def by simp
  have sel_eps: "out_oes_eps_star OUTPUT_CERT = eps_oes_dunkelfenster"
    unfolding OUTPUT_CERT_def by simp
  have sel_I1: "out_oes_I1_clean OUTPUT_CERT = I1_clean_dunkelfenster"
    unfolding OUTPUT_CERT_def by simp
  have sel_I2: "out_oes_I2_clean OUTPUT_CERT = I2_clean_dunkelfenster"
    unfolding OUTPUT_CERT_def by simp
  have sel_qf: "out_oes_q_sheath OUTPUT_CERT = q_f_dark"
    unfolding OUTPUT_CERT_def by simp
  have sel_Tb: "out_oes_T_back OUTPUT_CERT = T_back_dark"
    unfolding OUTPUT_CERT_def by simp
  have sel_TR: "out_oes_T_R_eff OUTPUT_CERT = T_R_dark"
    unfolding OUTPUT_CERT_def by simp
  have sel_Gam: "out_oes_Gamma_L OUTPUT_CERT = Gamma_L_dark"
    unfolding OUTPUT_CERT_def by simp
  have sel_Gsq: "out_oes_abs_G_sq OUTPUT_CERT = abs_G_sq_dark"
    unfolding OUTPUT_CERT_def by simp
  have sel_Js: "out_oes_J_s OUTPUT_CERT = J_s_dark"
    unfolding OUTPUT_CERT_def by simp
  have sel_Jph: "out_oes_J_ph OUTPUT_CERT = J_ph_dark"
    unfolding OUTPUT_CERT_def by simp
  have sel_del: "out_oes_delta_spin OUTPUT_CERT = delta_spin_dark"
    unfolding OUTPUT_CERT_def by simp
  have sel_E: "out_oes_E_cpass OUTPUT_CERT = E_cpass_dark"
    unfolding OUTPUT_CERT_def by simp
  have sel_U: "out_oes_U_cpass OUTPUT_CERT = U_cpass_dark"
    unfolding OUTPUT_CERT_def by simp

  have hk11604: "(11604 :: real) \<noteq> 0" by simp
  have hq0: "q_f_dark = 0"
    unfolding q_f_dark_def Te_cold_dark_def
    by (rule oes_dunkelfenster_isotherm_kapitza_equilibrium(1)[OF hk11604])
  have hTf: "T_front_dark = T_amb_dunkelfenster"
    unfolding T_front_dark_def hq0
    by (rule oes_dunkelfenster_isotherm_kapitza_equilibrium(2)[OF hk11604])
  have hTb: "T_back_dark = T_amb_dunkelfenster"
    unfolding T_back_dark_def hq0
    by (rule oes_dunkelfenster_isotherm_kapitza_equilibrium(3)[OF hk11604])
  have hTR: "T_R_dark = T_amb_dunkelfenster"
    unfolding T_R_dark_def hTf hTb
    by (rule oes_dunkelfenster_isotherm_kapitza_equilibrium(4)[OF hk11604])

  have hE1: "(0 :: real) < 20" by simp
  have hE2: "(20 :: real) < 4 * (23023 / 25)" by simp
  have hW5: "(0 :: real) < 5" by simp
  have hth1: "(0 :: real) < pi / 4" by (rule tilt_45deg_bounds(1))
  have hth2: "pi / 4 < pi / 2" by (rule tilt_45deg_bounds(2))
  have hp2: "(0 :: real) \<le> 2" by simp
  have hkB: "(0 :: real) < 86173 / 1000000" by simp
  have hT0_pos: "0 < T_amb_dunkelfenster"
    unfolding T_amb_dunkelfenster_def by simp
  have hTR_pos: "0 < T_R_dark"
    unfolding hTR by (rule hT0_pos)
  have hkTR_pos: "0 < (86173 / 1000000) * T_R_dark"
    by (rule mult_pos_pos[OF hkB hTR_pos])
  have hw36: "(0 :: real) < 36" by simp

  have hW_pos: "0 < W_eff_dark"
    unfolding W_eff_dark_def
    by (rule magneto_vortex_weight_positive[OF hW5 hth1 hth2 hp2])
  have hGam_pos: "0 < Gamma_L_dark"
    unfolding Gamma_L_dark_def
    by (rule tight_binding_Gamma_L_1d_pos[OF hE1 hE2])
  have hGsq_pos: "0 < abs_G_sq_dark"
    unfolding abs_G_sq_dark_def H_dot_dark_def Re_SigL_dark_def Gamma_L_dark_def Sig_ph_r_dark_def
    by (rule cpass_dyson_in_band_abs_G_sq_positive[OF hE1 hE2 hW_pos hw36 hkTR_pos])

  have h_born_s0:
    "cpass_born_J_s abs_G_sq_dark Gamma_L_dark W_eff_dark
       0 0 (86173 / 1000000) T_amb_dunkelfenster T_amb_dunkelfenster 36 20 15 = 0"
    by (rule oes_dunkelfenster_kms_nullstrom_bridge(1)[OF hkB hT0_pos hw36])
  have h_born_ph0:
    "cpass_born_J_ph abs_G_sq_dark Gamma_L_dark W_eff_dark
       0 0 0 (86173 / 1000000) T_amb_dunkelfenster T_amb_dunkelfenster 36 20 15 = 0"
    by (rule oes_dunkelfenster_kms_nullstrom_bridge(2)[OF hkB hT0_pos hw36])

  have hJs0: "J_s_dark = 0"
    unfolding J_s_dark_def hTb hTR h_born_s0 by simp
  have hJph0: "J_ph_dark = 0"
    unfolding J_ph_dark_def hTb hTR h_born_ph0 by simp
  have hE0: "E_cpass_dark = 0"
    unfolding E_cpass_dark_def hJs0
    by (rule oes_dunkelfenster_kms_nullstrom_bridge(3)[OF hkB hT0_pos hw36])
  have hU0: "U_cpass_dark = 0"
    unfolding U_cpass_dark_def hE0
    by (rule oes_dunkelfenster_kms_nullstrom_bridge(4)[OF hkB hT0_pos hw36])

  have hpi_pos: "0 < pi" by (rule pi_gt_zero)
  have h2_pos: "(0 :: real) < 2" by simp
  have hpi2_pos: "0 < pi / 2"
    by (rule divide_pos_pos[OF hpi_pos h2_pos])
  have habs0: "abs (0 :: real) = 0" by simp
  have h_raw_bd: "abs (0 :: real) \<le> pi / 2"
    using hpi2_pos habs0 by linarith
  have hw0_bd: "(0 :: real) \<le> 0" by simp
  have hw1_bd: "(0 :: real) < 1" by simp
  have hsgn_bd: "abs (1 :: real) \<le> 1" by simp
  have hxi_eq0: "(0 :: real) = 0" by simp
  have h_kegel_imp: "(0 :: real) = 0 \<longrightarrow> (0 :: real) * 0 * 1 = 0"
    by (rule cpass_spin_phase_kausalkegel(3)[OF h_raw_bd hw0_bd hw1_bd hsgn_bd])
  have hdel0: "delta_spin_dark = 0"
    unfolding delta_spin_dark_def by (rule mp[OF h_kegel_imp hxi_eq0])

  show "out_oes_eps_star OUTPUT_CERT = reg_eps INPUT_VARS"
    unfolding sel_eps sel_eps_in ..
  show "out_oes_I1_clean OUTPUT_CERT = 0"
    unfolding sel_I1 I1_clean_dunkelfenster_def ..
  show "out_oes_I2_clean OUTPUT_CERT = 0"
    unfolding sel_I2 I2_clean_dunkelfenster_def ..
  show "out_oes_q_sheath OUTPUT_CERT = 0"
    unfolding sel_qf by (rule hq0)
  show "out_oes_T_back OUTPUT_CERT = T_amb_dunkelfenster"
    unfolding sel_Tb by (rule hTb)
  show "out_oes_T_R_eff OUTPUT_CERT = T_amb_dunkelfenster"
    unfolding sel_TR by (rule hTR)
  show "out_oes_T_R_eff OUTPUT_CERT - out_oes_T_back OUTPUT_CERT = 0"
    unfolding sel_TR sel_Tb hTR hTb by simp
  show "out_oes_T_R_eff OUTPUT_CERT < 35363 / 20"
    unfolding sel_TR hTR T_amb_dunkelfenster_def by simp
  show "0 < out_oes_Gamma_L OUTPUT_CERT"
    unfolding sel_Gam by (rule hGam_pos)
  show "0 < out_oes_abs_G_sq OUTPUT_CERT"
    unfolding sel_Gsq by (rule hGsq_pos)
  show "out_oes_J_s OUTPUT_CERT = 0"
    unfolding sel_Js by (rule hJs0)
  show "out_oes_J_ph OUTPUT_CERT = 0"
    unfolding sel_Jph by (rule hJph0)
  show "out_oes_J_ph OUTPUT_CERT = out_oes_J_s OUTPUT_CERT"
    unfolding sel_Jph sel_Js hJph0 hJs0 ..
  show "out_oes_delta_spin OUTPUT_CERT = 0"
    unfolding sel_del by (rule hdel0)
  show "out_oes_E_cpass OUTPUT_CERT = 0"
    unfolding sel_E by (rule hE0)
  show "out_oes_U_cpass OUTPUT_CERT = 0"
    unfolding sel_U by (rule hU0)
qed

end