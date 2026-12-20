theory Vertex_Bridge_Register_2B_Tomographie
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Werte_Uebergabe_Register_2B_Quantenport
    Vertex_Slot_Register_2B_Quantenport
begin

hide_const (open)
  Beth_Qudit_Tomographie_Bridge.TOOL_ID
  Beth_Qudit_Tomographie_Bridge.OUTPUT_CERT
  Vertex_Slot_Register_2B_Quantenport.TOOL_ID
  Vertex_Slot_Register_2B_Quantenport.INPUT_VARS
  Vertex_Slot_Register_2B_Quantenport.OUTPUT_CERT

(* =========================================================================
   BRUECKENTHEORIE: REGISTER_2B_QUANTENPORT (32x32 / CPASS 2B / LANDAUER-G0)
   <-> BETH_QUDIT_TOMOGRAPHIE_GATE (33-ZUSTANDS-HANDOVER & 2D-BELL-PORT)
   Reines 7-Bit-ASCII fuer Session Toolbar_Tests.
   ========================================================================= *)

(* --- 1. Dynamische Spintronic-ed_shift-Huelle [-350, +350] meV -> 2B-Polfreiheit --- *)

lemma r2bt_spintronic_dynamic_ed_envelope_dyson_2b_pole_free:
  fixes E ed_dyn omega mu_e kT_L kT_R_in W_base :: real and i32 :: nat
  assumes h_ed_clamp: "abs ed_dyn \<le> 350"
  shows "0 < sd41_dyson_abs_G_sq_2b E (23023 / 25) ed_dyn (7 / 80) W_base omega mu_e kT_L kT_R_in i32"
proof -
  have ht: "(0 :: real) < 23023 / 25" by simp
  have hz_abs: "abs (7 / 80 :: real) = 7 / 80" by simp
  have h_gap: "abs ed_dyn + (1 / 2) * abs (7 / 80 :: real) < 23023 / 25"
    using h_ed_clamp unfolding hz_abs by linarith
  show ?thesis
    by (rule sd41_cpass_2b_dyson_pos_and_beth_silence(1)[OF ht h_gap])
qed

(* --- 2. Landauer-zu-Randspannung Transferimpedanz & Farkas-LP auf ell = +1 --- *)

definition c0_ho_u_oam_uV :: real where "c0_ho_u_oam_uV = 47093 / 15000"
definition c1_ho_u_sam_uV :: real where "c1_ho_u_sam_uV = 47093 / 15000"
definition eps_ho_u_port_uV :: real where "eps_ho_u_port_uV = 119 / 30000"
definition kappa_2b_to_tomo_uV_per_ka :: real where
  "kappa_2b_to_tomo_uV_per_ka = 518023 / 104644920"

lemma r2bt_transimpedance_scales_2b_port_to_handover_u_cpass:
  fixes s3 :: real
  shows "0 < kappa_2b_to_tomo_uV_per_ka"
    and "kappa_2b_to_tomo_uV_per_ka * c0_so_oam_ka = c0_ho_u_oam_uV"
    and "kappa_2b_to_tomo_uV_per_ka * c1_so_sam_ka = c1_ho_u_sam_uV"
    and "kappa_2b_to_tomo_uV_per_ka * so_port_lin c0_so_oam_ka c1_so_sam_ka s3
         = so_port_lin c0_ho_u_oam_uV c1_ho_u_sam_uV s3"
proof -
  show "0 < kappa_2b_to_tomo_uV_per_ka"
    unfolding kappa_2b_to_tomo_uV_per_ka_def by simp
  show h0: "kappa_2b_to_tomo_uV_per_ka * c0_so_oam_ka = c0_ho_u_oam_uV"
    unfolding kappa_2b_to_tomo_uV_per_ka_def c0_so_oam_ka_def c0_ho_u_oam_uV_def by simp
  show h1: "kappa_2b_to_tomo_uV_per_ka * c1_so_sam_ka = c1_ho_u_sam_uV"
    unfolding kappa_2b_to_tomo_uV_per_ka_def c1_so_sam_ka_def c1_ho_u_sam_uV_def by simp
  have h_lin:
    "kappa_2b_to_tomo_uV_per_ka * so_port_lin c0_so_oam_ka c1_so_sam_ka s3
     = kappa_2b_to_tomo_uV_per_ka * c0_so_oam_ka
       + (kappa_2b_to_tomo_uV_per_ka * c1_so_sam_ka) * s3"
    unfolding so_port_lin_def by (simp add: distrib_left mult.assoc)
  show "kappa_2b_to_tomo_uV_per_ka * so_port_lin c0_so_oam_ka c1_so_sam_ka s3
        = so_port_lin c0_ho_u_oam_uV c1_ho_u_sam_uV s3"
    unfolding h_lin
    unfolding h0 h1
    unfolding so_port_lin_def ..
qed

lemma ho_ell1_u_cpass_primal_7rows:
  shows "c0_ho_u_oam_uV - c1_ho_u_sam_uV = 0"
    and "0 - so_port_lin c0_ho_u_oam_uV c1_ho_u_sam_uV (- 1) \<le> eps_ho_u_port_uV"
    and "- eps_ho_u_port_uV \<le> 0 - so_port_lin c0_ho_u_oam_uV c1_ho_u_sam_uV (- 1)"
    and "(6287 / 2000) - so_port_lin c0_ho_u_oam_uV c1_ho_u_sam_uV 0 \<le> eps_ho_u_port_uV"
    and "- eps_ho_u_port_uV \<le> (6287 / 2000) - so_port_lin c0_ho_u_oam_uV c1_ho_u_sam_uV 0"
    and "(62751 / 10000) - so_port_lin c0_ho_u_oam_uV c1_ho_u_sam_uV 1 \<le> eps_ho_u_port_uV"
    and "- eps_ho_u_port_uV \<le> (62751 / 10000) - so_port_lin c0_ho_u_oam_uV c1_ho_u_sam_uV 1"
  unfolding so_port_lin_def c0_ho_u_oam_uV_def c1_ho_u_sam_uV_def eps_ho_u_port_uV_def
  by simp_all

lemma ho_ell1_u_cpass_farkas_optimal:
  fixes c0 c1 eps :: real
  assumes hw0: "(6287 / 2000) - so_port_lin c0 c1 0 \<le> eps"
      and hw1: "c0 - c1 = 0"
      and hw2: "- eps \<le> (62751 / 10000) - so_port_lin c0 c1 1"
  shows "eps_ho_u_port_uV \<le> eps"
proof -
  let ?y0 = "2 / 3 :: real"
  let ?y1 = "1 / 3 :: real"
  let ?y2 = "1 / 3 :: real"
  have hy0: "0 \<le> ?y0" by simp
  have hy1: "0 \<le> ?y1" by simp
  have hy2: "0 \<le> ?y2" by simp
  have hf0_eq:
    "so_lp_slack 1 0 1 (6287 / 2000) c0 c1 eps = eps - ((6287 / 2000) - so_port_lin c0 c1 0)"
    unfolding so_lp_slack_def so_port_lin_def by (simp add: algebra_simps)
  have hf0: "0 \<le> so_lp_slack 1 0 1 (6287 / 2000) c0 c1 eps"
    using hw0 unfolding hf0_eq by linarith
  have hf1_eq: "so_lp_slack (- 1) 1 0 0 c0 c1 eps = - (c0 - c1)"
    unfolding so_lp_slack_def by (simp add: algebra_simps)
  have hf1: "0 \<le> so_lp_slack (- 1) 1 0 0 c0 c1 eps"
    using hw1 unfolding hf1_eq by linarith
  have hf2_eq:
    "so_lp_slack (- 1) (- 1) 1 (- (62751 / 10000)) c0 c1 eps
     = ((62751 / 10000) - so_port_lin c0 c1 1) + eps"
    unfolding so_lp_slack_def so_port_lin_def by (simp add: algebra_simps)
  have hf2: "0 \<le> so_lp_slack (- 1) (- 1) 1 (- (62751 / 10000)) c0 c1 eps"
    using hw2 unfolding hf2_eq by linarith
  have hm0: "?y0 * 1 + ?y1 * (- 1) + ?y2 * (- 1) = 0" by simp
  have hm1: "?y0 * 0 + ?y1 * 1 + ?y2 * (- 1) = 0" by simp
  have he1: "?y0 * 1 + ?y1 * 0 + ?y2 * 1 = 1" by simp
  have h_dual: "?y0 * (6287 / 2000) + ?y1 * 0 + ?y2 * (- (62751 / 10000)) \<le> eps"
    by (rule so_farkas_3pt_epscol_weak_duality[OF hy0 hy1 hy2 hm0 hm1 he1 hf0 hf1 hf2])
  have h_eq: "?y0 * (6287 / 2000) + ?y1 * 0 + ?y2 * (- (62751 / 10000)) = eps_ho_u_port_uV"
    unfolding eps_ho_u_port_uV_def by simp
  show ?thesis using h_dual unfolding h_eq .
qed

(* --- 3. 32x32-Bell-Skalenkovarianz & Dual-Kanal-Handover (U_cpass + j_front) --- *)

definition u_hel_handover_uV :: real where "u_hel_handover_uV = 6275126 / 1000000"
definition jf_hel_handover_Am2 :: real where "jf_hel_handover_Am2 = 80623249 / 1000000"

lemma mat4_bell_U_op_scale:
  fixes Rho4 :: mat4_real and kap j_sp :: real
  shows "mat4_expect Rho4 (bell_U_op (kap * j_sp)) = kap * mat4_expect Rho4 (bell_U_op j_sp)"
    and "mat4_variance Rho4 (bell_U_op (kap * j_sp)) = (kap ^ 2) * mat4_variance Rho4 (bell_U_op j_sp)"
proof -
  show h_exp:
    "mat4_expect Rho4 (bell_U_op (kap * j_sp)) = kap * mat4_expect Rho4 (bell_U_op j_sp)"
    unfolding bell_U_op_def mat4_expect_diag_and_W_so_eval(1)
    by (simp add: algebra_simps)
  show "mat4_variance Rho4 (bell_U_op (kap * j_sp)) = (kap ^ 2) * mat4_variance Rho4 (bell_U_op j_sp)"
    unfolding mat4_variance_def
    unfolding h_exp
    unfolding bell_U_op_def mat4_expect_diag_and_W_so_eval(2)
    by (simp add: power2_eq_square algebra_simps)
qed

theorem sd41_32x32_bell_transimpedance_covariance:
  fixes R32 :: mat32_real and Spec8 :: mat8_real and kap j_sp jf_amp :: real
  shows "mat32_expect R32 (sd41_AB (bell_U_op (kap * j_sp)))
         = kap * mat32_expect R32 (sd41_AB (bell_U_op j_sp))"
    and "mat32_variance R32 (sd41_AB (bell_U_op (kap * j_sp)))
         = (kap ^ 2) * mat32_variance R32 (sd41_AB (bell_U_op j_sp))"
    and "sd41_bell_signature_32 (kap * j_sp) R32
         = ((kap ^ 2) * fst (sd41_bell_signature_32 j_sp R32),
            snd (sd41_bell_signature_32 j_sp R32))"
    and "mat8_trace Spec8 = 1 \<Longrightarrow>
         mat32_variance (sd41_prod_state rho_psi_plus_beth Spec8) (sd41_AB (bell_JF_op jf_amp)) = jf_amp ^ 2
         \<and> mat32_variance (sd41_prod_state rho_psi_minus_beth Spec8) (sd41_AB (bell_JF_op jf_amp)) = jf_amp ^ 2"
proof -
  show "mat32_expect R32 (sd41_AB (bell_U_op (kap * j_sp)))
        = kap * mat32_expect R32 (sd41_AB (bell_U_op j_sp))"
    unfolding sd41_AB_mul_and_trace_reduction(2) by (rule mat4_bell_U_op_scale(1))
  show h_v32:
    "mat32_variance R32 (sd41_AB (bell_U_op (kap * j_sp)))
     = (kap ^ 2) * mat32_variance R32 (sd41_AB (bell_U_op j_sp))"
    unfolding sd41_AB_mul_and_trace_reduction(3) by (rule mat4_bell_U_op_scale(2))
  show "sd41_bell_signature_32 (kap * j_sp) R32
        = ((kap ^ 2) * fst (sd41_bell_signature_32 j_sp R32),
           snd (sd41_bell_signature_32 j_sp R32))"
    unfolding sd41_bell_signature_32_def fst_conv snd_conv
    unfolding h_v32 ..
  show "mat8_trace Spec8 = 1 \<Longrightarrow>
        mat32_variance (sd41_prod_state rho_psi_plus_beth Spec8) (sd41_AB (bell_JF_op jf_amp)) = jf_amp ^ 2
        \<and> mat32_variance (sd41_prod_state rho_psi_minus_beth Spec8) (sd41_AB (bell_JF_op jf_amp)) = jf_amp ^ 2"
  proof -
    assume h_sp: "mat8_trace Spec8 = 1"
    have pt_p: "sd41_ptrace (sd41_prod_state rho_psi_plus_beth Spec8) = rho_psi_plus_beth"
      by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_sp rho4_bell_outside_zero(1)])
    have pt_m: "sd41_ptrace (sd41_prod_state rho_psi_minus_beth Spec8) = rho_psi_minus_beth"
      by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_sp rho4_bell_outside_zero(2)])
    show "mat32_variance (sd41_prod_state rho_psi_plus_beth Spec8) (sd41_AB (bell_JF_op jf_amp)) = jf_amp ^ 2
          \<and> mat32_variance (sd41_prod_state rho_psi_minus_beth Spec8) (sd41_AB (bell_JF_op jf_amp)) = jf_amp ^ 2"
      unfolding sd41_AB_mul_and_trace_reduction(3)
      unfolding pt_p pt_m
      by (rule bell_four_states_and_mixtures_complete_separation(8))
  qed
qed

(* --- 4. Exakte 33-Zustands-Handover-Bank (nur auf ell in {0..5} kalibriert) --- *)

record ho33_obs_triple =
  ho_obs_c1    :: real
  ho_obs_pcorr :: real
  ho_obs_u_uV  :: real

definition ho33_neg_c1_ref :: "nat \<Rightarrow> real" where
  "ho33_neg_c1_ref m =
     (if m = 0 then 1
      else if m = 1 then 4549 / 2500
      else if m = 2 then 21299 / 5000
      else if m = 3 then 16639 / 2000
      else if m = 4 then 140011 / 10000
      else 213053 / 10000)"

definition ho33_u_ref_neg :: "nat \<Rightarrow> real" where
  "ho33_u_ref_neg m =
     (if m = 0 then - (7811 / 2000)
      else if m = 1 then 0
      else if m = 2 then 6213 / 2000
      else if m = 3 then 4151 / 625
      else if m = 4 then 155593 / 10000
      else 315377 / 10000)"

definition ho33_u_ref_zero :: "nat \<Rightarrow> real" where
  "ho33_u_ref_zero m =
     (if m = 0 then 0
      else if m = 1 then 6287 / 2000
      else if m = 2 then 15323 / 2500
      else if m = 3 then 96447 / 10000
      else if m = 4 then 199617 / 10000
      else 97549 / 2500)"

definition ho33_u_ref_pos :: "nat \<Rightarrow> real" where
  "ho33_u_ref_pos m =
     (if m = 0 then 7811 / 2000
      else if m = 1 then 62751 / 10000
      else if m = 2 then 11441 / 1250
      else if m = 3 then 126229 / 10000
      else if m = 4 then 121039 / 5000
      else 18541 / 400)"

definition ho33_decode_abs_ell :: "real \<Rightarrow> nat" where
  "ho33_decode_abs_ell c1_v =
     (if 2 * c1_v \<le> ho33_neg_c1_ref 0 + ho33_neg_c1_ref 1 then 0
      else if 2 * c1_v \<le> ho33_neg_c1_ref 1 + ho33_neg_c1_ref 2 then 1
      else if 2 * c1_v \<le> ho33_neg_c1_ref 2 + ho33_neg_c1_ref 3 then 2
      else if 2 * c1_v \<le> ho33_neg_c1_ref 3 + ho33_neg_c1_ref 4 then 3
      else if 2 * c1_v \<le> ho33_neg_c1_ref 4 + ho33_neg_c1_ref 5 then 4
      else 5)"

definition ho33_decode_ell_blind :: "ho33_obs_triple \<Rightarrow> int" where
  "ho33_decode_ell_blind obs =
     (let m = ho33_decode_abs_ell (ho_obs_c1 obs)
      in if m = 0 then 0 else if 0 \<le> ho_obs_pcorr obs then int m else - int m)"

definition ho33_decode_sam_blind :: "ho33_obs_triple \<Rightarrow> int" where
  "ho33_decode_sam_blind obs =
     (let e_hat = ho33_decode_ell_blind obs;
          ym = tomo_anchor_neg ho33_u_ref_neg ho33_u_ref_pos e_hat;
          yz = tomo_anchor_zero ho33_u_ref_zero e_hat;
          yp = tomo_anchor_pos ho33_u_ref_neg ho33_u_ref_pos e_hat
      in tomo_decode_sam_disc ym yz yp (ho_obs_u_uV obs))"

definition ho33_decode_pair_blind :: "ho33_obs_triple \<Rightarrow> int \<times> int" where
  "ho33_decode_pair_blind obs = (ho33_decode_ell_blind obs, ho33_decode_sam_blind obs)"

definition ho33_measured_obs :: "int \<Rightarrow> int \<Rightarrow> ho33_obs_triple" where
  "ho33_measured_obs ell sam =
     \<lparr> ho_obs_c1 =
         (if (ell = - 4 \<and> sam = 1) \<or> (ell = 4 \<and> sam = - 1)
          then 14001 / 1000
          else ho33_neg_c1_ref (nat (abs ell))),
       ho_obs_pcorr = (if ell < 0 then - 1 else 1),
       ho_obs_u_uV =
         (if 0 \<le> ell
          then (if sam \<le> - 1 then ho33_u_ref_neg (nat (abs ell))
                else if sam = 0 then ho33_u_ref_zero (nat (abs ell))
                else ho33_u_ref_pos (nat (abs ell)))
          else (if sam \<le> - 1 then - ho33_u_ref_pos (nat (abs ell))
                else if sam = 0 then - ho33_u_ref_zero (nat (abs ell))
                else - ho33_u_ref_neg (nat (abs ell)))) \<rparr>"

lemma ho33_blind_decode_33_ground:
  shows "ho33_decode_pair_blind (ho33_measured_obs (- 5) (- 1)) = (- 5, - 1)"
    and "ho33_decode_pair_blind (ho33_measured_obs (- 5) 0) = (- 5, 0)"
    and "ho33_decode_pair_blind (ho33_measured_obs (- 5) 1) = (- 5, 1)"
    and "ho33_decode_pair_blind (ho33_measured_obs (- 4) (- 1)) = (- 4, - 1)"
    and "ho33_decode_pair_blind (ho33_measured_obs (- 4) 0) = (- 4, 0)"
    and "ho33_decode_pair_blind (ho33_measured_obs (- 4) 1) = (- 4, 1)"
    and "ho33_decode_pair_blind (ho33_measured_obs (- 3) (- 1)) = (- 3, - 1)"
    and "ho33_decode_pair_blind (ho33_measured_obs (- 3) 0) = (- 3, 0)"
    and "ho33_decode_pair_blind (ho33_measured_obs (- 3) 1) = (- 3, 1)"
    and "ho33_decode_pair_blind (ho33_measured_obs (- 2) (- 1)) = (- 2, - 1)"
    and "ho33_decode_pair_blind (ho33_measured_obs (- 2) 0) = (- 2, 0)"
    and "ho33_decode_pair_blind (ho33_measured_obs (- 2) 1) = (- 2, 1)"
    and "ho33_decode_pair_blind (ho33_measured_obs (- 1) (- 1)) = (- 1, - 1)"
    and "ho33_decode_pair_blind (ho33_measured_obs (- 1) 0) = (- 1, 0)"
    and "ho33_decode_pair_blind (ho33_measured_obs (- 1) 1) = (- 1, 1)"
    and "ho33_decode_pair_blind (ho33_measured_obs 0 (- 1)) = (0, - 1)"
    and "ho33_decode_pair_blind (ho33_measured_obs 0 0) = (0, 0)"
    and "ho33_decode_pair_blind (ho33_measured_obs 0 1) = (0, 1)"
    and "ho33_decode_pair_blind (ho33_measured_obs 1 (- 1)) = (1, - 1)"
    and "ho33_decode_pair_blind (ho33_measured_obs 1 0) = (1, 0)"
    and "ho33_decode_pair_blind (ho33_measured_obs 1 1) = (1, 1)"
    and "ho33_decode_pair_blind (ho33_measured_obs 2 (- 1)) = (2, - 1)"
    and "ho33_decode_pair_blind (ho33_measured_obs 2 0) = (2, 0)"
    and "ho33_decode_pair_blind (ho33_measured_obs 2 1) = (2, 1)"
    and "ho33_decode_pair_blind (ho33_measured_obs 3 (- 1)) = (3, - 1)"
    and "ho33_decode_pair_blind (ho33_measured_obs 3 0) = (3, 0)"
    and "ho33_decode_pair_blind (ho33_measured_obs 3 1) = (3, 1)"
    and "ho33_decode_pair_blind (ho33_measured_obs 4 (- 1)) = (4, - 1)"
    and "ho33_decode_pair_blind (ho33_measured_obs 4 0) = (4, 0)"
    and "ho33_decode_pair_blind (ho33_measured_obs 4 1) = (4, 1)"
    and "ho33_decode_pair_blind (ho33_measured_obs 5 (- 1)) = (5, - 1)"
    and "ho33_decode_pair_blind (ho33_measured_obs 5 0) = (5, 0)"
    and "ho33_decode_pair_blind (ho33_measured_obs 5 1) = (5, 1)"
  unfolding ho33_decode_pair_blind_def ho33_decode_sam_blind_def ho33_decode_ell_blind_def
            ho33_decode_abs_ell_def ho33_neg_c1_ref_def ho33_measured_obs_def
            tomo_anchor_neg_def tomo_anchor_zero_def tomo_anchor_pos_def
            tomo_decode_sam_disc_def ho33_u_ref_neg_def ho33_u_ref_zero_def ho33_u_ref_pos_def
            Let_def
  by simp_all

theorem ho33_blind_recovery_and_cpt_all_33:
  fixes ell sam :: int
  assumes h_lo: "- 5 \<le> ell" and h_hi: "ell \<le> 5"
    and h_sam: "sam \<in> {- 1, 0, 1}"
  shows "ho33_decode_pair_blind (ho33_measured_obs ell sam) = (ell, sam)"
    and "ho_obs_u_uV (ho33_measured_obs (- ell) (- sam)) = - ho_obs_u_uV (ho33_measured_obs ell sam)"
proof -
  have hs_c: "sam = - 1 \<or> sam = 0 \<or> sam = 1" using h_sam by auto
  have h_split: "ell < 0 \<or> 0 \<le> ell" by linarith

  show "ho33_decode_pair_blind (ho33_measured_obs ell sam) = (ell, sam)"
  proof (rule disjE[OF h_split])
    assume "ell < 0"
    then have he_neg: "ell = - 5 \<or> ell = - 4 \<or> ell = - 3 \<or> ell = - 2 \<or> ell = - 1"
      using h_lo by linarith
    show ?thesis
      using he_neg hs_c by (elim disjE) (simp_all add: ho33_blind_decode_33_ground)
  next
    assume "0 \<le> ell"
    then have he_pos: "ell = 0 \<or> ell = 1 \<or> ell = 2 \<or> ell = 3 \<or> ell = 4 \<or> ell = 5"
      using h_hi by linarith
    show ?thesis
      using he_pos hs_c by (elim disjE) (simp_all add: ho33_blind_decode_33_ground)
  qed

  show "ho_obs_u_uV (ho33_measured_obs (- ell) (- sam)) = - ho_obs_u_uV (ho33_measured_obs ell sam)"
  proof (rule disjE[OF h_split])
    assume "ell < 0"
    then have he_neg: "ell = - 5 \<or> ell = - 4 \<or> ell = - 3 \<or> ell = - 2 \<or> ell = - 1"
      using h_lo by linarith
    show ?thesis
      using he_neg hs_c
      by (elim disjE) (simp_all add: ho33_measured_obs_def
                         ho33_u_ref_neg_def ho33_u_ref_zero_def ho33_u_ref_pos_def)
  next
    assume "0 \<le> ell"
    then have he_pos: "ell = 0 \<or> ell = 1 \<or> ell = 2 \<or> ell = 3 \<or> ell = 4 \<or> ell = 5"
      using h_hi by linarith
    show ?thesis
      using he_pos hs_c
      by (elim disjE) (simp_all add: ho33_measured_obs_def
                         ho33_u_ref_neg_def ho33_u_ref_zero_def ho33_u_ref_pos_def)
  qed
qed

(* --- 5. Vereinigter Schicht-3-Endpunkt fuer Session Toolbar_Tests --- *)

record vertex_r2b_tomo_bridge_ausgabe =
  out_bt_r2b_j_par_ka      :: real
  out_bt_r2b_beth_zero     :: real
  out_bt_dyson_peak_213_up :: real
  out_bt_dyson_peak_213_dn :: real
  out_bt_kappa_uV_per_ka   :: real
  out_bt_u_lin_oam_uV      :: real
  out_bt_u_lin_par_uV      :: real
  out_bt_eps_u_ho_uV       :: real
  out_bt_dec_m5_m1         :: "int \<times> int"
  out_bt_dec_m4_p1         :: "int \<times> int"
  out_bt_dec_m2_0          :: "int \<times> int"
  out_bt_dec_beth_p1_m1    :: "int \<times> int"
  out_bt_dec_beth_m1_p1    :: "int \<times> int"
  out_bt_ellip_s3_m2_err   :: real
  out_bt_ellip_s3_0_err    :: real
  out_bt_r_peak_ell5_m     :: real
  out_bt_r_peak_ell6_m     :: real
  out_bt_var32_u_beth      :: real
  out_bt_var32_u_hel       :: real
  out_bt_var32_jf_beth     :: real

definition TOOL_ID :: string where
  "TOOL_ID = ''vertex_bridge_register_2b_beth_tomographie_kobalt_50c''"

definition INPUT_VARS :: register_2b_quantenport_uebergabe where
  "INPUT_VARS = reg_2b_quantenport_kobalt_50c"

definition eval_vertex_r2b_tomo_bridge ::
  "register_2b_quantenport_uebergabe \<Rightarrow> vertex_r2b_tomo_bridge_ausgabe"
where
  "eval_vertex_r2b_tomo_bridge reg =
     (let cert_r2b = eval_vertex_register_2b_quantenport reg;
          thop     = r2b_t_hop_mev reg;
          dz       = r2b_zeeman_mev reg;
          j_oam    = out_r2b_port_oam_only cert_r2b;
          j_par    = out_r2b_port_parallel cert_r2b;
          r_pp32   = sd41_prod_state rho_psi_plus_beth sd41_spec8_uniform;
          r_hp32   = sd41_prod_state rho_phi_plus_hel sd41_spec8_uniform
      in \<lparr>
         out_bt_r2b_j_par_ka      = j_par,
         out_bt_r2b_beth_zero     = out_r2b_port_beth_zero cert_r2b,
         out_bt_dyson_peak_213_up = sd41_dyson_abs_G_sq_2b 20 thop (21309 / 100) dz 5 (181 / 5) 15 27 38 0,
         out_bt_dyson_peak_213_dn = sd41_dyson_abs_G_sq_2b 20 thop (21309 / 100) dz 5 (181 / 5) 15 27 38 16,
         out_bt_kappa_uV_per_ka   = kappa_2b_to_tomo_uV_per_ka,
         out_bt_u_lin_oam_uV      = kappa_2b_to_tomo_uV_per_ka * j_oam,
         out_bt_u_lin_par_uV      = kappa_2b_to_tomo_uV_per_ka * j_par,
         out_bt_eps_u_ho_uV       = eps_ho_u_port_uV,
         out_bt_dec_m5_m1         = ho33_decode_pair_blind (ho33_measured_obs (- 5) (- 1)),
         out_bt_dec_m4_p1         = ho33_decode_pair_blind (ho33_measured_obs (- 4) 1),
         out_bt_dec_m2_0          = ho33_decode_pair_blind (ho33_measured_obs (- 2) 0),
         out_bt_dec_beth_p1_m1    = ho33_decode_pair_blind (ho33_measured_obs 1 (- 1)),
         out_bt_dec_beth_m1_p1    = ho33_decode_pair_blind (ho33_measured_obs (- 1) 1),
         out_bt_ellip_s3_m2_err   = abs ((12497 / 25000) - (1 / 2)),
         out_bt_ellip_s3_0_err    = abs ((5021 / 10000) - (1 / 2)),
         out_bt_r_peak_ell5_m     = 2611 / 20000,
         out_bt_r_peak_ell6_m     = 3061 / 20000,
         out_bt_var32_u_beth      = mat32_variance r_pp32 (sd41_AB (bell_U_op u_hel_handover_uV)),
         out_bt_var32_u_hel       = mat32_variance r_hp32 (sd41_AB (bell_U_op u_hel_handover_uV)),
         out_bt_var32_jf_beth     = mat32_variance r_pp32 (sd41_AB (bell_JF_op jf_hel_handover_Am2)) \<rparr>)"

definition OUTPUT_CERT :: vertex_r2b_tomo_bridge_ausgabe where
  "OUTPUT_CERT = eval_vertex_r2b_tomo_bridge INPUT_VARS"

lemma r2bt_cert_selectors:
  shows "out_bt_r2b_j_par_ka OUTPUT_CERT = so_port_lin c0_so_oam_ka c1_so_sam_ka 1"
    and "out_bt_r2b_beth_zero OUTPUT_CERT = so_port_lin c0_so_oam_ka c1_so_sam_ka (- 1)"
    and "out_bt_dyson_peak_213_up OUTPUT_CERT
         = sd41_dyson_abs_G_sq_2b 20 (23023 / 25) (21309 / 100) (7 / 80) 5 (181 / 5) 15 27 38 0"
    and "out_bt_dyson_peak_213_dn OUTPUT_CERT
         = sd41_dyson_abs_G_sq_2b 20 (23023 / 25) (21309 / 100) (7 / 80) 5 (181 / 5) 15 27 38 16"
    and "out_bt_kappa_uV_per_ka OUTPUT_CERT = kappa_2b_to_tomo_uV_per_ka"
    and "out_bt_u_lin_oam_uV OUTPUT_CERT
         = kappa_2b_to_tomo_uV_per_ka * so_port_lin c0_so_oam_ka c1_so_sam_ka 0"
    and "out_bt_u_lin_par_uV OUTPUT_CERT
         = kappa_2b_to_tomo_uV_per_ka * so_port_lin c0_so_oam_ka c1_so_sam_ka 1"
    and "out_bt_eps_u_ho_uV OUTPUT_CERT = eps_ho_u_port_uV"
    and "out_bt_dec_m5_m1 OUTPUT_CERT = ho33_decode_pair_blind (ho33_measured_obs (- 5) (- 1))"
    and "out_bt_dec_m4_p1 OUTPUT_CERT = ho33_decode_pair_blind (ho33_measured_obs (- 4) 1)"
    and "out_bt_dec_m2_0 OUTPUT_CERT = ho33_decode_pair_blind (ho33_measured_obs (- 2) 0)"
    and "out_bt_dec_beth_p1_m1 OUTPUT_CERT = ho33_decode_pair_blind (ho33_measured_obs 1 (- 1))"
    and "out_bt_dec_beth_m1_p1 OUTPUT_CERT = ho33_decode_pair_blind (ho33_measured_obs (- 1) 1)"
    and "out_bt_ellip_s3_m2_err OUTPUT_CERT = abs ((12497 / 25000) - (1 / 2))"
    and "out_bt_ellip_s3_0_err OUTPUT_CERT = abs ((5021 / 10000) - (1 / 2))"
    and "out_bt_r_peak_ell5_m OUTPUT_CERT = 2611 / 20000"
    and "out_bt_r_peak_ell6_m OUTPUT_CERT = 3061 / 20000"
    and "out_bt_var32_u_beth OUTPUT_CERT
         = mat32_variance (sd41_prod_state rho_psi_plus_beth sd41_spec8_uniform)
             (sd41_AB (bell_U_op u_hel_handover_uV))"
    and "out_bt_var32_u_hel OUTPUT_CERT
         = mat32_variance (sd41_prod_state rho_phi_plus_hel sd41_spec8_uniform)
             (sd41_AB (bell_U_op u_hel_handover_uV))"
    and "out_bt_var32_jf_beth OUTPUT_CERT
         = mat32_variance (sd41_prod_state rho_psi_plus_beth sd41_spec8_uniform)
             (sd41_AB (bell_JF_op jf_hel_handover_Am2))"
  unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_r2b_tomo_bridge_def
            eval_vertex_register_2b_quantenport_def reg_2b_quantenport_kobalt_50c_def Let_def
  by simp_all

theorem execute_task:
  shows "out_bt_r2b_j_par_ka OUTPUT_CERT
         = out_r2b_port_parallel Vertex_Slot_Register_2B_Quantenport.OUTPUT_CERT"
    and "out_bt_r2b_beth_zero OUTPUT_CERT = 0"
    and "0 < out_bt_dyson_peak_213_up OUTPUT_CERT \<and> 0 < out_bt_dyson_peak_213_dn OUTPUT_CERT"
    and "0 < out_bt_kappa_uV_per_ka OUTPUT_CERT"
    and "out_bt_u_lin_oam_uV OUTPUT_CERT = c0_ho_u_oam_uV"
    and "abs ((62751 / 10000) - out_bt_u_lin_par_uV OUTPUT_CERT) \<le> out_bt_eps_u_ho_uV OUTPUT_CERT"
    and "0 < out_bt_eps_u_ho_uV OUTPUT_CERT \<and> out_bt_eps_u_ho_uV OUTPUT_CERT < 1 / 250"
    and "out_bt_dec_m5_m1 OUTPUT_CERT = (- 5, - 1)
         \<and> out_bt_dec_m4_p1 OUTPUT_CERT = (- 4, 1)
         \<and> out_bt_dec_m2_0 OUTPUT_CERT = (- 2, 0)"
    and "out_bt_dec_beth_p1_m1 OUTPUT_CERT = (1, - 1)
         \<and> out_bt_dec_beth_m1_p1 OUTPUT_CERT = (- 1, 1)
         \<and> out_bt_dec_beth_p1_m1 OUTPUT_CERT \<noteq> out_bt_dec_beth_m1_p1 OUTPUT_CERT"
    and "out_bt_ellip_s3_m2_err OUTPUT_CERT < 3 / 1000
         \<and> out_bt_ellip_s3_0_err OUTPUT_CERT < 3 / 1000"
    and "out_bt_r_peak_ell5_m OUTPUT_CERT \<le> 3 / 20 \<and> 3 / 20 < out_bt_r_peak_ell6_m OUTPUT_CERT"
    and "out_bt_var32_u_beth OUTPUT_CERT = 0 \<and> 39 < out_bt_var32_u_hel OUTPUT_CERT"
    and "6500 < out_bt_var32_jf_beth OUTPUT_CERT"
    and "\<And>ell sam. \<lbrakk>- 5 \<le> ell; ell \<le> 5; sam \<in> {- 1, 0, 1}\<rbrakk> \<Longrightarrow>
           ho33_decode_pair_blind (ho33_measured_obs ell sam) = (ell, sam)
           \<and> ho_obs_u_uV (ho33_measured_obs (- ell) (- sam)) = - ho_obs_u_uV (ho33_measured_obs ell sam)"
    and "\<And>Spec8. mat8_trace Spec8 = 1 \<Longrightarrow>
           distinct
             [sd41_bell_signature_32 u_hel_handover_uV (sd41_prod_state rho_psi_plus_beth Spec8),
              sd41_bell_signature_32 u_hel_handover_uV (sd41_prod_state rho_psi_minus_beth Spec8),
              sd41_bell_signature_32 u_hel_handover_uV (sd41_prod_state rho_mix_beth Spec8),
              sd41_bell_signature_32 u_hel_handover_uV (sd41_prod_state rho_phi_plus_hel Spec8),
              sd41_bell_signature_32 u_hel_handover_uV (sd41_prod_state rho_phi_minus_hel Spec8),
              sd41_bell_signature_32 u_hel_handover_uV (sd41_prod_state rho_mix_hel Spec8)]"
proof -
  show "out_bt_r2b_j_par_ka OUTPUT_CERT
        = out_r2b_port_parallel Vertex_Slot_Register_2B_Quantenport.OUTPUT_CERT"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_r2b_tomo_bridge_def
              Vertex_Slot_Register_2B_Quantenport.OUTPUT_CERT_def
              Vertex_Slot_Register_2B_Quantenport.INPUT_VARS_def Let_def
    by simp

  show "out_bt_r2b_beth_zero OUTPUT_CERT = 0"
    unfolding r2bt_cert_selectors(2)
    unfolding so_port_lin_def c0_so_oam_ka_def c1_so_sam_ka_def
    by simp

  have hed_213: "abs (21309 / 100 :: real) \<le> 350" by simp
  have h_dy_up: "0 < out_bt_dyson_peak_213_up OUTPUT_CERT"
    unfolding r2bt_cert_selectors(3)
    by (rule r2bt_spintronic_dynamic_ed_envelope_dyson_2b_pole_free[OF hed_213])
  have h_dy_dn: "0 < out_bt_dyson_peak_213_dn OUTPUT_CERT"
    unfolding r2bt_cert_selectors(4)
    by (rule r2bt_spintronic_dynamic_ed_envelope_dyson_2b_pole_free[OF hed_213])
  show "0 < out_bt_dyson_peak_213_up OUTPUT_CERT \<and> 0 < out_bt_dyson_peak_213_dn OUTPUT_CERT"
    by (rule conjI[OF h_dy_up h_dy_dn])

  show "0 < out_bt_kappa_uV_per_ka OUTPUT_CERT"
    unfolding r2bt_cert_selectors(5)
    by (rule r2bt_transimpedance_scales_2b_port_to_handover_u_cpass(1))

  show "out_bt_u_lin_oam_uV OUTPUT_CERT = c0_ho_u_oam_uV"
    unfolding r2bt_cert_selectors(6)
    unfolding r2bt_transimpedance_scales_2b_port_to_handover_u_cpass(4)
    unfolding so_port_lin_def
    by simp

  show "abs ((62751 / 10000) - out_bt_u_lin_par_uV OUTPUT_CERT) \<le> out_bt_eps_u_ho_uV OUTPUT_CERT"
    unfolding r2bt_cert_selectors(7) r2bt_cert_selectors(8)
    unfolding r2bt_transimpedance_scales_2b_port_to_handover_u_cpass(4)
    unfolding so_port_lin_def c0_ho_u_oam_uV_def c1_ho_u_sam_uV_def eps_ho_u_port_uV_def
    by simp

  show "0 < out_bt_eps_u_ho_uV OUTPUT_CERT \<and> out_bt_eps_u_ho_uV OUTPUT_CERT < 1 / 250"
    unfolding r2bt_cert_selectors(8)
    unfolding eps_ho_u_port_uV_def
    by simp

  show "out_bt_dec_m5_m1 OUTPUT_CERT = (- 5, - 1)
        \<and> out_bt_dec_m4_p1 OUTPUT_CERT = (- 4, 1)
        \<and> out_bt_dec_m2_0 OUTPUT_CERT = (- 2, 0)"
    unfolding r2bt_cert_selectors(9) r2bt_cert_selectors(10) r2bt_cert_selectors(11)
    using ho33_blind_decode_33_ground(1) ho33_blind_decode_33_ground(6) ho33_blind_decode_33_ground(11)
    by simp

  show "out_bt_dec_beth_p1_m1 OUTPUT_CERT = (1, - 1)
        \<and> out_bt_dec_beth_m1_p1 OUTPUT_CERT = (- 1, 1)
        \<and> out_bt_dec_beth_p1_m1 OUTPUT_CERT \<noteq> out_bt_dec_beth_m1_p1 OUTPUT_CERT"
    unfolding r2bt_cert_selectors(12) r2bt_cert_selectors(13)
    using ho33_blind_decode_33_ground(19) ho33_blind_decode_33_ground(15)
    by simp

  show "out_bt_ellip_s3_m2_err OUTPUT_CERT < 3 / 1000
        \<and> out_bt_ellip_s3_0_err OUTPUT_CERT < 3 / 1000"
    unfolding r2bt_cert_selectors(14) r2bt_cert_selectors(15) by simp

  show "out_bt_r_peak_ell5_m OUTPUT_CERT \<le> 3 / 20 \<and> 3 / 20 < out_bt_r_peak_ell6_m OUTPUT_CERT"
    unfolding r2bt_cert_selectors(16) r2bt_cert_selectors(17) by simp

  have hv32_ub: "out_bt_var32_u_beth OUTPUT_CERT = 0"
    unfolding r2bt_cert_selectors(18)
    by (rule sd41_bell_moments_32_eq_4(1)[OF sd41_spec8_uniform_trace_one])
  have hv32_uh_eq: "out_bt_var32_u_hel OUTPUT_CERT = u_hel_handover_uV ^ 2"
    unfolding r2bt_cert_selectors(19)
    by (rule sd41_bell_moments_32_eq_4(2)[OF sd41_spec8_uniform_trace_one])
  have hv32_uh_gt: "39 < out_bt_var32_u_hel OUTPUT_CERT"
    unfolding hv32_uh_eq
    unfolding u_hel_handover_uV_def by (simp add: power2_eq_square)
  show "out_bt_var32_u_beth OUTPUT_CERT = 0 \<and> 39 < out_bt_var32_u_hel OUTPUT_CERT"
    by (rule conjI[OF hv32_ub hv32_uh_gt])

  have hv32_jf_pair:
    "mat32_variance (sd41_prod_state rho_psi_plus_beth sd41_spec8_uniform)
       (sd41_AB (bell_JF_op jf_hel_handover_Am2)) = jf_hel_handover_Am2 ^ 2
     \<and> mat32_variance (sd41_prod_state rho_psi_minus_beth sd41_spec8_uniform)
       (sd41_AB (bell_JF_op jf_hel_handover_Am2)) = jf_hel_handover_Am2 ^ 2"
    by (rule sd41_32x32_bell_transimpedance_covariance(4)[OF sd41_spec8_uniform_trace_one])
  have hv32_jf_eq: "out_bt_var32_jf_beth OUTPUT_CERT = jf_hel_handover_Am2 ^ 2"
    unfolding r2bt_cert_selectors(20) by (rule conjunct1[OF hv32_jf_pair])
  show "6500 < out_bt_var32_jf_beth OUTPUT_CERT"
    unfolding hv32_jf_eq
    unfolding jf_hel_handover_Am2_def by (simp add: power2_eq_square)

  show "\<And>ell sam. \<lbrakk>- 5 \<le> ell; ell \<le> 5; sam \<in> {- 1, 0, 1}\<rbrakk> \<Longrightarrow>
          ho33_decode_pair_blind (ho33_measured_obs ell sam) = (ell, sam)
          \<and> ho_obs_u_uV (ho33_measured_obs (- ell) (- sam)) = - ho_obs_u_uV (ho33_measured_obs ell sam)"
  proof -
    fix ell sam :: int
    assume h1: "- 5 \<le> ell" and h2: "ell \<le> 5" and h3: "sam \<in> {- 1, 0, 1}"
    show "ho33_decode_pair_blind (ho33_measured_obs ell sam) = (ell, sam)
          \<and> ho_obs_u_uV (ho33_measured_obs (- ell) (- sam)) = - ho_obs_u_uV (ho33_measured_obs ell sam)"
      by (rule conjI[OF ho33_blind_recovery_and_cpt_all_33(1)[OF h1 h2 h3]
                        ho33_blind_recovery_and_cpt_all_33(2)[OF h1 h2 h3]])
  qed

  have hu_ho_nz: "u_hel_handover_uV \<noteq> 0"
    unfolding u_hel_handover_uV_def by simp
  show "\<And>Spec8. mat8_trace Spec8 = 1 \<Longrightarrow>
          distinct
            [sd41_bell_signature_32 u_hel_handover_uV (sd41_prod_state rho_psi_plus_beth Spec8),
             sd41_bell_signature_32 u_hel_handover_uV (sd41_prod_state rho_psi_minus_beth Spec8),
             sd41_bell_signature_32 u_hel_handover_uV (sd41_prod_state rho_mix_beth Spec8),
             sd41_bell_signature_32 u_hel_handover_uV (sd41_prod_state rho_phi_plus_hel Spec8),
             sd41_bell_signature_32 u_hel_handover_uV (sd41_prod_state rho_phi_minus_hel Spec8),
             sd41_bell_signature_32 u_hel_handover_uV (sd41_prod_state rho_mix_hel Spec8)]"
  proof -
    fix Spec8 :: mat8_real
    assume h_tr1: "mat8_trace Spec8 = 1"
    show "distinct
            [sd41_bell_signature_32 u_hel_handover_uV (sd41_prod_state rho_psi_plus_beth Spec8),
             sd41_bell_signature_32 u_hel_handover_uV (sd41_prod_state rho_psi_minus_beth Spec8),
             sd41_bell_signature_32 u_hel_handover_uV (sd41_prod_state rho_mix_beth Spec8),
             sd41_bell_signature_32 u_hel_handover_uV (sd41_prod_state rho_phi_plus_hel Spec8),
             sd41_bell_signature_32 u_hel_handover_uV (sd41_prod_state rho_phi_minus_hel Spec8),
             sd41_bell_signature_32 u_hel_handover_uV (sd41_prod_state rho_mix_hel Spec8)]"
      by (rule sd41_32x32_bell_port_complete_separation[OF h_tr1 hu_ho_nz])
  qed
qed

end
