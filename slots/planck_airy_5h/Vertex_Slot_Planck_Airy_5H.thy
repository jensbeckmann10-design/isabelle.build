theory Vertex_Slot_Planck_Airy_5H
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Werte_Uebergabe_Planck_Airy_5H
begin

(* =========================================================================
   SCHICHT 3 (BAUSTEIN 5H / SUBSLOT PLANCK_AIRY_5H): ANNAHMENFREIER VERTEX-ENDPUNKT
   Zertifiziert E/B-Feldteiler-Isomorphismus, Snellius-Selbstkollimation n_eff(E,B),
   schraege Tinkham-TE/TM-Aufspaltung, Schelkunoff-Wellenimpedanz Z_w(E/B, eta_airy),
   gekoppelte WKB-Airy-Aperturausbeute, 50-T-Boxcar-9-Plateau vs. Dunkelfenster-Leck
   sowie das 4-Punkt-Farkas-Amplitudenzertifikat auf eta_airy(E0).
   Reines 7-Bit-ASCII fuer Session Toolbar_Tests.
   ========================================================================= *)

record vertex_planck_airy_5h_ausgabe =
  out_5h_lp_c0         :: real
  out_5h_lp_c2         :: real
  out_5h_lp_eps        :: real
  out_xi_sq_vac        :: real
  out_xi_sq_50mT       :: real
  out_xi_sq_50T        :: real
  out_n_eff_50mT       :: real
  out_sin_eff_50mT     :: real
  out_cos_eff_50mT     :: real
  out_tink_0deg        :: real
  out_tink_TE          :: real
  out_tink_TM          :: real
  out_tink_chiral45    :: real
  out_Z0_ref           :: real
  out_Z_eb_airy_vac    :: real
  out_Z_eb_50T         :: real
  out_yield_2nm_starr  :: real
  out_yield_2nm_5h     :: real
  out_yield_500nm_5h   :: real
  out_hat_pre          :: real
  out_boxcar_pre_leak  :: real
  out_masked_pre       :: real
  out_boxcar_plateau   :: real
  out_boxcar_post_leak :: real
  out_masked_post      :: real

definition eval_vertex_planck_airy_5h ::
  "planck_airy_5h_register \<Rightarrow> vertex_planck_airy_5h_ausgabe"
where
  "eval_vertex_planck_airy_5h reg =
     (let bw0  = p5h_B_w0_T reg;
          bmT  = p5h_B_ext_mT_T reg;
          b50  = p5h_B_ext_cap_T reg;
          ae   = p5h_a_E_ref reg;
          sth0 = p5h_sin_th45_rat reg;
          ceff = p5h_cos_eff_rat reg;
          neff = n_eff_5h ae bw0 bmT;
          gsq  = fuchs_sondheimer_G_sq 16000000 22 10;
          mu0  = p5h_mu_0_rat reg;
          cl   = p5h_c_light_rat reg;
          eref = p5h_E_ref_Vm reg;
          est  = p5h_eta_starr reg;
          e5h  = p5h_eta_50mT reg;
          n1   = p5h_N1_front reg;
          n2   = p5h_N2_end reg;
          hp   = hat_pulse_5h n1 n2 b50
      in \<lparr>
         out_5h_lp_c0         = reg_c0 (p5h_lp_airy reg),
         out_5h_lp_c2         = reg_c2 (p5h_lp_airy reg),
         out_5h_lp_eps        = reg_eps (p5h_lp_airy reg),
         out_xi_sq_vac        = eb_xi_sq bw0 0,
         out_xi_sq_50mT       = eb_xi_sq bw0 bmT,
         out_xi_sq_50T        = eb_xi_sq bw0 b50,
         out_n_eff_50mT       = neff,
         out_sin_eff_50mT     = sin_theta_eff_5h sth0 neff,
         out_cos_eff_50mT     = cos_theta_eff_5h sth0 neff,
         out_tink_0deg        = tinkham_G0_trans (1 / 137) (1937 / 25000000) gsq,
         out_tink_TE          = tinkham_TE_5h (1 / 137) (1937 / 25000000) gsq ceff,
         out_tink_TM          = tinkham_TM_5h (1 / 137) (1937 / 25000000) gsq ceff,
         out_tink_chiral45    = tinkham_chiral45_5h (1 / 137) (1937 / 25000000) gsq ceff,
         out_Z0_ref           = mu0 * cl,
         out_Z_eb_airy_vac    = z_eb_disk_5h mu0 eref ((eref / cl) * est),
         out_Z_eb_50T         = z_eb_disk_5h mu0 eref b50,
         out_yield_2nm_starr  = wkb_airy_yield_5h (7 / 2) 2 est,
         out_yield_2nm_5h     = wkb_airy_yield_5h (7 / 2) 2 e5h,
         out_yield_500nm_5h   = wkb_airy_yield_5h (7 / 2) 500 e5h,
         out_hat_pre          = hp (n1 - 4),
         out_boxcar_pre_leak  = boxcar9_5h hp (n1 - 4),
         out_masked_pre       = masked_boxcar9_5h n1 n2 hp (n1 - 4),
         out_boxcar_plateau   = boxcar9_5h hp (p5h_i_mid reg),
         out_boxcar_post_leak = boxcar9_5h hp (n2 + 4),
         out_masked_post      = masked_boxcar9_5h n1 n2 hp (n2 + 4) \<rparr>)"

definition TOOL_ID :: string where
  "TOOL_ID = ''vertex_planck_airy_5h_kobalt''"

definition INPUT_VARS :: planck_airy_5h_register where
  "INPUT_VARS = reg_planck_airy_5h_kobalt"

definition OUTPUT_CERT :: vertex_planck_airy_5h_ausgabe where
  "OUTPUT_CERT = eval_vertex_planck_airy_5h INPUT_VARS"

theorem execute_task:
  shows "13 < out_5h_lp_c0 OUTPUT_CERT"
    and "out_5h_lp_c2 OUTPUT_CERT < 0"
    and "out_5h_lp_eps OUTPUT_CERT = 6833 / 37400"
    and "0 < out_5h_lp_eps OUTPUT_CERT \<and> out_5h_lp_eps OUTPUT_CERT < 1 / 5"
    and "out_xi_sq_vac OUTPUT_CERT = 1"
    and "0 < out_xi_sq_50mT OUTPUT_CERT \<and> out_xi_sq_50mT OUTPUT_CERT < 1"
    and "two_fluid_normal (out_xi_sq_50mT OUTPUT_CERT)
         < two_fluid_normal (out_xi_sq_50T OUTPUT_CERT)"
    and "1 < out_n_eff_50mT OUTPUT_CERT"
    and "0 < out_sin_eff_50mT OUTPUT_CERT \<and> out_sin_eff_50mT OUTPUT_CERT < 707 / 1000"
    and "0 < out_cos_eff_50mT OUTPUT_CERT \<and> out_cos_eff_50mT OUTPUT_CERT < 1"
    and "(out_sin_eff_50mT OUTPUT_CERT) ^ 2 + (out_cos_eff_50mT OUTPUT_CERT) ^ 2 = 1"
    and "0 < out_tink_TE OUTPUT_CERT \<and> out_tink_TE OUTPUT_CERT < out_tink_0deg OUTPUT_CERT"
    and "out_tink_0deg OUTPUT_CERT < out_tink_TM OUTPUT_CERT \<and> out_tink_TM OUTPUT_CERT < 1"
    and "out_tink_TE OUTPUT_CERT \<le> out_tink_chiral45 OUTPUT_CERT
         \<and> out_tink_chiral45 OUTPUT_CERT \<le> out_tink_TM OUTPUT_CERT"
    and "out_Z0_ref OUTPUT_CERT < out_Z_eb_airy_vac OUTPUT_CERT"
    and "0 < out_Z_eb_50T OUTPUT_CERT \<and> out_Z_eb_50T OUTPUT_CERT < 1"
    and "0 < out_yield_2nm_starr OUTPUT_CERT
         \<and> out_yield_2nm_starr OUTPUT_CERT < out_yield_2nm_5h OUTPUT_CERT"
    and "out_yield_2nm_5h OUTPUT_CERT < out_yield_500nm_5h OUTPUT_CERT
         \<and> out_yield_500nm_5h OUTPUT_CERT < 1"
    and "out_hat_pre OUTPUT_CERT = 0 \<and> out_masked_pre OUTPUT_CERT = 0"
    and "out_boxcar_pre_leak OUTPUT_CERT = 50 / 9 \<and> 0 < out_boxcar_pre_leak OUTPUT_CERT"
    and "out_boxcar_plateau OUTPUT_CERT = 50"
    and "out_boxcar_post_leak OUTPUT_CERT = 50 / 9 \<and> out_masked_post OUTPUT_CERT = 0"
proof -
  (* 1. 4-Punkt-Farkas-Amplitudenkennlinie auf eta_airy(E0) [%] *)
  have sel_c0: "out_5h_lp_c0 OUTPUT_CERT = c0_airy_5h"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_planck_airy_5h_def
              reg_planck_airy_5h_kobalt_def reg_lp_airy_5h_def Let_def by simp
  have sel_c2: "out_5h_lp_c2 OUTPUT_CERT = c2_airy_5h"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_planck_airy_5h_def
              reg_planck_airy_5h_kobalt_def reg_lp_airy_5h_def Let_def by simp
  have sel_eps: "out_5h_lp_eps OUTPUT_CERT = eps_airy_5h"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_planck_airy_5h_def
              reg_planck_airy_5h_kobalt_def reg_lp_airy_5h_def Let_def by simp

  show "13 < out_5h_lp_c0 OUTPUT_CERT"
    unfolding sel_c0 by (rule airy_5h_scheitel_bounds(1))
  show "out_5h_lp_c2 OUTPUT_CERT < 0"
    unfolding sel_c2 by (rule airy_5h_scheitel_bounds(2))
  show "out_5h_lp_eps OUTPUT_CERT = 6833 / 37400"
    unfolding sel_eps eps_airy_5h_def ..
  show "0 < out_5h_lp_eps OUTPUT_CERT \<and> out_5h_lp_eps OUTPUT_CERT < 1 / 5"
    unfolding sel_eps
    by (rule conjI[OF airy_5h_scheitel_bounds(3) airy_5h_scheitel_bounds(4)])

  (* 2. E/B-Feldteiler xi_EB^2 (Kapitza- & Zweifluessigkeits-Isomorphismus) *)
  have hbw1: "(0 :: real) < 3 / 125" by simp
  have hbw_lt: "(3 / 125 :: real) < 1" by simp
  have hbe1: "(0 :: real) < 1 / 20" by simp
  have hbe_lt: "(1 / 20 :: real) < 50" by simp

  have h_vac_pair:
    "eb_xi_sq (3 / 125) 0 = 1 \<and> two_fluid_normal (eb_xi_sq (3 / 125) 0) = 0"
    by (rule eb_field_partition_kapitza_isomorphism(3)[OF hbw1 hbw_lt hbe1 hbe_lt])
  have h_xi_mT_bounds:
    "0 < eb_xi_sq (3 / 125) (1 / 20) \<and> eb_xi_sq (3 / 125) (1 / 20) < 1"
    by (rule eb_field_partition_kapitza_isomorphism(4)[OF hbw1 hbw_lt hbe1 hbe_lt])
  have h_tf_drop:
    "two_fluid_normal (eb_xi_sq (3 / 125) (1 / 20))
     < two_fluid_normal (eb_xi_sq (3 / 125) 50)"
    by (rule eb_field_partition_kapitza_isomorphism(6)[OF hbw1 hbw_lt hbe1 hbe_lt])

  show "out_xi_sq_vac OUTPUT_CERT = 1"
    using conjunct1[OF h_vac_pair]
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_planck_airy_5h_def
              reg_planck_airy_5h_kobalt_def Let_def by simp
  show "0 < out_xi_sq_50mT OUTPUT_CERT \<and> out_xi_sq_50mT OUTPUT_CERT < 1"
    using h_xi_mT_bounds
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_planck_airy_5h_def
              reg_planck_airy_5h_kobalt_def Let_def by simp
  show "two_fluid_normal (out_xi_sq_50mT OUTPUT_CERT)
        < two_fluid_normal (out_xi_sq_50T OUTPUT_CERT)"
    using h_tf_drop
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_planck_airy_5h_def
              reg_planck_airy_5h_kobalt_def Let_def by simp

  (* 3. Snellius-Selbstkollimation n_eff(E, B) > 1 *)
  have hsth_lo: "(0 :: real) < 707 / 1000" by simp
  have hsth_hi: "(707 / 1000 :: real) < 1" by simp
  have hact_eb: "(9 / 40 :: real) \<noteq> 0 \<or> (1 / 20 :: real) \<noteq> 0" by simp

  have h_neff_gt1: "1 < n_eff_5h (9 / 40) (3 / 125) (1 / 20)"
    by (rule snell_eb_refraction_and_collimation(4)[OF hbw1 hsth_lo hsth_hi hact_eb])
  have h_seff_bds:
    "0 < sin_theta_eff_5h (707 / 1000) (n_eff_5h (9 / 40) (3 / 125) (1 / 20))
     \<and> sin_theta_eff_5h (707 / 1000) (n_eff_5h (9 / 40) (3 / 125) (1 / 20)) < 707 / 1000"
    by (rule snell_eb_refraction_and_collimation(5)[OF hbw1 hsth_lo hsth_hi hact_eb])
  have h_ceff_bds:
    "0 < cos_theta_eff_5h (707 / 1000) (n_eff_5h (9 / 40) (3 / 125) (1 / 20))
     \<and> cos_theta_eff_5h (707 / 1000) (n_eff_5h (9 / 40) (3 / 125) (1 / 20)) < 1"
    by (rule snell_eb_refraction_and_collimation(6)[OF hbw1 hsth_lo hsth_hi])
  have h_pyth_eff:
    "(sin_theta_eff_5h (707 / 1000) (n_eff_5h (9 / 40) (3 / 125) (1 / 20))) ^ 2
     + (cos_theta_eff_5h (707 / 1000) (n_eff_5h (9 / 40) (3 / 125) (1 / 20))) ^ 2 = 1"
    by (rule snell_eb_refraction_and_collimation(7)[OF hbw1 hsth_lo hsth_hi])

  show "1 < out_n_eff_50mT OUTPUT_CERT"
    using h_neff_gt1
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_planck_airy_5h_def
              reg_planck_airy_5h_kobalt_def Let_def by simp
  show "0 < out_sin_eff_50mT OUTPUT_CERT \<and> out_sin_eff_50mT OUTPUT_CERT < 707 / 1000"
    using h_seff_bds
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_planck_airy_5h_def
              reg_planck_airy_5h_kobalt_def Let_def by simp
  show "0 < out_cos_eff_50mT OUTPUT_CERT \<and> out_cos_eff_50mT OUTPUT_CERT < 1"
    using h_ceff_bds
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_planck_airy_5h_def
              reg_planck_airy_5h_kobalt_def Let_def by simp
  show "(out_sin_eff_50mT OUTPUT_CERT) ^ 2 + (out_cos_eff_50mT OUTPUT_CERT) ^ 2 = 1"
    using h_pyth_eff
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_planck_airy_5h_def
              reg_planck_airy_5h_kobalt_def Let_def by simp

  (* 4. Schraege Tinkham-TE/TM-Spreizung am 10-nm-Kobalt-Sensorfilm *)
  let ?gsq10 = "fuchs_sondheimer_G_sq 16000000 22 10"
  have hk_wkb: "(0 :: real) < 7 / 2" by simp
  have hd2: "(0 :: real) < 2" by simp
  have hd2_500: "(2 :: real) < 500" by simp
  have hs0: "(0 :: real) < 16000000" by simp
  have hlm: "(0 :: real) < 22" by simp
  have hf2_10: "(2 :: real) < 10" by simp
  have hal: "(0 :: real) < 1 / 137" by simp
  have hg0: "(0 :: real) < 1937 / 25000000" by simp
  have hcos_lo: "(0 :: real) < 17 / 20" by simp
  have hcos_hi: "(17 / 20 :: real) < 1" by simp

  have hgsq2_pos: "0 < fuchs_sondheimer_G_sq 16000000 22 2"
    by (rule planck_wkb_tinkham_bilayer_monotonicity(8)[OF
          hk_wkb hd2 hd2_500 hs0 hlm hd2 hf2_10 hal hg0])
  have hgsq2_lt10: "fuchs_sondheimer_G_sq 16000000 22 2 < ?gsq10"
    by (rule planck_wkb_tinkham_bilayer_monotonicity(9)[OF
          hk_wkb hd2 hd2_500 hs0 hlm hd2 hf2_10 hal hg0])
  have hgsq10_pos: "0 < ?gsq10"
    using hgsq2_pos hgsq2_lt10 by linarith

  have h_te_pos: "0 < tinkham_TE_5h (1 / 137) (1937 / 25000000) ?gsq10 (17 / 20)"
    by (rule tinkham_te_tm_oblique_splitting_5h(4)[OF hal hg0 hgsq10_pos hcos_lo hcos_hi])
  have h_te_lt0:
    "tinkham_TE_5h (1 / 137) (1937 / 25000000) ?gsq10 (17 / 20)
     < tinkham_G0_trans (1 / 137) (1937 / 25000000) ?gsq10"
    by (rule tinkham_te_tm_oblique_splitting_5h(5)[OF hal hg0 hgsq10_pos hcos_lo hcos_hi])
  have h_0_lt_tm:
    "tinkham_G0_trans (1 / 137) (1937 / 25000000) ?gsq10
     < tinkham_TM_5h (1 / 137) (1937 / 25000000) ?gsq10 (17 / 20)"
    by (rule tinkham_te_tm_oblique_splitting_5h(6)[OF hal hg0 hgsq10_pos hcos_lo hcos_hi])
  have h_tm_lt1: "tinkham_TM_5h (1 / 137) (1937 / 25000000) ?gsq10 (17 / 20) < 1"
    by (rule tinkham_te_tm_oblique_splitting_5h(7)[OF hal hg0 hgsq10_pos hcos_lo hcos_hi])
  have h_ch_lo:
    "tinkham_TE_5h (1 / 137) (1937 / 25000000) ?gsq10 (17 / 20)
     \<le> tinkham_chiral45_5h (1 / 137) (1937 / 25000000) ?gsq10 (17 / 20)"
    by (rule tinkham_te_tm_oblique_splitting_5h(8)[OF hal hg0 hgsq10_pos hcos_lo hcos_hi])
  have h_ch_hi:
    "tinkham_chiral45_5h (1 / 137) (1937 / 25000000) ?gsq10 (17 / 20)
     \<le> tinkham_TM_5h (1 / 137) (1937 / 25000000) ?gsq10 (17 / 20)"
    by (rule tinkham_te_tm_oblique_splitting_5h(9)[OF hal hg0 hgsq10_pos hcos_lo hcos_hi])

  show "0 < out_tink_TE OUTPUT_CERT \<and> out_tink_TE OUTPUT_CERT < out_tink_0deg OUTPUT_CERT"
    using conjI[OF h_te_pos h_te_lt0]
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_planck_airy_5h_def
              reg_planck_airy_5h_kobalt_def Let_def by simp
  show "out_tink_0deg OUTPUT_CERT < out_tink_TM OUTPUT_CERT \<and> out_tink_TM OUTPUT_CERT < 1"
    using conjI[OF h_0_lt_tm h_tm_lt1]
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_planck_airy_5h_def
              reg_planck_airy_5h_kobalt_def Let_def by simp
  show "out_tink_TE OUTPUT_CERT \<le> out_tink_chiral45 OUTPUT_CERT
        \<and> out_tink_chiral45 OUTPUT_CERT \<le> out_tink_TM OUTPUT_CERT"
    using conjI[OF h_ch_lo h_ch_hi]
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_planck_airy_5h_def
              reg_planck_airy_5h_kobalt_def Let_def by simp

  (* 5. Schelkunoff-Wellenimpedanz Z_w(E/B, eta_airy) & 50-T-Schranke *)
  let ?mu0 = "p5h_mu_0_rat reg_planck_airy_5h_kobalt"
  let ?cl = "p5h_c_light_rat reg_planck_airy_5h_kobalt"
  let ?eref = "p5h_E_ref_Vm reg_planck_airy_5h_kobalt"
  let ?est = "p5h_eta_starr reg_planck_airy_5h_kobalt"

  have hmu: "0 < ?mu0" unfolding reg_planck_airy_5h_kobalt_def by simp
  have hcl: "0 < ?cl" unfolding reg_planck_airy_5h_kobalt_def by simp
  have heref: "0 < ?eref" unfolding reg_planck_airy_5h_kobalt_def by simp
  have hest_lo: "0 < ?est" unfolding reg_planck_airy_5h_kobalt_def by simp
  have hest_hi: "?est < 1" unfolding reg_planck_airy_5h_kobalt_def by simp
  have hb50_pos: "(0 :: real) < 50" by simp
  have hlowZ_50: "?mu0 * ?eref < 50" unfolding reg_planck_airy_5h_kobalt_def by simp

  have hz_airy_gt:
    "?mu0 * ?cl < z_eb_disk_5h ?mu0 ?eref ((?eref / ?cl) * ?est)"
    by (rule schelkunoff_eb_impedance_bounds_5h(6)[OF
          hmu hcl heref hest_lo hest_hi hb50_pos hlowZ_50 hcos_lo hcos_hi])
  have hz_50t_bds:
    "0 < z_eb_disk_5h ?mu0 ?eref 50 \<and> z_eb_disk_5h ?mu0 ?eref 50 < 1"
    by (rule schelkunoff_eb_impedance_bounds_5h(7)[OF
          hmu hcl heref hest_lo hest_hi hb50_pos hlowZ_50 hcos_lo hcos_hi])

  show "out_Z0_ref OUTPUT_CERT < out_Z_eb_airy_vac OUTPUT_CERT"
    using hz_airy_gt
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_planck_airy_5h_def
              reg_planck_airy_5h_kobalt_def Let_def by simp
  show "0 < out_Z_eb_50T OUTPUT_CERT \<and> out_Z_eb_50T OUTPUT_CERT < 1"
    using hz_50t_bds
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_planck_airy_5h_def
              reg_planck_airy_5h_kobalt_def Let_def by simp

  (* 6. Gekoppelte WKB-Airy-Aperturausbeute & 50-T-Boxcar-9-Plateauwaechter *)
  have hest_lo_lit: "(0 :: real) < 159 / 5000" by simp
  have he_lt: "(159 / 5000 :: real) < 1279 / 10000" by simp
  have he_le1: "(1279 / 10000 :: real) \<le> 1" by simp

  have hy1: "0 < wkb_airy_yield_5h (7 / 2) 2 (159 / 5000)"
    by (rule wkb_airy_aperture_yield_5h(1)[OF hk_wkb hd2 hd2_500 hest_lo_lit he_lt he_le1])
  have hy2:
    "wkb_airy_yield_5h (7 / 2) 2 (159 / 5000) < wkb_airy_yield_5h (7 / 2) 2 (1279 / 10000)"
    by (rule wkb_airy_aperture_yield_5h(2)[OF hk_wkb hd2 hd2_500 hest_lo_lit he_lt he_le1])
  have hy3:
    "wkb_airy_yield_5h (7 / 2) 2 (1279 / 10000) < wkb_airy_yield_5h (7 / 2) 500 (1279 / 10000)"
    by (rule wkb_airy_aperture_yield_5h(3)[OF hk_wkb hd2 hd2_500 hest_lo_lit he_lt he_le1])
  have hy4: "wkb_airy_yield_5h (7 / 2) 500 (1279 / 10000) < 1"
    by (rule wkb_airy_aperture_yield_5h(4)[OF hk_wkb hd2 hd2_500 hest_lo_lit he_lt he_le1])

  show "0 < out_yield_2nm_starr OUTPUT_CERT
        \<and> out_yield_2nm_starr OUTPUT_CERT < out_yield_2nm_5h OUTPUT_CERT"
    using conjI[OF hy1 hy2]
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_planck_airy_5h_def
              reg_planck_airy_5h_kobalt_def Let_def by simp
  show "out_yield_2nm_5h OUTPUT_CERT < out_yield_500nm_5h OUTPUT_CERT
        \<and> out_yield_500nm_5h OUTPUT_CERT < 1"
    using conjI[OF hy3 hy4]
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_planck_airy_5h_def
              reg_planck_airy_5h_kobalt_def Let_def by simp

  let ?hp50 = "hat_pulse_5h 47 1047 50"
  have h4_47: "(4 :: nat) \<le> 47" by simp
  have hspan_47: "(47 :: nat) + 8 \<le> 1047" by simp
  have hmid_lo: "(47 :: nat) + 4 \<le> 547" by simp
  have hmid_hi: "(547 :: nat) + 4 \<le> 1047" by simp

  have hh_pre0: "?hp50 ((47 :: nat) - 4) = 0"
    by (rule boxcar9_50t_plateau_and_dark_leak_5h(1)[OF h4_47 hspan_47 hb50_pos])
  have hb_pre_val: "boxcar9_5h ?hp50 ((47 :: nat) - 4) = 50 / 9"
    by (rule boxcar9_50t_plateau_and_dark_leak_5h(2)[OF h4_47 hspan_47 hb50_pos])
  have hb_pre_pos: "0 < boxcar9_5h ?hp50 ((47 :: nat) - 4)"
    by (rule boxcar9_50t_plateau_and_dark_leak_5h(3)[OF h4_47 hspan_47 hb50_pos])
  have hm_pre0: "masked_boxcar9_5h 47 1047 ?hp50 ((47 :: nat) - 4) = 0"
    by (rule boxcar9_50t_plateau_and_dark_leak_5h(4)[OF h4_47 hspan_47 hb50_pos])
  have hb_plat50: "boxcar9_5h ?hp50 547 = 50"
    by (rule boxcar9_50t_plateau_and_dark_leak_5h(5)[OF h4_47 hspan_47 hb50_pos hmid_lo hmid_hi])
  have hb_post_val: "boxcar9_5h ?hp50 ((1047 :: nat) + 4) = 50 / 9"
    by (rule boxcar9_50t_plateau_and_dark_leak_5h(6)[OF h4_47 hspan_47 hb50_pos])
  have hm_post0: "masked_boxcar9_5h 47 1047 ?hp50 ((1047 :: nat) + 4) = 0"
    by (rule boxcar9_50t_plateau_and_dark_leak_5h(7)[OF h4_47 hspan_47 hb50_pos])

  show "out_hat_pre OUTPUT_CERT = 0 \<and> out_masked_pre OUTPUT_CERT = 0"
    using conjI[OF hh_pre0 hm_pre0]
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_planck_airy_5h_def
              reg_planck_airy_5h_kobalt_def Let_def by simp
  show "out_boxcar_pre_leak OUTPUT_CERT = 50 / 9 \<and> 0 < out_boxcar_pre_leak OUTPUT_CERT"
    using conjI[OF hb_pre_val hb_pre_pos]
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_planck_airy_5h_def
              reg_planck_airy_5h_kobalt_def Let_def by simp
  show "out_boxcar_plateau OUTPUT_CERT = 50"
    using hb_plat50
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_planck_airy_5h_def
              reg_planck_airy_5h_kobalt_def Let_def by simp
  show "out_boxcar_post_leak OUTPUT_CERT = 50 / 9 \<and> out_masked_post OUTPUT_CERT = 0"
    using conjI[OF hb_post_val hm_post0]
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_planck_airy_5h_def
              reg_planck_airy_5h_kobalt_def Let_def by simp
qed

end