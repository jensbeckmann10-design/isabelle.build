theory Vertex_Slot_Talbot_Sheath
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Werte_Uebergabe_Talbot_Sheath
begin

(* =========================================================================
   SCHICHT 3 (SUBSLOT TALBOT_SHEATH): ANNAHMENFREIER VERTEX-ENDPUNKT
   Zertifiziert Talbot-Laenge, 50T/100T-Feld-Einhuellende, Hartmann-Pinch,
   Sputter-Spiegelschutz, Akustik-Referenz und globale Dyson-Polfreiheit.
   ========================================================================= *)

lemma abs_sin_two_pi_quarter_ts:
  "abs (sin (2 * (pi / 4 :: real))) = 1"
proof -
  have h_45: "2 * (pi / 4 :: real) = pi / 2"
    by (simp add: field_simps)
  show ?thesis
    unfolding h_45 by simp
qed

definition b_ph_raw_eddy_kobalt_50c :: real where
  "b_ph_raw_eddy_kobalt_50c =
     phonon_B_raw (ts_pref_ph reg_talbot_kobalt_50c)
       (ts_gamma_m reg_talbot_kobalt_50c)
       (ts_rho_s reg_talbot_kobalt_50c)
       (ts_lambda_m reg_talbot_kobalt_50c)
       (ts_vf_eddy reg_talbot_kobalt_50c) (pi / 4)"

definition b_ph_raw_akust_kobalt_50c :: real where
  "b_ph_raw_akust_kobalt_50c =
     phonon_B_raw (ts_pref_ph reg_talbot_kobalt_50c)
       (ts_gamma_m reg_talbot_kobalt_50c)
       (ts_rho_s reg_talbot_kobalt_50c)
       (ts_lambda_m reg_talbot_kobalt_50c)
       (acoustic_particle_vel (ts_p_drive_pa reg_talbot_kobalt_50c)
          (ts_Z_sub reg_talbot_kobalt_50c)) (pi / 4)"

lemma talbot_kobalt_50c_phonon_raw_guards:
  shows "13000 < b_ph_raw_eddy_kobalt_50c"
    and "b_phonon_clamped b_ph_raw_eddy_kobalt_50c = 50"
    and "0 < b_ph_raw_akust_kobalt_50c"
    and "b_ph_raw_akust_kobalt_50c < 1 / 1000"
    and "b_phonon_clamped b_ph_raw_akust_kobalt_50c = b_ph_raw_akust_kobalt_50c"
proof -
  show h_eddy_gt: "13000 < b_ph_raw_eddy_kobalt_50c"
    unfolding b_ph_raw_eddy_kobalt_50c_def reg_talbot_kobalt_50c_def
              phonon_B_raw_def abs_sin_two_pi_quarter_ts
    by simp
  have h_eddy_nn: "0 \<le> b_ph_raw_eddy_kobalt_50c"
    using h_eddy_gt by linarith
  have h_eddy_ge50: "50 \<le> b_ph_raw_eddy_kobalt_50c"
    using h_eddy_gt by linarith
  show "b_phonon_clamped b_ph_raw_eddy_kobalt_50c = 50"
    unfolding b_phonon_clamped_def min_def max_def
    using h_eddy_nn h_eddy_ge50 by simp
  show h_ak_pos: "0 < b_ph_raw_akust_kobalt_50c"
    unfolding b_ph_raw_akust_kobalt_50c_def reg_talbot_kobalt_50c_def
              acoustic_particle_vel_def phonon_B_raw_def abs_sin_two_pi_quarter_ts
    by simp
  show h_ak_lt: "b_ph_raw_akust_kobalt_50c < 1 / 1000"
    unfolding b_ph_raw_akust_kobalt_50c_def reg_talbot_kobalt_50c_def
              acoustic_particle_vel_def phonon_B_raw_def abs_sin_two_pi_quarter_ts
    by simp
  have h_ak_nn: "0 \<le> b_ph_raw_akust_kobalt_50c"
    using h_ak_pos by linarith
  have h_ak_le50: "b_ph_raw_akust_kobalt_50c \<le> 50"
    using h_ak_lt by linarith
  show "b_phonon_clamped b_ph_raw_akust_kobalt_50c = b_ph_raw_akust_kobalt_50c"
    by (rule b_phonon_clamped_props(3)[OF h_ak_nn h_ak_le50])
qed

record vertex_talbot_sheath_ausgabe =
  out_talbot_len     :: real
  out_b_ph_raw_eddy  :: real
  out_b_ph_ceil      :: real
  out_b_ph_raw_akust :: real
  out_b_tot_env      :: real
  out_pinch_0p5T     :: real
  out_pinch_50T      :: real
  out_sheath_0p5T    :: real
  out_sheath_50T     :: real
  out_ratio_0p5T     :: real
  out_ratio_50T      :: real
  out_ion_eV_50T     :: real
  out_v_akust_co     :: real

definition eval_vertex_talbot_sheath :: "talbot_sheath_register \<Rightarrow> vertex_talbot_sheath_ausgabe" where
  "eval_vertex_talbot_sheath reg =
     (let b_eddy  = phonon_B_raw (ts_pref_ph reg) (ts_gamma_m reg) (ts_rho_s reg)
                      (ts_lambda_m reg) (ts_vf_eddy reg) (pi / 4);
          v_akust = acoustic_particle_vel (ts_p_drive_pa reg) (ts_Z_sub reg);
          b_akust = phonon_B_raw (ts_pref_ph reg) (ts_gamma_m reg) (ts_rho_s reg)
                      (ts_lambda_m reg) v_akust (pi / 4);
          L_tal   = talbot_length (ts_pitch_m reg) (ts_lambda_m reg)
      in \<lparr>
         out_talbot_len     = L_tal,
         out_b_ph_raw_eddy  = b_eddy,
         out_b_ph_ceil      = b_phonon_clamped b_eddy,
         out_b_ph_raw_akust = b_akust,
         out_b_tot_env      = b_total_mag (ts_b_pl_ceil reg) (ts_b_phi_ceil reg)
                                (b_phonon_clamped (ts_b_ph_ceil reg)),
         out_pinch_0p5T     = hartmann_pinch_factor (ts_b_probe reg) 0,
         out_pinch_50T      = hartmann_pinch_factor (ts_b_ph_ceil reg) 0,
         out_sheath_0p5T    = pinched_sheath_thickness (ts_d_sheath0 reg) (ts_b_probe reg) 0,
         out_sheath_50T     = pinched_sheath_thickness (ts_d_sheath0 reg) (ts_b_ph_ceil reg) 0,
         out_ratio_0p5T     = talbot_sheath_ratio L_tal (ts_d_sheath0 reg) (ts_b_probe reg) 0,
         out_ratio_50T      = talbot_sheath_ratio L_tal (ts_d_sheath0 reg) (ts_b_ph_ceil reg) 0,
         out_ion_eV_50T     = mag_mirror_ion_eV 170 (ts_b_ph_ceil reg),
         out_v_akust_co     = v_akust \<rparr>)"

definition TOOL_ID :: string where
  "TOOL_ID = ''vertex_talbot_sheath_kobalt_50c''"

definition INPUT_VARS :: talbot_sheath_register where
  "INPUT_VARS = reg_talbot_kobalt_50c"

definition OUTPUT_CERT :: vertex_talbot_sheath_ausgabe where
  "OUTPUT_CERT = eval_vertex_talbot_sheath INPUT_VARS"

theorem execute_task:
  shows "out_talbot_len OUTPUT_CERT = 9 / 5"
    and "13000 < out_b_ph_raw_eddy OUTPUT_CERT"
    and "out_b_ph_ceil OUTPUT_CERT = 50"
    and "0 < out_b_ph_raw_akust OUTPUT_CERT"
    and "out_b_ph_raw_akust OUTPUT_CERT < 1 / 1000"
    and "b_phonon_clamped (out_b_ph_raw_akust OUTPUT_CERT) = out_b_ph_raw_akust OUTPUT_CERT"
    and "out_b_tot_env OUTPUT_CERT \<le> 112"
    and "4 \<le> out_pinch_0p5T OUTPUT_CERT"
    and "400 \<le> out_pinch_50T OUTPUT_CERT"
    and "0 < out_sheath_50T OUTPUT_CERT"
    and "out_sheath_50T OUTPUT_CERT \<le> out_sheath_0p5T OUTPUT_CERT"
    and "14400 \<le> out_ratio_0p5T OUTPUT_CERT"
    and "1440000 \<le> out_ratio_50T OUTPUT_CERT"
    and "out_ion_eV_50T OUTPUT_CERT \<le> 20"
    and "out_v_akust_co OUTPUT_CERT = 1 / 42008"
    and "\<And>E ed_dyn b_tr b_phi b_raw re_p re_lt re_gt W_k kT_L kT_R.
           \<lbrakk>abs ed_dyn \<le> 350; abs b_tr \<le> 100; abs b_phi \<le> 1\<rbrakk> \<Longrightarrow>
           0 < (cmod (dyson_G_up_r E
                 (H_dot_up (23023 / 25) ed_dyn
                   (zeeman_from_B (289419 / 5000000) (7 / 1000)
                     (b_total_mag b_tr b_phi (b_phonon_clamped b_raw))))
                 (Re_Sigma_L_1d_full E (23023 / 25))
                 (Gamma_L_1d_full E (23023 / 25))
                 (kb_sigma_ph_born_guarded E (23023 / 25) re_p re_lt re_gt
                   W_k (181 / 5) 15 kT_L kT_R))) ^ 2"
proof -
  have sel_tlen: "out_talbot_len OUTPUT_CERT = talbot_length (3 / 10) (1 / 10)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_talbot_sheath_def
              reg_talbot_kobalt_50c_def Let_def by simp
  show "out_talbot_len OUTPUT_CERT = 9 / 5"
    unfolding sel_tlen talbot_length_def
    by (simp add: power2_eq_square)

  have sel_raw_eddy:
    "out_b_ph_raw_eddy OUTPUT_CERT = b_ph_raw_eddy_kobalt_50c"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_talbot_sheath_def
              b_ph_raw_eddy_kobalt_50c_def Let_def
    by simp
  have sel_ceil:
    "out_b_ph_ceil OUTPUT_CERT = b_phonon_clamped b_ph_raw_eddy_kobalt_50c"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_talbot_sheath_def
              b_ph_raw_eddy_kobalt_50c_def Let_def
    by simp
  have sel_raw_akust:
    "out_b_ph_raw_akust OUTPUT_CERT = b_ph_raw_akust_kobalt_50c"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_talbot_sheath_def
              b_ph_raw_akust_kobalt_50c_def Let_def
    by simp

  show "13000 < out_b_ph_raw_eddy OUTPUT_CERT"
    unfolding sel_raw_eddy by (rule talbot_kobalt_50c_phonon_raw_guards(1))
  show "out_b_ph_ceil OUTPUT_CERT = 50"
    unfolding sel_ceil by (rule talbot_kobalt_50c_phonon_raw_guards(2))
  show "0 < out_b_ph_raw_akust OUTPUT_CERT"
    unfolding sel_raw_akust by (rule talbot_kobalt_50c_phonon_raw_guards(3))
  show "out_b_ph_raw_akust OUTPUT_CERT < 1 / 1000"
    unfolding sel_raw_akust by (rule talbot_kobalt_50c_phonon_raw_guards(4))
  show "b_phonon_clamped (out_b_ph_raw_akust OUTPUT_CERT) = out_b_ph_raw_akust OUTPUT_CERT"
    unfolding sel_raw_akust by (rule talbot_kobalt_50c_phonon_raw_guards(5))

  have sel_btot:
    "out_b_tot_env OUTPUT_CERT = b_total_mag 100 1 (b_phonon_clamped 50)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_talbot_sheath_def
              reg_talbot_kobalt_50c_def Let_def
    by simp
  have htr_100: "abs (100 :: real) \<le> 100" by simp
  have hphi_1: "abs (1 :: real) \<le> 1" by simp
  have hph50_lo: "0 \<le> b_phonon_clamped 50"
    by (rule b_phonon_clamped_props(1))
  have hph50_hi: "b_phonon_clamped 50 \<le> 50"
    by (rule b_phonon_clamped_props(2))
  have habs_ph50: "abs (b_phonon_clamped 50) \<le> 50"
    using hph50_lo hph50_hi by linarith
  have h112_nn: "(0 :: real) \<le> 112" by simp
  have h_pyth_112: "(100 :: real) ^ 2 + 1 ^ 2 + 50 ^ 2 \<le> 112 ^ 2"
    by (simp add: power2_eq_square)
  have h_btot_le: "b_total_mag 100 1 (b_phonon_clamped 50) \<le> 112"
    by (rule b_total_mag_envelope(4)[OF htr_100 hphi_1 habs_ph50 h112_nn h_pyth_112])
  show "out_b_tot_env OUTPUT_CERT \<le> 112"
    unfolding sel_btot by (rule h_btot_le)

  have sel_p05: "out_pinch_0p5T OUTPUT_CERT = hartmann_pinch_factor (1 / 2) 0"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_talbot_sheath_def
              reg_talbot_kobalt_50c_def Let_def
    by simp
  have sel_p50: "out_pinch_50T OUTPUT_CERT = hartmann_pinch_factor 50 0"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_talbot_sheath_def
              reg_talbot_kobalt_50c_def Let_def
    by simp
  have sel_s05: "out_sheath_0p5T OUTPUT_CERT = pinched_sheath_thickness (1 / 2000) (1 / 2) 0"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_talbot_sheath_def
              reg_talbot_kobalt_50c_def Let_def
    by simp
  have sel_s50: "out_sheath_50T OUTPUT_CERT = pinched_sheath_thickness (1 / 2000) 50 0"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_talbot_sheath_def
              reg_talbot_kobalt_50c_def Let_def
    by simp
  have sel_r05: "out_ratio_0p5T OUTPUT_CERT = talbot_sheath_ratio (9 / 5) (1 / 2000) (1 / 2) 0"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_talbot_sheath_def
              reg_talbot_kobalt_50c_def talbot_length_def Let_def
    by (simp add: power2_eq_square)
  have sel_r50: "out_ratio_50T OUTPUT_CERT = talbot_sheath_ratio (9 / 5) (1 / 2000) 50 0"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_talbot_sheath_def
              reg_talbot_kobalt_50c_def talbot_length_def Let_def
    by (simp add: power2_eq_square)

  have hL_pos: "(0 :: real) < 9 / 5" by simp
  have hd0_pos: "(0 :: real) < 1 / 2000" by simp
  have hb05_nn: "(0 :: real) \<le> 1 / 2" by simp
  have hb50_nn: "(0 :: real) \<le> 50" by simp
  have hb05_le_50: "(1 / 2 :: real) \<le> abs (50 :: real)" by simp
  have hb05_le_05: "(1 / 2 :: real) \<le> abs (1 / 2 :: real)" by simp
  have hb50_le_50: "(50 :: real) \<le> abs (50 :: real)" by simp
  have habs50_le: "abs (50 :: real) \<le> 50" by simp
  have habs05_le: "abs (1 / 2 :: real) \<le> 1 / 2" by simp
  have hp4_nn: "(0 :: real) \<le> 4" by simp
  have hp400_nn: "(0 :: real) \<le> 400" by simp
  have hp4_sq: "(4 :: real) ^ 2 \<le> 1 + (8 * (1 / 2)) ^ 2"
    by (simp add: power2_eq_square)
  have hp400_sq: "(400 :: real) ^ 2 \<le> 1 + (8 * 50) ^ 2"
    by (simp add: power2_eq_square)

  have h_p05: "4 \<le> hartmann_pinch_factor (1 / 2) 0"
    by (rule hartmann_pinch_mono_and_bounds(1)[OF
          hL_pos hd0_pos hb05_nn hb05_le_50 habs50_le hp4_nn hp4_sq])
  show "4 \<le> out_pinch_0p5T OUTPUT_CERT"
    unfolding sel_p05 by (rule h_p05)

  have h_p50: "400 \<le> hartmann_pinch_factor 50 0"
    by (rule hartmann_pinch_mono_and_bounds(1)[OF
          hL_pos hd0_pos hb50_nn hb50_le_50 habs50_le hp400_nn hp400_sq])
  show "400 \<le> out_pinch_50T OUTPUT_CERT"
    unfolding sel_p50 by (rule h_p50)

  have h_s50_pos: "0 < pinched_sheath_thickness (1 / 2000) 50 0"
    by (rule hartmann_pinch_mono_and_bounds(4)[OF
          hL_pos hd0_pos hb05_nn hb05_le_50 habs50_le hp4_nn hp4_sq])
  show "0 < out_sheath_50T OUTPUT_CERT"
    unfolding sel_s50 by (rule h_s50_pos)

  have h_s50_le_s05:
    "pinched_sheath_thickness (1 / 2000) 50 0
     \<le> pinched_sheath_thickness (1 / 2000) (1 / 2) 0"
    by (rule hartmann_pinch_mono_and_bounds(6)[OF
          hL_pos hd0_pos hb05_nn hb05_le_50 habs50_le hp4_nn hp4_sq])
  show "out_sheath_50T OUTPUT_CERT \<le> out_sheath_0p5T OUTPUT_CERT"
    unfolding sel_s50 sel_s05 by (rule h_s50_le_s05)

  have h_r05_raw:
    "((9 / 5 :: real) / (1 / 2000)) * 4
     \<le> talbot_sheath_ratio (9 / 5) (1 / 2000) (1 / 2) 0"
    by (rule hartmann_pinch_mono_and_bounds(7)[OF
          hL_pos hd0_pos hb05_nn hb05_le_05 habs05_le hp4_nn hp4_sq])
  have h_r05_num: "((9 / 5 :: real) / (1 / 2000)) * 4 = 14400"
    by simp
  have h_r05: "14400 \<le> talbot_sheath_ratio (9 / 5) (1 / 2000) (1 / 2) 0"
    using h_r05_raw h_r05_num by linarith
  show "14400 \<le> out_ratio_0p5T OUTPUT_CERT"
    unfolding sel_r05 by (rule h_r05)

  have h_r50_raw:
    "((9 / 5 :: real) / (1 / 2000)) * 400
     \<le> talbot_sheath_ratio (9 / 5) (1 / 2000) 50 0"
    by (rule hartmann_pinch_mono_and_bounds(7)[OF
          hL_pos hd0_pos hb50_nn hb50_le_50 habs50_le hp400_nn hp400_sq])
  have h_r50_num: "((9 / 5 :: real) / (1 / 2000)) * 400 = 1440000"
    by simp
  have h_r50: "1440000 \<le> talbot_sheath_ratio (9 / 5) (1 / 2000) 50 0"
    using h_r50_raw h_r50_num by linarith
  show "1440000 \<le> out_ratio_50T OUTPUT_CERT"
    unfolding sel_r50 by (rule h_r50)

  have sel_ion: "out_ion_eV_50T OUTPUT_CERT = mag_mirror_ion_eV 170 50"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_talbot_sheath_def
              reg_talbot_kobalt_50c_def Let_def by simp
  show "out_ion_eV_50T OUTPUT_CERT \<le> 20"
    unfolding sel_ion mag_mirror_ion_eV_def
    by (simp add: max_def)

  have sel_vak: "out_v_akust_co OUTPUT_CERT = acoustic_particle_vel 1000 42008000"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_talbot_sheath_def
              reg_talbot_kobalt_50c_def Let_def by simp
  show "out_v_akust_co OUTPUT_CERT = 1 / 42008"
    unfolding sel_vak acoustic_particle_vel_def
    by simp

  show "\<And>E ed_dyn b_tr b_phi b_raw re_p re_lt re_gt W_k kT_L kT_R.
          \<lbrakk>abs ed_dyn \<le> 350; abs b_tr \<le> 100; abs b_phi \<le> 1\<rbrakk> \<Longrightarrow>
          0 < (cmod (dyson_G_up_r E
                (H_dot_up (23023 / 25) ed_dyn
                  (zeeman_from_B (289419 / 5000000) (7 / 1000)
                    (b_total_mag b_tr b_phi (b_phonon_clamped b_raw))))
                (Re_Sigma_L_1d_full E (23023 / 25))
                (Gamma_L_1d_full E (23023 / 25))
                (kb_sigma_ph_born_guarded E (23023 / 25) re_p re_lt re_gt
                  W_k (181 / 5) 15 kT_L kT_R))) ^ 2"
  proof -
    fix E ed_dyn b_tr b_phi b_raw re_p re_lt re_gt W_k kT_L kT_R :: real
    assume hed: "abs ed_dyn \<le> 350"
      and hb_tr: "abs b_tr \<le> 100"
      and hb_phi: "abs b_phi \<le> 1"
    have hph_0: "0 \<le> b_phonon_clamped b_raw"
      by (rule b_phonon_clamped_props(1))
    have hph_50: "b_phonon_clamped b_raw \<le> 50"
      by (rule b_phonon_clamped_props(2))
    have habs_ph: "abs (b_phonon_clamped b_raw) \<le> 50"
      using hph_0 hph_50 by linarith
    have hB_nn: "0 \<le> b_total_mag b_tr b_phi (b_phonon_clamped b_raw)"
      by (rule b_total_mag_envelope(1)[OF hb_tr hb_phi habs_ph h112_nn h_pyth_112])
    have hB_ub: "b_total_mag b_tr b_phi (b_phonon_clamped b_raw) \<le> 112"
      by (rule b_total_mag_envelope(4)[OF hb_tr hb_phi habs_ph h112_nn h_pyth_112])
    have ht_co: "(0 :: real) < 23023 / 25" by simp
    have hmuB_nn: "(0 :: real) \<le> 289419 / 5000000" by simp
    have hBint_nn: "(0 :: real) \<le> 7 / 1000" by simp
    have h_marg: "(350 :: real) + (1 / 2) * ((289419 / 5000000) * (112 + 7 / 1000)) < 23023 / 25"
      by simp
    show "0 < (cmod (dyson_G_up_r E
                (H_dot_up (23023 / 25) ed_dyn
                  (zeeman_from_B (289419 / 5000000) (7 / 1000)
                    (b_total_mag b_tr b_phi (b_phonon_clamped b_raw))))
                (Re_Sigma_L_1d_full E (23023 / 25))
                (Gamma_L_1d_full E (23023 / 25))
                (kb_sigma_ph_born_guarded E (23023 / 25) re_p re_lt re_gt
                  W_k (181 / 5) 15 kT_L kT_R))) ^ 2"
      by (rule zeeman_envelope_dyson_pole_free(2)[OF
            ht_co hed hmuB_nn hBint_nn hB_nn hB_ub h_marg])
  qed
qed

end
