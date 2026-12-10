theory Vertex_Slot_Membran_Moden
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Werte_Uebergabe_Membran_Moden
begin

(* =========================================================================
   SCHICHT 3 (SUBSLOT MEMBRAN_MODEN): ANNAHMENFREIER VERTEX-ENDPUNKT
   Zertifiziert 4-Punkt-Farkas-Warmstreckgrenze Re(T), Von-Mises-Doppelskala
   (50T-Grenzdicke vs. Akustik-/Plasmapfad & 0.5-mm-Planck-Folie),
   Foeppl-von-Karman-Membranversteifung, 2D-Bessel-Eigenmoden-Hierarchie,
   >6000x HHT-Resonanzluecke sowie 20-um-Heydemann-Encoder-Phasenbruecke.
   Reines 7-Bit-ASCII fuer Session Toolbar_Tests.
   ========================================================================= *)

record vertex_membran_moden_ausgabe =
  out_re_lp_eps         :: real
  out_re_50c_lower      :: real
  out_vm_sq_50T_10cm    :: real
  out_vm_sq_50T_12cm    :: real
  out_vm_sq_phys_foil   :: real
  out_plate_cu_foil_50T :: real
  out_fvk_cu_foil_50T   :: real
  out_freq_mode_01      :: real
  out_freq_mode_11      :: real
  out_freq_mode_21      :: real
  out_freq_hht_ref      :: real
  out_enc_roundtrip_20  :: real

definition eval_vertex_membran_moden :: "membran_moden_register \<Rightarrow> vertex_membran_moden_ausgabe" where
  "eval_vertex_membran_moden reg =
     (let R   = mm_R_disk_m reg;
          d10 = mm_d1_std_m reg;
          d12 = mm_d1_safe_m reg;
          df  = mm_d1_foil_m reg;
          p50 = mm_p_50T_mpa reg;
          pph = mm_p_phys_mpa reg;
          t10 = mm_tau_std_mnm reg;
          tf  = mm_tau_foil_mnm reg;
          vs  = mm_v_sound_ms reg
      in \<lparr>
         out_re_lp_eps         = reg_eps (mm_lp_re_warm reg),
         out_re_50c_lower      = re_warm_lp_lower (mm_lp_re_warm reg) (mm_u_temp_50c reg),
         out_vm_sq_50T_10cm    = von_mises_sq (kirchhoff_sigma_b p50 R d10) (rim_torsion_tau t10 R d10),
         out_vm_sq_50T_12cm    = von_mises_sq (kirchhoff_sigma_b p50 R d12) (rim_torsion_tau t10 R d12),
         out_vm_sq_phys_foil   = von_mises_sq (kirchhoff_sigma_b pph R df) (rim_torsion_tau tf R df),
         out_plate_cu_foil_50T = kirchhoff_plate_stress_cu p50 R df,
         out_fvk_cu_foil_50T   = fvk_membrane_stress_cu (mm_E_young_mpa reg) p50 R df,
         out_freq_mode_01      = bessel_mode_freq_hz (mm_alpha_01 reg) vs R,
         out_freq_mode_11      = bessel_mode_freq_hz (mm_alpha_11 reg) vs R,
         out_freq_mode_21      = bessel_mode_freq_hz (mm_alpha_21 reg) vs R,
         out_freq_hht_ref      = hht_ref_freq_hz (mm_omega_hht reg),
         out_enc_roundtrip_20  = encoder_pos_um (membrane_disp_phase 20) \<rparr>)"

definition TOOL_ID :: string where
  "TOOL_ID = ''vertex_membran_moden_kobalt_50c''"

definition INPUT_VARS :: membran_moden_register where
  "INPUT_VARS = reg_membran_kobalt_50c"

definition OUTPUT_CERT :: vertex_membran_moden_ausgabe where
  "OUTPUT_CERT = eval_vertex_membran_moden INPUT_VARS"

theorem execute_task:
  shows "out_re_lp_eps OUTPUT_CERT = 88185 / 7259"
    and "0 < out_re_lp_eps OUTPUT_CERT \<and> out_re_lp_eps OUTPUT_CERT < 13"
    and "out_re_50c_lower OUTPUT_CERT = 258771 / 595"
    and "434 < out_re_50c_lower OUTPUT_CERT \<and> out_re_50c_lower OUTPUT_CERT \<le> 3069 / 7"
    and "(3069 / 7) ^ 2 < out_vm_sq_50T_10cm OUTPUT_CERT"
    and "out_vm_sq_50T_12cm OUTPUT_CERT < (out_re_50c_lower OUTPUT_CERT) ^ 2"
    and "out_vm_sq_phys_foil OUTPUT_CERT < 1"
    and "0 < out_fvk_cu_foil_50T OUTPUT_CERT"
    and "out_fvk_cu_foil_50T OUTPUT_CERT < out_plate_cu_foil_50T OUTPUT_CERT"
    and "0 < out_freq_mode_01 OUTPUT_CERT"
    and "out_freq_mode_01 OUTPUT_CERT < out_freq_mode_11 OUTPUT_CERT"
    and "out_freq_mode_11 OUTPUT_CERT < out_freq_mode_21 OUTPUT_CERT"
    and "0 < out_freq_hht_ref OUTPUT_CERT"
    and "6000 < (out_freq_mode_01 OUTPUT_CERT) / (out_freq_hht_ref OUTPUT_CERT)"
    and "out_enc_roundtrip_20 OUTPUT_CERT = 20 \<and> membrane_disp_phase 20 = 2 * pi"
    and "\<And>d1_eff d1_base active_zone.
           \<lbrakk>0 < d1_eff; d1_eff < d1_base; 0 < active_zone\<rbrakk> \<Longrightarrow>
           kapitza_divider d1_base active_zone < kapitza_divider d1_eff active_zone"
proof -
  (* 1. 4-Punkt-Farkas-Warmstreckgrenzen-Zertifikat Re(T) bei 50 C *)
  have sel_eps: "out_re_lp_eps OUTPUT_CERT = eps_re_kobalt"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_membran_moden_def
              reg_membran_kobalt_50c_def reg_mm_re_kobalt_def Let_def by simp
  have sel_re50:
    "out_re_50c_lower OUTPUT_CERT = re_warm_lp_lower reg_mm_re_kobalt (- (47 / 50))"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_membran_moden_def
              reg_membran_kobalt_50c_def Let_def by simp

  show "out_re_lp_eps OUTPUT_CERT = 88185 / 7259"
    unfolding sel_eps eps_re_kobalt_def ..
  show "0 < out_re_lp_eps OUTPUT_CERT \<and> out_re_lp_eps OUTPUT_CERT < 13"
    unfolding sel_eps
    by (rule conjI[OF mm_kobalt_re_50c_guards(4) mm_kobalt_re_50c_guards(5)])
  show "out_re_50c_lower OUTPUT_CERT = 258771 / 595"
    unfolding sel_re50 by (rule mm_kobalt_re_50c_guards(1))
  show "434 < out_re_50c_lower OUTPUT_CERT \<and> out_re_50c_lower OUTPUT_CERT \<le> 3069 / 7"
    unfolding sel_re50
    by (rule conjI[OF mm_kobalt_re_50c_guards(2) mm_kobalt_re_50c_guards(3)])

  (* 2. Wurzelfreie Von-Mises-Doppelskala (10 cm / 12 cm / 0.5-mm-Planck-Folie) *)
  have sel_vm10:
    "out_vm_sq_50T_10cm OUTPUT_CERT
     = von_mises_sq (kirchhoff_sigma_b (6963 / 20) (3 / 20) (1 / 10))
                    (rim_torsion_tau (17 / 1000000) (3 / 20) (1 / 10))"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_membran_moden_def
              reg_membran_kobalt_50c_def Let_def by simp
  have sel_vm12:
    "out_vm_sq_50T_12cm OUTPUT_CERT
     = von_mises_sq (kirchhoff_sigma_b (6963 / 20) (3 / 20) (3 / 25))
                    (rim_torsion_tau (17 / 1000000) (3 / 20) (3 / 25))"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_membran_moden_def
              reg_membran_kobalt_50c_def Let_def by simp
  have sel_vm_foil:
    "out_vm_sq_phys_foil OUTPUT_CERT
     = von_mises_sq (kirchhoff_sigma_b (3 / 1000000) (3 / 20) (1 / 2000))
                    (rim_torsion_tau (17 / 200000000) (3 / 20) (1 / 2000))"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_membran_moden_def
              reg_membran_kobalt_50c_def Let_def by simp

  show "(3069 / 7) ^ 2 < out_vm_sq_50T_10cm OUTPUT_CERT"
    unfolding sel_vm10 by (rule mm_kobalt_50c_dual_scale_guards(1))
  show "out_vm_sq_50T_12cm OUTPUT_CERT < (out_re_50c_lower OUTPUT_CERT) ^ 2"
    unfolding sel_vm12 sel_re50 by (rule mm_kobalt_50c_dual_scale_guards(2))
  show "out_vm_sq_phys_foil OUTPUT_CERT < 1"
    unfolding sel_vm_foil by (rule mm_kobalt_50c_dual_scale_guards(3))

  (* 3. Foeppl-von-Karman Platte-zu-Membran-Zugversteifung der 0.5-mm-Folie *)
  have sel_plate_cu:
    "out_plate_cu_foil_50T OUTPUT_CERT
     = kirchhoff_plate_stress_cu (6963 / 20) (3 / 20) (1 / 2000)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_membran_moden_def
              reg_membran_kobalt_50c_def Let_def by simp
  have sel_fvk_cu:
    "out_fvk_cu_foil_50T OUTPUT_CERT
     = fvk_membrane_stress_cu 209000 (6963 / 20) (3 / 20) (1 / 2000)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_membran_moden_def
              reg_membran_kobalt_50c_def Let_def by simp

  have hE: "(0 :: real) < 209000" by simp
  have hp50: "(0 :: real) < 6963 / 20" by simp
  have hR: "(0 :: real) < 3 / 20" by simp
  have hdf: "(0 :: real) < 1 / 2000" by simp
  have h_thin_foil:
    "(16 :: real) * 209000 * ((1 / 2000) ^ 4) < 27 * (6963 / 20) * ((3 / 20) ^ 4)"
    unfolding real_pow3_4_6_expand by simp

  show "0 < out_fvk_cu_foil_50T OUTPUT_CERT"
    unfolding sel_fvk_cu
    by (rule fvk_membrane_caps_kirchhoff_singularity(1)[OF hE hp50 hR hdf h_thin_foil])
  show "out_fvk_cu_foil_50T OUTPUT_CERT < out_plate_cu_foil_50T OUTPUT_CERT"
    unfolding sel_fvk_cu sel_plate_cu
    by (rule fvk_membrane_caps_kirchhoff_singularity(2)[OF hE hp50 hR hdf h_thin_foil])

  (* 4. 2D-Bessel-Chladni-Eigenmoden (0,1) < (1,1) < (2,1) & >6000x HHT-Luecke *)
  have sel_f01:
    "out_freq_mode_01 OUTPUT_CERT = bessel_mode_freq_hz (12 / 5) 4720 (3 / 20)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_membran_moden_def
              reg_membran_kobalt_50c_def Let_def by simp
  have sel_f11:
    "out_freq_mode_11 OUTPUT_CERT = bessel_mode_freq_hz (19 / 5) 4720 (3 / 20)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_membran_moden_def
              reg_membran_kobalt_50c_def Let_def by simp
  have sel_f21:
    "out_freq_mode_21 OUTPUT_CERT = bessel_mode_freq_hz (51 / 10) 4720 (3 / 20)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_membran_moden_def
              reg_membran_kobalt_50c_def Let_def by simp
  have sel_fhht:
    "out_freq_hht_ref OUTPUT_CERT = hht_ref_freq_hz 12"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_membran_moden_def
              reg_membran_kobalt_50c_def Let_def by simp

  have ha01: "(0 :: real) < 12 / 5" by simp
  have ha11: "(0 :: real) < 19 / 5" by simp
  have ha01_11: "(12 / 5 :: real) < 19 / 5" by simp
  have ha11_21: "(19 / 5 :: real) < 51 / 10" by simp
  have hvs: "(0 :: real) < 4720" by simp
  have hom: "(0 :: real) < 12" by simp
  have hgap_01: "(6000 :: real) * ((3 / 20) * 12) < (12 / 5) * 4720" by simp
  have hgap_11: "(6000 :: real) * ((3 / 20) * 12) < (19 / 5) * 4720" by simp

  show "0 < out_freq_mode_01 OUTPUT_CERT"
    unfolding sel_f01
    by (rule bessel_mode_monotonic_and_resonance_gap(1)[OF ha01 ha01_11 hvs hR hom hgap_01])
  show "out_freq_mode_01 OUTPUT_CERT < out_freq_mode_11 OUTPUT_CERT"
    unfolding sel_f01 sel_f11
    by (rule bessel_mode_monotonic_and_resonance_gap(2)[OF ha01 ha01_11 hvs hR hom hgap_01])
  show "out_freq_mode_11 OUTPUT_CERT < out_freq_mode_21 OUTPUT_CERT"
    unfolding sel_f11 sel_f21
    by (rule bessel_mode_monotonic_and_resonance_gap(2)[OF ha11 ha11_21 hvs hR hom hgap_11])
  show "0 < out_freq_hht_ref OUTPUT_CERT"
    unfolding sel_fhht
    by (rule bessel_mode_monotonic_and_resonance_gap(3)[OF ha01 ha01_11 hvs hR hom hgap_01])
  show "6000 < (out_freq_mode_01 OUTPUT_CERT) / (out_freq_hht_ref OUTPUT_CERT)"
    unfolding sel_f01 sel_fhht
    by (rule bessel_mode_monotonic_and_resonance_gap(5)[OF ha01 ha01_11 hvs hR hom hgap_01])

  (* 5. 20-um-Heydemann-Encoder-Phasenbruecke & Kapitza-Erosionsteiler *)
  have sel_enc:
    "out_enc_roundtrip_20 OUTPUT_CERT = encoder_pos_um (membrane_disp_phase 20)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_membran_moden_def
              reg_membran_kobalt_50c_def Let_def by simp
  have hd_eff_dummy: "(0 :: real) < 1 / 20" by simp
  have hd_lt_dummy: "(1 / 20 :: real) < 1 / 10" by simp
  have hz_dummy: "(0 :: real) < 1" by simp
  have herr_dummy: "abs ((20 :: real) - 20) \<le> 0" by simp

  have h_rt20: "encoder_pos_um (membrane_disp_phase 20) = 20"
    by (rule membrane_encoder_and_kapitza_bridge(1)[OF
          hd_eff_dummy hd_lt_dummy hz_dummy herr_dummy])
  have h_ph20: "membrane_disp_phase 20 = 2 * pi"
    by (rule membrane_encoder_and_kapitza_bridge(2)[OF
          hd_eff_dummy hd_lt_dummy hz_dummy herr_dummy])
  show "out_enc_roundtrip_20 OUTPUT_CERT = 20 \<and> membrane_disp_phase 20 = 2 * pi"
    unfolding sel_enc by (rule conjI[OF h_rt20 h_ph20])

  show "\<And>d1_eff d1_base active_zone.
          \<lbrakk>0 < d1_eff; d1_eff < d1_base; 0 < active_zone\<rbrakk> \<Longrightarrow>
          kapitza_divider d1_base active_zone < kapitza_divider d1_eff active_zone"
  proof -
    fix d1_eff d1_base active_zone :: real
    assume h1: "0 < d1_eff" and h2: "d1_eff < d1_base" and h3: "0 < active_zone"
    show "kapitza_divider d1_base active_zone < kapitza_divider d1_eff active_zone"
      by (rule membrane_encoder_and_kapitza_bridge(4)[OF h1 h2 h3 herr_dummy])
  qed
qed

end
