theory Vertex_Slot_Fidelity_Gate
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Werte_Uebergabe_Fidelity_Gate
begin

(* =========================================================================
   SCHICHT 3 (SUBSLOT FIDELITY_GATE): ANNAHMENFREIER VERTEX-ENDPUNKT
   Zertifiziert 4-Punkt-Farkas-Scheitelfit (e_cpass_raw), Rohkanal- vs.
   Boxcar-9-Signaltreue, Plasma-Randschichtkette, 5F-Quantenbarrieren,
   Landauer-Dreipfad-Quantenport sowie 5G-SCBA-Orakel & 201-Pt-Shift-Adjungiertheit.
   Reines 7-Bit-ASCII fuer Session Toolbar_Tests.
   ========================================================================= *)

record vertex_fidelity_gate_ausgabe =
  out_fg_lp_c0       :: real
  out_fg_lp_c2       :: real
  out_fg_lp_eps      :: real
  out_raw_vorlauf    :: real
  out_boxcar_vorlauf :: real
  out_raw_precursor  :: real
  out_boxcar_preleak :: real
  out_boxcar_plateau :: real
  out_phi_sheath     :: real
  out_ion_flux       :: real
  out_d_sheath       :: real
  out_wkb_2nm        :: real
  out_wkb_500nm      :: real
  out_tink_2nm       :: real
  out_tink_10nm      :: real
  out_E_cpass_fwd    :: real
  out_U_cpass_fwd    :: real
  out_E_cpass_kms    :: real
  out_U_cpass_kms    :: real
  out_phase_fwd      :: real
  out_phase_kms      :: real
  out_diode_eta      :: real

definition fg_kobalt_50c_E_fwd :: "fidelity_gate_register \<Rightarrow> real" where
  "fg_kobalt_50c_E_fwd reg =
     cpass_port_E_field
       (fg_T_R_K reg - fg_T_L_K reg)
       ((1017 / 5000000000000) ^ 2)
       1519267000000
       (1 / 5) (1 / 50) (3 / 25)
       12000000
       (5 / 38)
       0"

definition fg_kobalt_50c_E_kms :: real where
  "fg_kobalt_50c_E_kms =
     cpass_port_E_field
       0
       ((1017 / 5000000000000) ^ 2)
       1519267000000
       (1 / 5) (1 / 50) (3 / 25)
       12000000
       (5 / 38)
       0"

definition eval_vertex_fidelity_gate :: "fidelity_gate_register \<Rightarrow> vertex_fidelity_gate_ausgabe" where
  "eval_vertex_fidelity_gate reg =
     (let s_step = raw_onset_step (fg_N0_onset reg) (fg_amp_raw_uVm reg);
          e_fwd  = fg_kobalt_50c_E_fwd reg;
          e_kms  = fg_kobalt_50c_E_kms
      in \<lparr>
         out_fg_lp_c0       = reg_c0 (fg_lp_ecpass reg),
         out_fg_lp_c2       = reg_c2 (fg_lp_ecpass reg),
         out_fg_lp_eps      = reg_eps (fg_lp_ecpass reg),
         out_raw_vorlauf    = s_step (fg_i_front reg),
         out_boxcar_vorlauf = boxcar9_centered s_step (fg_i_front reg),
         out_raw_precursor  = s_step (fg_N0_onset reg - 4),
         out_boxcar_preleak = boxcar9_centered s_step (fg_N0_onset reg - 4),
         out_boxcar_plateau = boxcar9_centered s_step (fg_N0_onset reg + 4),
         out_phi_sheath     = bohm_sheath_potential (fg_Te_peak_eV reg) (fg_ln_mass_ir reg),
         out_ion_flux       = bohm_ion_flux (fg_ne_peak reg) (fg_v_bohm reg),
         out_d_sheath       = pinched_sheath_thickness (fg_d_sheath0 reg) (fg_B_pinch_T reg) 0,
         out_wkb_2nm        = wkb_bilayer_isolation (7 / 2) 2,
         out_wkb_500nm      = wkb_bilayer_isolation (7 / 2) 500,
         out_tink_2nm       = tinkham_G0_trans (1 / 137) (1937 / 25000000)
                                (fuchs_sondheimer_G_sq 16000000 22 2),
         out_tink_10nm      = tinkham_G0_trans (1 / 137) (1937 / 25000000)
                                (fuchs_sondheimer_G_sq 16000000 22 10),
         out_E_cpass_fwd    = e_fwd,
         out_U_cpass_fwd    = cpass_port_U_rim e_fwd (fg_diam_m reg) 0,
         out_E_cpass_kms    = e_kms,
         out_U_cpass_kms    = cpass_port_U_rim e_kms (fg_diam_m reg) 0,
         out_phase_fwd      = fg_kobalt_50c_scba_oracle.oracle_scatter_phase
                                (fg_T_L_K reg) (fg_T_R_K reg) 1,
         out_phase_kms      = fg_kobalt_50c_scba_oracle.oracle_scatter_phase
                                (fg_T_L_K reg) (fg_T_L_K reg) 1,
         out_diode_eta      = fg_kobalt_50c_scba_oracle.oracle_rectification_eta
                                (fg_T_0_diode_K reg) (fg_dT_diode_K reg) \<rparr>)"

definition TOOL_ID :: string where
  "TOOL_ID = ''vertex_fidelity_gate_kobalt_50c''"

definition INPUT_VARS :: fidelity_gate_register where
  "INPUT_VARS = reg_fidelity_kobalt_50c"

definition OUTPUT_CERT :: vertex_fidelity_gate_ausgabe where
  "OUTPUT_CERT = eval_vertex_fidelity_gate INPUT_VARS"

theorem execute_task:
  shows "6 < out_fg_lp_c0 OUTPUT_CERT"
    and "out_fg_lp_c2 OUTPUT_CERT < 0"
    and "out_fg_lp_eps OUTPUT_CERT = 1299 / 14000"
    and "0 < out_fg_lp_eps OUTPUT_CERT \<and> out_fg_lp_eps OUTPUT_CERT < 1 / 10"
    and "out_raw_vorlauf OUTPUT_CERT = 0"
    and "out_boxcar_vorlauf OUTPUT_CERT = 0"
    and "out_raw_precursor OUTPUT_CERT = 0"
    and "out_boxcar_preleak OUTPUT_CERT = 13 / 18"
    and "0 < out_boxcar_preleak OUTPUT_CERT"
    and "out_boxcar_plateau OUTPUT_CERT = 13 / 2"
    and "0 < out_phi_sheath OUTPUT_CERT"
    and "0 < out_ion_flux OUTPUT_CERT"
    and "0 < out_d_sheath OUTPUT_CERT \<and> out_d_sheath OUTPUT_CERT < 1 / 2000"
    and "0 < out_wkb_2nm OUTPUT_CERT \<and> out_wkb_2nm OUTPUT_CERT < out_wkb_500nm OUTPUT_CERT"
    and "out_wkb_500nm OUTPUT_CERT < 1"
    and "0 < out_tink_10nm OUTPUT_CERT \<and> out_tink_10nm OUTPUT_CERT < out_tink_2nm OUTPUT_CERT"
    and "out_tink_2nm OUTPUT_CERT < 1"
    and "0 < out_E_cpass_fwd OUTPUT_CERT"
    and "0 < out_U_cpass_fwd OUTPUT_CERT"
    and "out_E_cpass_fwd OUTPUT_CERT * (pi * (3 / 10)) \<le> out_U_cpass_fwd OUTPUT_CERT"
    and "out_E_cpass_kms OUTPUT_CERT = 0 \<and> out_U_cpass_kms OUTPUT_CERT = 0"
    and "- (pi / 2) < out_phase_fwd OUTPUT_CERT \<and> out_phase_fwd OUTPUT_CERT < pi / 2"
    and "out_phase_kms OUTPUT_CERT = 0"
    and "0 < out_diode_eta OUTPUT_CERT"
    and "\<And>e_ch hbar A_chan I_V.
           \<lbrakk>0 < e_ch; 0 < hbar; 0 < A_chan\<rbrakk> \<Longrightarrow>
           port_j_spin_rate e_ch hbar A_chan I_V = port_j_spin_py e_ch hbar A_chan I_V
           \<and> port_j_spin_py e_ch hbar A_chan I_V = port_j_spin_landauer e_ch hbar A_chan I_V"
    and "\<And>k (w :: real) f g.
           (\<Sum>i < 201. f i * (grid_shift_minus 201 k g i * w))
           = (\<Sum>j < 201. (grid_shift_plus 201 k f j * w) * g j)"
proof -
  (* 1. 4-Punkt-Farkas-Scheitelzertifikat auf e_cpass_raw *)
  have sel_c0: "out_fg_lp_c0 OUTPUT_CERT = c0_fg_kobalt_50c"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def
              reg_fidelity_kobalt_50c_def reg_fg_lp_kobalt_50c_def Let_def by simp
  have sel_c2: "out_fg_lp_c2 OUTPUT_CERT = c2_fg_kobalt_50c"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def
              reg_fidelity_kobalt_50c_def reg_fg_lp_kobalt_50c_def Let_def by simp
  have sel_eps: "out_fg_lp_eps OUTPUT_CERT = eps_fg_kobalt_50c"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def
              reg_fidelity_kobalt_50c_def reg_fg_lp_kobalt_50c_def Let_def by simp

  show "6 < out_fg_lp_c0 OUTPUT_CERT"
    unfolding sel_c0 by (rule fg_kobalt_50c_scheitel_bounds(1))
  show "out_fg_lp_c2 OUTPUT_CERT < 0"
    unfolding sel_c2 by (rule fg_kobalt_50c_scheitel_bounds(2))
  show "out_fg_lp_eps OUTPUT_CERT = 1299 / 14000"
    unfolding sel_eps eps_fg_kobalt_50c_def ..
  show "0 < out_fg_lp_eps OUTPUT_CERT \<and> out_fg_lp_eps OUTPUT_CERT < 1 / 10"
    unfolding sel_eps
    by (rule conjI[OF fg_kobalt_50c_scheitel_bounds(3) fg_kobalt_50c_scheitel_bounds(4)])

  (* 2. Rohkanal- vs. Boxcar-9-Signaltreue (N0 = 82, i_front = 46, A = 13 / 2) *)
  have sel_raw_vor: "out_raw_vorlauf OUTPUT_CERT = raw_onset_step 82 (13 / 2) 46"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def
              reg_fidelity_kobalt_50c_def Let_def by simp
  have sel_box_vor:
    "out_boxcar_vorlauf OUTPUT_CERT = boxcar9_centered (raw_onset_step 82 (13 / 2)) 46"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def
              reg_fidelity_kobalt_50c_def Let_def by simp
  have sel_raw_pre:
    "out_raw_precursor OUTPUT_CERT = raw_onset_step 82 (13 / 2) ((82 :: nat) - 4)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def
              reg_fidelity_kobalt_50c_def Let_def by simp
  have sel_box_pre:
    "out_boxcar_preleak OUTPUT_CERT
     = boxcar9_centered (raw_onset_step 82 (13 / 2)) ((82 :: nat) - 4)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def
              reg_fidelity_kobalt_50c_def Let_def by simp
  have sel_box_plat:
    "out_boxcar_plateau OUTPUT_CERT = boxcar9_centered (raw_onset_step 82 (13 / 2)) 86"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def
              reg_fidelity_kobalt_50c_def Let_def by simp

  have h_pre46: "(46 :: nat) + 4 < 82" by simp
  have h_4le82: "(4 :: nat) \<le> 82" by simp
  have h_A_pos: "(0 :: real) < 13 / 2" by simp
  have h_plat86: "(82 :: nat) + 4 \<le> 86" by simp

  show "out_raw_vorlauf OUTPUT_CERT = 0"
    unfolding sel_raw_vor
    by (rule boxcar9_fidelity_and_precursor_leak(1)[OF h_pre46])
  show "out_boxcar_vorlauf OUTPUT_CERT = 0"
    unfolding sel_box_vor
    by (rule boxcar9_fidelity_and_precursor_leak(2)[OF h_pre46])
  show "out_raw_precursor OUTPUT_CERT = 0"
    unfolding sel_raw_pre
    by (rule boxcar9_fidelity_and_precursor_leak(3)[OF h_4le82])

  have h_leak_raw:
    "boxcar9_centered (raw_onset_step 82 (13 / 2)) ((82 :: nat) - 4) = (13 / 2) / 9"
    by (rule boxcar9_fidelity_and_precursor_leak(4)[OF h_4le82])
  show "out_boxcar_preleak OUTPUT_CERT = 13 / 18"
    unfolding sel_box_pre h_leak_raw by simp
  show "0 < out_boxcar_preleak OUTPUT_CERT"
    unfolding sel_box_pre
    by (rule boxcar9_fidelity_and_precursor_leak(5)[OF h_4le82 h_A_pos])

  have h_plat_eq:
    "boxcar9_centered (raw_onset_step 82 (13 / 2)) 86 = raw_onset_step 82 (13 / 2) 86"
    by (rule boxcar9_fidelity_and_precursor_leak(6)[OF h_plat86])
  show "out_boxcar_plateau OUTPUT_CERT = 13 / 2"
    unfolding sel_box_plat h_plat_eq raw_onset_step_def by simp

  (* 3. Plasma-Randschicht-Treiberkette *)
  have sel_phi: "out_phi_sheath OUTPUT_CERT = bohm_sheath_potential (9 / 10) (1093 / 100)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def
              reg_fidelity_kobalt_50c_def Let_def by simp
  have sel_flux: "out_ion_flux OUTPUT_CERT = bohm_ion_flux 4897000000000000000 674"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def
              reg_fidelity_kobalt_50c_def Let_def by simp
  have sel_dsh: "out_d_sheath OUTPUT_CERT = pinched_sheath_thickness (1 / 2000) 50 0"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def
              reg_fidelity_kobalt_50c_def Let_def by simp

  have hTe: "(0 :: real) < 9 / 10" by simp
  have hln: "(0 :: real) < 1093 / 100" by simp
  have hne: "(0 :: real) < 4897000000000000000" by simp
  have hvb: "(0 :: real) < 674" by simp
  have hd0: "(0 :: real) < 1 / 2000" by simp
  have hBact: "(50 :: real) \<noteq> 0 \<or> (0 :: real) \<noteq> 0" by simp

  show "0 < out_phi_sheath OUTPUT_CERT"
    unfolding sel_phi
    by (rule sheath_driver_chain_well_posed(1)[OF hTe hln hne hvb hd0])
  show "0 < out_ion_flux OUTPUT_CERT"
    unfolding sel_flux
    by (rule sheath_driver_chain_well_posed(2)[OF hTe hln hne hvb hd0])

  have hdsh_pos: "0 < pinched_sheath_thickness (1 / 2000) 50 0"
    by (rule sheath_driver_chain_well_posed(3)[OF hTe hln hne hvb hd0])
  have hdsh_lt: "pinched_sheath_thickness (1 / 2000) 50 0 < 1 / 2000"
    by (rule sheath_driver_chain_well_posed(4)[OF hTe hln hne hvb hd0 hBact])
  show "0 < out_d_sheath OUTPUT_CERT \<and> out_d_sheath OUTPUT_CERT < 1 / 2000"
    unfolding sel_dsh by (rule conjI[OF hdsh_pos hdsh_lt])

  (* 4. Abschnitt 5F: WKB-Isolation & Tinkham-G0-Monotonie *)
  have sel_wkb2: "out_wkb_2nm OUTPUT_CERT = wkb_bilayer_isolation (7 / 2) 2"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def
              reg_fidelity_kobalt_50c_def Let_def by simp
  have sel_wkb500: "out_wkb_500nm OUTPUT_CERT = wkb_bilayer_isolation (7 / 2) 500"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def
              reg_fidelity_kobalt_50c_def Let_def by simp
  have sel_tink2:
    "out_tink_2nm OUTPUT_CERT
     = tinkham_G0_trans (1 / 137) (1937 / 25000000) (fuchs_sondheimer_G_sq 16000000 22 2)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def
              reg_fidelity_kobalt_50c_def Let_def by simp
  have sel_tink10:
    "out_tink_10nm OUTPUT_CERT
     = tinkham_G0_trans (1 / 137) (1937 / 25000000) (fuchs_sondheimer_G_sq 16000000 22 10)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def
              reg_fidelity_kobalt_50c_def Let_def by simp

  show "0 < out_wkb_2nm OUTPUT_CERT \<and> out_wkb_2nm OUTPUT_CERT < out_wkb_500nm OUTPUT_CERT"
    unfolding sel_wkb2 sel_wkb500
    by (rule conjI[OF fg_kobalt_50c_5F_barrier_guards(2) fg_kobalt_50c_5F_barrier_guards(3)])
  show "out_wkb_500nm OUTPUT_CERT < 1"
    unfolding sel_wkb500 by (rule fg_kobalt_50c_5F_barrier_guards(4))
  show "0 < out_tink_10nm OUTPUT_CERT \<and> out_tink_10nm OUTPUT_CERT < out_tink_2nm OUTPUT_CERT"
    unfolding sel_tink10 sel_tink2
    by (rule conjI[OF fg_kobalt_50c_5F_barrier_guards(7) fg_kobalt_50c_5F_barrier_guards(8)])
  show "out_tink_2nm OUTPUT_CERT < 1"
    unfolding sel_tink2 by (rule fg_kobalt_50c_5F_barrier_guards(9))

  (* 5. Landauer-Port-Randspannung (Vorwaertspumpen vs. KMS-Ruhelage) *)
  have sel_Efwd:
    "out_E_cpass_fwd OUTPUT_CERT = fg_kobalt_50c_E_fwd reg_fidelity_kobalt_50c"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def Let_def by simp
  have sel_Ufwd:
    "out_U_cpass_fwd OUTPUT_CERT
     = cpass_port_U_rim (fg_kobalt_50c_E_fwd reg_fidelity_kobalt_50c) (3 / 10) 0"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def
              reg_fidelity_kobalt_50c_def Let_def by simp
  have sel_Ekms: "out_E_cpass_kms OUTPUT_CERT = fg_kobalt_50c_E_kms"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def Let_def by simp
  have sel_Ukms:
    "out_U_cpass_kms OUTPUT_CERT = cpass_port_U_rim fg_kobalt_50c_E_kms (3 / 10) 0"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def
              reg_fidelity_kobalt_50c_def Let_def by simp

  have h_efwd_eval:
    "fg_kobalt_50c_E_fwd reg_fidelity_kobalt_50c
     = cpass_port_E_field 120 ((1017 / 5000000000000) ^ 2) 1519267000000
         (1 / 5) (1 / 50) (3 / 25) 12000000 (5 / 38) 0"
    unfolding fg_kobalt_50c_E_fwd_def reg_fidelity_kobalt_50c_def by simp

  have hJs120: "(0 :: real) < 120" by simp
  have hA: "(0 :: real) < (1017 / 5000000000000) ^ 2" by simp
  have hsc: "(0 :: real) < 1519267000000" by simp
  have hc0: "(0 :: real) \<le> 1 / 5" by simp
  have hc1: "(1 / 5 :: real) \<le> 1" by simp
  have hts: "(0 :: real) < 1 / 50" by simp
  have htl: "(1 / 50 :: real) \<le> 3 / 25" by simp
  have hxs: "(0 :: real) \<le> 5 / 38" by simp
  have hdm: "(0 :: real) < 3 / 10" by simp
  have hb1: "(- 1 :: real) < 0" by simp
  have hb2: "(0 :: real) < 1" by simp

  show "0 < out_E_cpass_fwd OUTPUT_CERT"
    unfolding sel_Efwd h_efwd_eval
    by (rule cpass_port_U_rim_positive(1)[OF hJs120 hA hsc hc0 hc1 hts htl hxs hdm hb1 hb2])
  show "0 < out_U_cpass_fwd OUTPUT_CERT"
    unfolding sel_Ufwd h_efwd_eval
    by (rule cpass_port_U_rim_positive(2)[OF hJs120 hA hsc hc0 hc1 hts htl hxs hdm hb1 hb2])
  show "out_E_cpass_fwd OUTPUT_CERT * (pi * (3 / 10)) \<le> out_U_cpass_fwd OUTPUT_CERT"
    unfolding sel_Efwd sel_Ufwd h_efwd_eval
    by (rule cpass_port_U_rim_positive(3)[OF hJs120 hA hsc hc0 hc1 hts htl hxs hdm hb1 hb2])

  have h_ekms_zero: "fg_kobalt_50c_E_kms = 0"
    unfolding fg_kobalt_50c_E_kms_def cpass_port_E_field_def Let_def by simp
  have h_ukms_zero: "cpass_port_U_rim fg_kobalt_50c_E_kms (3 / 10) 0 = 0"
    unfolding cpass_port_U_rim_def h_ekms_zero by simp
  show "out_E_cpass_kms OUTPUT_CERT = 0 \<and> out_U_cpass_kms OUTPUT_CERT = 0"
    unfolding sel_Ekms sel_Ukms by (rule conjI[OF h_ekms_zero h_ukms_zero])

  (* 6. Abschnitt 5G: SCBA-Streuphasenkegel, KMS-Phase, Spin-Diode & 201-Pt-Adjungiertheit *)
  have sel_ph_fwd:
    "out_phase_fwd OUTPUT_CERT
     = fg_kobalt_50c_scba_oracle.oracle_scatter_phase (6463 / 20) (8863 / 20) 1"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def
              reg_fidelity_kobalt_50c_def Let_def by simp
  have sel_ph_kms:
    "out_phase_kms OUTPUT_CERT
     = fg_kobalt_50c_scba_oracle.oracle_scatter_phase (6463 / 20) (6463 / 20) 1"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def
              reg_fidelity_kobalt_50c_def Let_def by simp
  have sel_eta:
    "out_diode_eta OUTPUT_CERT
     = fg_kobalt_50c_scba_oracle.oracle_rectification_eta 383 120"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_fidelity_gate_def
              reg_fidelity_kobalt_50c_def Let_def by simp

  have hTL_pos: "(0 :: real) < 6463 / 20" by simp
  have hTL_lt: "(6463 / 20 :: real) < 35363 / 20" by simp
  have hTR_pos: "(0 :: real) < 8863 / 20" by simp
  have hTR_lt: "(8863 / 20 :: real) < 35363 / 20" by simp
  have hgrad: "(6463 / 20 :: real) < 8863 / 20" by simp
  have hGam1: "(0 :: real) < 1" by simp
  have hsgn1: "abs (1 :: real) \<le> 1" by simp
  have hTL_eq: "(6463 / 20 :: real) = 6463 / 20" by simp
  have hdT_pos: "(0 :: real) < 120" by simp
  have hTlo_pos: "(0 :: real) < 383 - 120 / 2" by simp
  have hThi_lt: "(383 :: real) + 120 / 2 < 35363 / 20" by simp

  have hph_lo:
    "- (pi / 2) < fg_kobalt_50c_scba_oracle.oracle_scatter_phase (6463 / 20) (8863 / 20) 1"
    by (rule fg_kobalt_50c_scba_oracle.oracle_dyson_and_phase_bridge(3)[OF
          hTL_pos hTL_lt hTR_pos hTR_lt hGam1 hsgn1])
  have hph_hi:
    "fg_kobalt_50c_scba_oracle.oracle_scatter_phase (6463 / 20) (8863 / 20) 1 < pi / 2"
    by (rule fg_kobalt_50c_scba_oracle.oracle_dyson_and_phase_bridge(4)[OF
          hTL_pos hTL_lt hTR_pos hTR_lt hGam1 hsgn1])
  show "- (pi / 2) < out_phase_fwd OUTPUT_CERT \<and> out_phase_fwd OUTPUT_CERT < pi / 2"
    unfolding sel_ph_fwd by (rule conjI[OF hph_lo hph_hi])

  have hph_kms_imp:
    "(6463 / 20 :: real) = 6463 / 20
     \<longrightarrow> fg_kobalt_50c_scba_oracle.oracle_scatter_phase (6463 / 20) (6463 / 20) 1 = 0"
    by (rule fg_kobalt_50c_scba_oracle.oracle_dyson_and_phase_bridge(5)[OF
          hTL_pos hTL_lt hTL_pos hTL_lt hGam1 hsgn1])
  show "out_phase_kms OUTPUT_CERT = 0"
    unfolding sel_ph_kms by (rule mp[OF hph_kms_imp hTL_eq])

  show "0 < out_diode_eta OUTPUT_CERT"
    unfolding sel_eta
    by (rule fg_kobalt_50c_scba_oracle.oracle_port_rim_and_diode_well_posed(6)[OF
          hTL_pos hgrad hTR_lt hdT_pos hTlo_pos hThi_lt
          hA hsc hc0 hc1 hts htl hxs hdm hb1 hb2])

  show "\<And>e_ch hbar A_chan I_V.
          \<lbrakk>0 < e_ch; 0 < hbar; 0 < A_chan\<rbrakk> \<Longrightarrow>
          port_j_spin_rate e_ch hbar A_chan I_V = port_j_spin_py e_ch hbar A_chan I_V
          \<and> port_j_spin_py e_ch hbar A_chan I_V = port_j_spin_landauer e_ch hbar A_chan I_V"
  proof -
    fix e_ch hbar A_chan I_V :: real
    assume he: "0 < e_ch" and hhb: "0 < hbar" and hAc: "0 < A_chan"
    have p12: "port_j_spin_rate e_ch hbar A_chan I_V = port_j_spin_py e_ch hbar A_chan I_V"
      by (rule landauer_three_path_port_equivalence(1)[OF he hhb hAc])
    have p23: "port_j_spin_py e_ch hbar A_chan I_V = port_j_spin_landauer e_ch hbar A_chan I_V"
      by (rule landauer_three_path_port_equivalence(2)[OF he hhb hAc])
    show "port_j_spin_rate e_ch hbar A_chan I_V = port_j_spin_py e_ch hbar A_chan I_V
          \<and> port_j_spin_py e_ch hbar A_chan I_V = port_j_spin_landauer e_ch hbar A_chan I_V"
      by (rule conjI[OF p12 p23])
  qed

  show "\<And>k (w :: real) f g.
          (\<Sum>i < 201. f i * (grid_shift_minus 201 k g i * w))
          = (\<Sum>j < 201. (grid_shift_plus 201 k f j * w) * g j)"
    by (rule fg_scba_201pt_shift_adjoint(1))
qed

end
