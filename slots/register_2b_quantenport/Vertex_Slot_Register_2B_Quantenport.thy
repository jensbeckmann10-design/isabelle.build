theory Vertex_Slot_Register_2B_Quantenport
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
