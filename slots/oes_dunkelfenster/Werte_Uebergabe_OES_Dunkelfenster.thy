theory Werte_Uebergabe_OES_Dunkelfenster
  imports Chiral_Magneto_Suite.Spintronic_Sammeltheorie
begin

(* =========================================================================
   SCHICHT 2 (SUBSLOT OES_DUNKELFENSTER): BEIDSEITIGE DRIFT- & KMS-BRUECKE
   Betriebspunkt: Stromloses Dunkelfenster (E0 = 0, I1_clean = I2_clean = 0)
   Beweist:
   1. Beidseitige L_inf-Schranken auf allen 8 Dunkelfenster-Stuetzstellen
   2. Exakte 4-Punkt-Farkas-Optimalitaet fuer eps_oes_dunkelfenster = 1579/12800
   3. Isotherme Kapitza-Ruhelage (q_f = 0 => T_front = T_back = T_R = T_amb)
   4. Exaktes KMS-Nullstrom-Gesetz (J_s = 0, J_ph = 0, E_cpass = 0, U_cpass = 0)
   ========================================================================= *)

definition c0_oes_dunkelfenster :: real where "c0_oes_dunkelfenster = 153387 / 12800"
definition c1_oes_dunkelfenster :: real where "c1_oes_dunkelfenster = 16497 / 20000"
definition c2_oes_dunkelfenster :: real where "c2_oes_dunkelfenster = - (1671 / 40000)"
definition eps_oes_dunkelfenster :: real where "eps_oes_dunkelfenster = 1579 / 12800"

definition T_amb_dunkelfenster :: real where "T_amb_dunkelfenster = 6463 / 20"
definition I1_clean_dunkelfenster :: real where "I1_clean_dunkelfenster = 0"
definition I2_clean_dunkelfenster :: real where "I2_clean_dunkelfenster = 0"

definition reg_oes_dunkelfenster :: lp_kalib_register where
  "reg_oes_dunkelfenster = \<lparr>
     reg_c0  = c0_oes_dunkelfenster,
     reg_c1  = c1_oes_dunkelfenster,
     reg_c2  = c2_oes_dunkelfenster,
     reg_eps = eps_oes_dunkelfenster \<rparr>"

(* 1. Beidseitige L_inf-Einschlussgarantie auf allen 8 Dunkelfenster-Punkten *)
lemma oes_dunkelfenster_8pt_two_sided_bounds:
  shows "(593 / 50) - drift_poly c0_oes_dunkelfenster c1_oes_dunkelfenster c2_oes_dunkelfenster 0 \<le> eps_oes_dunkelfenster"
    and "- eps_oes_dunkelfenster \<le> (593 / 50) - drift_poly c0_oes_dunkelfenster c1_oes_dunkelfenster c2_oes_dunkelfenster 0"
    and "(1233 / 100) - drift_poly c0_oes_dunkelfenster c1_oes_dunkelfenster c2_oes_dunkelfenster (1 / 2) \<le> eps_oes_dunkelfenster"
    and "- eps_oes_dunkelfenster \<le> (1233 / 100) - drift_poly c0_oes_dunkelfenster c1_oes_dunkelfenster c2_oes_dunkelfenster (1 / 2)"
    and "(321 / 25) - drift_poly c0_oes_dunkelfenster c1_oes_dunkelfenster c2_oes_dunkelfenster 1 \<le> eps_oes_dunkelfenster"
    and "- eps_oes_dunkelfenster \<le> (321 / 25) - drift_poly c0_oes_dunkelfenster c1_oes_dunkelfenster c2_oes_dunkelfenster 1"
    and "(53 / 4) - drift_poly c0_oes_dunkelfenster c1_oes_dunkelfenster c2_oes_dunkelfenster (3 / 2) \<le> eps_oes_dunkelfenster"
    and "- eps_oes_dunkelfenster \<le> (53 / 4) - drift_poly c0_oes_dunkelfenster c1_oes_dunkelfenster c2_oes_dunkelfenster (3 / 2)"
    and "(1589 / 100) - drift_poly c0_oes_dunkelfenster c1_oes_dunkelfenster c2_oes_dunkelfenster (25 / 2) \<le> eps_oes_dunkelfenster"
    and "- eps_oes_dunkelfenster \<le> (1589 / 100) - drift_poly c0_oes_dunkelfenster c1_oes_dunkelfenster c2_oes_dunkelfenster (25 / 2)"
    and "(1571 / 100) - drift_poly c0_oes_dunkelfenster c1_oes_dunkelfenster c2_oes_dunkelfenster 13 \<le> eps_oes_dunkelfenster"
    and "- eps_oes_dunkelfenster \<le> (1571 / 100) - drift_poly c0_oes_dunkelfenster c1_oes_dunkelfenster c2_oes_dunkelfenster 13"
    and "(773 / 50) - drift_poly c0_oes_dunkelfenster c1_oes_dunkelfenster c2_oes_dunkelfenster (27 / 2) \<le> eps_oes_dunkelfenster"
    and "- eps_oes_dunkelfenster \<le> (773 / 50) - drift_poly c0_oes_dunkelfenster c1_oes_dunkelfenster c2_oes_dunkelfenster (27 / 2)"
    and "(761 / 50) - drift_poly c0_oes_dunkelfenster c1_oes_dunkelfenster c2_oes_dunkelfenster 14 \<le> eps_oes_dunkelfenster"
    and "- eps_oes_dunkelfenster \<le> (761 / 50) - drift_poly c0_oes_dunkelfenster c1_oes_dunkelfenster c2_oes_dunkelfenster 14"
  unfolding drift_poly_def c0_oes_dunkelfenster_def c1_oes_dunkelfenster_def
            c2_oes_dunkelfenster_def eps_oes_dunkelfenster_def
  by (simp_all add: power2_eq_square)

(* 2. Exakte 4-Punkt-Farkas-Optimalitaet fuer eps_oes_dunkelfenster *)
lemma oes_dunkelfenster_farkas_minimax_optimal:
  fixes c0 c1 c2 eps :: real
  assumes hf0: "0 \<le> lp_row_slack (- 1) 0 0 (- (593 / 50)) c0 c1 c2 eps"
    and hf1: "0 \<le> lp_row_slack 1 (3 / 2) (9 / 4) (53 / 4) c0 c1 c2 eps"
    and hf2: "0 \<le> lp_row_slack (- 1) (- 2) (- 4) (- (66713 / 5000)) c0 c1 c2 eps"
    and hf3: "0 \<le> lp_row_slack 1 (25 / 2) (625 / 4) (1589 / 100) c0 c1 c2 eps"
  shows "eps_oes_dunkelfenster \<le> eps"
proof -
  have h_dual:
    "(7 / 64) * (- (593 / 50))
     + (175 / 352) * (53 / 4)
     + (25 / 64) * (- (66713 / 5000))
     + (1 / 352) * (1589 / 100) \<le> eps"
    by (rule farkas_4pt_weak_duality[
          of "7 / 64" "175 / 352" "25 / 64" "1 / 352",
          OF _ _ _ _ _ _ _ _ hf0 hf1 hf2 hf3],
        simp_all)
  have h_eq:
    "(7 / 64) * (- (593 / 50))
     + (175 / 352) * (53 / 4)
     + (25 / 64) * (- (66713 / 5000))
     + (1 / 352) * (1589 / 100) = eps_oes_dunkelfenster"
    unfolding eps_oes_dunkelfenster_def by simp
  show ?thesis
    using h_dual unfolding h_eq .
qed

(* 3. Isotherme Ruhelage ohne Plasmaheizung (q_f = 0 => T_front = T_back = T_R = T0) *)
lemma oes_dunkelfenster_isotherm_kapitza_equilibrium:
  fixes T0 h_sheath k_eV_K d1 k_solid diff_fac ell_k0 lambda_sd Z_ir Z_sub cov dT_limit :: real
  assumes hk: "k_eV_K \<noteq> 0"
  shows "sheath_heat_flux h_sheath k_eV_K (T0 / k_eV_K) T0 = 0"
    and "axial_T_front T0 0 d1 k_solid = T0"
    and "axial_T_back T0 T0 0 d1 k_solid diff_fac = T0"
    and "kapitza_T_R T0 T0 d1 ell_k0 lambda_sd Z_ir Z_sub cov dT_limit = T0"
proof -
  show "sheath_heat_flux h_sheath k_eV_K (T0 / k_eV_K) T0 = 0"
    unfolding sheath_heat_flux_def using hk by (simp add: field_simps)
  show "axial_T_front T0 0 d1 k_solid = T0"
    unfolding axial_T_front_def by simp
  show "axial_T_back T0 T0 0 d1 k_solid diff_fac = T0"
    unfolding axial_T_back_def by (simp add: max_def)
  show "kapitza_T_R T0 T0 d1 ell_k0 lambda_sd Z_ir Z_sub cov dT_limit = T0"
    unfolding kapitza_T_R_def tanh_def sinh_def by simp
qed

(* 4. Exakter KMS-Nullstrom auf Elektron-, Phonon- und ISHE-Randspannungsport *)
lemma oes_dunkelfenster_kms_nullstrom_bridge:
  fixes abs_G_sq Gamma_L W re_part re_lt re_gt kB T0 omega E mu :: real
    and A_chan hbar_e_scale cov th_sub th_ir sig_qp x_sd psi_sq diam beta_phi :: real
  assumes hkB: "0 < kB"
    and hT0: "0 < T0"
    and hw: "0 < omega"
  shows "cpass_born_J_s abs_G_sq Gamma_L W re_lt re_gt kB T0 T0 omega E mu = 0"
    and "cpass_born_J_ph abs_G_sq Gamma_L W re_part re_lt re_gt kB T0 T0 omega E mu = 0"
    and "cpass_port_E_field 0 A_chan hbar_e_scale cov th_sub th_ir sig_qp x_sd psi_sq = 0"
    and "cpass_port_U_rim 0 diam beta_phi = 0"
proof -
  have hkT: "0 < kB * T0"
    by (rule mult_pos_pos[OF hkB hT0])
  have h_kms:
    "cpass_collision_kernel
       (fermi_dirac E mu (kB * T0))
       (fermi_dirac (E - omega) mu (kB * T0))
       (bose_einstein omega (kB * T0)) = 0"
    by (rule cpass_detailed_balance_equilibrium[OF hw hkT])

  show hJs0: "cpass_born_J_s abs_G_sq Gamma_L W re_lt re_gt kB T0 T0 omega E mu = 0"
    unfolding cpass_born_J_s_def kb_J_s_spec_def kb_J_eff_from_born_mode h_kms
    by simp

  have h_eq_ph:
    "cpass_born_J_ph abs_G_sq Gamma_L W re_part re_lt re_gt kB T0 T0 omega E mu
     = cpass_born_J_s abs_G_sq Gamma_L W re_lt re_gt kB T0 T0 omega E mu"
    unfolding cpass_born_J_ph_def cpass_born_J_s_def Let_def kadanoff_baym_spin_phonon_conservation ..

  show "cpass_born_J_ph abs_G_sq Gamma_L W re_part re_lt re_gt kB T0 T0 omega E mu = 0"
    unfolding h_eq_ph by (rule hJs0)

  show "cpass_port_E_field 0 A_chan hbar_e_scale cov th_sub th_ir sig_qp x_sd psi_sq = 0"
    unfolding cpass_port_E_field_def Let_def by simp

  show "cpass_port_U_rim 0 diam beta_phi = 0"
    unfolding cpass_port_U_rim_def by simp
qed

end