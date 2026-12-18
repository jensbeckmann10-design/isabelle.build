theory Werte_Uebergabe_Grasp_Dualpol
  imports Chiral_Magneto_Suite.Heydemann_Inversion_Bridge
begin

(* =========================================================================
   SCHICHT 2 (SUBSLOT GRASP_DUALPOL): DUALPOL-ANTISYMMETRIE, POINCARE-STOKES,
   BETH-SPIN-ORBIT-ALGEBRA (OAM + SAM) & HEYDEMANN-/5E/5F/5G-KANALTRENNUNG
   Reines 7-Bit-ASCII fuer Session Toolbar_Tests (ohne Eingriff in Session 1).
   ========================================================================= *)

(* --- 1. Vorzeichen-Operator & Poincare-Stokes-Zwangsbedingung --- *)

definition real_sgn :: "real \<Rightarrow> real" where
  "real_sgn x = (if 0 < x then 1 else if x < 0 then - 1 else 0)"

lemma real_sgn_props:
  fixes x :: real
  shows "real_sgn (- x) = - real_sgn x"
    and "abs (real_sgn x) \<le> 1"
    and "x = 0 \<Longrightarrow> real_sgn x = 0"
    and "0 < x \<Longrightarrow> real_sgn x = 1"
    and "x < 0 \<Longrightarrow> real_sgn x = - 1"
proof -
  show "real_sgn (- x) = - real_sgn x"
    by (cases "0 < x"; cases "x < 0") (simp_all add: real_sgn_def, (linarith+)?)
  show "abs (real_sgn x) \<le> 1"
    by (cases "0 < x"; cases "x < 0") (simp_all add: real_sgn_def)
  show "x = 0 \<Longrightarrow> real_sgn x = 0"
    by (simp add: real_sgn_def)
  show "0 < x \<Longrightarrow> real_sgn x = 1"
    by (simp add: real_sgn_def)
  show "x < 0 \<Longrightarrow> real_sgn x = - 1"
    by (simp add: real_sgn_def)
qed

(* Auf der Poincare-Kugel s1^2 + s2^2 + s3^2 <= 1 erzwingt reine lineare
   Diagonalpolarisation (s2^2 = 1 bei 45 / 135 Grad) zwingend sam_sigma = s3 = 0 *)
lemma poincare_linear_diag_implies_zero_sam:
  fixes s1 s2 s3 :: real
  assumes h_sphere: "s1 ^ 2 + s2 ^ 2 + s3 ^ 2 \<le> 1"
    and h_diag: "s2 ^ 2 = 1"
  shows "s1 = 0"
    and "s3 = 0"
proof -
  have hs1_nn: "0 \<le> s1 ^ 2" by simp
  have hs3_nn: "0 \<le> s3 ^ 2" by simp
  have hs1_z: "s1 ^ 2 = 0"
    using h_sphere h_diag hs1_nn hs3_nn by linarith
  have hs3_z: "s3 ^ 2 = 0"
    using h_sphere h_diag hs1_nn hs3_nn by linarith
  show "s1 = 0" using hs1_z by simp
  show "s3 = 0" using hs3_z by simp
qed

(* Auf der Poincare-Kugel s1^2 + s2^2 + s3^2 <= 1 erzwingt reine Zirkularpolarisation
   an Nord- und Suedpol (s3^2 = 1, sam_sigma = +-1) verschwindende Linearanteile s1 = s2 = 0 *)
lemma poincare_circular_pole_implies_zero_linear:
  fixes s1 s2 s3 :: real
  assumes h_sphere: "s1 ^ 2 + s2 ^ 2 + s3 ^ 2 \<le> 1"
    and h_pole: "s3 ^ 2 = 1"
  shows "s1 = 0"
    and "s2 = 0"
proof -
  have hs1_nn: "0 \<le> s1 ^ 2" by simp
  have hs2_nn: "0 \<le> s2 ^ 2" by simp
  have hs1_z: "s1 ^ 2 = 0"
    using h_sphere h_pole hs1_nn hs2_nn by linarith
  have hs2_z: "s2 ^ 2 = 0"
    using h_sphere h_pole hs1_nn hs2_nn by linarith
  show "s1 = 0" using hs1_z by simp
  show "s2 = 0" using hs2_z by simp
qed

(* --- 2. Dualpol-Chiralitaet & Beth-Spin-Orbit-Drehimpuls (ell + sam) --- *)

definition beth_jz_hbar :: "real \<Rightarrow> real \<Rightarrow> real" where
  "beth_jz_hbar ell sigma_sam = ell + sigma_sam"

definition helicity_sgn :: "real \<Rightarrow> real \<Rightarrow> real" where
  "helicity_sgn ell sigma_sam = real_sgn (beth_jz_hbar ell sigma_sam)"

definition dualpol_chiral_sgn :: "real \<Rightarrow> real" where
  "dualpol_chiral_sgn theta_pol = real_sgn (sin (2 * theta_pol))"

definition grasp_total_sgn :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "grasp_total_sgn theta_pol ell sigma_sam =
     dualpol_chiral_sgn theta_pol * helicity_sgn ell sigma_sam"

lemma dualpol_angle_evaluations:
  fixes theta :: real
  shows "dualpol_chiral_sgn (pi / 4) = 1"
    and "dualpol_chiral_sgn ((3 * pi) / 4) = - 1"
    and "dualpol_chiral_sgn 0 = 0"
    and "dualpol_chiral_sgn (pi / 2) = 0"
    and "dualpol_chiral_sgn (theta + pi / 2) = - dualpol_chiral_sgn theta"
proof -
  have h_45: "2 * (pi / 4 :: real) = pi / 2"
    by (simp add: field_simps)
  show "dualpol_chiral_sgn (pi / 4) = 1"
    unfolding dualpol_chiral_sgn_def h_45 real_sgn_def by simp

  have h_135: "2 * ((3 * pi) / 4 :: real) = pi + pi / 2"
    by (simp add: field_simps)
  have h_sin_135: "sin (2 * ((3 * pi) / 4 :: real)) = - 1"
    unfolding h_135 sin_add by simp
  show "dualpol_chiral_sgn ((3 * pi) / 4) = - 1"
    unfolding dualpol_chiral_sgn_def h_sin_135 real_sgn_def by simp

  show "dualpol_chiral_sgn 0 = 0"
    unfolding dualpol_chiral_sgn_def real_sgn_def by simp

  have h_90: "2 * (pi / 2 :: real) = pi"
    by (simp add: field_simps)
  show "dualpol_chiral_sgn (pi / 2) = 0"
    unfolding dualpol_chiral_sgn_def h_90 real_sgn_def by simp

  have h_rot: "2 * (theta + pi / 2) = 2 * theta + pi"
    by (simp add: algebra_simps)
  have h_sin_rot: "sin (2 * (theta + pi / 2)) = - sin (2 * theta)"
    unfolding h_rot sin_add by simp
  show "dualpol_chiral_sgn (theta + pi / 2) = - dualpol_chiral_sgn theta"
    unfolding dualpol_chiral_sgn_def h_sin_rot
    by (rule real_sgn_props(1))
qed

(* Alle 4 Spin-Orbit-Regime: Gesamt-Helizitaet, reines OAM (sigma=0),
   reines SAM (ell=0) und antiparallele Beth-Ausloeschung (ell + (-ell) = 0) *)
lemma beth_spin_orbit_four_regimes:
  fixes theta_pol ell sigma_sam :: real
  shows "beth_jz_hbar (- ell) (- sigma_sam) = - beth_jz_hbar ell sigma_sam"
    and "helicity_sgn (- ell) (- sigma_sam) = - helicity_sgn ell sigma_sam"
    and "grasp_total_sgn theta_pol (- ell) (- sigma_sam)
         = - grasp_total_sgn theta_pol ell sigma_sam"
    and "grasp_total_sgn (theta_pol + pi / 2) ell sigma_sam
         = - grasp_total_sgn theta_pol ell sigma_sam"
    and "grasp_total_sgn (theta_pol + pi / 2) (- ell) (- sigma_sam)
         = grasp_total_sgn theta_pol ell sigma_sam"
    and "0 < ell \<Longrightarrow> helicity_sgn ell 0 = 1 \<and> helicity_sgn (- ell) 0 = - 1"
    and "0 < sigma_sam \<Longrightarrow> helicity_sgn 0 sigma_sam = 1 \<and> helicity_sgn 0 (- sigma_sam) = - 1"
    and "beth_jz_hbar ell (- ell) = 0"
    and "helicity_sgn ell (- ell) = 0"
    and "grasp_total_sgn theta_pol ell (- ell) = 0"
proof -
  show h_jz_neg: "beth_jz_hbar (- ell) (- sigma_sam) = - beth_jz_hbar ell sigma_sam"
    unfolding beth_jz_hbar_def by linarith
  show h_hel_neg: "helicity_sgn (- ell) (- sigma_sam) = - helicity_sgn ell sigma_sam"
    unfolding helicity_sgn_def h_jz_neg by (rule real_sgn_props(1))
  show "grasp_total_sgn theta_pol (- ell) (- sigma_sam)
        = - grasp_total_sgn theta_pol ell sigma_sam"
    unfolding grasp_total_sgn_def h_hel_neg by simp
  show "grasp_total_sgn (theta_pol + pi / 2) ell sigma_sam
        = - grasp_total_sgn theta_pol ell sigma_sam"
    unfolding grasp_total_sgn_def dualpol_angle_evaluations(5) by simp
  show "grasp_total_sgn (theta_pol + pi / 2) (- ell) (- sigma_sam)
        = grasp_total_sgn theta_pol ell sigma_sam"
    unfolding grasp_total_sgn_def dualpol_angle_evaluations(5) h_hel_neg by simp
  show "0 < ell \<Longrightarrow> helicity_sgn ell 0 = 1 \<and> helicity_sgn (- ell) 0 = - 1"
  proof -
    assume hell: "0 < ell"
    have h1: "helicity_sgn ell 0 = 1"
      unfolding helicity_sgn_def beth_jz_hbar_def using hell by (simp add: real_sgn_def)
    have h2: "helicity_sgn (- ell) 0 = - 1"
      unfolding helicity_sgn_def beth_jz_hbar_def using hell by (simp add: real_sgn_def)
    show "helicity_sgn ell 0 = 1 \<and> helicity_sgn (- ell) 0 = - 1"
      by (rule conjI[OF h1 h2])
  qed
  show "0 < sigma_sam \<Longrightarrow> helicity_sgn 0 sigma_sam = 1 \<and> helicity_sgn 0 (- sigma_sam) = - 1"
  proof -
    assume hsig: "0 < sigma_sam"
    have h1: "helicity_sgn 0 sigma_sam = 1"
      unfolding helicity_sgn_def beth_jz_hbar_def using hsig by (simp add: real_sgn_def)
    have h2: "helicity_sgn 0 (- sigma_sam) = - 1"
      unfolding helicity_sgn_def beth_jz_hbar_def using hsig by (simp add: real_sgn_def)
    show "helicity_sgn 0 sigma_sam = 1 \<and> helicity_sgn 0 (- sigma_sam) = - 1"
      by (rule conjI[OF h1 h2])
  qed
  show h_cancel: "beth_jz_hbar ell (- ell) = 0"
    unfolding beth_jz_hbar_def by simp
  show h_hel_z: "helicity_sgn ell (- ell) = 0"
    unfolding helicity_sgn_def h_cancel real_sgn_def by simp
  show "grasp_total_sgn theta_pol ell (- ell) = 0"
    unfolding grasp_total_sgn_def h_hel_z by simp
qed

(* --- 3. Bruecke zu 5E (Streuphasenkegel), 5F (WKB-Isolation) & 5G (Port) --- *)

definition grasp_signed_port :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "grasp_signed_port E_base zeta_sml eta_wkb chi_tot =
     (E_base * zeta_sml * eta_wkb) * chi_tot"

definition grasp_signed_phase :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "grasp_signed_phase ph_raw xi_w chi_tot = ph_raw * xi_w * chi_tot"

lemma grasp_port_and_phase_channel_separation:
  fixes E_base zeta_sml kappa d_ci ph_raw xi_w theta_pol ell sigma_sam :: real
  assumes hE: "0 < E_base"
    and hzeta: "0 < zeta_sml"
    and hkap: "0 < kappa"
    and hdci: "0 < d_ci"
    and hraw: "abs ph_raw \<le> pi / 2"
    and hxi0: "0 \<le> xi_w"
    and hxi1: "xi_w < 1"
  defines "eta_wkb \<equiv> wkb_bilayer_isolation kappa d_ci"
    and "chi_p \<equiv> grasp_total_sgn theta_pol ell sigma_sam"
    and "chi_pol_inv \<equiv> grasp_total_sgn (theta_pol + pi / 2) ell sigma_sam"
    and "chi_hel_inv \<equiv> grasp_total_sgn theta_pol (- ell) (- sigma_sam)"
    and "chi_cancel \<equiv> grasp_total_sgn theta_pol ell (- ell)"
  shows "0 < eta_wkb \<and> eta_wkb < 1"
    and "grasp_signed_port E_base zeta_sml eta_wkb chi_p
         + grasp_signed_port E_base zeta_sml eta_wkb chi_pol_inv = 0"
    and "grasp_signed_port E_base zeta_sml eta_wkb chi_p
         + grasp_signed_port E_base zeta_sml eta_wkb chi_hel_inv = 0"
    and "grasp_signed_port E_base zeta_sml eta_wkb chi_cancel = 0"
    and "grasp_signed_phase ph_raw xi_w chi_p
         + grasp_signed_phase ph_raw xi_w chi_pol_inv = 0"
    and "grasp_signed_phase ph_raw xi_w chi_p
         + grasp_signed_phase ph_raw xi_w chi_hel_inv = 0"
    and "grasp_signed_phase ph_raw xi_w chi_cancel = 0"
    and "- (pi / 2) < grasp_signed_phase ph_raw xi_w chi_p"
    and "grasp_signed_phase ph_raw xi_w chi_p < pi / 2"
proof -
  have h2_pos: "(0 :: real) < 2" by simp
  have h2k_pos: "0 < 2 * kappa" by (rule mult_pos_pos[OF h2_pos hkap])
  have harg_pos: "0 < (2 * kappa) * d_ci" by (rule mult_pos_pos[OF h2k_pos hdci])
  have harg_lt: "(2 * kappa) * d_ci < (2 * kappa) * d_ci + 1" by linarith
  have hexp_pos: "0 < exp (- ((2 * kappa) * d_ci))" by simp
  have hexp_lt1: "exp (- ((2 * kappa) * d_ci)) < 1"
    by (rule exp_neg_strict_antimono_and_bounds(3)[OF harg_pos harg_lt])
  show "0 < eta_wkb \<and> eta_wkb < 1"
    unfolding eta_wkb_def wkb_bilayer_isolation_def wkb_tunnel_prob_def
    using hexp_pos hexp_lt1 by linarith

  have h_pol_neg: "chi_pol_inv = - chi_p"
    unfolding chi_pol_inv_def chi_p_def
    by (rule beth_spin_orbit_four_regimes(4))
  have h_hel_neg: "chi_hel_inv = - chi_p"
    unfolding chi_hel_inv_def chi_p_def
    by (rule beth_spin_orbit_four_regimes(3))
  have h_can_z: "chi_cancel = 0"
    unfolding chi_cancel_def
    by (rule beth_spin_orbit_four_regimes(10))

  show "grasp_signed_port E_base zeta_sml eta_wkb chi_p
        + grasp_signed_port E_base zeta_sml eta_wkb chi_pol_inv = 0"
    unfolding grasp_signed_port_def h_pol_neg by (simp add: algebra_simps)
  show "grasp_signed_port E_base zeta_sml eta_wkb chi_p
        + grasp_signed_port E_base zeta_sml eta_wkb chi_hel_inv = 0"
    unfolding grasp_signed_port_def h_hel_neg by (simp add: algebra_simps)
  show "grasp_signed_port E_base zeta_sml eta_wkb chi_cancel = 0"
    unfolding grasp_signed_port_def h_can_z by simp

  show "grasp_signed_phase ph_raw xi_w chi_p
        + grasp_signed_phase ph_raw xi_w chi_pol_inv = 0"
    unfolding grasp_signed_phase_def h_pol_neg by (simp add: algebra_simps)
  show "grasp_signed_phase ph_raw xi_w chi_p
        + grasp_signed_phase ph_raw xi_w chi_hel_inv = 0"
    unfolding grasp_signed_phase_def h_hel_neg by (simp add: algebra_simps)
  show "grasp_signed_phase ph_raw xi_w chi_cancel = 0"
    unfolding grasp_signed_phase_def h_can_z by simp

  have habs_d: "abs (dualpol_chiral_sgn theta_pol) \<le> 1"
    unfolding dualpol_chiral_sgn_def by (rule real_sgn_props(2))
  have habs_h: "abs (helicity_sgn ell sigma_sam) \<le> 1"
    unfolding helicity_sgn_def by (rule real_sgn_props(2))
  have habs_dh_nn: "0 \<le> abs (helicity_sgn ell sigma_sam)" by simp
  have habs_1_nn: "(0 :: real) \<le> 1" by simp
  have h_mul_le:
    "abs (dualpol_chiral_sgn theta_pol) * abs (helicity_sgn ell sigma_sam) \<le> 1 * 1"
    by (rule mult_mono[OF habs_d habs_h habs_1_nn habs_dh_nn])
  have hchi_le1: "abs chi_p \<le> 1"
    unfolding chi_p_def grasp_total_sgn_def abs_mult
    using h_mul_le by simp

  show "- (pi / 2) < grasp_signed_phase ph_raw xi_w chi_p"
    unfolding grasp_signed_phase_def
    by (rule cpass_spin_phase_kausalkegel(1)[OF hraw hxi0 hxi1 hchi_le1])
  show "grasp_signed_phase ph_raw xi_w chi_p < pi / 2"
    unfolding grasp_signed_phase_def
    by (rule cpass_spin_phase_kausalkegel(2)[OF hraw hxi0 hxi1 hchi_le1])
qed

(* --- 4. Heydemann-Inversionsbruecke unter Field-like-Phasenumkehr --- *)

definition heyd_dualpol_mirror_reg :: "enc_kalib_register \<Rightarrow> enc_kalib_register" where
  "heyd_dualpol_mirror_reg reg = \<lparr>
     reg_enc_c0  = reg_enc_c0 reg,
     reg_enc_c1  = reg_enc_c1 reg,
     reg_enc_c2  = - (reg_enc_c2 reg),
     reg_enc_c3  = reg_enc_c3 reg,
     reg_enc_c4  = - (reg_enc_c4 reg),
     reg_enc_eps = reg_enc_eps reg \<rparr>"

lemma heyd_dualpol_mirror_invariance:
  fixes reg :: enc_kalib_register
  defines "mreg \<equiv> heyd_dualpol_mirror_reg reg"
  shows "heyd_disc mreg = heyd_disc reg"
    and "heyd_axis_ratio_sq mreg = heyd_axis_ratio_sq reg"
    and "heyd_sin_sq_delta mreg = heyd_sin_sq_delta reg"
    and "heyd_cos_sq_delta mreg = heyd_cos_sq_delta reg"
    and "heyd_u0 mreg = heyd_u0 reg"
    and "heyd_v0 mreg = - (heyd_v0 reg)"
    and "heyd_r_eff_sq mreg = heyd_r_eff_sq reg"
    and "heyd_b_semi_sq mreg = heyd_b_semi_sq reg"
    and "reg_enc_c2 reg + reg_enc_c2 mreg = 0"
proof -
  have sel_m_c0: "reg_enc_c0 mreg = reg_enc_c0 reg"
    unfolding mreg_def heyd_dualpol_mirror_reg_def by simp
  have sel_m_c1: "reg_enc_c1 mreg = reg_enc_c1 reg"
    unfolding mreg_def heyd_dualpol_mirror_reg_def by simp
  have sel_m_c2: "reg_enc_c2 mreg = - (reg_enc_c2 reg)"
    unfolding mreg_def heyd_dualpol_mirror_reg_def by simp
  have sel_m_c3: "reg_enc_c3 mreg = reg_enc_c3 reg"
    unfolding mreg_def heyd_dualpol_mirror_reg_def by simp
  have sel_m_c4: "reg_enc_c4 mreg = - (reg_enc_c4 reg)"
    unfolding mreg_def heyd_dualpol_mirror_reg_def by simp

  show eq_d: "heyd_disc mreg = heyd_disc reg"
    unfolding heyd_disc_def sel_m_c1 sel_m_c2 by simp
  show eq_ar: "heyd_axis_ratio_sq mreg = heyd_axis_ratio_sq reg"
    unfolding heyd_axis_ratio_sq_def sel_m_c1 ..
  show eq_sin: "heyd_sin_sq_delta mreg = heyd_sin_sq_delta reg"
    unfolding heyd_sin_sq_delta_def sel_m_c1 sel_m_c2 by simp
  show eq_cos: "heyd_cos_sq_delta mreg = heyd_cos_sq_delta reg"
    unfolding heyd_cos_sq_delta_def eq_d eq_ar eq_sin sel_m_c1 by simp
  show eq_u0: "heyd_u0 mreg = heyd_u0 reg"
    unfolding heyd_u0_def eq_d sel_m_c1 sel_m_c2 sel_m_c3 sel_m_c4 by simp

  show eq_v0: "heyd_v0 mreg = - (heyd_v0 reg)"
  proof -
    have h_sum: "heyd_v0 mreg + heyd_v0 reg = 0"
      unfolding heyd_v0_def
      unfolding eq_d sel_m_c2 sel_m_c3 sel_m_c4
      unfolding add_divide_distrib[symmetric]
      by (simp add: algebra_simps)
    show ?thesis
      using h_sum by linarith
  qed

  show eq_a2: "heyd_r_eff_sq mreg = heyd_r_eff_sq reg"
    unfolding heyd_r_eff_sq_def
    unfolding eq_d eq_ar eq_sin eq_cos eq_u0 eq_v0
    unfolding sel_m_c0 sel_m_c1 sel_m_c2 sel_m_c3 sel_m_c4
    by (simp add: algebra_simps)
  show "heyd_b_semi_sq mreg = heyd_b_semi_sq reg"
    unfolding heyd_b_semi_sq_def
    unfolding eq_a2 eq_ar eq_d eq_sin eq_cos
    unfolding sel_m_c0 sel_m_c1 sel_m_c2 sel_m_c3 sel_m_c4
    by (simp add: algebra_simps)
  show "reg_enc_c2 reg + reg_enc_c2 mreg = 0"
    unfolding sel_m_c2 by simp
qed

(* --- 5. Rationales Uebergabe-Register fuer Kobalt-50C Dualpol --- *)

record grasp_dualpol_register =
  gdp_enc_plus   :: enc_kalib_register
  gdp_E_base_uV  :: real
  gdp_zeta_sml   :: real
  gdp_kappa_nm   :: real
  gdp_d_ci_nm    :: real
  gdp_ph_raw_rad :: real
  gdp_xi_weight  :: real

definition reg_grasp_kobalt_50c :: grasp_dualpol_register where
  "reg_grasp_kobalt_50c = \<lparr>
     gdp_enc_plus   = aktives_enc_register,
     gdp_E_base_uV  = 13 / 2,
     gdp_zeta_sml   = 935 / 1000,
     gdp_kappa_nm   = 7 / 2,
     gdp_d_ci_nm    = 500,
     gdp_ph_raw_rad = - (1061 / 25000),
     gdp_xi_weight  = 19 / 20 \<rparr>"

end
