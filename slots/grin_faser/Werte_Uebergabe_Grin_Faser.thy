theory Werte_Uebergabe_Grin_Faser
  imports Complex_Main
begin

(* =========================================================================
   SCHICHT 2 (STANDALONE-SUBSLOT GRIN_FASER): SAITO-2023-WELLENLEITER,
   WURZEL-APERTURGESETZ, POINCARE-/BLOCH-INVARIANTEN & GRADIENTEN-SOI
   Automatisch synchronisiert durch Grin_Faser_Slot_Gate.py (--write-thy).
   Reines 7-Bit-ASCII auf Complex_Main ohne Iridium- oder CPASS-Imports.
   ========================================================================= *)

record grin_faser_register =
  gf_lambda_0_m :: real
  gf_n_0        :: real
  gf_w_0_m      :: real
  gf_r_core_m   :: real
  gf_n_photons  :: real

definition reg_grin_silica_1550 :: grin_faser_register where
  "reg_grin_silica_1550 = \<lparr>
     gf_lambda_0_m = 31 / 20000000,
     gf_n_0        = 73 / 50,
     gf_w_0_m      = 11 / 2000000,
     gf_r_core_m   = 7 / 500000,
     gf_n_photons  = 1 \<rparr>"

(* --- 1. Parabolisches GRIN-Profil & Wurzel-Radialgesetz vs. Bessel --- *)

definition grin_eps_profile :: "real \<Rightarrow> real \<Rightarrow> real" where
  "grin_eps_profile g r = 1 - (g * r) ^ 2"

definition grin_lg_peak_r_sq :: "real \<Rightarrow> int \<Rightarrow> real" where
  "grin_lg_peak_r_sq w0 ell = ((w0 ^ 2) / 2) * real_of_int (abs ell)"

definition grin_bessel_matched_r_sq :: "real \<Rightarrow> int \<Rightarrow> real" where
  "grin_bessel_matched_r_sq w0 ell = ((w0 ^ 2) / 2) * ((real_of_int (abs ell)) ^ 2)"

definition grin_caustic_r_sq :: "real \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> real" where
  "grin_caustic_r_sq w0 nr ell =
     (w0 ^ 2) * (2 * real nr + real_of_int (abs ell) + 1)"

lemma grin_lg_sublinear_vs_bessel_sq:
  fixes w0 :: real
    and ell :: int
  assumes hw0: "0 < w0"
  shows "grin_lg_peak_r_sq w0 (- ell) = grin_lg_peak_r_sq w0 ell"
    and "abs ell = 1 \<Longrightarrow> grin_lg_peak_r_sq w0 ell = grin_bessel_matched_r_sq w0 ell"
    and "2 \<le> abs ell \<Longrightarrow> grin_lg_peak_r_sq w0 ell < grin_bessel_matched_r_sq w0 ell"
proof -
  show "grin_lg_peak_r_sq w0 (- ell) = grin_lg_peak_r_sq w0 ell"
    unfolding grin_lg_peak_r_sq_def by simp

  show "abs ell = 1 \<Longrightarrow> grin_lg_peak_r_sq w0 ell = grin_bessel_matched_r_sq w0 ell"
  proof -
    assume h1: "abs ell = 1"
    show "grin_lg_peak_r_sq w0 ell = grin_bessel_matched_r_sq w0 ell"
      unfolding grin_lg_peak_r_sq_def grin_bessel_matched_r_sq_def h1 by simp
  qed

  show "2 \<le> abs ell \<Longrightarrow> grin_lg_peak_r_sq w0 ell < grin_bessel_matched_r_sq w0 ell"
  proof -
    assume hge2: "2 \<le> abs ell"
    have hw0_sq: "0 < w0 ^ 2"
      using hw0 by simp
    have h2_pos: "(0 :: real) < 2"
      by simp
    have hw_sq: "0 < (w0 ^ 2) / 2"
      by (rule divide_pos_pos[OF hw0_sq h2_pos])
    have h_int2: "real_of_int 2 \<le> real_of_int (abs ell)"
      unfolding of_int_le_iff by (rule hge2)
    have hm_real: "(2 :: real) \<le> real_of_int (abs ell)"
      using h_int2 by simp
    have hm_pos: "(0 :: real) < real_of_int (abs ell)"
      using hm_real by linarith
    have hm_gt1: "(1 :: real) < real_of_int (abs ell)"
      using hm_real by linarith
    have h_mul:
      "real_of_int (abs ell) * 1 < real_of_int (abs ell) * real_of_int (abs ell)"
      by (rule mult_strict_left_mono[OF hm_gt1 hm_pos])
    have h_sq_gt: "real_of_int (abs ell) < (real_of_int (abs ell)) ^ 2"
      using h_mul unfolding mult_1_right power2_eq_square[symmetric] .
    show "grin_lg_peak_r_sq w0 ell < grin_bessel_matched_r_sq w0 ell"
      unfolding grin_lg_peak_r_sq_def grin_bessel_matched_r_sq_def
      by (rule mult_strict_left_mono[OF h_sq_gt hw_sq])
  qed
qed

(* --- 2. Vektorielle GRIN-Spin-Bahn-Kopplung & Beth-Drehimpuls (Saito 2023) --- *)

definition grin_vec_dbeta_sq :: "real \<Rightarrow> int \<Rightarrow> real \<Rightarrow> real" where
  "grin_vec_dbeta_sq g ell s3 = - ((g ^ 2) * (1 + s3 * real_of_int ell))"

definition saito_total_jz :: "real \<Rightarrow> int \<Rightarrow> real \<Rightarrow> real" where
  "saito_total_jz n_phot ell s3 = n_phot * (real_of_int ell + s3)"

lemma grin_soi_splitting_and_beth_degeneracy:
  fixes g n_phot :: real
    and ell :: int
    and s3 :: real
  assumes hg: "0 < g"
  shows "grin_vec_dbeta_sq g (- ell) (- s3) = grin_vec_dbeta_sq g ell s3"
    and "grin_vec_dbeta_sq g 1 (- 1) = 0 \<and> grin_vec_dbeta_sq g (- 1) 1 = 0"
    and "saito_total_jz n_phot 1 (- 1) = 0 \<and> saito_total_jz n_phot (- 1) 1 = 0"
    and "0 < ell \<Longrightarrow> grin_vec_dbeta_sq g ell 1 < grin_vec_dbeta_sq g ell (- 1)"
proof -
  show "grin_vec_dbeta_sq g (- ell) (- s3) = grin_vec_dbeta_sq g ell s3"
    unfolding grin_vec_dbeta_sq_def by (simp add: algebra_simps)

  show "grin_vec_dbeta_sq g 1 (- 1) = 0 \<and> grin_vec_dbeta_sq g (- 1) 1 = 0"
    unfolding grin_vec_dbeta_sq_def by simp

  show "saito_total_jz n_phot 1 (- 1) = 0 \<and> saito_total_jz n_phot (- 1) 1 = 0"
    unfolding saito_total_jz_def by simp

  show "0 < ell \<Longrightarrow> grin_vec_dbeta_sq g ell 1 < grin_vec_dbeta_sq g ell (- 1)"
  proof -
    assume hell: "0 < ell"
    have hg2: "0 < g ^ 2"
      using hg by simp
    have h_int_pos: "real_of_int 0 < real_of_int ell"
      unfolding of_int_less_iff by (rule hell)
    have hr_pos: "(0 :: real) < real_of_int ell"
      using h_int_pos by simp
    have h_diff: "(1 - real_of_int ell) < (1 + real_of_int ell)"
      using hr_pos by linarith
    have h_mul: "(g ^ 2) * (1 - real_of_int ell) < (g ^ 2) * (1 + real_of_int ell)"
      by (rule mult_strict_left_mono[OF h_diff hg2])
    have h_neg: "- ((g ^ 2) * (1 + real_of_int ell)) < - ((g ^ 2) * (1 - real_of_int ell))"
      using h_mul by linarith
    have h_lhs: "grin_vec_dbeta_sq g ell 1 = - ((g ^ 2) * (1 + real_of_int ell))"
      unfolding grin_vec_dbeta_sq_def by (simp add: algebra_simps)
    have h_rhs: "grin_vec_dbeta_sq g ell (- 1) = - ((g ^ 2) * (1 - real_of_int ell))"
      unfolding grin_vec_dbeta_sq_def by (simp add: algebra_simps)
    show "grin_vec_dbeta_sq g ell 1 < grin_vec_dbeta_sq g ell (- 1)"
      unfolding h_lhs h_rhs by (rule h_neg)
  qed
qed

(* --- 3. Gefuehrter Kern-Cutoff |ell| <= 5 vs. |ell| >= 6 auf Silica-1550 --- *)

lemma silica_1550_core_aperture_cutoff:
  fixes ell :: int
  defines "w0 \<equiv> gf_w_0_m reg_grin_silica_1550"
    and "rc \<equiv> gf_r_core_m reg_grin_silica_1550"
  shows "abs ell \<le> 5 \<Longrightarrow> grin_caustic_r_sq w0 0 ell < rc ^ 2"
    and "6 \<le> abs ell \<Longrightarrow> rc ^ 2 < grin_caustic_r_sq w0 0 ell"
proof -
  have hw0_sq_nn: "(0 :: real) \<le> w0 ^ 2"
    by simp

  show "abs ell \<le> 5 \<Longrightarrow> grin_caustic_r_sq w0 0 ell < rc ^ 2"
  proof -
    assume h5: "abs ell \<le> 5"
    have h_int5: "real_of_int (abs ell) \<le> real_of_int 5"
      unfolding of_int_le_iff by (rule h5)
    have hr5: "real_of_int (abs ell) \<le> 5"
      using h_int5 by simp
    have h_arg_le6: "2 * real (0 :: nat) + real_of_int (abs ell) + 1 \<le> 6"
      using hr5 by linarith
    have h_mul_le:
      "(w0 ^ 2) * (2 * real (0 :: nat) + real_of_int (abs ell) + 1) \<le> (w0 ^ 2) * 6"
      by (rule mult_left_mono[OF h_arg_le6 hw0_sq_nn])
    have h_6_lt_rc: "(w0 ^ 2) * 6 < rc ^ 2"
      unfolding w0_def rc_def reg_grin_silica_1550_def
      by (simp add: power2_eq_square)
    show "grin_caustic_r_sq w0 0 ell < rc ^ 2"
      unfolding grin_caustic_r_sq_def
      by (rule le_less_trans[OF h_mul_le h_6_lt_rc])
  qed

  show "6 \<le> abs ell \<Longrightarrow> rc ^ 2 < grin_caustic_r_sq w0 0 ell"
  proof -
    assume h6: "6 \<le> abs ell"
    have h_int6: "real_of_int 6 \<le> real_of_int (abs ell)"
      unfolding of_int_le_iff by (rule h6)
    have hr6: "(6 :: real) \<le> real_of_int (abs ell)"
      using h_int6 by simp
    have h_arg_ge7: "(7 :: real) \<le> 2 * real (0 :: nat) + real_of_int (abs ell) + 1"
      using hr6 by linarith
    have h_rc_lt_7: "rc ^ 2 < (w0 ^ 2) * 7"
      unfolding w0_def rc_def reg_grin_silica_1550_def
      by (simp add: power2_eq_square)
    have h_mul_ge:
      "(w0 ^ 2) * 7 \<le> (w0 ^ 2) * (2 * real (0 :: nat) + real_of_int (abs ell) + 1)"
      by (rule mult_left_mono[OF h_arg_ge7 hw0_sq_nn])
    show "rc ^ 2 < grin_caustic_r_sq w0 0 ell"
      unfolding grin_caustic_r_sq_def
      by (rule less_le_trans[OF h_rc_lt_7 h_mul_ge])
  qed
qed

end
