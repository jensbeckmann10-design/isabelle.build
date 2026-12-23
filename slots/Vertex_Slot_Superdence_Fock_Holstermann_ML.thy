theory Vertex_Slot_Superdence_Fock_Holstermann_ML
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Werte_Uebergabe_Grin_Faser
    Holstermann_Four_Rail_Arithmetic_Bridge
begin

(* =========================================================================
   SCHICHT-3-VERTEX (ERWEITERUNG SCHRITT 5):
   PARAMETRISCHER d-QUDIT-SUPERDENSE-KERN (d = 2, 11, 33), CARBONSYMNQUBITS,
   10-REGISTER-FOCK-RAUM & TEIL-6-PURE-STATE-GESETZE, HOLSTERMANN-ReLU-ML
   (SWAP_AB-AEQUIVARIANZ & THM. 1.11/1.12 SPLINE) & 1-HZ-BETH-LASERJUSTAGE
   Formale Isabelle/HOL-Bruecke zu superdense_fock_holstermann_ml.py und
   Superdence_Coding.thy (inkl. Bonus & Teil 6), ohne separate Werte_Uebergabe.
   Reines 7-Bit-ASCII fuer Session Toolbar_Tests (ohne +-Kombinatoren, ohne sorry).
   ========================================================================= *)

(* =========================================================================
   1. SCHRITT 1 VEREINT FUER ALLGEMEINES d > 0 (INKL. d = 2, 11, 33):
      FUNDAMENTALER WEYL-HEISENBERG-QUDIT-SUPERDENSE-KERN OHNE REGISTERBALLAST
   ========================================================================= *)

definition sf5_omega :: "nat \<Rightarrow> complex" where
  "sf5_omega d = exp (\<i> * complex_of_real ((2 * pi) / real d))"

lemma sf5_exp_i_real_pow:
  fixes th :: real and k :: nat
  shows "(exp (\<i> * complex_of_real th)) ^ k = exp (\<i> * complex_of_real (real k * th))"
proof (induct k)
  case 0
  show ?case by simp
next
  case (Suc k)
  have h_r: "real (Suc k) * th = th + real k * th"
    by (simp add: algebra_simps)
  have h_c: "\<i> * complex_of_real (th + real k * th) =
             \<i> * complex_of_real th + \<i> * complex_of_real (real k * th)"
    by (simp add: algebra_simps)
  have "(exp (\<i> * complex_of_real th)) ^ Suc k =
        exp (\<i> * complex_of_real th) * (exp (\<i> * complex_of_real th)) ^ k"
    by simp
  also have "... = exp (\<i> * complex_of_real th) * exp (\<i> * complex_of_real (real k * th))"
    unfolding Suc ..
  also have "... = exp (\<i> * complex_of_real th + \<i> * complex_of_real (real k * th))"
    by (rule exp_add[symmetric])
  also have "... = exp (\<i> * complex_of_real (real (Suc k) * th))"
    unfolding h_r h_c ..
  finally show ?case .
qed

lemma sf5_Re_exp_i_real:
  fixes x :: real
  shows "Re (exp (\<i> * complex_of_real x)) = cos x"
  by (simp add: Re_exp)

lemma sf5_Im_exp_i_real:
  fixes x :: real
  shows "Im (exp (\<i> * complex_of_real x)) = sin x"
  by (simp add: Im_exp)

lemma sf5_pow_linear_decomp:
  fixes z :: complex and d q r :: nat
  shows "z ^ (d * q + r) = (z ^ d) ^ q * z ^ r"
  unfolding power_add power_mult ..

lemma sf5_omega_pow_d:
  fixes d :: nat
  assumes hd: "0 < d"
  shows "(sf5_omega d) ^ d = 1"
proof -
  have hd_nz: "real d \<noteq> 0"
    using hd by simp
  have h_th: "real d * ((2 * pi) / real d) = 2 * pi"
    using hd_nz by (simp add: field_simps)
  have h_2pi: "(2 :: real) * pi = pi + pi"
    by simp
  have h_cos: "cos (2 * pi) = 1"
    unfolding h_2pi by (simp add: cos_add)
  have h_sin: "sin (2 * pi) = 0"
    unfolding h_2pi by (simp add: sin_add)
  have h_pow: "(sf5_omega d) ^ d = exp (\<i> * complex_of_real (2 * pi))"
    unfolding sf5_omega_def sf5_exp_i_real_pow h_th ..
  have h_re: "Re ((sf5_omega d) ^ d) = 1"
    unfolding h_pow sf5_Re_exp_i_real by (rule h_cos)
  have h_im: "Im ((sf5_omega d) ^ d) = 0"
    unfolding h_pow sf5_Im_exp_i_real by (rule h_sin)
  show "(sf5_omega d) ^ d = 1"
    using h_re h_im by (simp add: complex_eq_iff)
qed

lemma sf5_omega_pow_mod:
  fixes d n :: nat
  assumes hd: "0 < d"
  shows "(sf5_omega d) ^ n = (sf5_omega d) ^ (n mod d)"
proof -
  let ?q = "n div d"
  let ?r = "n mod d"
  have h_decomp: "n = d * ?q + ?r"
    by simp
  have "(sf5_omega d) ^ n = (sf5_omega d) ^ (d * ?q + ?r)"
    by (rule arg_cong[where f = "\<lambda>m. (sf5_omega d) ^ m", OF h_decomp])
  also have "... = ((sf5_omega d) ^ d) ^ ?q * (sf5_omega d) ^ ?r"
    by (rule sf5_pow_linear_decomp)
  also have "... = (sf5_omega d) ^ ?r"
    unfolding sf5_omega_pow_d[OF hd] by simp
  finally show "(sf5_omega d) ^ n = (sf5_omega d) ^ (n mod d)" .
qed

lemma sf5_omega_pow_neq_one:
  fixes k d :: nat
  assumes hk0: "0 < k"
    and hkd: "k < d"
  shows "(sf5_omega d) ^ k \<noteq> 1"
proof
  assume h_eq1: "(sf5_omega d) ^ k = 1"
  let ?th = "real k * ((2 * pi) / real d)"
  have hd_pos: "(0 :: real) < real d"
    using hk0 hkd by linarith
  have hk_pos: "(0 :: real) < real k"
    using hk0 by simp
  have hkd_r: "real k < real d"
    using hkd by simp
  have h2pi_pos: "(0 :: real) < 2 * pi"
    using pi_gt_zero by linarith
  have h_div_pos: "0 < (2 * pi) / real d"
    by (rule divide_pos_pos[OF h2pi_pos hd_pos])
  have h_th_pos: "0 < ?th"
    by (rule mult_pos_pos[OF hk_pos h_div_pos])
  have "real k * ((2 * pi) / real d) < real d * ((2 * pi) / real d)"
    by (rule mult_strict_right_mono[OF hkd_r h_div_pos])
  also have "... = 2 * pi"
    using hd_pos by (simp add: field_simps)
  finally have h_th_lt: "?th < 2 * pi" .
  have h_pow: "(sf5_omega d) ^ k = exp (\<i> * complex_of_real ?th)"
    unfolding sf5_omega_def sf5_exp_i_real_pow ..
  have h_re_eq: "Re ((sf5_omega d) ^ k) = Re 1"
    by (rule arg_cong[where f = Re, OF h_eq1])
  have h_cos1: "cos ?th = 1"
    using h_re_eq unfolding h_pow sf5_Re_exp_i_real by simp
  have h_im_eq: "Im ((sf5_omega d) ^ k) = Im 1"
    by (rule arg_cong[where f = Im, OF h_eq1])
  have h_sin0: "sin ?th = 0"
    using h_im_eq unfolding h_pow sf5_Im_exp_i_real by simp
  show False
  proof (cases "?th < pi")
    case True
    have "0 < sin ?th"
      by (rule sin_gt_zero[OF h_th_pos True])
    then show False using h_sin0 by linarith
  next
    case False
    have h_ge_pi: "pi \<le> ?th"
      using False by linarith
    show False
    proof (cases "?th = pi")
      case True
      have "cos ?th = - 1"
        unfolding True by simp
      then show False using h_cos1 by linarith
    next
      case False
      have h_gt_pi: "pi < ?th"
        using h_ge_pi False by linarith
      have hd1: "0 < ?th - pi"
        using h_gt_pi by linarith
      have hd2: "?th - pi < pi"
        using h_th_lt by linarith
      have h_sp: "0 < sin (?th - pi)"
        by (rule sin_gt_zero[OF hd1 hd2])
      have h_sd: "sin (?th - pi) = - sin ?th"
        by (simp add: sin_diff)
      show False using h_sp h_sd h_sin0 by linarith
    qed
  qed
qed

lemma sf5_geom_sum:
  fixes z :: complex and d :: nat
  shows "(z - 1) * (\<Sum>j<d. z ^ j) = z ^ d - 1"
proof (induct d)
  case 0
  show ?case by simp
next
  case (Suc d)
  have "(z - 1) * (\<Sum>j<Suc d. z ^ j) = (z - 1) * (\<Sum>j<d. z ^ j) + (z - 1) * (z ^ d)"
    by (simp add: algebra_simps)
  also have "... = (z ^ d - 1) + (z - 1) * (z ^ d)"
    unfolding Suc ..
  also have "... = z ^ Suc d - 1"
    by (simp add: algebra_simps)
  finally show ?case .
qed

lemma sf5_mod_diff_bounds:
  fixes c1 r d :: nat
  assumes hc1: "c1 < d"
    and hr: "r < d"
  shows "r = c1 \<Longrightarrow> (c1 + d - r) mod d = 0"
    and "r \<noteq> c1 \<Longrightarrow> 0 < (c1 + d - r) mod d \<and> (c1 + d - r) mod d < d"
proof -
  show "r = c1 \<Longrightarrow> (c1 + d - r) mod d = 0"
  proof -
    assume heq: "r = c1"
    have "c1 + d - r = d"
      using heq by simp
    then show "(c1 + d - r) mod d = 0"
      by simp
  qed
  show "r \<noteq> c1 \<Longrightarrow> 0 < (c1 + d - r) mod d \<and> (c1 + d - r) mod d < d"
  proof -
    assume hneq: "r \<noteq> c1"
    show "0 < (c1 + d - r) mod d \<and> (c1 + d - r) mod d < d"
    proof (cases "r < c1")
      case True
      let ?u = "c1 - r"
      have hu_pos: "0 < ?u"
        using True by linarith
      have hu_lt: "?u < d"
        using hc1 by linarith
      have h_split: "c1 + d - r = d + ?u"
        using True by linarith
      have h_mod: "(d + ?u) mod d = ?u"
        using hu_lt by simp
      show ?thesis
        unfolding h_split h_mod using hu_pos hu_lt by simp
    next
      case False
      have hc_lt: "c1 < r"
        using False hneq by linarith
      let ?v = "c1 + d - r"
      have hv_pos: "0 < ?v"
        using hr by linarith
      have hv_lt: "?v < d"
        using hc_lt hr by linarith
      have h_mod: "?v mod d = ?v"
        using hv_lt by simp
      show ?thesis
        unfolding h_mod using hv_pos hv_lt by simp
    qed
  qed
qed

lemma sf5_omega_ortho_sum:
  fixes c1 r d :: nat
  assumes hc1: "c1 < d"
    and hr: "r < d"
  shows "(\<Sum>j<d. (sf5_omega d) ^ ((c1 + d - r) * j)) = (if r = c1 then of_nat d else 0)"
proof -
  have hd: "0 < d"
    using hc1 by linarith
  let ?k = "(c1 + d - r) mod d"
  let ?z = "(sf5_omega d) ^ ?k"
  have h_term: "\<And>j. (sf5_omega d) ^ ((c1 + d - r) * j) = ?z ^ j"
  proof -
    fix j :: nat
    have "(sf5_omega d) ^ ((c1 + d - r) * j) = ((sf5_omega d) ^ (c1 + d - r)) ^ j"
      by (rule power_mult)
    also have "... = ?z ^ j"
      unfolding sf5_omega_pow_mod[OF hd, of "c1 + d - r"] ..
    finally show "(sf5_omega d) ^ ((c1 + d - r) * j) = ?z ^ j" .
  qed
  have h_sum_z: "(\<Sum>j<d. (sf5_omega d) ^ ((c1 + d - r) * j)) = (\<Sum>j<d. ?z ^ j)"
    using h_term by simp
  show ?thesis
  proof (cases "r = c1")
    case True
    have hk0: "?k = 0"
      by (rule sf5_mod_diff_bounds(1)[OF hc1 hr True])
    show ?thesis
      unfolding h_sum_z hk0 using True by simp
  next
    case False
    have hk_bd: "0 < ?k \<and> ?k < d"
      by (rule sf5_mod_diff_bounds(2)[OF hc1 hr False])
    have hk0: "0 < ?k"
      using hk_bd by simp
    have hkd: "?k < d"
      using hk_bd by simp
    have hz_neq1: "?z \<noteq> 1"
      by (rule sf5_omega_pow_neq_one[OF hk0 hkd])
    have hz_sub: "?z - 1 \<noteq> 0"
      using hz_neq1 by simp
    have "?z ^ d = (sf5_omega d) ^ (?k * d)"
      by (rule power_mult[symmetric])
    also have "... = (sf5_omega d) ^ (d * ?k)"
      by (simp add: mult.commute)
    also have "... = ((sf5_omega d) ^ d) ^ ?k"
      by (rule power_mult)
    also have "... = 1"
      unfolding sf5_omega_pow_d[OF hd] by simp
    finally have hzd1: "?z ^ d = 1" .
    have h_gs: "(?z - 1) * (\<Sum>j<d. ?z ^ j) = 0"
      unfolding sf5_geom_sum hzd1 by simp
    have h_zero: "(\<Sum>j<d. ?z ^ j) = 0"
      using h_gs hz_sub by simp
    show ?thesis
      unfolding h_sum_z h_zero using False by simp
  qed
qed

lemma sf5_mod_reflect_invol:
  fixes j m d :: nat
  assumes hj: "j < d"
    and hm: "m < d"
  shows "(j + d - ((j + d - m) mod d)) mod d = m"
proof (cases "m \<le> j")
  case True
  let ?u = "j - m"
  have hu_lt: "?u < d"
    using hj by linarith
  have h1: "j + d - m = d + ?u"
    using True by linarith
  have h2: "(d + ?u) mod d = ?u"
    using hu_lt by simp
  have h3: "j + d - ?u = d + m"
    using True by linarith
  have h4: "(d + m) mod d = m"
    using hm by simp
  show ?thesis
    unfolding h1 h2 h3 h4 ..
next
  case False
  have hgt: "j < m"
    using False by linarith
  let ?v = "j + d - m"
  have hv_lt: "?v < d"
    using hgt hm by linarith
  have h1: "?v mod d = ?v"
    using hv_lt by simp
  have h2: "j + d - ?v = m"
    using hm by linarith
  have h3: "m mod d = m"
    using hm by simp
  show ?thesis
    unfolding h1 h2 h3 ..
qed

lemma sf5_mod_reflect_eq_iff:
  fixes j c2 m d :: nat
  assumes hj: "j < d"
    and hc2: "c2 < d"
    and hm: "m < d"
  shows "((j + d - c2) mod d = (j + d - m) mod d) \<longleftrightarrow> (m = c2)"
proof
  assume heq: "(j + d - c2) mod d = (j + d - m) mod d"
  have "m = (j + d - ((j + d - m) mod d)) mod d"
    by (rule sf5_mod_reflect_invol[OF hj hm, symmetric])
  also have "... = (j + d - ((j + d - c2) mod d)) mod d"
    unfolding heq ..
  also have "... = c2"
    by (rule sf5_mod_reflect_invol[OF hj hc2])
  finally show "m = c2" .
next
  assume "m = c2"
  then show "(j + d - c2) mod d = (j + d - m) mod d"
    by simp
qed

definition sf5_inv_sqrtd :: "nat \<Rightarrow> complex" where
  "sf5_inv_sqrtd d = complex_of_real (1 / sqrt (real d))"

lemma sf5_inv_sqrtd_sq_mul_d:
  fixes d :: nat
  assumes hd: "0 < d"
  shows "sf5_inv_sqrtd d * (sf5_inv_sqrtd d * (of_nat d :: complex)) = 1"
proof -
  have hd_pos: "(0 :: real) < real d"
    using hd by simp
  have hd_nn: "(0 :: real) \<le> real d"
    using hd_pos by linarith
  have h_sq: "sqrt (real d) * sqrt (real d) = real d"
    using hd_nn by simp
  have hs_nz: "sqrt (real d) \<noteq> 0"
    using hd_pos by simp
  have h_s1: "(1 / sqrt (real d)) * sqrt (real d) = 1"
    using hs_nz by (simp add: field_simps)
  have "(1 / sqrt (real d)) * ((1 / sqrt (real d)) * (sqrt (real d) * sqrt (real d))) =
        (1 / sqrt (real d)) * (((1 / sqrt (real d)) * sqrt (real d)) * sqrt (real d))"
    by (simp only: mult.assoc)
  also have "... = (1 / sqrt (real d)) * (1 * sqrt (real d))"
    by (simp only: h_s1)
  also have "... = (1 / sqrt (real d)) * sqrt (real d)"
    by (simp only: mult_1_left)
  also have "... = 1"
    by (rule h_s1)
  finally have h_aux:
    "(1 / sqrt (real d)) * ((1 / sqrt (real d)) * (sqrt (real d) * sqrt (real d))) = 1" .
  have h_real_one: "(1 / sqrt (real d)) * ((1 / sqrt (real d)) * real d) = 1"
    using h_aux unfolding h_sq .
  have h_of_nat: "(of_nat d :: complex) = complex_of_real (real d)"
    by simp
  have hm1: "complex_of_real (1 / sqrt (real d)) * complex_of_real (real d) =
             complex_of_real ((1 / sqrt (real d)) * real d)"
    by (rule of_real_mult[symmetric])
  have hm2: "complex_of_real (1 / sqrt (real d)) *
             complex_of_real ((1 / sqrt (real d)) * real d) =
             complex_of_real ((1 / sqrt (real d)) * ((1 / sqrt (real d)) * real d))"
    by (rule of_real_mult[symmetric])
  show ?thesis
    unfolding sf5_inv_sqrtd_def h_of_nat hm1 hm2 h_real_one by simp
qed

definition sf5_qudit_bell00 :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> complex" where
  "sf5_qudit_bell00 d j k =
     (if j < d \<and> k < d \<and> j = k then sf5_inv_sqrtd d else 0)"

definition sf5_qudit_X_pow ::
  "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex)"
where
  "sf5_qudit_X_pow d c2 psi j k =
     (if j < d \<and> k < d then psi ((j + d - (c2 mod d)) mod d) k else 0)"

definition sf5_qudit_Z_pow ::
  "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex)"
where
  "sf5_qudit_Z_pow d c1 psi j k =
     (if j < d \<and> k < d then (sf5_omega d) ^ (c1 * j) * psi j k else 0)"

definition sf5_qudit_alice_encode ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex)"
where
  "sf5_qudit_alice_encode d c1 c2 psi =
     sf5_qudit_Z_pow d c1 (sf5_qudit_X_pow d c2 psi)"

definition sf5_qudit_csum_inv ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex)"
where
  "sf5_qudit_csum_inv d psi j m =
     (if j < d \<and> m < d then psi j ((j + d - m) mod d) else 0)"

definition sf5_qudit_qft_dag_fst ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex)"
where
  "sf5_qudit_qft_dag_fst d psi r m =
     (if r < d \<and> m < d
      then sf5_inv_sqrtd d
           * (\<Sum>j<d. (sf5_omega d) ^ ((d - r) * j) * psi j m)
      else 0)"

definition sf5_qudit_bob_decode ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex)"
where
  "sf5_qudit_bob_decode d psi = sf5_qudit_qft_dag_fst d (sf5_qudit_csum_inv d psi)"

definition sf5_qudit_ket2 :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> complex)" where
  "sf5_qudit_ket2 c1 c2 r m = (if r = c1 \<and> m = c2 then 1 else 0)"

lemma sf5_qudit_csum_after_alice:
  fixes d c1 c2 j m :: nat
  assumes hc1: "c1 < d"
    and hc2: "c2 < d"
  shows "sf5_qudit_csum_inv d (sf5_qudit_alice_encode d c1 c2 (sf5_qudit_bell00 d)) j m =
         (if j < d \<and> m < d \<and> m = c2
          then (sf5_omega d) ^ (c1 * j) * sf5_inv_sqrtd d
          else 0)"
proof (cases "j < d \<and> m < d")
  case True
  have hj: "j < d"
    using True by simp
  have hm: "m < d"
    using True by simp
  have hd: "0 < d"
    using hj by linarith
  have hk_lt: "(j + d - m) mod d < d"
    using hd by simp
  have hc2_mod: "c2 mod d = c2"
    using hc2 by simp
  have ha_lt: "(j + d - c2) mod d < d"
    using hd by simp
  have h_iff: "((j + d - c2) mod d = (j + d - m) mod d) \<longleftrightarrow> (m = c2)"
    by (rule sf5_mod_reflect_eq_iff[OF hj hc2 hm])
  show ?thesis
    unfolding sf5_qudit_csum_inv_def sf5_qudit_alice_encode_def
              sf5_qudit_Z_pow_def sf5_qudit_X_pow_def sf5_qudit_bell00_def
    using hj hm hk_lt hc2_mod ha_lt h_iff by simp
next
  case False
  have h_lhs0:
    "sf5_qudit_csum_inv d (sf5_qudit_alice_encode d c1 c2 (sf5_qudit_bell00 d)) j m = 0"
    unfolding sf5_qudit_csum_inv_def by (rule if_not_P[OF False])
  have h_not3: "\<not> (j < d \<and> m < d \<and> m = c2)"
    using False by blast
  have h_rhs0:
    "(if j < d \<and> m < d \<and> m = c2
      then (sf5_omega d) ^ (c1 * j) * sf5_inv_sqrtd d
      else 0) = 0"
    by (rule if_not_P[OF h_not3])
  show ?thesis
    unfolding h_lhs0 h_rhs0 ..
qed

theorem sf5_qudit_superdense_step1_core:
  fixes d c1 c2 r m :: nat
  assumes hc1: "c1 < d"
    and hc2: "c2 < d"
  shows "sf5_qudit_bob_decode d
           (sf5_qudit_alice_encode d c1 c2 (sf5_qudit_bell00 d)) r m =
         sf5_qudit_ket2 c1 c2 r m"
proof (cases "r < d \<and> m < d")
  case False
  have h_lhs0:
    "sf5_qudit_bob_decode d
       (sf5_qudit_alice_encode d c1 c2 (sf5_qudit_bell00 d)) r m = 0"
    unfolding sf5_qudit_bob_decode_def sf5_qudit_qft_dag_fst_def
    by (rule if_not_P[OF False])
  have h_not_eq: "\<not> (r = c1 \<and> m = c2)"
    using False hc1 hc2 by blast
  have h_rhs0: "sf5_qudit_ket2 c1 c2 r m = 0"
    unfolding sf5_qudit_ket2_def by (rule if_not_P[OF h_not_eq])
  show ?thesis
    unfolding h_lhs0 h_rhs0 ..
next
  case True
  have hr: "r < d"
    using True by simp
  have hm: "m < d"
    using True by simp
  have h_rm: "r < d \<and> m < d"
    using hr hm by simp
  show ?thesis
  proof (cases "m = c2")
    case False
    have h_term0:
      "\<And>j. (sf5_omega d) ^ ((d - r) * j) *
            sf5_qudit_csum_inv d (sf5_qudit_alice_encode d c1 c2 (sf5_qudit_bell00 d)) j m = 0"
    proof -
      fix j :: nat
      have h_not_jmc: "\<not> (j < d \<and> m < d \<and> m = c2)"
        using False by simp
      show "(sf5_omega d) ^ ((d - r) * j) *
            sf5_qudit_csum_inv d (sf5_qudit_alice_encode d c1 c2 (sf5_qudit_bell00 d)) j m = 0"
        unfolding sf5_qudit_csum_after_alice[OF hc1 hc2, of j m] if_not_P[OF h_not_jmc]
        by simp
    qed
    have h_sum0:
      "(\<Sum>j<d. (sf5_omega d) ^ ((d - r) * j) *
        sf5_qudit_csum_inv d (sf5_qudit_alice_encode d c1 c2 (sf5_qudit_bell00 d)) j m) = 0"
      unfolding h_term0 by simp
    have h_lhs0:
      "sf5_qudit_bob_decode d
         (sf5_qudit_alice_encode d c1 c2 (sf5_qudit_bell00 d)) r m = 0"
      unfolding sf5_qudit_bob_decode_def sf5_qudit_qft_dag_fst_def if_P[OF h_rm] h_sum0
      by simp
    have h_not_eq: "\<not> (r = c1 \<and> m = c2)"
      using False by simp
    have h_rhs0: "sf5_qudit_ket2 c1 c2 r m = 0"
      unfolding sf5_qudit_ket2_def by (rule if_not_P[OF h_not_eq])
    show ?thesis
      unfolding h_lhs0 h_rhs0 ..
  next
    case True
    have hm_eq: "m = c2"
      using True .
    let ?inv = "sf5_inv_sqrtd d"
    have h_add_dr: "(d - r) + c1 = c1 + d - r"
      using hr by linarith
    have h_term:
      "\<And>j. j < d \<Longrightarrow>
         (sf5_omega d) ^ ((d - r) * j) *
         sf5_qudit_csum_inv d (sf5_qudit_alice_encode d c1 c2 (sf5_qudit_bell00 d)) j m =
         ?inv * (sf5_omega d) ^ ((c1 + d - r) * j)"
    proof -
      fix j :: nat assume hj: "j < d"
      have h_jmc: "j < d \<and> m < d \<and> m = c2"
        using hj hm hm_eq by simp
      have h_exp_j: "(d - r) * j + c1 * j = (c1 + d - r) * j"
      proof -
        have "(d - r) * j + c1 * j = ((d - r) + c1) * j"
          by (simp add: algebra_simps)
        also have "... = (c1 + d - r) * j"
          unfolding h_add_dr ..
        finally show ?thesis .
      qed
      have "(sf5_omega d) ^ ((d - r) * j) *
            sf5_qudit_csum_inv d (sf5_qudit_alice_encode d c1 c2 (sf5_qudit_bell00 d)) j m =
            ?inv * ((sf5_omega d) ^ ((d - r) * j) * (sf5_omega d) ^ (c1 * j))"
        unfolding sf5_qudit_csum_after_alice[OF hc1 hc2, of j m] if_P[OF h_jmc]
        by (simp add: algebra_simps)
      also have "... = ?inv * (sf5_omega d) ^ ((d - r) * j + c1 * j)"
        unfolding power_add[symmetric] ..
      also have "... = ?inv * (sf5_omega d) ^ ((c1 + d - r) * j)"
        unfolding h_exp_j ..
      finally show
        "(sf5_omega d) ^ ((d - r) * j) *
         sf5_qudit_csum_inv d (sf5_qudit_alice_encode d c1 c2 (sf5_qudit_bell00 d)) j m =
         ?inv * (sf5_omega d) ^ ((c1 + d - r) * j)" .
    qed
    have h_sum:
      "(\<Sum>j<d. (sf5_omega d) ^ ((d - r) * j) *
        sf5_qudit_csum_inv d (sf5_qudit_alice_encode d c1 c2 (sf5_qudit_bell00 d)) j m) =
       ?inv * (\<Sum>j<d. (sf5_omega d) ^ ((c1 + d - r) * j))"
    proof -
      have "(\<Sum>j<d. (sf5_omega d) ^ ((d - r) * j) *
             sf5_qudit_csum_inv d (sf5_qudit_alice_encode d c1 c2 (sf5_qudit_bell00 d)) j m) =
            (\<Sum>j<d. ?inv * (sf5_omega d) ^ ((c1 + d - r) * j))"
      proof (rule sum.cong[OF refl])
        fix j :: nat assume "j \<in> {..<d}"
        then have hj: "j < d" by simp
        show "(sf5_omega d) ^ ((d - r) * j) *
              sf5_qudit_csum_inv d (sf5_qudit_alice_encode d c1 c2 (sf5_qudit_bell00 d)) j m =
              ?inv * (sf5_omega d) ^ ((c1 + d - r) * j)"
          by (rule h_term[OF hj])
      qed
      also have "... = ?inv * (\<Sum>j<d. (sf5_omega d) ^ ((c1 + d - r) * j))"
        by (rule sum_distrib_left[symmetric])
      finally show ?thesis .
    qed
    have hd: "0 < d"
      using hc1 by linarith
    have h_cplx_one: "?inv * (?inv * (of_nat d :: complex)) = 1"
      by (rule sf5_inv_sqrtd_sq_mul_d[OF hd])
    have h_lhs_eval:
      "sf5_qudit_bob_decode d
         (sf5_qudit_alice_encode d c1 c2 (sf5_qudit_bell00 d)) r m =
       ?inv * (?inv * (if r = c1 then of_nat d else 0))"
      unfolding sf5_qudit_bob_decode_def sf5_qudit_qft_dag_fst_def
                if_P[OF h_rm] h_sum sf5_omega_ortho_sum[OF hc1 hr] ..
    show ?thesis
    proof (cases "r = c1")
      case True
      have h_rc: "r = c1 \<and> m = c2"
        using True hm_eq by simp
      have h_l1:
        "sf5_qudit_bob_decode d
           (sf5_qudit_alice_encode d c1 c2 (sf5_qudit_bell00 d)) r m = 1"
        unfolding h_lhs_eval if_P[OF True] by (rule h_cplx_one)
      have h_r1: "sf5_qudit_ket2 c1 c2 r m = 1"
        unfolding sf5_qudit_ket2_def by (rule if_P[OF h_rc])
      show ?thesis
        unfolding h_l1 h_r1 ..
    next
      case False
      have h_nrc: "\<not> (r = c1 \<and> m = c2)"
        using False by simp
      have h_l0:
        "sf5_qudit_bob_decode d
           (sf5_qudit_alice_encode d c1 c2 (sf5_qudit_bell00 d)) r m = 0"
        unfolding h_lhs_eval if_not_P[OF False] by simp
      have h_r0: "sf5_qudit_ket2 c1 c2 r m = 0"
        unfolding sf5_qudit_ket2_def by (rule if_not_P[OF h_nrc])
      show ?thesis
        unfolding h_l0 h_r0 ..
    qed
  qed
qed

(* --- Physikalische 11-OAM vs. 33-GRIN-Spin-Bahn-Struktur & J_z-Entartung --- *)

definition sf5_grin33_idx :: "int \<Rightarrow> int \<Rightarrow> nat" where
  "sf5_grin33_idx ell s3 = 3 * nat (ell + 5) + nat (s3 + 1)"

definition sf5_grin33_ell :: "nat \<Rightarrow> int" where
  "sf5_grin33_ell k = int (k div 3) - 5"

definition sf5_grin33_s3 :: "nat \<Rightarrow> int" where
  "sf5_grin33_s3 k = int (k mod 3) - 1"

lemma sf5_grin_11_and_33_qudit_structure:
  shows "\<And>c1 c2 r m. \<lbrakk>c1 < 11; c2 < 11\<rbrakk> \<Longrightarrow>
           sf5_qudit_bob_decode 11 (sf5_qudit_alice_encode 11 c1 c2 (sf5_qudit_bell00 11)) r m =
           sf5_qudit_ket2 c1 c2 r m"
    and "\<And>c1 c2 r m. \<lbrakk>c1 < 33; c2 < 33\<rbrakk> \<Longrightarrow>
           sf5_qudit_bob_decode 33 (sf5_qudit_alice_encode 33 c1 c2 (sf5_qudit_bell00 33)) r m =
           sf5_qudit_ket2 c1 c2 r m"
    and "\<And>k. k < 33 \<Longrightarrow>
           - 5 \<le> sf5_grin33_ell k \<and> sf5_grin33_ell k \<le> 5
           \<and> - 1 \<le> sf5_grin33_s3 k \<and> sf5_grin33_s3 k \<le> 1
           \<and> sf5_grin33_idx (sf5_grin33_ell k) (sf5_grin33_s3 k) = k"
    and "\<And>q_chi s2th ell1 ell2. \<lbrakk>q_chi \<noteq> 0; s2th \<noteq> 0;
           strip_chiral_drive q_chi s2th ell1 0 = strip_chiral_drive q_chi s2th ell2 0\<rbrakk>
           \<Longrightarrow> ell1 = ell2"
    and "\<And>q_chi s2th.
           strip_chiral_drive q_chi s2th (- 1) 1 = 0
           \<and> strip_chiral_drive q_chi s2th 0 0 = 0
           \<and> strip_chiral_drive q_chi s2th 1 (- 1) = 0"
proof -
  show "\<And>c1 c2 r m. \<lbrakk>c1 < 11; c2 < 11\<rbrakk> \<Longrightarrow>
          sf5_qudit_bob_decode 11 (sf5_qudit_alice_encode 11 c1 c2 (sf5_qudit_bell00 11)) r m =
          sf5_qudit_ket2 c1 c2 r m"
    by (rule sf5_qudit_superdense_step1_core)
  show "\<And>c1 c2 r m. \<lbrakk>c1 < 33; c2 < 33\<rbrakk> \<Longrightarrow>
          sf5_qudit_bob_decode 33 (sf5_qudit_alice_encode 33 c1 c2 (sf5_qudit_bell00 33)) r m =
          sf5_qudit_ket2 c1 c2 r m"
    by (rule sf5_qudit_superdense_step1_core)
  show "\<And>k. k < 33 \<Longrightarrow>
          - 5 \<le> sf5_grin33_ell k \<and> sf5_grin33_ell k \<le> 5
          \<and> - 1 \<le> sf5_grin33_s3 k \<and> sf5_grin33_s3 k \<le> 1
          \<and> sf5_grin33_idx (sf5_grin33_ell k) (sf5_grin33_s3 k) = k"
  proof -
    fix k :: nat assume hk: "k < 33"
    have h_div: "k div 3 < 11"
    proof (rule ccontr)
      assume "\<not> (k div 3 < 11)"
      then have hge: "11 \<le> k div 3" by linarith
      have "11 * (3 :: nat) \<le> (k div 3) * 3"
        by (rule mult_right_mono[OF hge]) simp
      also have "... \<le> k" by simp
      finally show False using hk by linarith
    qed
    have h_mod: "k mod 3 < 3"
      by simp
    have hq_int0: "(0 :: int) \<le> int (k div 3)" by simp
    have hq_int11: "int (k div 3) < 11" using h_div by simp
    have hb1a: "- 5 \<le> sf5_grin33_ell k"
      unfolding sf5_grin33_ell_def using hq_int0 by linarith
    have hb1b: "sf5_grin33_ell k \<le> 5"
      unfolding sf5_grin33_ell_def using hq_int11 by linarith
    have hr_int0: "(0 :: int) \<le> int (k mod 3)" by simp
    have hr_int3: "int (k mod 3) < 3" using h_mod by simp
    have hb2a: "- 1 \<le> sf5_grin33_s3 k"
      unfolding sf5_grin33_s3_def using hr_int0 by linarith
    have hb2b: "sf5_grin33_s3 k \<le> 1"
      unfolding sf5_grin33_s3_def using hr_int3 by linarith
    have h_e5: "sf5_grin33_ell k + 5 = int (k div 3)"
      unfolding sf5_grin33_ell_def by linarith
    have h_s1: "sf5_grin33_s3 k + 1 = int (k mod 3)"
      unfolding sf5_grin33_s3_def by linarith
    have hb3: "sf5_grin33_idx (sf5_grin33_ell k) (sf5_grin33_s3 k) = k"
      unfolding sf5_grin33_idx_def h_e5 h_s1 by simp
    show "- 5 \<le> sf5_grin33_ell k \<and> sf5_grin33_ell k \<le> 5
          \<and> - 1 \<le> sf5_grin33_s3 k \<and> sf5_grin33_s3 k \<le> 1
          \<and> sf5_grin33_idx (sf5_grin33_ell k) (sf5_grin33_s3 k) = k"
      using hb1a hb1b hb2a hb2b hb3 by simp
  qed
  show "\<And>q_chi s2th ell1 ell2. \<lbrakk>q_chi \<noteq> 0; s2th \<noteq> 0;
          strip_chiral_drive q_chi s2th ell1 0 = strip_chiral_drive q_chi s2th ell2 0\<rbrakk>
          \<Longrightarrow> ell1 = ell2"
  proof -
    fix q_chi s2th :: real and ell1 ell2 :: int
    assume hq: "q_chi \<noteq> 0" and hs: "s2th \<noteq> 0"
      and heq: "strip_chiral_drive q_chi s2th ell1 0 = strip_chiral_drive q_chi s2th ell2 0"
    have hd0: "\<And>e. strip_chiral_drive q_chi s2th e 0 = (q_chi * s2th) * ((1 / 2) * real_of_int e)"
      unfolding strip_chiral_drive_def qudit_jz_total_def by simp
    have h_prod: "(q_chi * s2th) * ((1 / 2) * real_of_int ell1) =
                  (q_chi * s2th) * ((1 / 2) * real_of_int ell2)"
      using heq unfolding hd0 .
    have h_qs_nz: "q_chi * s2th \<noteq> 0"
      using hq hs by simp
    have h_half: "(1 / 2 :: real) * real_of_int ell1 = (1 / 2) * real_of_int ell2"
      using mult_left_cancel[THEN iffD1, OF h_qs_nz h_prod] .
    have h_real: "real_of_int ell1 = real_of_int ell2"
      using h_half by linarith
    show "ell1 = ell2"
      using h_real by simp
  qed
  show "\<And>q_chi s2th.
          strip_chiral_drive q_chi s2th (- 1) 1 = 0
          \<and> strip_chiral_drive q_chi s2th 0 0 = 0
          \<and> strip_chiral_drive q_chi s2th 1 (- 1) = 0"
    unfolding strip_chiral_drive_def qudit_jz_total_def by simp
qed


(* =========================================================================
   2. SCHRITT 1 + 2 VEREINT: MISCHBASIS-REGISTER-LIFTING (compatible & computable),
      CARBONSYMNQUBITS (N=4 KET & PSI_4Q, N=5), 10-REGISTER-FOCK-RAUM & TEIL 6
   ========================================================================= *)

lemma sf5_div_mod_linear:
  fixes M q m :: nat
  assumes hm: "m < M"
  shows "(M * q + m) div M = q"
    and "(M * q + m) mod M = m"
proof -
  have hM_nz: "M \<noteq> 0"
    using hm by linarith
  show "(M * q + m) div M = q"
    using hm hM_nz by simp
  show "(M * q + m) mod M = m"
    using hm by simp
qed

lemma sf5_pair_idx_bound:
  fixes d c1 c2 :: nat
  assumes hc1: "c1 < d"
    and hc2: "c2 < d"
  shows "d * c1 + c2 < d * d"
    and "(d * c1 + c2) div d = c1"
    and "(d * c1 + c2) mod d = c2"
proof -
  have hc1_le: "c1 + 1 \<le> d"
    using hc1 by linarith
  have hd_nn: "(0 :: nat) \<le> d"
    by simp
  have "d * c1 + c2 < d * c1 + d"
    using hc2 by linarith
  also have "... = d * (c1 + 1)"
    by simp
  also have "... \<le> d * d"
    by (rule mult_left_mono[OF hc1_le hd_nn])
  finally show "d * c1 + c2 < d * d" .
  show "(d * c1 + c2) div d = c1"
    by (rule sf5_div_mod_linear(1)[OF hc2])
  show "(d * c1 + c2) mod d = c2"
    by (rule sf5_div_mod_linear(2)[OF hc2])
qed

lemma sf5_qudit_protocol_scale_linear:
  fixes d c1 c2 r m :: nat and a :: complex and psi :: "nat \<Rightarrow> nat \<Rightarrow> complex"
  shows "sf5_qudit_bob_decode d (sf5_qudit_alice_encode d c1 c2 (\<lambda>j k. a * psi j k)) r m =
         a * sf5_qudit_bob_decode d (sf5_qudit_alice_encode d c1 c2 psi) r m"
proof -
  have hx: "sf5_qudit_X_pow d c2 (\<lambda>j k. a * psi j k) =
            (\<lambda>j k. a * sf5_qudit_X_pow d c2 psi j k)"
    by (intro ext) (simp add: sf5_qudit_X_pow_def)
  have h_enc: "sf5_qudit_alice_encode d c1 c2 (\<lambda>j k. a * psi j k) =
               (\<lambda>j k. a * sf5_qudit_alice_encode d c1 c2 psi j k)"
    unfolding sf5_qudit_alice_encode_def hx
    by (intro ext) (simp add: sf5_qudit_Z_pow_def algebra_simps)
  have hcs: "sf5_qudit_csum_inv d (sf5_qudit_alice_encode d c1 c2 (\<lambda>j k. a * psi j k)) =
             (\<lambda>j m'. a * sf5_qudit_csum_inv d (sf5_qudit_alice_encode d c1 c2 psi) j m')"
    unfolding h_enc by (intro ext) (simp add: sf5_qudit_csum_inv_def)
  let ?chi = "sf5_qudit_csum_inv d (sf5_qudit_alice_encode d c1 c2 psi)"
  let ?S = "(\<Sum>j<d. (sf5_omega d) ^ ((d - r) * j) * ?chi j m)"
  have h_sum:
    "(\<Sum>j<d. (sf5_omega d) ^ ((d - r) * j) * (a * ?chi j m)) = a * ?S"
  proof -
    have "(\<Sum>j<d. (sf5_omega d) ^ ((d - r) * j) * (a * ?chi j m)) =
          (\<Sum>j<d. a * ((sf5_omega d) ^ ((d - r) * j) * ?chi j m))"
    proof (rule sum.cong[OF refl])
      fix j :: nat assume "j \<in> {..<d}"
      show "(sf5_omega d) ^ ((d - r) * j) * (a * ?chi j m) =
            a * ((sf5_omega d) ^ ((d - r) * j) * ?chi j m)"
        by (simp only: mult.left_commute)
    qed
    also have "... = a * ?S"
      by (rule sum_distrib_left[symmetric])
    finally show ?thesis .
  qed
  show ?thesis
  proof (cases "r < d \<and> m < d")
    case True
    have h_lhs:
      "sf5_qudit_bob_decode d (sf5_qudit_alice_encode d c1 c2 (\<lambda>j k. a * psi j k)) r m =
       sf5_inv_sqrtd d * (a * ?S)"
      unfolding sf5_qudit_bob_decode_def hcs sf5_qudit_qft_dag_fst_def if_P[OF True] h_sum ..
    have h_rhs:
      "a * sf5_qudit_bob_decode d (sf5_qudit_alice_encode d c1 c2 psi) r m =
       a * (sf5_inv_sqrtd d * ?S)"
      unfolding sf5_qudit_bob_decode_def sf5_qudit_qft_dag_fst_def if_P[OF True] ..
    show ?thesis
      unfolding h_lhs h_rhs by (simp only: mult.left_commute)
  next
    case False
    have h_lhs0:
      "sf5_qudit_bob_decode d (sf5_qudit_alice_encode d c1 c2 (\<lambda>j k. a * psi j k)) r m = 0"
      unfolding sf5_qudit_bob_decode_def hcs sf5_qudit_qft_dag_fst_def
      by (rule if_not_P[OF False])
    have h_rhs0:
      "sf5_qudit_bob_decode d (sf5_qudit_alice_encode d c1 c2 psi) r m = 0"
      unfolding sf5_qudit_bob_decode_def sf5_qudit_qft_dag_fst_def
      by (rule if_not_P[OF False])
    show ?thesis
      unfolding h_lhs0 h_rhs0 by simp
  qed
qed

definition sf5_qudit_reg_compatible ::
  "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> nat) \<Rightarrow> bool"
where
  "sf5_qudit_reg_compatible d S ab_f sp_f cp_f \<longleftrightarrow>
     (\<forall>i < d * d * S. ab_f i < d * d \<and> sp_f i < S \<and> cp_f (ab_f i) (sp_f i) = i) \<and>
     (\<forall>r < d * d. \<forall>s < S. cp_f r s < d * d * S \<and> ab_f (cp_f r s) = r \<and> sp_f (cp_f r s) = s)"

definition sf5_lifted_qudit_protocol ::
  "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> nat)
   \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> complex) \<Rightarrow> (nat \<Rightarrow> complex)"
where
  "sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 Psi i =
     (if i < d * d * S
      then sf5_qudit_bob_decode d
             (sf5_qudit_alice_encode d c1 c2
               (\<lambda>j k. Psi (cp_f 0 (sp_f i)) * sf5_qudit_bell00 d j k))
             (ab_f i div d) (ab_f i mod d)
      else 0)"

definition sf5_ket_vec :: "nat \<Rightarrow> (nat \<Rightarrow> complex)" where
  "sf5_ket_vec idx i = (if i = idx then 1 else 0)"

theorem sf5_unified_qudit_superdense_step1_and_step2:
  fixes d S c1 c2 :: nat
    and ab_f sp_f :: "nat \<Rightarrow> nat"
    and cp_f :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes h_comp: "sf5_qudit_reg_compatible d S ab_f sp_f cp_f"
    and hc1: "c1 < d"
    and hc2: "c2 < d"
  shows "\<And>Psi i. sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 Psi i =
                  (if i < d * d * S \<and> ab_f i = d * c1 + c2 then Psi (cp_f 0 (sp_f i)) else 0)"
    and "\<And>a b Psi1 Psi2 i.
           sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 (\<lambda>k. a * Psi1 k + b * Psi2 k) i =
           a * sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 Psi1 i +
           b * sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 Psi2 i"
    and "\<And>s0. s0 < S \<Longrightarrow>
           sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 (sf5_ket_vec (cp_f 0 s0)) =
           sf5_ket_vec (cp_f (d * c1 + c2) s0)"
    and "\<And>r0 s0. \<lbrakk>0 < r0; r0 < d * d; s0 < S\<rbrakk> \<Longrightarrow>
           sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 (sf5_ket_vec (cp_f r0 s0)) =
           (\<lambda>i. 0)"
proof -
  have hd: "0 < d"
    using hc1 by linarith
  have hdd_pos: "0 < d * d"
    using hd by simp
  have h_c12_bd: "d * c1 + c2 < d * d"
    by (rule sf5_pair_idx_bound(1)[OF hc1 hc2])

  show h_pt:
    "\<And>Psi i. sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 Psi i =
              (if i < d * d * S \<and> ab_f i = d * c1 + c2 then Psi (cp_f 0 (sp_f i)) else 0)"
  proof -
    fix Psi :: "nat \<Rightarrow> complex" and i :: nat
    show "sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 Psi i =
          (if i < d * d * S \<and> ab_f i = d * c1 + c2 then Psi (cp_f 0 (sp_f i)) else 0)"
    proof (cases "i < d * d * S")
      case False
      show ?thesis
        unfolding sf5_lifted_qudit_protocol_def using False by simp
    next
      case True
      have h_ket_iff: "(ab_f i div d = c1 \<and> ab_f i mod d = c2) \<longleftrightarrow> (ab_f i = d * c1 + c2)"
      proof
        assume h_dm: "ab_f i div d = c1 \<and> ab_f i mod d = c2"
        have hc1_eq: "ab_f i div d = c1" using h_dm by simp
        have hc2_eq: "ab_f i mod d = c2" using h_dm by simp
        have "ab_f i = d * (ab_f i div d) + (ab_f i mod d)"
          by simp
        also have "... = d * c1 + c2"
          unfolding hc1_eq hc2_eq ..
        finally show "ab_f i = d * c1 + c2" .
      next
        assume heq: "ab_f i = d * c1 + c2"
        show "ab_f i div d = c1 \<and> ab_f i mod d = c2"
          unfolding heq using sf5_pair_idx_bound(2,3)[OF hc1 hc2] by simp
      qed
      show ?thesis
        unfolding sf5_lifted_qudit_protocol_def
                  sf5_qudit_protocol_scale_linear
                  sf5_qudit_superdense_step1_core[OF hc1 hc2]
                  sf5_qudit_ket2_def
        using True h_ket_iff by simp
    qed
  qed

  show "\<And>a b Psi1 Psi2 i.
          sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 (\<lambda>k. a * Psi1 k + b * Psi2 k) i =
          a * sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 Psi1 i +
          b * sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 Psi2 i"
    unfolding h_pt by (simp add: algebra_simps)

  show "\<And>s0. s0 < S \<Longrightarrow>
          sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 (sf5_ket_vec (cp_f 0 s0)) =
          sf5_ket_vec (cp_f (d * c1 + c2) s0)"
  proof -
    fix s0 :: nat assume hs0: "s0 < S"
    show "sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 (sf5_ket_vec (cp_f 0 s0)) =
          sf5_ket_vec (cp_f (d * c1 + c2) s0)"
    proof (intro ext)
      fix i :: nat
      have h_out_all:
        "cp_f (d * c1 + c2) s0 < d * d * S
         \<and> ab_f (cp_f (d * c1 + c2) s0) = d * c1 + c2
         \<and> sp_f (cp_f (d * c1 + c2) s0) = s0"
        using h_comp h_c12_bd hs0 unfolding sf5_qudit_reg_compatible_def by blast
      have h_out_bd: "cp_f (d * c1 + c2) s0 < d * d * S"
        and h_out_ab: "ab_f (cp_f (d * c1 + c2) s0) = d * c1 + c2"
        and h_out_sp: "sp_f (cp_f (d * c1 + c2) s0) = s0"
        using h_out_all by simp_all
      show "sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 (sf5_ket_vec (cp_f 0 s0)) i =
            sf5_ket_vec (cp_f (d * c1 + c2) s0) i"
      proof (cases "i < d * d * S \<and> ab_f i = d * c1 + c2")
        case False
        have h_neq: "i \<noteq> cp_f (d * c1 + c2) s0"
          using False h_out_bd h_out_ab by blast
        have h_lhs0:
          "sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 (sf5_ket_vec (cp_f 0 s0)) i = 0"
          unfolding h_pt by (rule if_not_P[OF False])
        have h_rhs0: "sf5_ket_vec (cp_f (d * c1 + c2) s0) i = 0"
          unfolding sf5_ket_vec_def by (rule if_not_P[OF h_neq])
        show ?thesis
          unfolding h_lhs0 h_rhs0 ..
      next
        case True
        have hi_lt: "i < d * d * S" and hi_ab: "ab_f i = d * c1 + c2"
          using True by simp_all
        have h_i_all: "sp_f i < S \<and> cp_f (ab_f i) (sp_f i) = i"
          using h_comp hi_lt unfolding sf5_qudit_reg_compatible_def by blast
        have hsp_lt: "sp_f i < S" and hi_cp: "cp_f (ab_f i) (sp_f i) = i"
          using h_i_all by simp_all
        have h_cp0_iff: "(cp_f 0 (sp_f i) = cp_f 0 s0) \<longleftrightarrow> (i = cp_f (d * c1 + c2) s0)"
        proof
          assume h0: "cp_f 0 (sp_f i) = cp_f 0 s0"
          have h_sp_i: "sp_f (cp_f 0 (sp_f i)) = sp_f i"
            using h_comp hdd_pos hsp_lt unfolding sf5_qudit_reg_compatible_def by blast
          have h_sp_s0: "sp_f (cp_f 0 s0) = s0"
            using h_comp hdd_pos hs0 unfolding sf5_qudit_reg_compatible_def by blast
          have "sp_f i = sp_f (cp_f 0 (sp_f i))"
            by (rule h_sp_i[symmetric])
          also have "... = sp_f (cp_f 0 s0)"
            unfolding h0 ..
          also have "... = s0"
            by (rule h_sp_s0)
          finally have h_s_eq: "sp_f i = s0" .
          show "i = cp_f (d * c1 + c2) s0"
            using hi_cp[symmetric] unfolding hi_ab h_s_eq .
        next
          assume hi_eq: "i = cp_f (d * c1 + c2) s0"
          show "cp_f 0 (sp_f i) = cp_f 0 s0"
            unfolding hi_eq h_out_sp ..
        qed
        have h_lhs1:
          "sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 (sf5_ket_vec (cp_f 0 s0)) i =
           sf5_ket_vec (cp_f 0 s0) (cp_f 0 (sp_f i))"
          unfolding h_pt by (rule if_P[OF True])
        have "sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 (sf5_ket_vec (cp_f 0 s0)) i =
              (if cp_f 0 (sp_f i) = cp_f 0 s0 then 1 else 0)"
          unfolding h_lhs1 sf5_ket_vec_def ..
        also have "... = (if i = cp_f (d * c1 + c2) s0 then 1 else 0)"
          unfolding h_cp0_iff ..
        also have "... = sf5_ket_vec (cp_f (d * c1 + c2) s0) i"
          unfolding sf5_ket_vec_def ..
        finally show ?thesis .
      qed
    qed
  qed

  show "\<And>r0 s0. \<lbrakk>0 < r0; r0 < d * d; s0 < S\<rbrakk> \<Longrightarrow>
          sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 (sf5_ket_vec (cp_f r0 s0)) =
          (\<lambda>i. 0)"
  proof -
    fix r0 s0 :: nat
    assume hr0_pos: "0 < r0" and hr0_lt: "r0 < d * d" and hs0: "s0 < S"
    show "sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 (sf5_ket_vec (cp_f r0 s0)) = (\<lambda>i. 0)"
    proof (intro ext)
      fix i :: nat
      show "sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 (sf5_ket_vec (cp_f r0 s0)) i = 0"
      proof (cases "i < d * d * S")
        case False
        then show ?thesis unfolding h_pt by simp
      next
        case True
        have hsp_lt: "sp_f i < S"
          using h_comp True unfolding sf5_qudit_reg_compatible_def by blast
        have hab_0: "ab_f (cp_f 0 (sp_f i)) = 0"
          using h_comp hdd_pos hsp_lt unfolding sf5_qudit_reg_compatible_def by blast
        have hab_r0: "ab_f (cp_f r0 s0) = r0"
          using h_comp hr0_lt hs0 unfolding sf5_qudit_reg_compatible_def by blast
        have h_neq_cp: "cp_f 0 (sp_f i) \<noteq> cp_f r0 s0"
        proof
          assume h_eq_cp: "cp_f 0 (sp_f i) = cp_f r0 s0"
          have "0 = ab_f (cp_f 0 (sp_f i))"
            by (rule hab_0[symmetric])
          also have "... = ab_f (cp_f r0 s0)"
            unfolding h_eq_cp ..
          also have "... = r0"
            by (rule hab_r0)
          finally show False
            using hr0_pos by linarith
        qed
        have h_ket0: "sf5_ket_vec (cp_f r0 s0) (cp_f 0 (sp_f i)) = 0"
          unfolding sf5_ket_vec_def by (rule if_not_P[OF h_neq_cp])
        show ?thesis
          unfolding h_pt h_ket0 by simp
      qed
    qed
  qed
qed

lemma sf5_lifted_qudit_protocol_linear3:
  fixes d S c1 c2 :: nat
    and ab_f sp_f :: "nat \<Rightarrow> nat"
    and cp_f :: "nat \<Rightarrow> nat \<Rightarrow> nat"
    and a b g :: complex
    and Psi1 Psi2 Psi3 :: "nat \<Rightarrow> complex"
  assumes h_comp: "sf5_qudit_reg_compatible d S ab_f sp_f cp_f"
    and hc1: "c1 < d"
    and hc2: "c2 < d"
  shows "sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2
           (\<lambda>k. a * Psi1 k + b * Psi2 k + g * Psi3 k) =
         (\<lambda>i. a * sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 Psi1 i
              + b * sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 Psi2 i
              + g * sf5_lifted_qudit_protocol d S ab_f sp_f cp_f c1 c2 Psi3 i)"
  by (intro ext)
     (simp add: sf5_unified_qudit_superdense_step1_and_step2(1)[OF h_comp hc1 hc2] algebra_simps)

(* --- Parametrische C-Order-Bijektion fuer 4Q, Qudit-4Reg (11 & 33), 5Q & 10-Reg Fock --- *)

definition sf5_gen_ab_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "sf5_gen_ab_idx Amid i = 2 * (i mod 2) + ((i div (2 * Amid)) mod 2)"

definition sf5_gen_sp_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "sf5_gen_sp_idx Amid i = Amid * (i div (4 * Amid)) + ((i div 2) mod Amid)"

definition sf5_gen_cp_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "sf5_gen_cp_idx Amid r s =
     (4 * Amid) * (s div Amid) + (2 * Amid) * (r mod 2) + 2 * (s mod Amid) + (r div 2)"

lemma sf5_gen_cp_ring_id:
  fixes Amid q0 b m a :: nat
  shows "(4 * Amid) * q0 + (2 * Amid) * b + 2 * m + a =
         2 * (Amid * (2 * q0 + b) + m) + a"
  by (simp add: algebra_simps)

lemma sf5_div_4mult_eq:
  fixes i M :: nat
  shows "i div (4 * M) = ((i div 2) div M) div 2"
proof -
  have h4: "4 * M = (2 * M) * 2" by simp
  have "i div (4 * M) = i div ((2 * M) * 2)"
    unfolding h4 ..
  also have "... = (i div (2 * M)) div 2"
    by (rule div_mult2_eq)
  also have "... = ((i div 2) div M) div 2"
    unfolding div_mult2_eq ..
  finally show ?thesis .
qed

theorem sf5_gen_corder_compatible:
  fixes A0 Amid :: nat
  assumes hA0: "0 < A0"
    and hAmid: "0 < Amid"
  shows "sf5_qudit_reg_compatible 2 (A0 * Amid)
           (sf5_gen_ab_idx Amid) (sf5_gen_sp_idx Amid) (sf5_gen_cp_idx Amid)"
proof -
  have h_fwd:
    "\<And>i. i < 2 * 2 * (A0 * Amid) \<Longrightarrow>
       sf5_gen_ab_idx Amid i < 2 * 2
       \<and> sf5_gen_sp_idx Amid i < A0 * Amid
       \<and> sf5_gen_cp_idx Amid (sf5_gen_ab_idx Amid i) (sf5_gen_sp_idx Amid i) = i"
  proof -
    fix i :: nat assume hi: "i < 2 * 2 * (A0 * Amid)"
    let ?a = "i mod 2"
    let ?u1 = "i div 2"
    let ?m = "?u1 mod Amid"
    let ?u2 = "?u1 div Amid"
    let ?b = "?u2 mod 2"
    let ?q0 = "?u2 div 2"

    have ha_lt: "?a < 2" by simp
    have hm_lt: "?m < Amid" using hAmid by simp
    have hb_lt: "?b < 2" by simp
    have h_u2_eq: "i div (2 * Amid) = ?u2"
      by (rule div_mult2_eq)
    have h_q0_eq: "i div (4 * Amid) = ?q0"
      by (rule sf5_div_4mult_eq)
    have h_ab_lt: "sf5_gen_ab_idx Amid i < 2 * 2"
      unfolding sf5_gen_ab_idx_def h_u2_eq using ha_lt hb_lt by linarith

    have hq0_lt: "?q0 < A0"
    proof (rule ccontr)
      assume "\<not> (?q0 < A0)"
      then have h_ge: "A0 \<le> ?q0" by linarith
      have h4A_nn: "(0 :: nat) \<le> 4 * Amid" by simp
      have "A0 * (4 * Amid) \<le> ?q0 * (4 * Amid)"
        by (rule mult_right_mono[OF h_ge h4A_nn])
      also have "... = (i div (4 * Amid)) * (4 * Amid)"
        unfolding h_q0_eq ..
      also have "... \<le> i"
        by simp
      finally show False using hi by linarith
    qed
    have hq0_le: "?q0 + 1 \<le> A0"
      using hq0_lt by linarith
    have hAmid_nn: "(0 :: nat) \<le> Amid"
      by simp
    have h_q0A_le: "(?q0 + 1) * Amid \<le> A0 * Amid"
      by (rule mult_right_mono[OF hq0_le hAmid_nn])
    have "sf5_gen_sp_idx Amid i = Amid * ?q0 + ?m"
      unfolding sf5_gen_sp_idx_def h_q0_eq ..
    also have "... < Amid * ?q0 + Amid"
      using hm_lt by linarith
    also have "... = (?q0 + 1) * Amid"
      by (simp add: algebra_simps)
    also have "... \<le> A0 * Amid"
      by (rule h_q0A_le)
    finally have h_sp_lt: "sf5_gen_sp_idx Amid i < A0 * Amid" .

    have hr_div: "(2 * ?a + ?b) div 2 = ?a"
      by (rule sf5_div_mod_linear(1)[OF hb_lt])
    have hr_mod: "(2 * ?a + ?b) mod 2 = ?b"
      by (rule sf5_div_mod_linear(2)[OF hb_lt])
    have hs_div: "(Amid * ?q0 + ?m) div Amid = ?q0"
      by (rule sf5_div_mod_linear(1)[OF hm_lt])
    have hs_mod: "(Amid * ?q0 + ?m) mod Amid = ?m"
      by (rule sf5_div_mod_linear(2)[OF hm_lt])

    have hu2_rec: "2 * ?q0 + ?b = ?u2" by simp
    have hu1_rec: "Amid * ?u2 + ?m = ?u1" by simp
    have hi_rec: "2 * ?u1 + ?a = i" by simp
    have "(4 * Amid) * ?q0 + (2 * Amid) * ?b + 2 * ?m + ?a =
          2 * (Amid * (2 * ?q0 + ?b) + ?m) + ?a"
      by (rule sf5_gen_cp_ring_id)
    also have "... = i"
      unfolding hu2_rec hu1_rec hi_rec ..
    finally have h_cp_i: "(4 * Amid) * ?q0 + (2 * Amid) * ?b + 2 * ?m + ?a = i" .

    have h_cp_eq: "sf5_gen_cp_idx Amid (sf5_gen_ab_idx Amid i) (sf5_gen_sp_idx Amid i) = i"
      unfolding sf5_gen_cp_idx_def sf5_gen_ab_idx_def sf5_gen_sp_idx_def h_u2_eq h_q0_eq
                hr_div hr_mod hs_div hs_mod
      by (rule h_cp_i)

    show "sf5_gen_ab_idx Amid i < 2 * 2
          \<and> sf5_gen_sp_idx Amid i < A0 * Amid
          \<and> sf5_gen_cp_idx Amid (sf5_gen_ab_idx Amid i) (sf5_gen_sp_idx Amid i) = i"
      using h_ab_lt h_sp_lt h_cp_eq by simp
  qed

  have h_bwd:
    "\<And>r s. \<lbrakk>r < 2 * 2; s < A0 * Amid\<rbrakk> \<Longrightarrow>
       sf5_gen_cp_idx Amid r s < 2 * 2 * (A0 * Amid)
       \<and> sf5_gen_ab_idx Amid (sf5_gen_cp_idx Amid r s) = r
       \<and> sf5_gen_sp_idx Amid (sf5_gen_cp_idx Amid r s) = s"
  proof -
    fix r s :: nat
    assume hr: "r < 2 * 2" and hs: "s < A0 * Amid"
    let ?a = "r div 2"
    let ?b = "r mod 2"
    let ?q0 = "s div Amid"
    let ?m = "s mod Amid"
    let ?i = "sf5_gen_cp_idx Amid r s"

    have ha_lt: "?a < 2"
    proof (rule ccontr)
      assume "\<not> (?a < 2)"
      then have hge: "2 \<le> ?a" by linarith
      have "2 * (2 :: nat) \<le> ?a * 2"
        by (rule mult_right_mono[OF hge]) simp
      also have "... \<le> r" by simp
      finally show False using hr by linarith
    qed
    have hb_lt: "?b < 2" by simp
    have hm_lt: "?m < Amid" using hAmid by simp

    have hq0_lt: "?q0 < A0"
    proof (rule ccontr)
      assume "\<not> (?q0 < A0)"
      then have h_ge: "A0 \<le> ?q0" by linarith
      have hAmid_nn: "(0 :: nat) \<le> Amid" by simp
      have "A0 * Amid \<le> ?q0 * Amid"
        by (rule mult_right_mono[OF h_ge hAmid_nn])
      also have "... \<le> s" by simp
      finally show False using hs by linarith
    qed
    have hq0_le: "?q0 + 1 \<le> A0"
      using hq0_lt by linarith
    have h4A_nn: "(0 :: nat) \<le> 4 * Amid"
      by simp
    have ha_le1: "?a \<le> 1"
      using ha_lt by linarith
    have hb_le1: "?b \<le> 1"
      using hb_lt by linarith
    have h_b_term: "(2 * Amid) * ?b \<le> 2 * Amid"
    proof -
      have "(2 * Amid) * ?b \<le> (2 * Amid) * 1"
        by (rule mult_left_mono[OF hb_le1]) simp
      then show ?thesis by simp
    qed
    have h_ma_term: "2 * ?m + ?a < 2 * Amid"
      using hm_lt ha_le1 by linarith
    have h_q0_4A: "(?q0 + 1) * (4 * Amid) \<le> A0 * (4 * Amid)"
      by (rule mult_right_mono[OF hq0_le h4A_nn])
    have "?i = (4 * Amid) * ?q0 + (2 * Amid) * ?b + (2 * ?m + ?a)"
      unfolding sf5_gen_cp_idx_def by simp
    also have "... < (4 * Amid) * ?q0 + (2 * Amid) + (2 * Amid)"
      using h_b_term h_ma_term by linarith
    also have "... = (?q0 + 1) * (4 * Amid)"
      by (simp add: algebra_simps)
    also have "... \<le> A0 * (4 * Amid)"
      by (rule h_q0_4A)
    also have "... = 2 * 2 * (A0 * Amid)"
      by (simp add: algebra_simps)
    finally have h_i_lt: "?i < 2 * 2 * (A0 * Amid)" .

    have hi_grp: "?i = 2 * (Amid * (2 * ?q0 + ?b) + ?m) + ?a"
      unfolding sf5_gen_cp_idx_def by (rule sf5_gen_cp_ring_id)
    have h_imod2: "?i mod 2 = ?a"
      unfolding hi_grp by (rule sf5_div_mod_linear(2)[OF ha_lt])
    have h_idiv2: "?i div 2 = Amid * (2 * ?q0 + ?b) + ?m"
      unfolding hi_grp by (rule sf5_div_mod_linear(1)[OF ha_lt])
    have h_m_rec: "(?i div 2) mod Amid = ?m"
      unfolding h_idiv2 by (rule sf5_div_mod_linear(2)[OF hm_lt])
    have h_u2_rec: "?i div (2 * Amid) = 2 * ?q0 + ?b"
      unfolding div_mult2_eq h_idiv2 by (rule sf5_div_mod_linear(1)[OF hm_lt])
    have h_b_rec: "(?i div (2 * Amid)) mod 2 = ?b"
      unfolding h_u2_rec by (rule sf5_div_mod_linear(2)[OF hb_lt])
    have h_q0_rec: "?i div (4 * Amid) = ?q0"
      unfolding sf5_div_4mult_eq h_idiv2 sf5_div_mod_linear(1)[OF hm_lt]
      by (rule sf5_div_mod_linear(1)[OF hb_lt])

    have h_ab_rec: "sf5_gen_ab_idx Amid ?i = r"
      unfolding sf5_gen_ab_idx_def h_imod2 h_b_rec by simp
    have h_sp_rec: "sf5_gen_sp_idx Amid ?i = s"
      unfolding sf5_gen_sp_idx_def h_q0_rec h_m_rec by simp

    show "?i < 2 * 2 * (A0 * Amid)
          \<and> sf5_gen_ab_idx Amid ?i = r
          \<and> sf5_gen_sp_idx Amid ?i = s"
      using h_i_lt h_ab_rec h_sp_rec by simp
  qed

  show ?thesis
    unfolding sf5_qudit_reg_compatible_def using h_fwd h_bwd by blast
qed

(* --- CarbonSymnqubits (N=4 Ket & Superposition Psi_4q auf Qubits + Qudits 11 & 33, N=5) --- *)

definition sf5_ket4_qudit_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "sf5_ket4_qudit_idx ds m0 q1 m2 q3 = (4 * ds) * m0 + (2 * ds) * q1 + 2 * m2 + q3"

definition sf5_carbon_protocol_4reg ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> complex) \<Rightarrow> (nat \<Rightarrow> complex)"
where
  "sf5_carbon_protocol_4reg ds b1 b2 Psi =
     sf5_lifted_qudit_protocol 2 (ds * ds)
       (sf5_gen_ab_idx ds) (sf5_gen_sp_idx ds) (sf5_gen_cp_idx ds) b1 b2 Psi"

theorem sf5_carbon_symnqubits_and_qudit_spectators:
  fixes ds m0 m2 m0' m2' m0'' m2'' b1 b2 :: nat
    and alpha beta gamma :: complex
  assumes hm0: "m0 < ds" and hm2: "m2 < ds"
    and hm0': "m0' < ds" and hm2': "m2' < ds"
    and hm0'': "m0'' < ds" and hm2'': "m2'' < ds"
    and hb1: "b1 < 2" and hb2: "b2 < 2"
  shows "sf5_carbon_protocol_4reg 2 1 0 (sf5_ket_vec 10) = sf5_ket_vec 11"
    and "sf5_carbon_protocol_4reg 2 1 0
           (\<lambda>i. alpha * sf5_ket_vec 2 i + beta * sf5_ket_vec 8 i + gamma * sf5_ket_vec 14 i) =
         (\<lambda>i. alpha * sf5_ket_vec 3 i + beta * sf5_ket_vec 9 i)"
    and "sf5_lifted_qudit_protocol 2 8
           (sf5_gen_ab_idx 4) (sf5_gen_sp_idx 4) (sf5_gen_cp_idx 4) 0 1 (sf5_ket_vec 18) =
         sf5_ket_vec 26"
    and "sf5_carbon_protocol_4reg ds b1 b2
           (\<lambda>i. alpha * sf5_ket_vec (sf5_ket4_qudit_idx ds m0 0 m2 0) i
                + beta * sf5_ket_vec (sf5_ket4_qudit_idx ds m0' 0 m2' 0) i
                + gamma * sf5_ket_vec (sf5_ket4_qudit_idx ds m0'' 1 m2'' 0) i) =
         (\<lambda>i. alpha * sf5_ket_vec (sf5_ket4_qudit_idx ds m0 b2 m2 b1) i
              + beta * sf5_ket_vec (sf5_ket4_qudit_idx ds m0' b2 m2' b1) i)"
proof -
  have h2_pos: "(0 :: nat) < 2" and h1_lt2: "(1 :: nat) < 2"
    and h0_lt1: "(0 :: nat) < 1" and h1_lt4: "(1 :: nat) < 2 * 2"
    and h3_lt4: "(3 :: nat) < 2 * 2" and h2_lt4: "(2 :: nat) < 2 * 2"
    by simp_all
  have h_comp2:
    "sf5_qudit_reg_compatible 2 (2 * 2) (sf5_gen_ab_idx 2) (sf5_gen_sp_idx 2) (sf5_gen_cp_idx 2)"
    by (rule sf5_gen_corder_compatible[OF h2_pos h2_pos])
  have h10_ev: "sf5_gen_cp_idx 2 0 3 = 10"
    and h11_ev: "sf5_gen_cp_idx 2 (2 * 1 + 0) 3 = 11"
    and h2_ev: "sf5_gen_cp_idx 2 0 1 = 2"
    and h3_ev: "sf5_gen_cp_idx 2 (2 * 1 + 0) 1 = 3"
    and h8_ev: "sf5_gen_cp_idx 2 0 2 = 8"
    and h9_ev: "sf5_gen_cp_idx 2 (2 * 1 + 0) 2 = 9"
    and h14_ev: "sf5_gen_cp_idx 2 1 3 = 14"
    unfolding sf5_gen_cp_idx_def by simp_all
  have h_k10_raw:
    "sf5_carbon_protocol_4reg 2 1 0 (sf5_ket_vec (sf5_gen_cp_idx 2 0 3)) =
     sf5_ket_vec (sf5_gen_cp_idx 2 (2 * 1 + 0) 3)"
    unfolding sf5_carbon_protocol_4reg_def
    by (rule sf5_unified_qudit_superdense_step1_and_step2(3)[OF h_comp2 h1_lt2 h2_pos h3_lt4])
  show "sf5_carbon_protocol_4reg 2 1 0 (sf5_ket_vec 10) = sf5_ket_vec 11"
    using h_k10_raw unfolding h10_ev h11_ev .

  have h_k2_raw:
    "sf5_carbon_protocol_4reg 2 1 0 (sf5_ket_vec (sf5_gen_cp_idx 2 0 1)) =
     sf5_ket_vec (sf5_gen_cp_idx 2 (2 * 1 + 0) 1)"
    unfolding sf5_carbon_protocol_4reg_def
    by (rule sf5_unified_qudit_superdense_step1_and_step2(3)[OF h_comp2 h1_lt2 h2_pos h1_lt4])
  have h_k2: "sf5_carbon_protocol_4reg 2 1 0 (sf5_ket_vec 2) = sf5_ket_vec 3"
    using h_k2_raw unfolding h2_ev h3_ev .

  have h_k8_raw:
    "sf5_carbon_protocol_4reg 2 1 0 (sf5_ket_vec (sf5_gen_cp_idx 2 0 2)) =
     sf5_ket_vec (sf5_gen_cp_idx 2 (2 * 1 + 0) 2)"
    unfolding sf5_carbon_protocol_4reg_def
    by (rule sf5_unified_qudit_superdense_step1_and_step2(3)[OF h_comp2 h1_lt2 h2_pos h2_lt4])
  have h_k8: "sf5_carbon_protocol_4reg 2 1 0 (sf5_ket_vec 8) = sf5_ket_vec 9"
    using h_k8_raw unfolding h8_ev h9_ev .

  have h_k14_raw:
    "sf5_carbon_protocol_4reg 2 1 0 (sf5_ket_vec (sf5_gen_cp_idx 2 1 3)) = (\<lambda>i. 0)"
    unfolding sf5_carbon_protocol_4reg_def
    by (rule sf5_unified_qudit_superdense_step1_and_step2(4)[OF h_comp2 h1_lt2 h2_pos h0_lt1 h1_lt4 h3_lt4])
  have h_k14: "sf5_carbon_protocol_4reg 2 1 0 (sf5_ket_vec 14) = (\<lambda>i. 0)"
    using h_k14_raw unfolding h14_ev .

  have h_lin_4q:
    "sf5_carbon_protocol_4reg 2 1 0
       (\<lambda>k. alpha * sf5_ket_vec 2 k + beta * sf5_ket_vec 8 k + gamma * sf5_ket_vec 14 k) =
     (\<lambda>i. alpha * sf5_carbon_protocol_4reg 2 1 0 (sf5_ket_vec 2) i
          + beta * sf5_carbon_protocol_4reg 2 1 0 (sf5_ket_vec 8) i
          + gamma * sf5_carbon_protocol_4reg 2 1 0 (sf5_ket_vec 14) i)"
    unfolding sf5_carbon_protocol_4reg_def
    by (rule sf5_lifted_qudit_protocol_linear3[OF h_comp2 h1_lt2 h2_pos])
  show "sf5_carbon_protocol_4reg 2 1 0
          (\<lambda>i. alpha * sf5_ket_vec 2 i + beta * sf5_ket_vec 8 i + gamma * sf5_ket_vec 14 i) =
        (\<lambda>i. alpha * sf5_ket_vec 3 i + beta * sf5_ket_vec 9 i)"
    unfolding h_lin_4q h_k2 h_k8 h_k14 by simp

  have h4_pos: "(0 :: nat) < 4" and h5_lt8: "(5 :: nat) < 8" and h_2x4: "(2 :: nat) * 4 = 8"
    by simp_all
  have h_comp5:
    "sf5_qudit_reg_compatible 2 8 (sf5_gen_ab_idx 4) (sf5_gen_sp_idx 4) (sf5_gen_cp_idx 4)"
    using sf5_gen_corder_compatible[OF h2_pos h4_pos] unfolding h_2x4 .
  have h18_ev: "sf5_gen_cp_idx 4 0 5 = 18"
    and h26_ev: "sf5_gen_cp_idx 4 (2 * 0 + 1) 5 = 26"
    unfolding sf5_gen_cp_idx_def by simp_all
  have h_k18_raw:
    "sf5_lifted_qudit_protocol 2 8
       (sf5_gen_ab_idx 4) (sf5_gen_sp_idx 4) (sf5_gen_cp_idx 4) 0 1
       (sf5_ket_vec (sf5_gen_cp_idx 4 0 5)) =
     sf5_ket_vec (sf5_gen_cp_idx 4 (2 * 0 + 1) 5)"
    by (rule sf5_unified_qudit_superdense_step1_and_step2(3)[OF h_comp5 h2_pos h1_lt2 h5_lt8])
  show "sf5_lifted_qudit_protocol 2 8
          (sf5_gen_ab_idx 4) (sf5_gen_sp_idx 4) (sf5_gen_cp_idx 4) 0 1 (sf5_ket_vec 18) =
        sf5_ket_vec 26"
    using h_k18_raw unfolding h18_ev h26_ev .

  have hds_pos: "0 < ds"
    using hm0 by linarith
  have h_comp_ds:
    "sf5_qudit_reg_compatible 2 (ds * ds)
       (sf5_gen_ab_idx ds) (sf5_gen_sp_idx ds) (sf5_gen_cp_idx ds)"
    by (rule sf5_gen_corder_compatible[OF hds_pos hds_pos])
  have h_sp_bd: "\<And>u v. \<lbrakk>u < ds; v < ds\<rbrakk> \<Longrightarrow> ds * u + v < ds * ds"
    by (rule sf5_pair_idx_bound(1))
  have h_cp_ds:
    "\<And>u v q1 q3. \<lbrakk>u < ds; v < ds; q1 < 2; q3 < 2\<rbrakk> \<Longrightarrow>
       sf5_ket4_qudit_idx ds u q1 v q3 = sf5_gen_cp_idx ds (2 * q3 + q1) (ds * u + v)"
  proof -
    fix u v q1 q3 :: nat
    assume hu: "u < ds" and hv: "v < ds" and hq1: "q1 < 2" and hq3: "q3 < 2"
    show "sf5_ket4_qudit_idx ds u q1 v q3 = sf5_gen_cp_idx ds (2 * q3 + q1) (ds * u + v)"
      unfolding sf5_ket4_qudit_idx_def sf5_gen_cp_idx_def
                sf5_div_mod_linear(1)[OF hv] sf5_div_mod_linear(2)[OF hv]
                sf5_div_mod_linear(1)[OF hq1] sf5_div_mod_linear(2)[OF hq1] ..
  qed
  have h_cp_00:
    "\<And>u v. \<lbrakk>u < ds; v < ds\<rbrakk> \<Longrightarrow>
       sf5_ket4_qudit_idx ds u 0 v 0 = sf5_gen_cp_idx ds 0 (ds * u + v)"
  proof -
    fix u v :: nat assume hu: "u < ds" and hv: "v < ds"
    have "sf5_ket4_qudit_idx ds u 0 v 0 = sf5_gen_cp_idx ds (2 * 0 + 0) (ds * u + v)"
      by (rule h_cp_ds[OF hu hv h2_pos h2_pos])
    also have "... = sf5_gen_cp_idx ds 0 (ds * u + v)"
      by simp
    finally show "sf5_ket4_qudit_idx ds u 0 v 0 = sf5_gen_cp_idx ds 0 (ds * u + v)" .
  qed
  have h_cp_10:
    "\<And>u v. \<lbrakk>u < ds; v < ds\<rbrakk> \<Longrightarrow>
       sf5_ket4_qudit_idx ds u 1 v 0 = sf5_gen_cp_idx ds 1 (ds * u + v)"
  proof -
    fix u v :: nat assume hu: "u < ds" and hv: "v < ds"
    have "sf5_ket4_qudit_idx ds u 1 v 0 = sf5_gen_cp_idx ds (2 * 0 + 1) (ds * u + v)"
      by (rule h_cp_ds[OF hu hv h1_lt2 h2_pos])
    also have "... = sf5_gen_cp_idx ds 1 (ds * u + v)"
      by simp
    finally show "sf5_ket4_qudit_idx ds u 1 v 0 = sf5_gen_cp_idx ds 1 (ds * u + v)" .
  qed
  have hk_a:
    "sf5_carbon_protocol_4reg ds b1 b2 (sf5_ket_vec (sf5_ket4_qudit_idx ds m0 0 m2 0)) =
     sf5_ket_vec (sf5_ket4_qudit_idx ds m0 b2 m2 b1)"
    unfolding sf5_carbon_protocol_4reg_def
              h_cp_00[OF hm0 hm2]
              h_cp_ds[OF hm0 hm2 hb2 hb1]
    by (rule sf5_unified_qudit_superdense_step1_and_step2(3)[OF h_comp_ds hb1 hb2 h_sp_bd[OF hm0 hm2]])
  have hk_b:
    "sf5_carbon_protocol_4reg ds b1 b2 (sf5_ket_vec (sf5_ket4_qudit_idx ds m0' 0 m2' 0)) =
     sf5_ket_vec (sf5_ket4_qudit_idx ds m0' b2 m2' b1)"
    unfolding sf5_carbon_protocol_4reg_def
              h_cp_00[OF hm0' hm2']
              h_cp_ds[OF hm0' hm2' hb2 hb1]
    by (rule sf5_unified_qudit_superdense_step1_and_step2(3)[OF h_comp_ds hb1 hb2 h_sp_bd[OF hm0' hm2']])
  have hk_g:
    "sf5_carbon_protocol_4reg ds b1 b2 (sf5_ket_vec (sf5_ket4_qudit_idx ds m0'' 1 m2'' 0)) = (\<lambda>i. 0)"
    unfolding sf5_carbon_protocol_4reg_def
              h_cp_10[OF hm0'' hm2'']
    by (rule sf5_unified_qudit_superdense_step1_and_step2(4)[OF h_comp_ds hb1 hb2 h0_lt1 h1_lt4 h_sp_bd[OF hm0'' hm2'']])
  have h_lin_ds:
    "sf5_carbon_protocol_4reg ds b1 b2
       (\<lambda>k. alpha * sf5_ket_vec (sf5_ket4_qudit_idx ds m0 0 m2 0) k
            + beta * sf5_ket_vec (sf5_ket4_qudit_idx ds m0' 0 m2' 0) k
            + gamma * sf5_ket_vec (sf5_ket4_qudit_idx ds m0'' 1 m2'' 0) k) =
     (\<lambda>i. alpha * sf5_carbon_protocol_4reg ds b1 b2 (sf5_ket_vec (sf5_ket4_qudit_idx ds m0 0 m2 0)) i
          + beta * sf5_carbon_protocol_4reg ds b1 b2 (sf5_ket_vec (sf5_ket4_qudit_idx ds m0' 0 m2' 0)) i
          + gamma * sf5_carbon_protocol_4reg ds b1 b2 (sf5_ket_vec (sf5_ket4_qudit_idx ds m0'' 1 m2'' 0)) i)"
    unfolding sf5_carbon_protocol_4reg_def
    by (rule sf5_lifted_qudit_protocol_linear3[OF h_comp_ds hb1 hb2])
  show "sf5_carbon_protocol_4reg ds b1 b2
          (\<lambda>i. alpha * sf5_ket_vec (sf5_ket4_qudit_idx ds m0 0 m2 0) i
               + beta * sf5_ket_vec (sf5_ket4_qudit_idx ds m0' 0 m2' 0) i
               + gamma * sf5_ket_vec (sf5_ket4_qudit_idx ds m0'' 1 m2'' 0) i) =
        (\<lambda>i. alpha * sf5_ket_vec (sf5_ket4_qudit_idx ds m0 b2 m2 b1) i
             + beta * sf5_ket_vec (sf5_ket4_qudit_idx ds m0' b2 m2' b1) i)"
    unfolding h_lin_ds hk_a hk_b hk_g by simp
qed

(* --- 10-Register-Fock-/Qudit-Raum (mixed_10_mem) & Teil-6-pure_state_eq-Gesetze --- *)

definition sf5_ten_reg_dim :: "nat \<Rightarrow> nat" where
  "sf5_ten_reg_dim D = 128 * D * D * D"

definition sf5_spec_dim :: "nat \<Rightarrow> nat" where
  "sf5_spec_dim D = 32 * D * D * D"

definition sf5_mid7_dim :: "nat \<Rightarrow> nat" where
  "sf5_mid7_dim D = 16 * D * D * D"

definition sf5_sd10_ab_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "sf5_sd10_ab_idx D i = sf5_gen_ab_idx (sf5_mid7_dim D) i"

definition sf5_sd10_spec_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "sf5_sd10_spec_idx D i = sf5_gen_sp_idx (sf5_mid7_dim D) i"

definition sf5_sd10_compose_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "sf5_sd10_compose_idx D r s = sf5_gen_cp_idx (sf5_mid7_dim D) r s"

definition sf5_mid7_idx ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat"
where
  "sf5_mid7_idx D n2 q3 q4 n5 q6 q7 n8 =
     (((((n2 * 2 + q3) * 2 + q4) * D + n5) * 2 + q6) * 2 + q7) * D + n8"

definition sf5_ket10_flat_idx ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat"
where
  "sf5_ket10_flat_idx D q0 q1 n2 q3 q4 n5 q6 q7 n8 q9 =
     (64 * D * D * D) * q0 + (32 * D * D * D) * q1
     + 2 * sf5_mid7_idx D n2 q3 q4 n5 q6 q7 n8 + q9"

lemma sf5_mid7_dim_mul24:
  fixes D :: nat
  shows "2 * sf5_mid7_dim D = 32 * D * D * D"
    and "4 * sf5_mid7_dim D = 64 * D * D * D"
  unfolding sf5_mid7_dim_def by (simp_all flip: mult.assoc)

lemma sf5_step_mul2_add:
  fixes x B q :: nat
  assumes hx: "x < B"
    and hq: "q < 2"
  shows "x * 2 + q < 2 * B"
  using hx hq by linarith

lemma sf5_step_mulD_add:
  fixes x B D n :: nat
  assumes hx: "x < B"
    and hn: "n < D"
  shows "x * D + n < B * D"
proof -
  have hx_le: "x + 1 \<le> B"
    using hx by linarith
  have hD_nn: "(0 :: nat) \<le> D"
    by simp
  have "x * D + n < x * D + D"
    using hn by linarith
  also have "... = (x + 1) * D"
    by (simp add: algebra_simps)
  also have "... \<le> B * D"
    by (rule mult_right_mono[OF hx_le hD_nn])
  finally show ?thesis .
qed

lemma sf5_mid7_idx_bound:
  fixes D n2 q3 q4 n5 q6 q7 n8 :: nat
  assumes hn2: "n2 < D" and hq3: "q3 < 2" and hq4: "q4 < 2"
    and hn5: "n5 < D" and hq6: "q6 < 2" and hq7: "q7 < 2" and hn8: "n8 < D"
  shows "sf5_mid7_idx D n2 q3 q4 n5 q6 q7 n8 < sf5_mid7_dim D"
proof -
  have h1: "n2 * 2 + q3 < 2 * D"
    by (rule sf5_step_mul2_add[OF hn2 hq3])
  have h2_raw: "(n2 * 2 + q3) * 2 + q4 < 2 * (2 * D)"
    by (rule sf5_step_mul2_add[OF h1 hq4])
  have h2: "(n2 * 2 + q3) * 2 + q4 < 4 * D"
    using h2_raw by (simp flip: mult.assoc)
  have h3: "((n2 * 2 + q3) * 2 + q4) * D + n5 < (4 * D) * D"
    by (rule sf5_step_mulD_add[OF h2 hn5])
  have h4_raw: "(((n2 * 2 + q3) * 2 + q4) * D + n5) * 2 + q6 < 2 * ((4 * D) * D)"
    by (rule sf5_step_mul2_add[OF h3 hq6])
  have h4: "(((n2 * 2 + q3) * 2 + q4) * D + n5) * 2 + q6 < (8 * D) * D"
    using h4_raw by (simp flip: mult.assoc)
  have h5_raw: "((((n2 * 2 + q3) * 2 + q4) * D + n5) * 2 + q6) * 2 + q7 < 2 * ((8 * D) * D)"
    by (rule sf5_step_mul2_add[OF h4 hq7])
  have h5: "((((n2 * 2 + q3) * 2 + q4) * D + n5) * 2 + q6) * 2 + q7 < (16 * D) * D"
    using h5_raw by (simp flip: mult.assoc)
  have h6: "sf5_mid7_idx D n2 q3 q4 n5 q6 q7 n8 < ((16 * D) * D) * D"
    unfolding sf5_mid7_idx_def by (rule sf5_step_mulD_add[OF h5 hn8])
  show ?thesis
    unfolding sf5_mid7_dim_def by (rule h6)
qed

theorem sf5_sd10_fock_compatible_and_ket_witness:
  fixes D b1 b2 :: nat
  assumes hD: "5 \<le> D"
    and hb1: "b1 < 2"
    and hb2: "b2 < 2"
  shows "sf5_qudit_reg_compatible 2 (sf5_spec_dim D)
           (sf5_sd10_ab_idx D) (sf5_sd10_spec_idx D) (sf5_sd10_compose_idx D)"
    and "sf5_lifted_qudit_protocol 2 (sf5_spec_dim D)
           (sf5_sd10_ab_idx D) (sf5_sd10_spec_idx D) (sf5_sd10_compose_idx D) b1 b2
           (sf5_ket_vec (sf5_ket10_flat_idx D 1 0 3 0 1 1 1 0 4 0)) =
         sf5_ket_vec (sf5_ket10_flat_idx D 1 b2 3 0 1 1 1 0 4 b1)"
    and "sf5_ten_reg_dim 5 = 16000 \<and> sf5_ten_reg_dim 7 = 43904
         \<and> sf5_ten_reg_dim 11 = 170368 \<and> sf5_ten_reg_dim 33 = 4599936"
proof -
  have h2_pos: "(0 :: nat) < 2" and h1_lt2: "(1 :: nat) < 2" by simp_all
  have h_m7_pos: "0 < sf5_mid7_dim D"
  proof -
    have "0 < D" using hD by linarith
    then show ?thesis unfolding sf5_mid7_dim_def by simp
  qed
  have h_sp_eq: "sf5_spec_dim D = 2 * sf5_mid7_dim D"
    unfolding sf5_spec_dim_def sf5_mid7_dim_mul24 ..
  show h_comp10:
    "sf5_qudit_reg_compatible 2 (sf5_spec_dim D)
       (sf5_sd10_ab_idx D) (sf5_sd10_spec_idx D) (sf5_sd10_compose_idx D)"
    unfolding sf5_sd10_ab_idx_def sf5_sd10_spec_idx_def sf5_sd10_compose_idx_def h_sp_eq
    by (rule sf5_gen_corder_compatible[OF h2_pos h_m7_pos])

  let ?mid = "sf5_mid7_idx D 3 0 1 1 1 0 4"
  let ?M = "sf5_mid7_dim D"
  let ?s = "?M * 1 + ?mid"
  have h3D: "3 < D" using hD by linarith
  have h1D: "1 < D" using hD by linarith
  have h4D: "4 < D" using hD by linarith
  have h_mid_lt: "?mid < ?M"
    by (rule sf5_mid7_idx_bound[OF h3D h2_pos h1_lt2 h1D h1_lt2 h2_pos h4D])
  have hs_lt: "?s < sf5_spec_dim D"
    unfolding h_sp_eq using h_mid_lt by linarith
  have hs_div_M: "?s div ?M = 1"
    by (rule sf5_div_mod_linear(1)[OF h_mid_lt])
  have hs_mod_M: "?s mod ?M = ?mid"
    by (rule sf5_div_mod_linear(2)[OF h_mid_lt])
  have h_in_eq: "sf5_ket10_flat_idx D 1 0 3 0 1 1 1 0 4 0 = sf5_sd10_compose_idx D 0 ?s"
    unfolding sf5_ket10_flat_idx_def sf5_sd10_compose_idx_def sf5_gen_cp_idx_def
              hs_div_M hs_mod_M sf5_mid7_dim_mul24
    by simp
  have h_out_eq:
    "sf5_ket10_flat_idx D 1 b2 3 0 1 1 1 0 4 b1 = sf5_sd10_compose_idx D (2 * b1 + b2) ?s"
    unfolding sf5_ket10_flat_idx_def sf5_sd10_compose_idx_def sf5_gen_cp_idx_def
              hs_div_M hs_mod_M
              sf5_div_mod_linear(1)[OF hb2] sf5_div_mod_linear(2)[OF hb2]
              sf5_mid7_dim_mul24
    by simp
  show "sf5_lifted_qudit_protocol 2 (sf5_spec_dim D)
          (sf5_sd10_ab_idx D) (sf5_sd10_spec_idx D) (sf5_sd10_compose_idx D) b1 b2
          (sf5_ket_vec (sf5_ket10_flat_idx D 1 0 3 0 1 1 1 0 4 0)) =
        sf5_ket_vec (sf5_ket10_flat_idx D 1 b2 3 0 1 1 1 0 4 b1)"
    unfolding h_in_eq h_out_eq
    by (rule sf5_unified_qudit_superdense_step1_and_step2(3)[OF h_comp10 hb1 hb2 hs_lt])

  show "sf5_ten_reg_dim 5 = 16000 \<and> sf5_ten_reg_dim 7 = 43904
        \<and> sf5_ten_reg_dim 11 = 170368 \<and> sf5_ten_reg_dim 33 = 4599936"
    unfolding sf5_ten_reg_dim_def by simp
qed

(* --- Teil 6 (Registers.Pure_States): split, swap_AB & five_qubit_nested_reorder --- *)

definition sf5_pure_pair_ab ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> complex) \<Rightarrow> (nat \<Rightarrow> complex)"
where
  "sf5_pure_pair_ab D b1 b2 Psi i =
     (if i < sf5_ten_reg_dim D \<and> i mod 2 = b1 \<and> (i div (32 * D * D * D)) mod 2 = b2
      then Psi (sf5_sd10_compose_idx D 0 (sf5_sd10_spec_idx D i))
      else 0)"

definition sf5_pure_alice_single ::
  "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> complex) \<Rightarrow> (nat \<Rightarrow> complex)"
where
  "sf5_pure_alice_single D b1 Psi i =
     (if i < sf5_ten_reg_dim D \<and> i mod 2 = b1 then Psi (2 * (i div 2)) else 0)"

definition sf5_pure_bob_single ::
  "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> complex) \<Rightarrow> (nat \<Rightarrow> complex)"
where
  "sf5_pure_bob_single D b2 Psi i =
     (if i < sf5_ten_reg_dim D \<and> (i div (32 * D * D * D)) mod 2 = b2
      then Psi ((64 * D * D * D) * (i div (64 * D * D * D)) + (i mod (32 * D * D * D)))
      else 0)"

definition sf5_pure_split_ab ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> complex) \<Rightarrow> (nat \<Rightarrow> complex)"
where
  "sf5_pure_split_ab D b1 b2 Psi =
     sf5_pure_alice_single D b1 (sf5_pure_bob_single D b2 Psi)"

definition sf5_pure_swap_ba ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> complex) \<Rightarrow> (nat \<Rightarrow> complex)"
where
  "sf5_pure_swap_ba D b2 b1 Psi i =
     (if i < sf5_ten_reg_dim D \<and> (i div (32 * D * D * D)) mod 2 = b2 \<and> i mod 2 = b1
      then Psi (sf5_sd10_compose_idx D 0 (sf5_sd10_spec_idx D i))
      else 0)"

definition sf5_nested_5q_lhs ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> complex) \<Rightarrow> (nat \<Rightarrow> complex)"
where
  "sf5_nested_5q_lhs b1 q2 b2 Psi i =
     (if i < 32 \<and> (i mod 2 = b1 \<and> ((i div 4) mod 2 = q2 \<and> (i div 8) mod 2 = b2))
      then Psi (16 * (i div 16) + 2 * ((i div 2) mod 2))
      else 0)"

definition sf5_nested_5q_rhs ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> complex) \<Rightarrow> (nat \<Rightarrow> complex)"
where
  "sf5_nested_5q_rhs b2 b1 q2 Psi i =
     (if i < 32 \<and> (((i div 8) mod 2 = b2 \<and> i mod 2 = b1) \<and> (i div 4) mod 2 = q2)
      then Psi (16 * (i div 16) + 2 * ((i div 2) mod 2))
      else 0)"

lemma sf5_double_decomp:
  fixes a M q r :: nat
  assumes "a = M * q + r"
  shows "2 * a = (2 * M) * q + 2 * r"
  using assms by (simp add: algebra_simps)

lemma sf5_even_floor_div_mod:
  fixes i M :: nat
  assumes hM: "0 < M"
  shows "(2 * (i div 2)) div (2 * M) = i div (2 * M)"
    and "(2 * (i div 2)) div (4 * M) = i div (4 * M)"
    and "(2 * (i div 2)) mod (2 * M) = 2 * ((i div 2) mod M)"
proof -
  have "((2 * (i div 2)) div 2) = i div 2"
    by simp
  then show "(2 * (i div 2)) div (2 * M) = i div (2 * M)"
    unfolding div_mult2_eq by simp
  show "(2 * (i div 2)) div (4 * M) = i div (4 * M)"
    unfolding sf5_div_4mult_eq by simp
  let ?a = "i div 2"
  let ?q = "?a div M"
  let ?r = "?a mod M"
  have ha_eq: "?a = M * ?q + ?r"
    by simp
  have hr_lt: "?r < M"
    using hM by simp
  have h2r_lt: "2 * ?r < 2 * M"
    using hr_lt by linarith
  have h2a_eq: "2 * ?a = (2 * M) * ?q + 2 * ?r"
    by (rule sf5_double_decomp[OF ha_eq])
  show "(2 * ?a) mod (2 * M) = 2 * (?a mod M)"
    unfolding h2a_eq by (rule sf5_div_mod_linear(2)[OF h2r_lt])
qed

theorem sf5_part6_pure_state_split_swap_and_5q_nested_reorder:
  fixes D b1 b2 q2 :: nat
    and Psi :: "nat \<Rightarrow> complex"
  assumes hD: "0 < D"
    and hb1: "b1 < 2"
    and hb2: "b2 < 2"
    and hq2: "q2 < 2"
  shows "sf5_pure_pair_ab D b1 b2 Psi = sf5_pure_split_ab D b1 b2 Psi"
    and "sf5_pure_pair_ab D b1 b2 Psi = sf5_pure_swap_ba D b2 b1 Psi"
    and "sf5_nested_5q_lhs b1 q2 b2 Psi = sf5_nested_5q_rhs b2 b1 q2 Psi"
proof -
  let ?M = "sf5_mid7_dim D"
  have hM_pos: "0 < ?M"
    using hD unfolding sf5_mid7_dim_def by simp

  show "sf5_pure_pair_ab D b1 b2 Psi = sf5_pure_split_ab D b1 b2 Psi"
  proof (intro ext)
    fix i :: nat
    show "sf5_pure_pair_ab D b1 b2 Psi i = sf5_pure_split_ab D b1 b2 Psi i"
    proof (cases "i < sf5_ten_reg_dim D")
      case False
      then show ?thesis
        unfolding sf5_pure_pair_ab_def sf5_pure_split_ab_def sf5_pure_alice_single_def
        by simp
    next
      case True
      let ?i0 = "2 * (i div 2)"
      have hi0_le: "?i0 \<le> i" by simp
      have hi0_lt: "?i0 < sf5_ten_reg_dim D"
        using hi0_le True by linarith
      have hi0_div32: "?i0 div (2 * ?M) = i div (2 * ?M)"
        by (rule sf5_even_floor_div_mod(1)[OF hM_pos])
      have hi0_div64: "?i0 div (4 * ?M) = i div (4 * ?M)"
        by (rule sf5_even_floor_div_mod(2)[OF hM_pos])
      have hi0_mod32: "?i0 mod (2 * ?M) = 2 * ((i div 2) mod ?M)"
        by (rule sf5_even_floor_div_mod(3)[OF hM_pos])
      have hm_lt: "(i div 2) mod ?M < ?M"
        using hM_pos by simp
      have h_cp0:
        "sf5_sd10_compose_idx D 0 (sf5_sd10_spec_idx D i) =
         (4 * ?M) * (i div (4 * ?M)) + 2 * ((i div 2) mod ?M)"
        unfolding sf5_sd10_compose_idx_def sf5_sd10_spec_idx_def
                  sf5_gen_cp_idx_def sf5_gen_sp_idx_def
                  sf5_div_mod_linear(1)[OF hm_lt] sf5_div_mod_linear(2)[OF hm_lt]
        by simp
      have h32_eq: "32 * D * D * D = 2 * ?M"
        by (rule sf5_mid7_dim_mul24(1)[symmetric])
      have h64_eq: "64 * D * D * D = 4 * ?M"
        by (rule sf5_mid7_dim_mul24(2)[symmetric])
      show ?thesis
        unfolding sf5_pure_pair_ab_def sf5_pure_split_ab_def
                  sf5_pure_alice_single_def sf5_pure_bob_single_def
                  h_cp0 h32_eq h64_eq hi0_div32 hi0_div64 hi0_mod32
        using True hi0_lt by simp
    qed
  qed

  show "sf5_pure_pair_ab D b1 b2 Psi = sf5_pure_swap_ba D b2 b1 Psi"
  proof (intro ext)
    fix i :: nat
    have hc_eq:
      "(i < sf5_ten_reg_dim D \<and> i mod 2 = b1 \<and> (i div (32 * D * D * D)) mod 2 = b2) \<longleftrightarrow>
       (i < sf5_ten_reg_dim D \<and> (i div (32 * D * D * D)) mod 2 = b2 \<and> i mod 2 = b1)"
      by blast
    show "sf5_pure_pair_ab D b1 b2 Psi i = sf5_pure_swap_ba D b2 b1 Psi i"
      unfolding sf5_pure_pair_ab_def sf5_pure_swap_ba_def hc_eq ..
  qed

  show "sf5_nested_5q_lhs b1 q2 b2 Psi = sf5_nested_5q_rhs b2 b1 q2 Psi"
  proof (intro ext)
    fix i :: nat
    have hc_eq:
      "(i < 32 \<and> (i mod 2 = b1 \<and> ((i div 4) mod 2 = q2 \<and> (i div 8) mod 2 = b2))) \<longleftrightarrow>
       (i < 32 \<and> (((i div 8) mod 2 = b2 \<and> i mod 2 = b1) \<and> (i div 4) mod 2 = q2))"
      by blast
    show "sf5_nested_5q_lhs b1 q2 b2 Psi i = sf5_nested_5q_rhs b2 b1 q2 Psi i"
      unfolding sf5_nested_5q_lhs_def sf5_nested_5q_rhs_def hc_eq ..
  qed
qed

(* --- Fock-/Qudit-Gram-Partialspur: Symmetrie & SOS-Positivitaet --- *)

lemma sf5_sum_lessThan_4:
  fixes g :: "nat \<Rightarrow> real"
  shows "(\<Sum>r<4. g r) = g 0 + g 1 + g 2 + g 3"
proof -
  have h4: "(4 :: nat) = Suc 3"
    and h3: "(3 :: nat) = Suc 2"
    and h2: "(2 :: nat) = Suc 1"
    and h1: "(1 :: nat) = Suc 0"
    by simp_all
  have "(\<Sum>r<4. g r) = (\<Sum>r<3. g r) + g 3"
    unfolding h4 by (rule sum.lessThan_Suc)
  also have "(\<Sum>r<3. g r) = (\<Sum>r<2. g r) + g 2"
    unfolding h3 by (rule sum.lessThan_Suc)
  also have "(\<Sum>r<2. g r) = (\<Sum>r<1. g r) + g 1"
    unfolding h2 by (rule sum.lessThan_Suc)
  also have "(\<Sum>r<1. g r) = g 0"
    unfolding h1 by simp
  finally show ?thesis
    by (simp add: algebra_simps)
qed

definition sf5_fock_gram_ptrace ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real"
where
  "sf5_fock_gram_ptrace S F r c =
     (if r < 4 \<and> c < 4 then (\<Sum>s<S. F r s * F c s) else 0)"

theorem sf5_fock_gram_ptrace_symmetric_and_sos:
  fixes S :: nat and F :: "nat \<Rightarrow> nat \<Rightarrow> real" and x :: "nat \<Rightarrow> real"
  shows "\<And>r c. sf5_fock_gram_ptrace S F r c = sf5_fock_gram_ptrace S F c r"
    and "0 \<le> (\<Sum>r<4. \<Sum>c<4. x r * sf5_fock_gram_ptrace S F r c * x c)"
    and "0 \<le> (\<Sum>r<4. sf5_fock_gram_ptrace S F r r)"
proof -
  show "\<And>r c. sf5_fock_gram_ptrace S F r c = sf5_fock_gram_ptrace S F c r"
    unfolding sf5_fock_gram_ptrace_def by (simp add: mult.commute)

  have h_quad_eq:
    "(\<Sum>r<4. \<Sum>c<4. x r * sf5_fock_gram_ptrace S F r c * x c) =
     (\<Sum>s<S. (x 0 * F 0 s + x 1 * F 1 s + x 2 * F 2 s + x 3 * F 3 s) ^ 2)"
  proof -
    have "(\<Sum>r<4. \<Sum>c<4. x r * sf5_fock_gram_ptrace S F r c * x c) =
          (\<Sum>s<S. x 0 * (F 0 s * F 0 s) * x 0) + (\<Sum>s<S. x 0 * (F 0 s * F 1 s) * x 1)
          + (\<Sum>s<S. x 0 * (F 0 s * F 2 s) * x 2) + (\<Sum>s<S. x 0 * (F 0 s * F 3 s) * x 3)
          + (\<Sum>s<S. x 1 * (F 1 s * F 0 s) * x 0) + (\<Sum>s<S. x 1 * (F 1 s * F 1 s) * x 1)
          + (\<Sum>s<S. x 1 * (F 1 s * F 2 s) * x 2) + (\<Sum>s<S. x 1 * (F 1 s * F 3 s) * x 3)
          + (\<Sum>s<S. x 2 * (F 2 s * F 0 s) * x 0) + (\<Sum>s<S. x 2 * (F 2 s * F 1 s) * x 1)
          + (\<Sum>s<S. x 2 * (F 2 s * F 2 s) * x 2) + (\<Sum>s<S. x 2 * (F 2 s * F 3 s) * x 3)
          + (\<Sum>s<S. x 3 * (F 3 s * F 0 s) * x 0) + (\<Sum>s<S. x 3 * (F 3 s * F 1 s) * x 1)
          + (\<Sum>s<S. x 3 * (F 3 s * F 2 s) * x 2) + (\<Sum>s<S. x 3 * (F 3 s * F 3 s) * x 3)"
      unfolding sf5_sum_lessThan_4 sf5_fock_gram_ptrace_def
      by (simp add: sum_distrib_left sum_distrib_right)
    also have "... =
          (\<Sum>s<S. x 0 * (F 0 s * F 0 s) * x 0 + x 0 * (F 0 s * F 1 s) * x 1
                  + x 0 * (F 0 s * F 2 s) * x 2 + x 0 * (F 0 s * F 3 s) * x 3
                  + x 1 * (F 1 s * F 0 s) * x 0 + x 1 * (F 1 s * F 1 s) * x 1
                  + x 1 * (F 1 s * F 2 s) * x 2 + x 1 * (F 1 s * F 3 s) * x 3
                  + x 2 * (F 2 s * F 0 s) * x 0 + x 2 * (F 2 s * F 1 s) * x 1
                  + x 2 * (F 2 s * F 2 s) * x 2 + x 2 * (F 2 s * F 3 s) * x 3
                  + x 3 * (F 3 s * F 0 s) * x 0 + x 3 * (F 3 s * F 1 s) * x 1
                  + x 3 * (F 3 s * F 2 s) * x 2 + x 3 * (F 3 s * F 3 s) * x 3)"
      by (simp flip: sum.distrib)
    also have "... = (\<Sum>s<S. (x 0 * F 0 s + x 1 * F 1 s + x 2 * F 2 s + x 3 * F 3 s) ^ 2)"
    proof (rule sum.cong[OF refl])
      fix s :: nat
      show "x 0 * (F 0 s * F 0 s) * x 0 + x 0 * (F 0 s * F 1 s) * x 1
            + x 0 * (F 0 s * F 2 s) * x 2 + x 0 * (F 0 s * F 3 s) * x 3
            + x 1 * (F 1 s * F 0 s) * x 0 + x 1 * (F 1 s * F 1 s) * x 1
            + x 1 * (F 1 s * F 2 s) * x 2 + x 1 * (F 1 s * F 3 s) * x 3
            + x 2 * (F 2 s * F 0 s) * x 0 + x 2 * (F 2 s * F 1 s) * x 1
            + x 2 * (F 2 s * F 2 s) * x 2 + x 2 * (F 2 s * F 3 s) * x 3
            + x 3 * (F 3 s * F 0 s) * x 0 + x 3 * (F 3 s * F 1 s) * x 1
            + x 3 * (F 3 s * F 2 s) * x 2 + x 3 * (F 3 s * F 3 s) * x 3 =
            (x 0 * F 0 s + x 1 * F 1 s + x 2 * F 2 s + x 3 * F 3 s) ^ 2"
        by (simp add: power2_eq_square algebra_simps)
    qed
    finally show ?thesis .
  qed
  show "0 \<le> (\<Sum>r<4. \<Sum>c<4. x r * sf5_fock_gram_ptrace S F r c * x c)"
    unfolding h_quad_eq by (rule sum_nonneg) simp

  have h_tr_eq:
    "(\<Sum>r<4. sf5_fock_gram_ptrace S F r r) =
     (\<Sum>s<S. (F 0 s) ^ 2 + (F 1 s) ^ 2 + (F 2 s) ^ 2 + (F 3 s) ^ 2)"
  proof -
    have "(\<Sum>r<4. sf5_fock_gram_ptrace S F r r) =
          (\<Sum>s<S. F 0 s * F 0 s) + (\<Sum>s<S. F 1 s * F 1 s)
          + (\<Sum>s<S. F 2 s * F 2 s) + (\<Sum>s<S. F 3 s * F 3 s)"
      unfolding sf5_sum_lessThan_4 sf5_fock_gram_ptrace_def by simp
    also have "... = (\<Sum>s<S. (F 0 s) ^ 2 + (F 1 s) ^ 2 + (F 2 s) ^ 2 + (F 3 s) ^ 2)"
      by (simp flip: sum.distrib add: power2_eq_square)
    finally show ?thesis .
  qed
  show "0 \<le> (\<Sum>r<4. sf5_fock_gram_ptrace S F r r)"
    unfolding h_tr_eq by (rule sum_nonneg) simp
qed


(* =========================================================================
   3. MACHINE LEARNING I: Z_2-/swap_AB-AEQUIVARIANTES HOLSTERMANN-ReLU-NETZ
      & LEMMA-6.2/6.3-SPINDIODEN-ROTATIONSINVARIANZ GEGEN PHASEN-SKEW
   ========================================================================= *)

definition sf5_relu :: "real \<Rightarrow> real" where
  "sf5_relu x = max 0 x"

lemma sf5_relu_neg:
  fixes u :: real
  assumes "u \<le> 0"
  shows "sf5_relu u = 0"
  using assms unfolding sf5_relu_def by linarith

lemma sf5_relu_pos:
  fixes u :: real
  assumes "0 \<le> u"
  shows "sf5_relu u = u"
  using assms unfolding sf5_relu_def by linarith

definition sf5_reflect_rails :: "(nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real)" where
  "sf5_reflect_rails r k =
     (if k = 0 then - r 0 else if k = 1 then - r 1 else r k)"

lemma sf5_reflect_rails_invol:
  fixes r :: "nat \<Rightarrow> real"
  shows "sf5_reflect_rails (sf5_reflect_rails r) = r"
  by (intro ext) (simp add: sf5_reflect_rails_def)

definition sf5_z2_swap_perm :: "nat \<Rightarrow> nat" where
  "sf5_z2_swap_perm c =
     (if c = 0 then 4
      else if c = 1 then 3
      else if c = 2 then 5
      else if c = 3 then 1
      else if c = 4 then 0
      else if c = 5 then 2
      else c)"

lemma sf5_z2_swap_perm_invol:
  fixes c :: nat
  shows "sf5_z2_swap_perm (sf5_z2_swap_perm c) = c"
    and "c < 6 \<Longrightarrow> sf5_z2_swap_perm c < 6"
proof -
  have h_all: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3 \<or> c = 4 \<or> c = 5 \<or> 6 \<le> c"
    by linarith
  show "sf5_z2_swap_perm (sf5_z2_swap_perm c) = c"
    using h_all
  proof (elim disjE)
    assume "c = 0" then show ?thesis by (simp add: sf5_z2_swap_perm_def)
  next
    assume "c = 1" then show ?thesis by (simp add: sf5_z2_swap_perm_def)
  next
    assume "c = 2" then show ?thesis by (simp add: sf5_z2_swap_perm_def)
  next
    assume "c = 3" then show ?thesis by (simp add: sf5_z2_swap_perm_def)
  next
    assume "c = 4" then show ?thesis by (simp add: sf5_z2_swap_perm_def)
  next
    assume "c = 5" then show ?thesis by (simp add: sf5_z2_swap_perm_def)
  next
    assume "6 \<le> c" then show ?thesis by (simp add: sf5_z2_swap_perm_def)
  qed
  show "c < 6 \<Longrightarrow> sf5_z2_swap_perm c < 6"
  proof -
    assume hc: "c < 6"
    have hc6: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3 \<or> c = 4 \<or> c = 5"
      using hc by linarith
    show "sf5_z2_swap_perm c < 6"
      using hc6
    proof (elim disjE)
      assume "c = 0" then show ?thesis by (simp add: sf5_z2_swap_perm_def)
    next
      assume "c = 1" then show ?thesis by (simp add: sf5_z2_swap_perm_def)
    next
      assume "c = 2" then show ?thesis by (simp add: sf5_z2_swap_perm_def)
    next
      assume "c = 3" then show ?thesis by (simp add: sf5_z2_swap_perm_def)
    next
      assume "c = 4" then show ?thesis by (simp add: sf5_z2_swap_perm_def)
    next
      assume "c = 5" then show ?thesis by (simp add: sf5_z2_swap_perm_def)
    qed
  qed
qed

definition sf5_spindiode_feat8 :: "(nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real)" where
  "sf5_spindiode_feat8 r j =
     (if j = 0 then r 0
      else if j = 1 then r 1
      else if j = 2 then r 2
      else if j = 3 then r 3
      else if j = 4 then (r 0 + r 1) ^ 2
      else if j = 5 then (r 0 - r 1) ^ 2
      else if j = 6 then r 0 * r 1
      else if j = 7 then (r 2) ^ 2
      else 0)"

lemma sf5_spindiode_feat8_45:
  fixes r :: "nat \<Rightarrow> real"
  shows "sf5_spindiode_feat8 r 4 = (r 0 + r 1) ^ 2"
    and "sf5_spindiode_feat8 r 5 = (r 0 - r 1) ^ 2"
  by (simp_all add: sf5_spindiode_feat8_def)

definition sf5_spindiode_rot_energy :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "sf5_spindiode_rot_energy r =
     (1 / 2) * (sf5_spindiode_feat8 r 4 + sf5_spindiode_feat8 r 5)"

definition sf5_skew_rot_rails :: "real \<Rightarrow> real \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real)" where
  "sf5_skew_rot_rails ct st r k =
     (if k = 0 then ct * r 0 - st * r 1
      else if k = 1 then st * r 0 + ct * r 1
      else r k)"

definition sf5_ideal_rails6 :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "sf5_ideal_rails6 c k =
     (if c = 0 then (if k = 0 then 0 else if k = 1 then 1 else if k = 2 then - 1 else if k = 3 then 1 else 0)
      else if c = 1 then (if k = 0 then - 1 else if k = 1 then 0 else if k = 2 then 1 else if k = 3 then 1 else 0)
      else if c = 2 then (if k = 0 then - (1 / 2) else if k = 1 then 1 / 2 else if k = 2 then 0 else if k = 3 then 1 else 0)
      else if c = 3 then (if k = 0 then 1 else if k = 1 then 0 else if k = 2 then 1 else if k = 3 then 1 else 0)
      else if c = 4 then (if k = 0 then 0 else if k = 1 then - 1 else if k = 2 then - 1 else if k = 3 then 1 else 0)
      else if c = 5 then (if k = 0 then 1 / 2 else if k = 1 then - (1 / 2) else if k = 2 then 0 else if k = 3 then 1 else 0)
      else 0)"

lemma sf5_ideal_rails6_01:
  shows "sf5_ideal_rails6 0 0 = 0" and "sf5_ideal_rails6 0 1 = 1"
    and "sf5_ideal_rails6 1 0 = - 1" and "sf5_ideal_rails6 1 1 = 0"
    and "sf5_ideal_rails6 2 0 = - (1 / 2)" and "sf5_ideal_rails6 2 1 = 1 / 2"
    and "sf5_ideal_rails6 3 0 = 1" and "sf5_ideal_rails6 3 1 = 0"
    and "sf5_ideal_rails6 4 0 = 0" and "sf5_ideal_rails6 4 1 = - 1"
    and "sf5_ideal_rails6 5 0 = 1 / 2" and "sf5_ideal_rails6 5 1 = - (1 / 2)"
  by (simp_all add: sf5_ideal_rails6_def)

definition sf5_relu_branch_out ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real)
   \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> real"
where
  "sf5_relu_branch_out H W1 b1 W2 b2 phi c =
     b2 c + (\<Sum>h<H. sf5_relu (b1 h + (\<Sum>j<8. phi j * W1 j h)) * W2 h c)"

definition sf5_equivariant_relu_logits ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real)
   \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> real"
where
  "sf5_equivariant_relu_logits H W1 b1 W2 b2 r c =
     (1 / 2) * (sf5_relu_branch_out H W1 b1 W2 b2 (sf5_spindiode_feat8 r) c
                + sf5_relu_branch_out H W1 b1 W2 b2
                    (sf5_spindiode_feat8 (sf5_reflect_rails r)) (sf5_z2_swap_perm c))"

theorem sf5_spindiode_skew_invariance_and_exact_swap_equivariance:
  fixes ct st :: real
    and r :: "nat \<Rightarrow> real"
    and H :: nat
    and W1 W2 :: "nat \<Rightarrow> nat \<Rightarrow> real"
    and b1 b2 :: "nat \<Rightarrow> real"
    and c :: nat
  shows "sf5_spindiode_rot_energy r = (r 0) ^ 2 + (r 1) ^ 2"
    and "ct ^ 2 + st ^ 2 = 1 \<Longrightarrow>
           sf5_spindiode_rot_energy (sf5_skew_rot_rails ct st r) = (r 0) ^ 2 + (r 1) ^ 2"
    and "ct ^ 2 + st ^ 2 = 1 \<Longrightarrow>
           sf5_spindiode_rot_energy (sf5_skew_rot_rails ct st (sf5_ideal_rails6 0)) = 1
           \<and> sf5_spindiode_rot_energy (sf5_skew_rot_rails ct st (sf5_ideal_rails6 1)) = 1
           \<and> sf5_spindiode_rot_energy (sf5_skew_rot_rails ct st (sf5_ideal_rails6 3)) = 1
           \<and> sf5_spindiode_rot_energy (sf5_skew_rot_rails ct st (sf5_ideal_rails6 4)) = 1
           \<and> sf5_spindiode_rot_energy (sf5_skew_rot_rails ct st (sf5_ideal_rails6 2)) = 1 / 2
           \<and> sf5_spindiode_rot_energy (sf5_skew_rot_rails ct st (sf5_ideal_rails6 5)) = 1 / 2"
    and "(sf5_skew_rot_rails (4 / 5) (3 / 5) (sf5_ideal_rails6 0) 0
          + sf5_skew_rot_rails (4 / 5) (3 / 5) (sf5_ideal_rails6 0) 1) < 1 / 2
         \<and> sf5_spindiode_rot_energy (sf5_skew_rot_rails (4 / 5) (3 / 5) (sf5_ideal_rails6 0)) = 1"
    and "c < 6 \<Longrightarrow> sf5_reflect_rails (sf5_ideal_rails6 c) = sf5_ideal_rails6 (sf5_z2_swap_perm c)"
    and "sf5_equivariant_relu_logits H W1 b1 W2 b2 (sf5_reflect_rails r) c =
         sf5_equivariant_relu_logits H W1 b1 W2 b2 r (sf5_z2_swap_perm c)"
proof -
  have h_en_any: "\<And>u. sf5_spindiode_rot_energy u = (u 0) ^ 2 + (u 1) ^ 2"
    unfolding sf5_spindiode_rot_energy_def sf5_spindiode_feat8_45
    by (simp add: power2_eq_square algebra_simps)

  show "sf5_spindiode_rot_energy r = (r 0) ^ 2 + (r 1) ^ 2"
    by (rule h_en_any)

  have h_rot_gen:
    "\<And>u. ct ^ 2 + st ^ 2 = 1 \<Longrightarrow>
       sf5_spindiode_rot_energy (sf5_skew_rot_rails ct st u) = (u 0) ^ 2 + (u 1) ^ 2"
  proof -
    fix u :: "nat \<Rightarrow> real" assume h_unit: "ct ^ 2 + st ^ 2 = 1"
    have "sf5_spindiode_rot_energy (sf5_skew_rot_rails ct st u) =
          (ct * u 0 - st * u 1) ^ 2 + (st * u 0 + ct * u 1) ^ 2"
      unfolding h_en_any sf5_skew_rot_rails_def by simp
    also have "... = (ct ^ 2 + st ^ 2) * ((u 0) ^ 2 + (u 1) ^ 2)"
      by (simp add: power2_eq_square algebra_simps)
    also have "... = (u 0) ^ 2 + (u 1) ^ 2"
      unfolding h_unit by simp
    finally show "sf5_spindiode_rot_energy (sf5_skew_rot_rails ct st u) = (u 0) ^ 2 + (u 1) ^ 2" .
  qed

  show "ct ^ 2 + st ^ 2 = 1 \<Longrightarrow>
          sf5_spindiode_rot_energy (sf5_skew_rot_rails ct st r) = (r 0) ^ 2 + (r 1) ^ 2"
    by (rule h_rot_gen)

  show "ct ^ 2 + st ^ 2 = 1 \<Longrightarrow>
          sf5_spindiode_rot_energy (sf5_skew_rot_rails ct st (sf5_ideal_rails6 0)) = 1
          \<and> sf5_spindiode_rot_energy (sf5_skew_rot_rails ct st (sf5_ideal_rails6 1)) = 1
          \<and> sf5_spindiode_rot_energy (sf5_skew_rot_rails ct st (sf5_ideal_rails6 3)) = 1
          \<and> sf5_spindiode_rot_energy (sf5_skew_rot_rails ct st (sf5_ideal_rails6 4)) = 1
          \<and> sf5_spindiode_rot_energy (sf5_skew_rot_rails ct st (sf5_ideal_rails6 2)) = 1 / 2
          \<and> sf5_spindiode_rot_energy (sf5_skew_rot_rails ct st (sf5_ideal_rails6 5)) = 1 / 2"
  proof -
    assume hu: "ct ^ 2 + st ^ 2 = 1"
    show ?thesis
      unfolding h_rot_gen[OF hu] sf5_ideal_rails6_01
      by (simp add: power2_eq_square)
  qed

  show "(sf5_skew_rot_rails (4 / 5) (3 / 5) (sf5_ideal_rails6 0) 0
         + sf5_skew_rot_rails (4 / 5) (3 / 5) (sf5_ideal_rails6 0) 1) < 1 / 2
        \<and> sf5_spindiode_rot_energy (sf5_skew_rot_rails (4 / 5) (3 / 5) (sf5_ideal_rails6 0)) = 1"
    unfolding h_en_any sf5_skew_rot_rails_def sf5_ideal_rails6_01
    by (simp add: power2_eq_square)

  show "c < 6 \<Longrightarrow> sf5_reflect_rails (sf5_ideal_rails6 c) = sf5_ideal_rails6 (sf5_z2_swap_perm c)"
  proof -
    assume hc: "c < 6"
    show "sf5_reflect_rails (sf5_ideal_rails6 c) = sf5_ideal_rails6 (sf5_z2_swap_perm c)"
    proof (intro ext)
      fix k :: nat
      have hc6: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3 \<or> c = 4 \<or> c = 5"
        using hc by linarith
      show "sf5_reflect_rails (sf5_ideal_rails6 c) k =
            sf5_ideal_rails6 (sf5_z2_swap_perm c) k"
        using hc6
      proof (elim disjE)
        assume "c = 0" then show ?thesis
          by (simp add: sf5_reflect_rails_def sf5_z2_swap_perm_def sf5_ideal_rails6_def)
      next
        assume "c = 1" then show ?thesis
          by (simp add: sf5_reflect_rails_def sf5_z2_swap_perm_def sf5_ideal_rails6_def)
      next
        assume "c = 2" then show ?thesis
          by (simp add: sf5_reflect_rails_def sf5_z2_swap_perm_def sf5_ideal_rails6_def)
      next
        assume "c = 3" then show ?thesis
          by (simp add: sf5_reflect_rails_def sf5_z2_swap_perm_def sf5_ideal_rails6_def)
      next
        assume "c = 4" then show ?thesis
          by (simp add: sf5_reflect_rails_def sf5_z2_swap_perm_def sf5_ideal_rails6_def)
      next
        assume "c = 5" then show ?thesis
          by (simp add: sf5_reflect_rails_def sf5_z2_swap_perm_def sf5_ideal_rails6_def)
      qed
    qed
  qed

  show "sf5_equivariant_relu_logits H W1 b1 W2 b2 (sf5_reflect_rails r) c =
        sf5_equivariant_relu_logits H W1 b1 W2 b2 r (sf5_z2_swap_perm c)"
    unfolding sf5_equivariant_relu_logits_def
              sf5_reflect_rails_invol
              sf5_z2_swap_perm_invol(1)
    by (simp add: algebra_simps)
qed


(* =========================================================================
   4. MACHINE LEARNING II: GELERNTES 6-REGIONEN-WOOTTERS-ReLU-SPLINE LIVE
      KOMPILIERT VIA JAN HOLSTERMANN THEOREM 1.11 (4x BREITE 3) & THEOREM 1.12
   ========================================================================= *)

definition sf5_wootters_uncal :: "real \<Rightarrow> real" where
  "sf5_wootters_uncal x = sf5_relu ((1 / 2) * (3 * x - 1))"

definition sf5_wootters_pwa_target :: "real \<Rightarrow> real" where
  "sf5_wootters_pwa_target x =
     (if x < 17 / 40 then 0
      else if x < 1953 / 4000 then (21 / 200) * (x - 17 / 40)
      else if x < 609 / 1000 then (5313 / 800000) + (295 / 200) * (x - 1953 / 4000)
      else if x < 1517 / 2000 then (73899 / 400000) + (342 / 200) * (x - 609 / 1000)
      else if x < 1793 / 2000 then (176157 / 400000) + (431 / 200) * (x - 1517 / 2000)
      else (295113 / 400000) + (243 / 100) * (x - 1793 / 2000))"

definition sf5_wootters_thm1_12_4rail :: "real \<Rightarrow> real" where
  "sf5_wootters_thm1_12_4rail x =
     (21 / 200) * sf5_relu (x - 17 / 40)
     + (274 / 200) * sf5_relu (x - 1953 / 4000)
     + (47 / 200) * sf5_relu (x - 609 / 1000)
     + (89 / 200) * sf5_relu (x - 1517 / 2000)
     + (55 / 200) * sf5_relu (x - 1793 / 2000)"

definition sf5_wootters_thm1_11_layer0 :: "real \<Rightarrow> real" where
  "sf5_wootters_thm1_11_layer0 x = 17 / 40 + sf5_relu (x - 17 / 40)"

definition sf5_wootters_thm1_11_layer1 :: "real \<Rightarrow> real" where
  "sf5_wootters_thm1_11_layer1 u =
     1953 / 4000 - (21 / 295) * sf5_relu (1953 / 4000 - u) + sf5_relu (u - 1953 / 4000)"

definition sf5_wootters_thm1_11_layer2 :: "real \<Rightarrow> real" where
  "sf5_wootters_thm1_11_layer2 u =
     609 / 1000 - (295 / 342) * sf5_relu (609 / 1000 - u) + sf5_relu (u - 609 / 1000)"

definition sf5_wootters_thm1_11_layer3 :: "real \<Rightarrow> real" where
  "sf5_wootters_thm1_11_layer3 u =
     176157 / 400000
     - (171 / 100) * sf5_relu (1517 / 2000 - u)
     + (431 / 200) * sf5_relu (u - 1517 / 2000)
     + (11 / 40) * sf5_relu (u - 1793 / 2000)"

definition sf5_wootters_thm1_11_cascade :: "real \<Rightarrow> real" where
  "sf5_wootters_thm1_11_cascade x =
     sf5_wootters_thm1_11_layer3
       (sf5_wootters_thm1_11_layer2
         (sf5_wootters_thm1_11_layer1
           (sf5_wootters_thm1_11_layer0 x)))"

lemma sf5_wootters_interval_0_equiv:
  fixes x :: real
  assumes hx: "x < 17 / 40"
  shows "sf5_wootters_thm1_12_4rail x = sf5_wootters_pwa_target x"
    and "sf5_wootters_thm1_11_cascade x = sf5_wootters_pwa_target x"
proof -
  have hn0: "x - 17 / 40 \<le> 0" using hx by linarith
  have hn1: "x - 1953 / 4000 \<le> 0" using hx by linarith
  have hn2: "x - 609 / 1000 \<le> 0" using hx by linarith
  have hn3: "x - 1517 / 2000 \<le> 0" using hx by linarith
  have hn4: "x - 1793 / 2000 \<le> 0" using hx by linarith
  show "sf5_wootters_thm1_12_4rail x = sf5_wootters_pwa_target x"
    unfolding sf5_wootters_thm1_12_4rail_def sf5_wootters_pwa_target_def
              sf5_relu_neg[OF hn0] sf5_relu_neg[OF hn1] sf5_relu_neg[OF hn2]
              sf5_relu_neg[OF hn3] sf5_relu_neg[OF hn4]
    using hx by simp

  have hu0: "sf5_wootters_thm1_11_layer0 x = 17 / 40"
    unfolding sf5_wootters_thm1_11_layer0_def sf5_relu_neg[OF hn0] by simp
  have hu1: "sf5_wootters_thm1_11_layer1 (17 / 40) = 285411 / 590000"
    unfolding sf5_wootters_thm1_11_layer1_def sf5_relu_def max_def by simp
  have hu2: "sf5_wootters_thm1_11_layer2 (285411 / 590000) = 38073 / 76000"
    unfolding sf5_wootters_thm1_11_layer2_def sf5_relu_def max_def by simp
  have hu3: "sf5_wootters_thm1_11_layer3 (38073 / 76000) = 0"
    unfolding sf5_wootters_thm1_11_layer3_def sf5_relu_def max_def by simp
  show "sf5_wootters_thm1_11_cascade x = sf5_wootters_pwa_target x"
    unfolding sf5_wootters_thm1_11_cascade_def hu0 hu1 hu2 hu3 sf5_wootters_pwa_target_def
    using hx by simp
qed

lemma sf5_sub_nonneg_le:
  fixes c d :: real
  assumes "0 \<le> d"
  shows "c - d \<le> c"
  using assms by linarith

lemma sf5_le_imp_sub_bounds:
  fixes a b :: real
  assumes "a \<le> b"
  shows "0 \<le> b - a"
    and "a - b \<le> 0"
proof -
  show "0 \<le> b - a" using assms by linarith
  show "a - b \<le> 0" using assms by linarith
qed

lemma sf5_shift_to_affine:
  fixes w xk x :: real
  shows "w * (x - xk) = w * x + (- (w * xk))"
  by (simp add: algebra_simps)

lemma sf5_c_plus_shift_to_affine:
  fixes c w xk x :: real
  shows "c + w * (x - xk) = w * x + (c - w * xk)"
  by (simp add: algebra_simps)

lemma sf5_c_minus_x_to_affine:
  fixes c w xk x :: real
  shows "c - w * (xk - x) = w * x + (c - w * xk)"
  by (simp add: algebra_simps)

lemma sf5_c_minus_aff_to_affine:
  fixes c w xk m b x :: real
  shows "c - w * (xk - (m * x + b)) = (w * m) * x + (c - w * (xk - b))"
  by (simp add: algebra_simps)

lemma sf5_affine_add:
  fixes m1 b1 m2 b2 x :: real
  shows "(m1 * x + b1) + (m2 * x + b2) = (m1 + m2) * x + (b1 + b2)"
  by (simp add: algebra_simps)

lemma sf5_wootters_interval_1_equiv:
  fixes x :: real
  assumes hlo: "17 / 40 \<le> x"
    and hhi: "x < 1953 / 4000"
  shows "sf5_wootters_thm1_12_4rail x = sf5_wootters_pwa_target x"
    and "sf5_wootters_thm1_11_cascade x = sf5_wootters_pwa_target x"
proof -
  have hp0: "0 \<le> x - 17 / 40" using hlo hhi by linarith
  have hn1: "x - 1953 / 4000 \<le> 0" using hlo hhi by linarith
  have hn2: "x - 609 / 1000 \<le> 0" using hlo hhi by linarith
  have hn3: "x - 1517 / 2000 \<le> 0" using hlo hhi by linarith
  have hn4: "x - 1793 / 2000 \<le> 0" using hlo hhi by linarith
  have h_tgt: "sf5_wootters_pwa_target x = (21 / 200) * (x - 17 / 40)"
    unfolding sf5_wootters_pwa_target_def using hlo hhi by simp
  show "sf5_wootters_thm1_12_4rail x = sf5_wootters_pwa_target x"
    unfolding sf5_wootters_thm1_12_4rail_def h_tgt
              sf5_relu_pos[OF hp0] sf5_relu_neg[OF hn1] sf5_relu_neg[OF hn2]
              sf5_relu_neg[OF hn3] sf5_relu_neg[OF hn4]
    by simp

  have hk_1953_609: "(1953 / 4000 :: real) \<le> 609 / 1000" by simp
  have hk_609_1517: "(609 / 1000 :: real) \<le> 1517 / 2000" by simp
  have hk_609_1793: "(609 / 1000 :: real) \<le> 1793 / 2000" by simp

  have hu0: "sf5_wootters_thm1_11_layer0 x = x"
    unfolding sf5_wootters_thm1_11_layer0_def sf5_relu_pos[OF hp0] by linarith
  have hp1_l: "0 \<le> 1953 / 4000 - x"
    using hhi by linarith
  let ?u1 = "1953 / 4000 - (21 / 295) * (1953 / 4000 - x)"
  have hu1: "sf5_wootters_thm1_11_layer1 x = ?u1"
    unfolding sf5_wootters_thm1_11_layer1_def sf5_relu_pos[OF hp1_l] sf5_relu_neg[OF hn1]
    by simp
  have h_c21_nn: "(0 :: real) \<le> 21 / 295" by simp
  have h_sub1_nn: "0 \<le> (21 / 295) * (1953 / 4000 - x)"
    by (rule mult_nonneg_nonneg[OF h_c21_nn hp1_l])
  have hu1_le: "?u1 \<le> 1953 / 4000"
    by (rule sf5_sub_nonneg_le[OF h_sub1_nn])
  have hu1_le_609: "?u1 \<le> 609 / 1000"
    by (rule order_trans[OF hu1_le hk_1953_609])
  have hp2_l: "0 \<le> 609 / 1000 - ?u1"
    by (rule sf5_le_imp_sub_bounds(1)[OF hu1_le_609])
  have hn2_r: "?u1 - 609 / 1000 \<le> 0"
    by (rule sf5_le_imp_sub_bounds(2)[OF hu1_le_609])

  let ?u2 = "609 / 1000 - (295 / 342) * (609 / 1000 - ?u1)"
  have hu2: "sf5_wootters_thm1_11_layer2 ?u1 = ?u2"
    unfolding sf5_wootters_thm1_11_layer2_def sf5_relu_pos[OF hp2_l] sf5_relu_neg[OF hn2_r]
    by simp
  have h_c295_nn: "(0 :: real) \<le> 295 / 342" by simp
  have h_sub2_nn: "0 \<le> (295 / 342) * (609 / 1000 - ?u1)"
    by (rule mult_nonneg_nonneg[OF h_c295_nn hp2_l])
  have hu2_le: "?u2 \<le> 609 / 1000"
    by (rule sf5_sub_nonneg_le[OF h_sub2_nn])
  have hu2_le_1517: "?u2 \<le> 1517 / 2000"
    by (rule order_trans[OF hu2_le hk_609_1517])
  have hu2_le_1793: "?u2 \<le> 1793 / 2000"
    by (rule order_trans[OF hu2_le hk_609_1793])
  have hp3_l: "0 \<le> 1517 / 2000 - ?u2"
    by (rule sf5_le_imp_sub_bounds(1)[OF hu2_le_1517])
  have hn3_m: "?u2 - 1517 / 2000 \<le> 0"
    by (rule sf5_le_imp_sub_bounds(2)[OF hu2_le_1517])
  have hn3_r: "?u2 - 1793 / 2000 \<le> 0"
    by (rule sf5_le_imp_sub_bounds(2)[OF hu2_le_1793])

  have hu1_aff: "?u1 = (21 / 295) * x + (1953 / 4000 - (21 / 295) * (1953 / 4000))"
    by (rule sf5_c_minus_x_to_affine)
  have "?u2 = 609 / 1000 - (295 / 342) *
              (609 / 1000 - ((21 / 295) * x + (1953 / 4000 - (21 / 295) * (1953 / 4000))))"
    by (rule arg_cong[where f = "\<lambda>z. 609 / 1000 - (295 / 342) * (609 / 1000 - z)", OF hu1_aff])
  also have "... = ((295 / 342) * (21 / 295)) * x
                   + (609 / 1000 - (295 / 342) * (609 / 1000 - (1953 / 4000 - (21 / 295) * (1953 / 4000))))"
    by (rule sf5_c_minus_aff_to_affine)
  finally have hu2_aff:
    "?u2 = ((295 / 342) * (21 / 295)) * x
           + (609 / 1000 - (295 / 342) * (609 / 1000 - (1953 / 4000 - (21 / 295) * (1953 / 4000))))" .

  have hu3_raw: "sf5_wootters_thm1_11_layer3 ?u2 = 176157 / 400000 - (171 / 100) * (1517 / 2000 - ?u2)"
    unfolding sf5_wootters_thm1_11_layer3_def
              sf5_relu_pos[OF hp3_l] sf5_relu_neg[OF hn3_m] sf5_relu_neg[OF hn3_r]
    by simp
  have h_tgt_aff: "sf5_wootters_pwa_target x = (21 / 200) * x + (- ((21 / 200) * (17 / 40)))"
    unfolding h_tgt by (rule sf5_shift_to_affine)

  have "sf5_wootters_thm1_11_layer3 ?u2 = 176157 / 400000 - (171 / 100) * (1517 / 2000 - ?u2)"
    by (rule hu3_raw)
  also have "... = 176157 / 400000 - (171 / 100) *
                   (1517 / 2000 - (((295 / 342) * (21 / 295)) * x
                    + (609 / 1000 - (295 / 342) * (609 / 1000 - (1953 / 4000 - (21 / 295) * (1953 / 4000))))))"
    by (rule arg_cong[where f = "\<lambda>z. 176157 / 400000 - (171 / 100) * (1517 / 2000 - z)", OF hu2_aff])
  also have "... = ((171 / 100) * ((295 / 342) * (21 / 295))) * x
                   + (176157 / 400000 - (171 / 100) *
                      (1517 / 2000 - (609 / 1000 - (295 / 342) * (609 / 1000 - (1953 / 4000 - (21 / 295) * (1953 / 4000))))))"
    by (rule sf5_c_minus_aff_to_affine)
  also have "... = sf5_wootters_pwa_target x"
    unfolding h_tgt_aff by simp
  finally have hu3: "sf5_wootters_thm1_11_layer3 ?u2 = sf5_wootters_pwa_target x" .

  show "sf5_wootters_thm1_11_cascade x = sf5_wootters_pwa_target x"
    unfolding sf5_wootters_thm1_11_cascade_def hu0 hu1 hu2 hu3 ..
qed

lemma sf5_wootters_interval_2_equiv:
  fixes x :: real
  assumes hlo: "1953 / 4000 \<le> x"
    and hhi: "x < 609 / 1000"
  shows "sf5_wootters_thm1_12_4rail x = sf5_wootters_pwa_target x"
    and "sf5_wootters_thm1_11_cascade x = sf5_wootters_pwa_target x"
proof -
  have hp0: "0 \<le> x - 17 / 40" using hlo hhi by linarith
  have hp1: "0 \<le> x - 1953 / 4000" using hlo hhi by linarith
  have hn1_l: "1953 / 4000 - x \<le> 0" using hlo hhi by linarith
  have hn2: "x - 609 / 1000 \<le> 0" using hlo hhi by linarith
  have hp2_l: "0 \<le> 609 / 1000 - x" using hlo hhi by linarith
  have hn3: "x - 1517 / 2000 \<le> 0" using hlo hhi by linarith
  have hn4: "x - 1793 / 2000 \<le> 0" using hlo hhi by linarith
  have h_tgt: "sf5_wootters_pwa_target x = (5313 / 800000) + (295 / 200) * (x - 1953 / 4000)"
    unfolding sf5_wootters_pwa_target_def using hlo hhi by simp
  have h_tgt_aff:
    "sf5_wootters_pwa_target x = (295 / 200) * x + (5313 / 800000 - (295 / 200) * (1953 / 4000))"
    unfolding h_tgt by (rule sf5_c_plus_shift_to_affine)
  have h_sum_act:
    "sf5_wootters_thm1_12_4rail x =
     (21 / 200) * (x - 17 / 40) + (274 / 200) * (x - 1953 / 4000)"
    unfolding sf5_wootters_thm1_12_4rail_def
              sf5_relu_pos[OF hp0] sf5_relu_pos[OF hp1] sf5_relu_neg[OF hn2]
              sf5_relu_neg[OF hn3] sf5_relu_neg[OF hn4]
    by simp
  have h_sum_aff:
    "sf5_wootters_thm1_12_4rail x =
     (21 / 200 + 274 / 200) * x + (- ((21 / 200) * (17 / 40)) + (- ((274 / 200) * (1953 / 4000))))"
    unfolding h_sum_act sf5_shift_to_affine sf5_affine_add ..
  show "sf5_wootters_thm1_12_4rail x = sf5_wootters_pwa_target x"
    unfolding h_sum_aff h_tgt_aff by simp

  have hk_609_1517: "(609 / 1000 :: real) \<le> 1517 / 2000" by simp
  have hk_609_1793: "(609 / 1000 :: real) \<le> 1793 / 2000" by simp

  have hu0: "sf5_wootters_thm1_11_layer0 x = x"
    unfolding sf5_wootters_thm1_11_layer0_def sf5_relu_pos[OF hp0] by linarith
  have hu1: "sf5_wootters_thm1_11_layer1 x = x"
    unfolding sf5_wootters_thm1_11_layer1_def sf5_relu_neg[OF hn1_l] sf5_relu_pos[OF hp1]
    by linarith
  let ?u2 = "609 / 1000 - (295 / 342) * (609 / 1000 - x)"
  have hu2: "sf5_wootters_thm1_11_layer2 x = ?u2"
    unfolding sf5_wootters_thm1_11_layer2_def sf5_relu_pos[OF hp2_l] sf5_relu_neg[OF hn2]
    by simp
  have h_c295_nn: "(0 :: real) \<le> 295 / 342" by simp
  have h_sub2_nn: "0 \<le> (295 / 342) * (609 / 1000 - x)"
    by (rule mult_nonneg_nonneg[OF h_c295_nn hp2_l])
  have hu2_le: "?u2 \<le> 609 / 1000"
    by (rule sf5_sub_nonneg_le[OF h_sub2_nn])
  have hu2_le_1517: "?u2 \<le> 1517 / 2000"
    by (rule order_trans[OF hu2_le hk_609_1517])
  have hu2_le_1793: "?u2 \<le> 1793 / 2000"
    by (rule order_trans[OF hu2_le hk_609_1793])
  have hp3_l: "0 \<le> 1517 / 2000 - ?u2"
    by (rule sf5_le_imp_sub_bounds(1)[OF hu2_le_1517])
  have hn3_m: "?u2 - 1517 / 2000 \<le> 0"
    by (rule sf5_le_imp_sub_bounds(2)[OF hu2_le_1517])
  have hn3_r: "?u2 - 1793 / 2000 \<le> 0"
    by (rule sf5_le_imp_sub_bounds(2)[OF hu2_le_1793])

  have hu2_aff: "?u2 = (295 / 342) * x + (609 / 1000 - (295 / 342) * (609 / 1000))"
    by (rule sf5_c_minus_x_to_affine)
  have hu3_raw: "sf5_wootters_thm1_11_layer3 ?u2 = 176157 / 400000 - (171 / 100) * (1517 / 2000 - ?u2)"
    unfolding sf5_wootters_thm1_11_layer3_def
              sf5_relu_pos[OF hp3_l] sf5_relu_neg[OF hn3_m] sf5_relu_neg[OF hn3_r]
    by simp

  have "sf5_wootters_thm1_11_layer3 ?u2 = 176157 / 400000 - (171 / 100) * (1517 / 2000 - ?u2)"
    by (rule hu3_raw)
  also have "... = 176157 / 400000 - (171 / 100) *
                   (1517 / 2000 - ((295 / 342) * x + (609 / 1000 - (295 / 342) * (609 / 1000))))"
    by (rule arg_cong[where f = "\<lambda>z. 176157 / 400000 - (171 / 100) * (1517 / 2000 - z)", OF hu2_aff])
  also have "... = ((171 / 100) * (295 / 342)) * x
                   + (176157 / 400000 - (171 / 100) * (1517 / 2000 - (609 / 1000 - (295 / 342) * (609 / 1000))))"
    by (rule sf5_c_minus_aff_to_affine)
  also have "... = sf5_wootters_pwa_target x"
    unfolding h_tgt_aff by simp
  finally have hu3: "sf5_wootters_thm1_11_layer3 ?u2 = sf5_wootters_pwa_target x" .

  show "sf5_wootters_thm1_11_cascade x = sf5_wootters_pwa_target x"
    unfolding sf5_wootters_thm1_11_cascade_def hu0 hu1 hu2 hu3 ..
qed

lemma sf5_wootters_interval_3_equiv:
  fixes x :: real
  assumes hlo: "609 / 1000 \<le> x"
    and hhi: "x < 1517 / 2000"
  shows "sf5_wootters_thm1_12_4rail x = sf5_wootters_pwa_target x"
    and "sf5_wootters_thm1_11_cascade x = sf5_wootters_pwa_target x"
proof -
  have hp0: "0 \<le> x - 17 / 40" using hlo hhi by linarith
  have hp1: "0 \<le> x - 1953 / 4000" using hlo hhi by linarith
  have hn1_l: "1953 / 4000 - x \<le> 0" using hlo hhi by linarith
  have hp2: "0 \<le> x - 609 / 1000" using hlo hhi by linarith
  have hn2_l: "609 / 1000 - x \<le> 0" using hlo hhi by linarith
  have hp3_l: "0 \<le> 1517 / 2000 - x" using hlo hhi by linarith
  have hn3: "x - 1517 / 2000 \<le> 0" using hlo hhi by linarith
  have hn4: "x - 1793 / 2000 \<le> 0" using hlo hhi by linarith
  have h_tgt: "sf5_wootters_pwa_target x = (73899 / 400000) + (342 / 200) * (x - 609 / 1000)"
    unfolding sf5_wootters_pwa_target_def using hlo hhi by simp
  have h_tgt_aff:
    "sf5_wootters_pwa_target x = (342 / 200) * x + (73899 / 400000 - (342 / 200) * (609 / 1000))"
    unfolding h_tgt by (rule sf5_c_plus_shift_to_affine)
  have h_sum_act:
    "sf5_wootters_thm1_12_4rail x =
     (21 / 200) * (x - 17 / 40) + (274 / 200) * (x - 1953 / 4000) + (47 / 200) * (x - 609 / 1000)"
    unfolding sf5_wootters_thm1_12_4rail_def
              sf5_relu_pos[OF hp0] sf5_relu_pos[OF hp1] sf5_relu_pos[OF hp2]
              sf5_relu_neg[OF hn3] sf5_relu_neg[OF hn4]
    by simp
  have h_sum_aff:
    "sf5_wootters_thm1_12_4rail x =
     ((21 / 200 + 274 / 200) + 47 / 200) * x
     + ((- ((21 / 200) * (17 / 40)) + (- ((274 / 200) * (1953 / 4000)))) + (- ((47 / 200) * (609 / 1000))))"
    unfolding h_sum_act sf5_shift_to_affine sf5_affine_add ..
  show "sf5_wootters_thm1_12_4rail x = sf5_wootters_pwa_target x"
    unfolding h_sum_aff h_tgt_aff by simp

  have hu0: "sf5_wootters_thm1_11_layer0 x = x"
    unfolding sf5_wootters_thm1_11_layer0_def sf5_relu_pos[OF hp0] by linarith
  have hu1: "sf5_wootters_thm1_11_layer1 x = x"
    unfolding sf5_wootters_thm1_11_layer1_def sf5_relu_neg[OF hn1_l] sf5_relu_pos[OF hp1]
    by linarith
  have hu2: "sf5_wootters_thm1_11_layer2 x = x"
    unfolding sf5_wootters_thm1_11_layer2_def sf5_relu_neg[OF hn2_l] sf5_relu_pos[OF hp2]
    by linarith
  have hu3_raw: "sf5_wootters_thm1_11_layer3 x = 176157 / 400000 - (171 / 100) * (1517 / 2000 - x)"
    unfolding sf5_wootters_thm1_11_layer3_def
              sf5_relu_pos[OF hp3_l] sf5_relu_neg[OF hn3] sf5_relu_neg[OF hn4]
    by simp
  have hu3: "sf5_wootters_thm1_11_layer3 x = sf5_wootters_pwa_target x"
    unfolding hu3_raw sf5_c_minus_x_to_affine h_tgt_aff
    by simp
  show "sf5_wootters_thm1_11_cascade x = sf5_wootters_pwa_target x"
    unfolding sf5_wootters_thm1_11_cascade_def hu0 hu1 hu2 hu3 ..
qed

lemma sf5_wootters_interval_4_equiv:
  fixes x :: real
  assumes hlo: "1517 / 2000 \<le> x"
    and hhi: "x < 1793 / 2000"
  shows "sf5_wootters_thm1_12_4rail x = sf5_wootters_pwa_target x"
    and "sf5_wootters_thm1_11_cascade x = sf5_wootters_pwa_target x"
proof -
  have hp0: "0 \<le> x - 17 / 40" using hlo hhi by linarith
  have hp1: "0 \<le> x - 1953 / 4000" using hlo hhi by linarith
  have hn1_l: "1953 / 4000 - x \<le> 0" using hlo hhi by linarith
  have hp2: "0 \<le> x - 609 / 1000" using hlo hhi by linarith
  have hn2_l: "609 / 1000 - x \<le> 0" using hlo hhi by linarith
  have hn3_l: "1517 / 2000 - x \<le> 0" using hlo hhi by linarith
  have hp3: "0 \<le> x - 1517 / 2000" using hlo hhi by linarith
  have hn4: "x - 1793 / 2000 \<le> 0" using hlo hhi by linarith
  have h_tgt: "sf5_wootters_pwa_target x = (176157 / 400000) + (431 / 200) * (x - 1517 / 2000)"
    unfolding sf5_wootters_pwa_target_def using hlo hhi by simp
  have h_tgt_aff:
    "sf5_wootters_pwa_target x = (431 / 200) * x + (176157 / 400000 - (431 / 200) * (1517 / 2000))"
    unfolding h_tgt by (rule sf5_c_plus_shift_to_affine)
  have h_sum_act:
    "sf5_wootters_thm1_12_4rail x =
     (21 / 200) * (x - 17 / 40) + (274 / 200) * (x - 1953 / 4000)
     + (47 / 200) * (x - 609 / 1000) + (89 / 200) * (x - 1517 / 2000)"
    unfolding sf5_wootters_thm1_12_4rail_def
              sf5_relu_pos[OF hp0] sf5_relu_pos[OF hp1] sf5_relu_pos[OF hp2]
              sf5_relu_pos[OF hp3] sf5_relu_neg[OF hn4]
    by simp
  have h_sum_aff:
    "sf5_wootters_thm1_12_4rail x =
     (((21 / 200 + 274 / 200) + 47 / 200) + 89 / 200) * x
     + (((- ((21 / 200) * (17 / 40)) + (- ((274 / 200) * (1953 / 4000))))
         + (- ((47 / 200) * (609 / 1000)))) + (- ((89 / 200) * (1517 / 2000))))"
    unfolding h_sum_act sf5_shift_to_affine sf5_affine_add ..
  show "sf5_wootters_thm1_12_4rail x = sf5_wootters_pwa_target x"
    unfolding h_sum_aff h_tgt_aff by simp

  have hu0: "sf5_wootters_thm1_11_layer0 x = x"
    unfolding sf5_wootters_thm1_11_layer0_def sf5_relu_pos[OF hp0] by linarith
  have hu1: "sf5_wootters_thm1_11_layer1 x = x"
    unfolding sf5_wootters_thm1_11_layer1_def sf5_relu_neg[OF hn1_l] sf5_relu_pos[OF hp1]
    by linarith
  have hu2: "sf5_wootters_thm1_11_layer2 x = x"
    unfolding sf5_wootters_thm1_11_layer2_def sf5_relu_neg[OF hn2_l] sf5_relu_pos[OF hp2]
    by linarith
  have hu3: "sf5_wootters_thm1_11_layer3 x = (176157 / 400000) + (431 / 200) * (x - 1517 / 2000)"
    unfolding sf5_wootters_thm1_11_layer3_def
              sf5_relu_neg[OF hn3_l] sf5_relu_pos[OF hp3] sf5_relu_neg[OF hn4]
    by simp
  show "sf5_wootters_thm1_11_cascade x = sf5_wootters_pwa_target x"
    unfolding sf5_wootters_thm1_11_cascade_def hu0 hu1 hu2 hu3 h_tgt ..
qed

lemma sf5_wootters_interval_5_equiv:
  fixes x :: real
  assumes hlo: "1793 / 2000 \<le> x"
  shows "sf5_wootters_thm1_12_4rail x = sf5_wootters_pwa_target x"
    and "sf5_wootters_thm1_11_cascade x = sf5_wootters_pwa_target x"
proof -
  have hp0: "0 \<le> x - 17 / 40" using hlo by linarith
  have hp1: "0 \<le> x - 1953 / 4000" using hlo by linarith
  have hn1_l: "1953 / 4000 - x \<le> 0" using hlo by linarith
  have hp2: "0 \<le> x - 609 / 1000" using hlo by linarith
  have hn2_l: "609 / 1000 - x \<le> 0" using hlo by linarith
  have hn3_l: "1517 / 2000 - x \<le> 0" using hlo by linarith
  have hp3: "0 \<le> x - 1517 / 2000" using hlo by linarith
  have hp4: "0 \<le> x - 1793 / 2000" using hlo by linarith
  have h_tgt: "sf5_wootters_pwa_target x = (295113 / 400000) + (243 / 100) * (x - 1793 / 2000)"
    unfolding sf5_wootters_pwa_target_def using hlo by simp
  have h_tgt_aff:
    "sf5_wootters_pwa_target x = (243 / 100) * x + (295113 / 400000 - (243 / 100) * (1793 / 2000))"
    unfolding h_tgt by (rule sf5_c_plus_shift_to_affine)
  have h_sum_act:
    "sf5_wootters_thm1_12_4rail x =
     (21 / 200) * (x - 17 / 40) + (274 / 200) * (x - 1953 / 4000)
     + (47 / 200) * (x - 609 / 1000) + (89 / 200) * (x - 1517 / 2000)
     + (55 / 200) * (x - 1793 / 2000)"
    unfolding sf5_wootters_thm1_12_4rail_def
              sf5_relu_pos[OF hp0] sf5_relu_pos[OF hp1] sf5_relu_pos[OF hp2]
              sf5_relu_pos[OF hp3] sf5_relu_pos[OF hp4]
    by simp
  have h_sum_aff:
    "sf5_wootters_thm1_12_4rail x =
     ((((21 / 200 + 274 / 200) + 47 / 200) + 89 / 200) + 55 / 200) * x
     + ((((- ((21 / 200) * (17 / 40)) + (- ((274 / 200) * (1953 / 4000))))
          + (- ((47 / 200) * (609 / 1000)))) + (- ((89 / 200) * (1517 / 2000))))
        + (- ((55 / 200) * (1793 / 2000))))"
    unfolding h_sum_act sf5_shift_to_affine sf5_affine_add ..
  show "sf5_wootters_thm1_12_4rail x = sf5_wootters_pwa_target x"
    unfolding h_sum_aff h_tgt_aff by simp

  have hu0: "sf5_wootters_thm1_11_layer0 x = x"
    unfolding sf5_wootters_thm1_11_layer0_def sf5_relu_pos[OF hp0] by linarith
  have hu1: "sf5_wootters_thm1_11_layer1 x = x"
    unfolding sf5_wootters_thm1_11_layer1_def sf5_relu_neg[OF hn1_l] sf5_relu_pos[OF hp1]
    by linarith
  have hu2: "sf5_wootters_thm1_11_layer2 x = x"
    unfolding sf5_wootters_thm1_11_layer2_def sf5_relu_neg[OF hn2_l] sf5_relu_pos[OF hp2]
    by linarith
  have hu3_raw:
    "sf5_wootters_thm1_11_layer3 x =
     (176157 / 400000 + (431 / 200) * (x - 1517 / 2000)) + (11 / 40) * (x - 1793 / 2000)"
    unfolding sf5_wootters_thm1_11_layer3_def
              sf5_relu_neg[OF hn3_l] sf5_relu_pos[OF hp3] sf5_relu_pos[OF hp4]
    by simp
  have h_l3_a:
    "176157 / 400000 + (431 / 200) * (x - 1517 / 2000) =
     (431 / 200) * x + (176157 / 400000 - (431 / 200) * (1517 / 2000))"
    by (rule sf5_c_plus_shift_to_affine)
  have h_l3_b:
    "(11 / 40) * (x - 1793 / 2000) = (11 / 40) * x + (- ((11 / 40) * (1793 / 2000)))"
    by (rule sf5_shift_to_affine)
  have hu3_aff:
    "sf5_wootters_thm1_11_layer3 x =
     (431 / 200 + 11 / 40) * x
     + ((176157 / 400000 - (431 / 200) * (1517 / 2000)) + (- ((11 / 40) * (1793 / 2000))))"
    unfolding hu3_raw h_l3_a h_l3_b sf5_affine_add ..
  have hu3: "sf5_wootters_thm1_11_layer3 x = sf5_wootters_pwa_target x"
    unfolding hu3_aff h_tgt_aff by simp
  show "sf5_wootters_thm1_11_cascade x = sf5_wootters_pwa_target x"
    unfolding sf5_wootters_thm1_11_cascade_def hu0 hu1 hu2 hu3 ..
qed

theorem sf5_learned_wootters_spline_thm1_11_and_1_12_equivalence:
  fixes x :: real
  shows "sf5_wootters_thm1_12_4rail x = sf5_wootters_pwa_target x"
    and "sf5_wootters_thm1_11_cascade x = sf5_wootters_pwa_target x"
    and "sf5_wootters_thm1_12_4rail x = sf5_wootters_thm1_11_cascade x"
    and "x \<le> 17 / 40 \<Longrightarrow> sf5_wootters_thm1_11_cascade x = 0"
    and "\<lbrakk>1 / 3 < x; x \<le> 17 / 40\<rbrakk> \<Longrightarrow>
           0 < sf5_wootters_uncal x \<and> sf5_wootters_thm1_11_cascade x = 0"
proof -
  have h_both:
    "sf5_wootters_thm1_12_4rail x = sf5_wootters_pwa_target x
     \<and> sf5_wootters_thm1_11_cascade x = sf5_wootters_pwa_target x"
  proof (cases "x < 17 / 40")
    case True
    show ?thesis
      by (rule conjI[OF sf5_wootters_interval_0_equiv(1)[OF True]
                        sf5_wootters_interval_0_equiv(2)[OF True]])
  next
    case False
    have hge0: "17 / 40 \<le> x" using False by linarith
    show ?thesis
    proof (cases "x < 1953 / 4000")
      case True
      show ?thesis
        by (rule conjI[OF sf5_wootters_interval_1_equiv(1)[OF hge0 True]
                          sf5_wootters_interval_1_equiv(2)[OF hge0 True]])
    next
      case False
      have hge1: "1953 / 4000 \<le> x" using False by linarith
      show ?thesis
      proof (cases "x < 609 / 1000")
        case True
        show ?thesis
          by (rule conjI[OF sf5_wootters_interval_2_equiv(1)[OF hge1 True]
                            sf5_wootters_interval_2_equiv(2)[OF hge1 True]])
      next
        case False
        have hge2: "609 / 1000 \<le> x" using False by linarith
        show ?thesis
        proof (cases "x < 1517 / 2000")
          case True
          show ?thesis
            by (rule conjI[OF sf5_wootters_interval_3_equiv(1)[OF hge2 True]
                              sf5_wootters_interval_3_equiv(2)[OF hge2 True]])
        next
          case False
          have hge3: "1517 / 2000 \<le> x" using False by linarith
          show ?thesis
          proof (cases "x < 1793 / 2000")
            case True
            show ?thesis
              by (rule conjI[OF sf5_wootters_interval_4_equiv(1)[OF hge3 True]
                                sf5_wootters_interval_4_equiv(2)[OF hge3 True]])
          next
            case False
            have hge4: "1793 / 2000 \<le> x" using False by linarith
            show ?thesis
              by (rule conjI[OF sf5_wootters_interval_5_equiv(1)[OF hge4]
                                sf5_wootters_interval_5_equiv(2)[OF hge4]])
          qed
        qed
      qed
    qed
  qed

  show h12: "sf5_wootters_thm1_12_4rail x = sf5_wootters_pwa_target x"
    by (rule conjunct1[OF h_both])
  show h11: "sf5_wootters_thm1_11_cascade x = sf5_wootters_pwa_target x"
    by (rule conjunct2[OF h_both])
  show h12_eq_11: "sf5_wootters_thm1_12_4rail x = sf5_wootters_thm1_11_cascade x"
    unfolding h12 h11 ..

  show h_dead: "x \<le> 17 / 40 \<Longrightarrow> sf5_wootters_thm1_11_cascade x = 0"
  proof -
    assume hle: "x \<le> 17 / 40"
    have hn0: "x - 17 / 40 \<le> 0" using hle by linarith
    have hn1: "x - 1953 / 4000 \<le> 0" using hle by linarith
    have hn2: "x - 609 / 1000 \<le> 0" using hle by linarith
    have hn3: "x - 1517 / 2000 \<le> 0" using hle by linarith
    have hn4: "x - 1793 / 2000 \<le> 0" using hle by linarith
    have h12_zero: "sf5_wootters_thm1_12_4rail x = 0"
      unfolding sf5_wootters_thm1_12_4rail_def
                sf5_relu_neg[OF hn0] sf5_relu_neg[OF hn1] sf5_relu_neg[OF hn2]
                sf5_relu_neg[OF hn3] sf5_relu_neg[OF hn4]
      by simp
    show "sf5_wootters_thm1_11_cascade x = 0"
      unfolding h12_eq_11[symmetric] by (rule h12_zero)
  qed

  show "\<lbrakk>1 / 3 < x; x \<le> 17 / 40\<rbrakk> \<Longrightarrow>
          0 < sf5_wootters_uncal x \<and> sf5_wootters_thm1_11_cascade x = 0"
  proof -
    assume hgt: "1 / 3 < x" and hle: "x \<le> 17 / 40"
    have h3_pos: "(0 :: real) < 3" by simp
    have "(1 / 3) * 3 < x * 3"
      by (rule mult_strict_right_mono[OF hgt h3_pos])
    then have h3x_gt1: "1 < 3 * x"
      by (simp add: mult.commute)
    have h3x_sub_pos: "0 < 3 * x - 1"
      using h3x_gt1 by linarith
    have h_half_pos: "(0 :: real) < 1 / 2" by simp
    have h_prod_pos: "0 < (1 / 2) * (3 * x - 1)"
      by (rule mult_pos_pos[OF h_half_pos h3x_sub_pos])
    have hp: "0 \<le> (1 / 2) * (3 * x - 1)"
      using h_prod_pos by linarith
    have h_pos: "0 < sf5_wootters_uncal x"
      unfolding sf5_wootters_uncal_def sf5_relu_pos[OF hp]
      by (rule h_prod_pos)
    show "0 < sf5_wootters_uncal x \<and> sf5_wootters_thm1_11_cascade x = 0"
      using h_pos h_dead[OF hle] by simp
  qed
qed


(* =========================================================================
   5. AUTONOME 1-HZ-SUB-MIKROVOLT-BETH-NULL-LASERJUSTAGE & ANNAHMENFREIER
      SCHICHT-3-ENDPUNKT execute_task FUER SESSION Toolbar_Tests
   ========================================================================= *)

definition sf5_dualpol_1hz_noise_sq :: "real \<Rightarrow> real \<Rightarrow> real" where
  "sf5_dualpol_1hz_noise_sq v_hall_nV v_amp_nV = ((v_hall_nV ^ 2) + (v_amp_nV ^ 2)) / 2"

definition sf5_dx_1hz_resolution_limit_sq :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "sf5_dx_1hz_resolution_limit_sq v_hall_nV v_amp_nV k_ane_nV_um =
     sf5_dualpol_1hz_noise_sq v_hall_nV v_amp_nV / (k_ane_nV_um ^ 2)"

definition sf5_beth_spsa_step :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "sf5_beth_spsa_step dx g k_ane eta_p eta_m =
     dx - g * ((k_ane * dx + (1 / 2) * (eta_p + eta_m)) / k_ane)"

theorem sf5_beth_null_1hz_sub_uv_laser_alignment_convergence:
  fixes q_chi s2th dx g k_ane eta_p eta_m eps_n :: real
  assumes hg_pos: "0 < g"
    and hg_le1: "g \<le> 1"
    and hk_pos: "0 < k_ane"
    and hep: "abs eta_p \<le> eps_n"
    and hem: "abs eta_m \<le> eps_n"
  shows "strip_chiral_drive q_chi s2th 1 (- 1) = 0"
    and "sf5_beth_spsa_step dx g k_ane eta_p eta_m =
         (1 - g) * dx - (g / (2 * k_ane)) * (eta_p + eta_m)"
    and "abs (sf5_beth_spsa_step dx g k_ane eta_p eta_m) \<le>
         (1 - g) * abs dx + (g * eps_n) / k_ane"
    and "dx \<noteq> 0 \<Longrightarrow> abs (sf5_beth_spsa_step dx g k_ane 0 0) < abs dx"
    and "sf5_dualpol_1hz_noise_sq (733 / 1000) (11 / 10) < 1
         \<and> sf5_dx_1hz_resolution_limit_sq (733 / 1000) (11 / 10) (67615 / 10000) < (14 / 100) ^ 2"
proof -
  show "strip_chiral_drive q_chi s2th 1 (- 1) = 0"
    unfolding strip_chiral_drive_def qudit_jz_total_def by simp

  have hk_nz: "k_ane \<noteq> 0"
    using hk_pos by linarith
  show h_alg:
    "sf5_beth_spsa_step dx g k_ane eta_p eta_m =
     (1 - g) * dx - (g / (2 * k_ane)) * (eta_p + eta_m)"
    unfolding sf5_beth_spsa_step_def
    using hk_nz by (simp add: field_simps)

  have h1mg_nn: "0 \<le> 1 - g"
    using hg_le1 by linarith
  have h_abs1: "abs ((1 - g) * dx) = (1 - g) * abs dx"
    using h1mg_nn by (simp add: abs_mult)
  have hg2k_pos: "0 < g / (2 * k_ane)"
  proof -
    have "0 < 2 * k_ane" using hk_pos by linarith
    then show ?thesis by (rule divide_pos_pos[OF hg_pos])
  qed
  have h_eta_sum: "abs (eta_p + eta_m) \<le> 2 * eps_n"
    using hep hem by linarith
  have h_abs_g: "abs g = g"
    using hg_pos by simp
  have h_abs_k: "abs k_ane = k_ane"
    using hk_pos by simp
  have h_abs2_eq:
    "abs ((g / (2 * k_ane)) * (eta_p + eta_m)) = (g / (2 * k_ane)) * abs (eta_p + eta_m)"
    by (simp add: abs_mult h_abs_g h_abs_k)
  have hg2k_nn: "0 \<le> g / (2 * k_ane)"
    using hg2k_pos by linarith
  have "(g / (2 * k_ane)) * abs (eta_p + eta_m) \<le> (g / (2 * k_ane)) * (2 * eps_n)"
    by (rule mult_left_mono[OF h_eta_sum hg2k_nn])
  also have "... = (g * eps_n) / k_ane"
    using hk_nz by (simp add: field_simps)
  finally have h_noise_bd: "abs ((g / (2 * k_ane)) * (eta_p + eta_m)) \<le> (g * eps_n) / k_ane"
    unfolding h_abs2_eq .

  have "abs (sf5_beth_spsa_step dx g k_ane eta_p eta_m) \<le>
        abs ((1 - g) * dx) + abs ((g / (2 * k_ane)) * (eta_p + eta_m))"
    unfolding h_alg by linarith
  also have "... \<le> (1 - g) * abs dx + (g * eps_n) / k_ane"
    unfolding h_abs1 using h_noise_bd by linarith
  finally show
    "abs (sf5_beth_spsa_step dx g k_ane eta_p eta_m) \<le>
     (1 - g) * abs dx + (g * eps_n) / k_ane" .

  show "dx \<noteq> 0 \<Longrightarrow> abs (sf5_beth_spsa_step dx g k_ane 0 0) < abs dx"
  proof -
    assume hdx_nz: "dx \<noteq> 0"
    have hdx_pos: "0 < abs dx"
      using hdx_nz by simp
    have h_step0: "sf5_beth_spsa_step dx g k_ane 0 0 = (1 - g) * dx"
      unfolding sf5_beth_spsa_step_def using hk_nz by (simp add: field_simps)
    have h_lt1: "1 - g < 1"
      using hg_pos by linarith
    have "(1 - g) * abs dx < 1 * abs dx"
      by (rule mult_strict_right_mono[OF h_lt1 hdx_pos])
    then show "abs (sf5_beth_spsa_step dx g k_ane 0 0) < abs dx"
      unfolding h_step0 h_abs1 by simp
  qed

  show "sf5_dualpol_1hz_noise_sq (733 / 1000) (11 / 10) < 1
        \<and> sf5_dx_1hz_resolution_limit_sq (733 / 1000) (11 / 10) (67615 / 10000) < (14 / 100) ^ 2"
    unfolding sf5_dx_1hz_resolution_limit_sq_def sf5_dualpol_1hz_noise_sq_def
    by (simp add: power2_eq_square)
qed

(* --- Schicht-3-Register & annahmenfreier Endpunkt execute_task --- *)

record sf5_fock_ml_register =
  sf5_d_co_nm          :: real
  sf5_d_ir_nm          :: real
  sf5_fock_cutoff_d5   :: nat
  sf5_fock_cutoff_d7   :: nat
  sf5_grin_oam_d11     :: nat
  sf5_grin_so_d33      :: nat
  sf5_hall_noise_nV    :: real
  sf5_amp_noise_nV     :: real
  sf5_beth_ane_nV_um   :: real

definition reg_sf5_sputter_0p95nm_fock :: sf5_fock_ml_register where
  "reg_sf5_sputter_0p95nm_fock = \<lparr>
     sf5_d_co_nm        = 19 / 20,
     sf5_d_ir_nm        = 4,
     sf5_fock_cutoff_d5 = 5,
     sf5_fock_cutoff_d7 = 7,
     sf5_grin_oam_d11   = 11,
     sf5_grin_so_d33    = 33,
     sf5_hall_noise_nV  = 733 / 1000,
     sf5_amp_noise_nV   = 11 / 10,
     sf5_beth_ane_nV_um = 67615 / 10000 \<rparr>"

record vertex_sf5_fock_ml_ausgabe =
  out_sf5_dim_fock5        :: nat
  out_sf5_dim_fock7        :: nat
  out_sf5_dim_qudit11      :: nat
  out_sf5_dim_qudit33      :: nat
  out_sf5_bell_rot_inv     :: real
  out_sf5_mix_rot_inv      :: real
  out_sf5_skew_rigid_wso   :: real
  out_sf5_uncal_sep_fp     :: real
  out_sf5_ml_spline_sep    :: real
  out_sf5_1hz_noise_sq     :: real
  out_sf5_1hz_dx_lim_sq    :: real

definition eval_vertex_sf5_fock_ml ::
  "sf5_fock_ml_register \<Rightarrow> vertex_sf5_fock_ml_ausgabe"
where
  "eval_vertex_sf5_fock_ml reg = \<lparr>
     out_sf5_dim_fock5      = sf5_ten_reg_dim (sf5_fock_cutoff_d5 reg),
     out_sf5_dim_fock7      = sf5_ten_reg_dim (sf5_fock_cutoff_d7 reg),
     out_sf5_dim_qudit11    = (sf5_grin_oam_d11 reg) * (sf5_grin_oam_d11 reg),
     out_sf5_dim_qudit33    = (sf5_grin_so_d33 reg) * (sf5_grin_so_d33 reg),
     out_sf5_bell_rot_inv   = sf5_spindiode_rot_energy
                                (sf5_skew_rot_rails (4 / 5) (3 / 5) (sf5_ideal_rails6 0)),
     out_sf5_mix_rot_inv    = sf5_spindiode_rot_energy
                                (sf5_skew_rot_rails (4 / 5) (3 / 5) (sf5_ideal_rails6 2)),
     out_sf5_skew_rigid_wso = sf5_skew_rot_rails (4 / 5) (3 / 5) (sf5_ideal_rails6 0) 0
                              + sf5_skew_rot_rails (4 / 5) (3 / 5) (sf5_ideal_rails6 0) 1,
     out_sf5_uncal_sep_fp   = sf5_wootters_uncal (17 / 40),
     out_sf5_ml_spline_sep  = sf5_wootters_thm1_11_cascade (17 / 40),
     out_sf5_1hz_noise_sq   = sf5_dualpol_1hz_noise_sq
                                (sf5_hall_noise_nV reg) (sf5_amp_noise_nV reg),
     out_sf5_1hz_dx_lim_sq  = sf5_dx_1hz_resolution_limit_sq
                                (sf5_hall_noise_nV reg) (sf5_amp_noise_nV reg)
                                (sf5_beth_ane_nV_um reg) \<rparr>"

definition TOOL_ID :: string where
  "TOOL_ID = ''vertex_superdense_fock_holstermann_ml_0T''"

definition INPUT_VARS :: sf5_fock_ml_register where
  "INPUT_VARS = reg_sf5_sputter_0p95nm_fock"

definition OUTPUT_CERT :: vertex_sf5_fock_ml_ausgabe where
  "OUTPUT_CERT = eval_vertex_sf5_fock_ml INPUT_VARS"

lemma sf5_cert_selectors:
  shows "out_sf5_dim_fock5 OUTPUT_CERT = sf5_ten_reg_dim 5"
    and "out_sf5_dim_fock7 OUTPUT_CERT = sf5_ten_reg_dim 7"
    and "out_sf5_dim_qudit11 OUTPUT_CERT = 11 * 11"
    and "out_sf5_dim_qudit33 OUTPUT_CERT = 33 * 33"
    and "out_sf5_bell_rot_inv OUTPUT_CERT =
         sf5_spindiode_rot_energy (sf5_skew_rot_rails (4 / 5) (3 / 5) (sf5_ideal_rails6 0))"
    and "out_sf5_mix_rot_inv OUTPUT_CERT =
         sf5_spindiode_rot_energy (sf5_skew_rot_rails (4 / 5) (3 / 5) (sf5_ideal_rails6 2))"
    and "out_sf5_skew_rigid_wso OUTPUT_CERT =
         sf5_skew_rot_rails (4 / 5) (3 / 5) (sf5_ideal_rails6 0) 0
         + sf5_skew_rot_rails (4 / 5) (3 / 5) (sf5_ideal_rails6 0) 1"
    and "out_sf5_uncal_sep_fp OUTPUT_CERT = sf5_wootters_uncal (17 / 40)"
    and "out_sf5_ml_spline_sep OUTPUT_CERT = sf5_wootters_thm1_11_cascade (17 / 40)"
    and "out_sf5_1hz_noise_sq OUTPUT_CERT = sf5_dualpol_1hz_noise_sq (733 / 1000) (11 / 10)"
    and "out_sf5_1hz_dx_lim_sq OUTPUT_CERT =
         sf5_dx_1hz_resolution_limit_sq (733 / 1000) (11 / 10) (67615 / 10000)"
  unfolding OUTPUT_CERT_def eval_vertex_sf5_fock_ml_def
            INPUT_VARS_def reg_sf5_sputter_0p95nm_fock_def
  by simp_all

theorem execute_task:
  shows "TOOL_ID = ''vertex_superdense_fock_holstermann_ml_0T''"
    and "sf5_d_co_nm INPUT_VARS = 19 / 20 \<and> sf5_d_ir_nm INPUT_VARS = 4"
    and "out_sf5_dim_fock5 OUTPUT_CERT = 16000
         \<and> out_sf5_dim_fock7 OUTPUT_CERT = 43904
         \<and> out_sf5_dim_qudit11 OUTPUT_CERT = 121
         \<and> out_sf5_dim_qudit33 OUTPUT_CERT = 1089"
    and "out_sf5_bell_rot_inv OUTPUT_CERT = 1
         \<and> out_sf5_mix_rot_inv OUTPUT_CERT = 1 / 2
         \<and> out_sf5_skew_rigid_wso OUTPUT_CERT < 1 / 2"
    and "0 < out_sf5_uncal_sep_fp OUTPUT_CERT
         \<and> out_sf5_ml_spline_sep OUTPUT_CERT = 0"
    and "out_sf5_1hz_noise_sq OUTPUT_CERT < 1
         \<and> out_sf5_1hz_dx_lim_sq OUTPUT_CERT < (14 / 100) ^ 2"
    and "\<And>d c1 c2 r m. \<lbrakk>c1 < d; c2 < d\<rbrakk> \<Longrightarrow>
           sf5_qudit_bob_decode d (sf5_qudit_alice_encode d c1 c2 (sf5_qudit_bell00 d)) r m =
           sf5_qudit_ket2 c1 c2 r m"
    and "\<And>D b1 b2. \<lbrakk>5 \<le> D; b1 < 2; b2 < 2\<rbrakk> \<Longrightarrow>
           sf5_lifted_qudit_protocol 2 (sf5_spec_dim D)
             (sf5_sd10_ab_idx D) (sf5_sd10_spec_idx D) (sf5_sd10_compose_idx D) b1 b2
             (sf5_ket_vec (sf5_ket10_flat_idx D 1 0 3 0 1 1 1 0 4 0)) =
           sf5_ket_vec (sf5_ket10_flat_idx D 1 b2 3 0 1 1 1 0 4 b1)"
    and "\<And>D b1 b2 q2 Psi. \<lbrakk>0 < D; b1 < 2; b2 < 2; q2 < 2\<rbrakk> \<Longrightarrow>
           sf5_pure_pair_ab D b1 b2 Psi = sf5_pure_split_ab D b1 b2 Psi
           \<and> sf5_pure_pair_ab D b1 b2 Psi = sf5_pure_swap_ba D b2 b1 Psi
           \<and> sf5_nested_5q_lhs b1 q2 b2 Psi = sf5_nested_5q_rhs b2 b1 q2 Psi"
    and "\<And>H W1 b1 W2 b2 r c.
           sf5_equivariant_relu_logits H W1 b1 W2 b2 (sf5_reflect_rails r) c =
           sf5_equivariant_relu_logits H W1 b1 W2 b2 r (sf5_z2_swap_perm c)"
    and "\<And>x. sf5_wootters_thm1_12_4rail x = sf5_wootters_pwa_target x
              \<and> sf5_wootters_thm1_11_cascade x = sf5_wootters_pwa_target x"
proof -
  show "TOOL_ID = ''vertex_superdense_fock_holstermann_ml_0T''"
    unfolding TOOL_ID_def ..
  show "sf5_d_co_nm INPUT_VARS = 19 / 20 \<and> sf5_d_ir_nm INPUT_VARS = 4"
    unfolding INPUT_VARS_def reg_sf5_sputter_0p95nm_fock_def by simp
  show "out_sf5_dim_fock5 OUTPUT_CERT = 16000
        \<and> out_sf5_dim_fock7 OUTPUT_CERT = 43904
        \<and> out_sf5_dim_qudit11 OUTPUT_CERT = 121
        \<and> out_sf5_dim_qudit33 OUTPUT_CERT = 1089"
    unfolding sf5_cert_selectors(1,2,3,4) sf5_ten_reg_dim_def by simp
  show "out_sf5_bell_rot_inv OUTPUT_CERT = 1
        \<and> out_sf5_mix_rot_inv OUTPUT_CERT = 1 / 2
        \<and> out_sf5_skew_rigid_wso OUTPUT_CERT < 1 / 2"
    unfolding sf5_cert_selectors(5,6,7)
              sf5_spindiode_rot_energy_def sf5_spindiode_feat8_45
              sf5_skew_rot_rails_def sf5_ideal_rails6_01
    by (simp add: power2_eq_square)
  have h_sp_17_40: "sf5_wootters_thm1_11_cascade (17 / 40) = 0"
    by (rule sf5_learned_wootters_spline_thm1_11_and_1_12_equivalence(4)) simp
  have h_unc_17_40: "0 < sf5_wootters_uncal (17 / 40)"
    unfolding sf5_wootters_uncal_def sf5_relu_def max_def by simp
  show "0 < out_sf5_uncal_sep_fp OUTPUT_CERT
        \<and> out_sf5_ml_spline_sep OUTPUT_CERT = 0"
    unfolding sf5_cert_selectors(8,9)
    using h_unc_17_40 h_sp_17_40 by simp
  show "out_sf5_1hz_noise_sq OUTPUT_CERT < 1
        \<and> out_sf5_1hz_dx_lim_sq OUTPUT_CERT < (14 / 100) ^ 2"
    unfolding sf5_cert_selectors(10,11)
              sf5_dx_1hz_resolution_limit_sq_def sf5_dualpol_1hz_noise_sq_def
    by (simp add: power2_eq_square)
  show "\<And>d c1 c2 r m. \<lbrakk>c1 < d; c2 < d\<rbrakk> \<Longrightarrow>
          sf5_qudit_bob_decode d (sf5_qudit_alice_encode d c1 c2 (sf5_qudit_bell00 d)) r m =
          sf5_qudit_ket2 c1 c2 r m"
    by (rule sf5_qudit_superdense_step1_core)
  show "\<And>D b1 b2. \<lbrakk>5 \<le> D; b1 < 2; b2 < 2\<rbrakk> \<Longrightarrow>
          sf5_lifted_qudit_protocol 2 (sf5_spec_dim D)
            (sf5_sd10_ab_idx D) (sf5_sd10_spec_idx D) (sf5_sd10_compose_idx D) b1 b2
            (sf5_ket_vec (sf5_ket10_flat_idx D 1 0 3 0 1 1 1 0 4 0)) =
          sf5_ket_vec (sf5_ket10_flat_idx D 1 b2 3 0 1 1 1 0 4 b1)"
    by (rule sf5_sd10_fock_compatible_and_ket_witness(2))
  show "\<And>D b1 b2 q2 Psi. \<lbrakk>0 < D; b1 < 2; b2 < 2; q2 < 2\<rbrakk> \<Longrightarrow>
          sf5_pure_pair_ab D b1 b2 Psi = sf5_pure_split_ab D b1 b2 Psi
          \<and> sf5_pure_pair_ab D b1 b2 Psi = sf5_pure_swap_ba D b2 b1 Psi
          \<and> sf5_nested_5q_lhs b1 q2 b2 Psi = sf5_nested_5q_rhs b2 b1 q2 Psi"
  proof -
    fix D b1 b2 q2 :: nat and Psi :: "nat \<Rightarrow> complex"
    assume hD: "0 < D" and hb1: "b1 < 2" and hb2: "b2 < 2" and hq2: "q2 < 2"
    show "sf5_pure_pair_ab D b1 b2 Psi = sf5_pure_split_ab D b1 b2 Psi
          \<and> sf5_pure_pair_ab D b1 b2 Psi = sf5_pure_swap_ba D b2 b1 Psi
          \<and> sf5_nested_5q_lhs b1 q2 b2 Psi = sf5_nested_5q_rhs b2 b1 q2 Psi"
      using sf5_part6_pure_state_split_swap_and_5q_nested_reorder[OF hD hb1 hb2 hq2, of Psi]
      by simp
  qed
  show "\<And>H W1 b1 W2 b2 r c.
          sf5_equivariant_relu_logits H W1 b1 W2 b2 (sf5_reflect_rails r) c =
          sf5_equivariant_relu_logits H W1 b1 W2 b2 r (sf5_z2_swap_perm c)"
    by (rule sf5_spindiode_skew_invariance_and_exact_swap_equivariance(6))
  show "\<And>x. sf5_wootters_thm1_12_4rail x = sf5_wootters_pwa_target x
             \<and> sf5_wootters_thm1_11_cascade x = sf5_wootters_pwa_target x"
  proof -
    fix x :: real
    show "sf5_wootters_thm1_12_4rail x = sf5_wootters_pwa_target x
          \<and> sf5_wootters_thm1_11_cascade x = sf5_wootters_pwa_target x"
      by (rule conjI[OF sf5_learned_wootters_spline_thm1_11_and_1_12_equivalence(1)
                        sf5_learned_wootters_spline_thm1_11_and_1_12_equivalence(2)])
  qed
qed

end
