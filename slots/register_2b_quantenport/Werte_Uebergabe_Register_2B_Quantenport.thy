theory Werte_Uebergabe_Register_2B_Quantenport
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Werte_Uebergabe_Fidelity_Gate
    Drehimpuls_Quantenport_Bridge
    Beth_Qudit_Tomographie_Bridge
begin

(* =========================================================================
   SCHICHT 2: 32x32-REGISTER (CARBONSYMNQUBITS sd_4_1) <-> CPASS TEIL 2B
   <-> PHONONEN-/LANDAUER-DREHIMPULSPORT & SAM/OAM-AUFTEILUNG
   Generiert durch Register_2B_Quantenport_Generator.py (reines 7-Bit-ASCII).
   ========================================================================= *)

(* --- 1. 32x32 <-> 4x4 Register-Reduktion (sd_4_1: Alice=q4/OAM, Bob=q1/SAM) --- *)

type_synonym mat8_real = "nat \<Rightarrow> nat \<Rightarrow> real"
type_synonym mat32_real = "nat \<Rightarrow> nat \<Rightarrow> real"

definition sum8_idx :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "sum8_idx f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7"

definition sum32_idx :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "sum32_idx f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31"

lemma sum32_idx_zero:
  fixes f :: "nat \<Rightarrow> real"
  assumes "\<And>k. f k = 0"
  shows "sum32_idx f = 0"
  unfolding sum32_idx_def using assms by simp

definition mat8_trace :: "mat8_real \<Rightarrow> real" where
  "mat8_trace S = sum8_idx (\<lambda>s. S s s)"

definition sd41_spec8_uniform :: mat8_real where
  "sd41_spec8_uniform s1 s2 = (if s1 < 8 \<and> s1 = s2 then 1 / 8 else 0)"

lemma sd41_spec8_uniform_trace_one:
  "mat8_trace sd41_spec8_uniform = 1"
  unfolding sd41_spec8_uniform_def mat8_trace_def sum8_idx_def by simp

definition mat32_mul :: "mat32_real \<Rightarrow> mat32_real \<Rightarrow> mat32_real" where
  "mat32_mul A B i j = sum32_idx (\<lambda>k. A i k * B k j)"

definition mat32_trace :: "mat32_real \<Rightarrow> real" where
  "mat32_trace A = sum32_idx (\<lambda>i. A i i)"

definition mat32_expect :: "mat32_real \<Rightarrow> mat32_real \<Rightarrow> real" where
  "mat32_expect R32 Op32 = mat32_trace (mat32_mul R32 Op32)"

definition mat32_variance :: "mat32_real \<Rightarrow> mat32_real \<Rightarrow> real" where
  "mat32_variance R32 Op32 = mat32_expect R32 (mat32_mul Op32 Op32) - (mat32_expect R32 Op32) ^ 2"

definition sd41_ab_idx :: "nat \<Rightarrow> nat" where
  "sd41_ab_idx i = 2 * (i mod 2) + ((i div 8) mod 2)"

definition sd41_spec_idx :: "nat \<Rightarrow> nat" where
  "sd41_spec_idx i = 4 * (i div 16) + 2 * ((i div 4) mod 2) + ((i div 2) mod 2)"

definition sd41_compose_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "sd41_compose_idx r s = 16 * (s div 4) + 8 * (r mod 2) + 4 * ((s div 2) mod 2) + 2 * (s mod 2) + (r div 2)"

definition sd41_AB :: "mat4_real \<Rightarrow> mat32_real" where
  "sd41_AB M i j = (if i < 32 \<and> j < 32 \<and> sd41_spec_idx i = sd41_spec_idx j
                    then M (sd41_ab_idx i) (sd41_ab_idx j) else 0)"

definition sd41_prod_state :: "mat4_real \<Rightarrow> mat8_real \<Rightarrow> mat32_real" where
  "sd41_prod_state Rho4 Spec8 i j =
     (if i < 32 \<and> j < 32
      then Rho4 (sd41_ab_idx i) (sd41_ab_idx j) * Spec8 (sd41_spec_idx i) (sd41_spec_idx j)
      else 0)"

definition sd41_ptrace :: "mat32_real \<Rightarrow> mat4_real" where
  "sd41_ptrace R32 r c =
     (if r < 4 \<and> c < 4
      then sum8_idx (\<lambda>s. R32 (sd41_compose_idx r s) (sd41_compose_idx c s))
      else 0)"

lemma sd41_index_bijection_and_ket_step:
  fixes i r s :: nat
  shows "i < 32 \<Longrightarrow> sd41_ab_idx i < 4 \<and> sd41_spec_idx i < 8
                    \<and> sd41_compose_idx (sd41_ab_idx i) (sd41_spec_idx i) = i"
    and "\<lbrakk>r < 4; s < 8\<rbrakk> \<Longrightarrow> sd41_compose_idx r s < 32
                          \<and> sd41_ab_idx (sd41_compose_idx r s) = r
                          \<and> sd41_spec_idx (sd41_compose_idx r s) = s"
    and "sd41_compose_idx 0 5 = 18 \<and> sd41_compose_idx 1 5 = 26"
proof -
  show "i < 32 \<Longrightarrow> sd41_ab_idx i < 4 \<and> sd41_spec_idx i < 8
                   \<and> sd41_compose_idx (sd41_ab_idx i) (sd41_spec_idx i) = i"
  proof -
    assume hi: "i < 32"
    have h_16: "i < 16 \<or> 16 \<le> i" by linarith
    show ?thesis
    proof (rule disjE[OF h_16])
      assume h_lt16: "i < 16"
      have h_08: "i < 8 \<or> 8 \<le> i" by linarith
      show ?thesis
      proof (rule disjE[OF h_08])
        assume "i < 8"
        then have "i = 0 \<or> i = 1 \<or> i = 2 \<or> i = 3 \<or> i = 4 \<or> i = 5 \<or> i = 6 \<or> i = 7"
          by linarith
        then show ?thesis
          by (elim disjE) (simp_all add: sd41_ab_idx_def sd41_spec_idx_def sd41_compose_idx_def)
      next
        assume "8 \<le> i"
        then have "i = 8 \<or> i = 9 \<or> i = 10 \<or> i = 11 \<or> i = 12 \<or> i = 13 \<or> i = 14 \<or> i = 15"
          using h_lt16 by linarith
        then show ?thesis
          by (elim disjE) (simp_all add: sd41_ab_idx_def sd41_spec_idx_def sd41_compose_idx_def)
      qed
    next
      assume h_ge16: "16 \<le> i"
      have h_24: "i < 24 \<or> 24 \<le> i" by linarith
      show ?thesis
      proof (rule disjE[OF h_24])
        assume "i < 24"
        then have "i = 16 \<or> i = 17 \<or> i = 18 \<or> i = 19 \<or> i = 20 \<or> i = 21 \<or> i = 22 \<or> i = 23"
          using h_ge16 by linarith
        then show ?thesis
          by (elim disjE) (simp_all add: sd41_ab_idx_def sd41_spec_idx_def sd41_compose_idx_def)
      next
        assume "24 \<le> i"
        then have "i = 24 \<or> i = 25 \<or> i = 26 \<or> i = 27 \<or> i = 28 \<or> i = 29 \<or> i = 30 \<or> i = 31"
          using hi by linarith
        then show ?thesis
          by (elim disjE) (simp_all add: sd41_ab_idx_def sd41_spec_idx_def sd41_compose_idx_def)
      qed
    qed
  qed
  show "\<lbrakk>r < 4; s < 8\<rbrakk> \<Longrightarrow> sd41_compose_idx r s < 32
                         \<and> sd41_ab_idx (sd41_compose_idx r s) = r
                         \<and> sd41_spec_idx (sd41_compose_idx r s) = s"
  proof -
    assume hr: "r < 4" and hs: "s < 8"
    have hr_c: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using hr by linarith
    have hs_c: "s = 0 \<or> s = 1 \<or> s = 2 \<or> s = 3 \<or> s = 4 \<or> s = 5 \<or> s = 6 \<or> s = 7" using hs by linarith
    show ?thesis
      using hr_c hs_c
      by (elim disjE) (simp_all add: sd41_compose_idx_def sd41_ab_idx_def sd41_spec_idx_def)
  qed
  show "sd41_compose_idx 0 5 = 18 \<and> sd41_compose_idx 1 5 = 26"
    unfolding sd41_compose_idx_def by simp
qed

lemma sum4_idx_cong_lt:
  fixes f g :: "nat \<Rightarrow> real"
  assumes "\<And>r. r < 4 \<Longrightarrow> f r = g r"
  shows "sum4_idx f = sum4_idx g"
  unfolding sum4_idx_def using assms by simp

lemma sum8_idx_cong_lt:
  fixes f g :: "nat \<Rightarrow> real"
  assumes "\<And>s. s < 8 \<Longrightarrow> f s = g s"
  shows "sum8_idx f = sum8_idx g"
  unfolding sum8_idx_def using assms by simp

lemma sum8_idx_delta_left:
  fixes s0 :: nat and val :: real
  assumes hs0: "s0 < 8"
  shows "sum8_idx (\<lambda>s. if s0 = s then val else 0) = val"
proof -
  have hs_c: "s0 = 0 \<or> s0 = 1 \<or> s0 = 2 \<or> s0 = 3 \<or> s0 = 4 \<or> s0 = 5 \<or> s0 = 6 \<or> s0 = 7"
    using hs0 by linarith
  show ?thesis
    using hs_c by (elim disjE) (simp_all add: sum8_idx_def)
qed

lemma sum8_idx_delta_right:
  fixes s0 :: nat and val :: real
  assumes hs0: "s0 < 8"
  shows "sum8_idx (\<lambda>s. if s = s0 then val else 0) = val"
proof -
  have hs_c: "s0 = 0 \<or> s0 = 1 \<or> s0 = 2 \<or> s0 = 3 \<or> s0 = 4 \<or> s0 = 5 \<or> s0 = 6 \<or> s0 = 7"
    using hs0 by linarith
  show ?thesis
    using hs_c by (elim disjE) (simp_all add: sum8_idx_def)
qed

lemma sum32_idx_sd41_rearrange:
  fixes f :: "nat \<Rightarrow> real"
  shows "sum32_idx f = sum4_idx (\<lambda>r. sum8_idx (\<lambda>s. f (sd41_compose_idx r s)))"
proof -
  have e2: "Suc (Suc 0) = (2 :: nat)" by simp
  have e3: "Suc (Suc (Suc 0)) = (3 :: nat)" by simp
  have h2: "f (Suc (Suc 0)) = f 2" unfolding e2 ..
  have h3: "f (Suc (Suc (Suc 0))) = f 3" unfolding e3 ..
  show ?thesis
    unfolding sum32_idx_def sum4_idx_def sum8_idx_def sd41_compose_idx_def
    by (simp add: h2 h3 ac_simps)
qed

lemma sum8_distrib_right:
  fixes f :: "nat \<Rightarrow> real" and x :: real
  shows "sum8_idx f * x = sum8_idx (\<lambda>s. f s * x)"
  unfolding sum8_idx_def by (simp only: distrib_right)

lemma sum8_sum4_swap:
  fixes H :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "sum8_idx (\<lambda>s. sum4_idx (\<lambda>c. H c s)) = sum4_idx (\<lambda>c. sum8_idx (\<lambda>s. H c s))"
  unfolding sum8_idx_def sum4_idx_def
  by (simp only: add.assoc add.commute add.left_commute)

lemma sum4_sum8_fubini_right:
  fixes G :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" and Op :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "sum4_idx (\<lambda>r. sum8_idx (\<lambda>s. sum4_idx (\<lambda>c. G r c s * Op c r)))
         = sum4_idx (\<lambda>r. sum4_idx (\<lambda>c. sum8_idx (\<lambda>s. G r c s) * Op c r))"
  by (simp add: sum8_distrib_right sum8_sum4_swap)

lemma sd41_row_dot_AB:
  fixes R32 :: mat32_real and Op4 :: mat4_real and r s :: nat
  assumes hr: "r < 4" and hs: "s < 8"
  shows "sum32_idx (\<lambda>j. R32 (sd41_compose_idx r s) j * sd41_AB Op4 j (sd41_compose_idx r s))
         = sum4_idx (\<lambda>c. R32 (sd41_compose_idx r s) (sd41_compose_idx c s) * Op4 c r)"
proof -
  have hi: "sd41_compose_idx r s < 32 \<and> sd41_ab_idx (sd41_compose_idx r s) = r
            \<and> sd41_spec_idx (sd41_compose_idx r s) = s"
    by (rule sd41_index_bijection_and_ket_step(2)[OF hr hs])
  have h_prod: "\<And>c sc. \<lbrakk>c < 4; sc < 8\<rbrakk> \<Longrightarrow>
    R32 (sd41_compose_idx r s) (sd41_compose_idx c sc)
    * sd41_AB Op4 (sd41_compose_idx c sc) (sd41_compose_idx r s)
    = (if sc = s then R32 (sd41_compose_idx r s) (sd41_compose_idx c s) * Op4 c r else 0)"
  proof -
    fix c sc :: nat
    assume hc: "c < 4" and hsc: "sc < 8"
    have hj: "sd41_compose_idx c sc < 32 \<and> sd41_ab_idx (sd41_compose_idx c sc) = c
              \<and> sd41_spec_idx (sd41_compose_idx c sc) = sc"
      by (rule sd41_index_bijection_and_ket_step(2)[OF hc hsc])
    show "R32 (sd41_compose_idx r s) (sd41_compose_idx c sc)
          * sd41_AB Op4 (sd41_compose_idx c sc) (sd41_compose_idx r s)
          = (if sc = s then R32 (sd41_compose_idx r s) (sd41_compose_idx c s) * Op4 c r else 0)"
    proof (cases "sc = s")
      case True
      then show ?thesis unfolding sd41_AB_def using hi hj by simp
    next
      case False
      then show ?thesis unfolding sd41_AB_def using hi hj by simp
    qed
  qed
  have "sum32_idx (\<lambda>j. R32 (sd41_compose_idx r s) j * sd41_AB Op4 j (sd41_compose_idx r s))
        = sum4_idx (\<lambda>c. sum8_idx (\<lambda>sc. R32 (sd41_compose_idx r s) (sd41_compose_idx c sc)
                                       * sd41_AB Op4 (sd41_compose_idx c sc) (sd41_compose_idx r s)))"
    by (rule sum32_idx_sd41_rearrange)
  also have "... = sum4_idx (\<lambda>c. sum8_idx (\<lambda>sc.
                     if sc = s then R32 (sd41_compose_idx r s) (sd41_compose_idx c s) * Op4 c r else 0))"
    by (intro sum4_idx_cong_lt sum8_idx_cong_lt h_prod)
  also have "... = sum4_idx (\<lambda>c. R32 (sd41_compose_idx r s) (sd41_compose_idx c s) * Op4 c r)"
    unfolding sum8_idx_delta_right[OF hs] ..
  finally show ?thesis .
qed

lemma sd41_AB_mul:
  fixes M N :: mat4_real
  shows "mat32_mul (sd41_AB M) (sd41_AB N) = sd41_AB (mat4_mul M N)"
proof (rule ext, rule ext)
    fix i j :: nat
    have h_out0: "\<And>k. \<not> (i < 32 \<and> j < 32) \<Longrightarrow> sd41_AB M i k * sd41_AB N k j = 0"
      unfolding sd41_AB_def by auto
    have h_ort0: "\<And>k. sd41_spec_idx i \<noteq> sd41_spec_idx j \<Longrightarrow> sd41_AB M i k * sd41_AB N k j = 0"
      unfolding sd41_AB_def by auto
    show "mat32_mul (sd41_AB M) (sd41_AB N) i j = sd41_AB (mat4_mul M N) i j"
    proof (cases "i < 32 \<and> j < 32")
      case True
      have hi: "i < 32" and hj: "j < 32" using True by simp_all
      have hbi: "sd41_ab_idx i < 4 \<and> sd41_spec_idx i < 8
                 \<and> sd41_compose_idx (sd41_ab_idx i) (sd41_spec_idx i) = i"
        by (rule sd41_index_bijection_and_ket_step(1)[OF hi])
      have hsi: "sd41_spec_idx i < 8" using hbi by simp
      show ?thesis
      proof (cases "sd41_spec_idx i = sd41_spec_idx j")
        case True
        have h_spec_ij: "sd41_spec_idx i = sd41_spec_idx j" by (rule True)
        have hk_eval: "\<And>m s. \<lbrakk>m < 4; s < 8\<rbrakk> \<Longrightarrow>
          sd41_AB M i (sd41_compose_idx m s) * sd41_AB N (sd41_compose_idx m s) j
          = (if sd41_spec_idx i = s then M (sd41_ab_idx i) m * N m (sd41_ab_idx j) else 0)"
        proof -
          fix m s :: nat
          assume hm: "m < 4" and hs: "s < 8"
          have hms: "sd41_compose_idx m s < 32 \<and> sd41_ab_idx (sd41_compose_idx m s) = m
                     \<and> sd41_spec_idx (sd41_compose_idx m s) = s"
            by (rule sd41_index_bijection_and_ket_step(2)[OF hm hs])
          show "sd41_AB M i (sd41_compose_idx m s) * sd41_AB N (sd41_compose_idx m s) j
                = (if sd41_spec_idx i = s then M (sd41_ab_idx i) m * N m (sd41_ab_idx j) else 0)"
          proof (cases "sd41_spec_idx i = s")
            case True
            then show ?thesis unfolding sd41_AB_def using hi hj h_spec_ij hms by simp
          next
            case False
            then show ?thesis unfolding sd41_AB_def using hi hj h_spec_ij hms by simp
          qed
        qed
        have h_rhs: "sd41_AB (mat4_mul M N) i j = mat4_mul M N (sd41_ab_idx i) (sd41_ab_idx j)"
          unfolding sd41_AB_def using hi hj h_spec_ij by simp
        have "mat32_mul (sd41_AB M) (sd41_AB N) i j
              = sum4_idx (\<lambda>m. sum8_idx (\<lambda>s. sd41_AB M i (sd41_compose_idx m s)
                                            * sd41_AB N (sd41_compose_idx m s) j))"
          unfolding mat32_mul_def by (rule sum32_idx_sd41_rearrange)
        also have "... = sum4_idx (\<lambda>m. sum8_idx (\<lambda>s.
                           if sd41_spec_idx i = s then M (sd41_ab_idx i) m * N m (sd41_ab_idx j) else 0))"
          by (intro sum4_idx_cong_lt sum8_idx_cong_lt hk_eval)
        also have "... = sum4_idx (\<lambda>m. M (sd41_ab_idx i) m * N m (sd41_ab_idx j))"
          unfolding sum8_idx_delta_left[OF hsi] ..
        also have "... = sd41_AB (mat4_mul M N) i j"
          unfolding h_rhs mat4_mul_def ..
        finally show ?thesis .
      next
        case False
        have h_ort_k: "\<And>k. sd41_AB M i k * sd41_AB N k j = 0"
          using False h_ort0 by blast
        have h_lhs0: "mat32_mul (sd41_AB M) (sd41_AB N) i j = 0"
          unfolding mat32_mul_def by (rule sum32_idx_zero[OF h_ort_k])
        have h_not_cond: "\<not> (i < 32 \<and> j < 32 \<and> sd41_spec_idx i = sd41_spec_idx j)"
          using False by blast
        have h_rhs0: "sd41_AB (mat4_mul M N) i j = 0"
          unfolding sd41_AB_def by (rule if_not_P[OF h_not_cond])
        show ?thesis unfolding h_lhs0 h_rhs0 ..
      qed
    next
      case False
      have h_out_k: "\<And>k. sd41_AB M i k * sd41_AB N k j = 0"
        using False h_out0 by blast
      have h_lhs0: "mat32_mul (sd41_AB M) (sd41_AB N) i j = 0"
        unfolding mat32_mul_def by (rule sum32_idx_zero[OF h_out_k])
      have h_not_cond: "\<not> (i < 32 \<and> j < 32 \<and> sd41_spec_idx i = sd41_spec_idx j)"
        using False by blast
      have h_rhs0: "sd41_AB (mat4_mul M N) i j = 0"
        unfolding sd41_AB_def by (rule if_not_P[OF h_not_cond])
      show ?thesis unfolding h_lhs0 h_rhs0 ..
    qed
qed

theorem sd41_AB_mul_and_trace_reduction:
  fixes R32 :: mat32_real and Rho4 M N :: mat4_real and Spec8 :: mat8_real
  shows "mat32_mul (sd41_AB M) (sd41_AB N) = sd41_AB (mat4_mul M N)"
    and "mat32_expect R32 (sd41_AB M) = mat4_expect (sd41_ptrace R32) M"
    and "mat32_variance R32 (sd41_AB M) = mat4_variance (sd41_ptrace R32) M"
    and "\<lbrakk>mat8_trace Spec8 = 1; \<And>r c. \<not> (r < 4 \<and> c < 4) \<Longrightarrow> Rho4 r c = 0\<rbrakk>
         \<Longrightarrow> sd41_ptrace (sd41_prod_state Rho4 Spec8) = Rho4"
proof -
  show "mat32_mul (sd41_AB M) (sd41_AB N) = sd41_AB (mat4_mul M N)"
    by (rule sd41_AB_mul)

  have h_exp_any: "\<And>Op :: mat4_real. mat32_expect R32 (sd41_AB Op) = mat4_expect (sd41_ptrace R32) Op"
  proof -
    fix Op :: mat4_real
    have "mat32_expect R32 (sd41_AB Op)
          = sum4_idx (\<lambda>r. sum8_idx (\<lambda>s. sum32_idx (\<lambda>j. R32 (sd41_compose_idx r s) j
                                                         * sd41_AB Op j (sd41_compose_idx r s))))"
      unfolding mat32_expect_def mat32_trace_def mat32_mul_def
      by (rule sum32_idx_sd41_rearrange)
    also have "... = sum4_idx (\<lambda>r. sum8_idx (\<lambda>s. sum4_idx (\<lambda>c.
                       R32 (sd41_compose_idx r s) (sd41_compose_idx c s) * Op c r)))"
      by (intro sum4_idx_cong_lt sum8_idx_cong_lt sd41_row_dot_AB)
    also have "... = sum4_idx (\<lambda>r. sum4_idx (\<lambda>c.
                       sum8_idx (\<lambda>s. R32 (sd41_compose_idx r s) (sd41_compose_idx c s)) * Op c r))"
      by (rule sum4_sum8_fubini_right)
    also have "... = mat4_expect (sd41_ptrace R32) Op"
      unfolding mat4_expect_def mat4_trace_def mat4_mul_def sd41_ptrace_def sum4_idx_def by simp
    finally show "mat32_expect R32 (sd41_AB Op) = mat4_expect (sd41_ptrace R32) Op" .
  qed

  show "mat32_expect R32 (sd41_AB M) = mat4_expect (sd41_ptrace R32) M"
    by (rule h_exp_any)

  show "mat32_variance R32 (sd41_AB M) = mat4_variance (sd41_ptrace R32) M"
    unfolding mat32_variance_def mat4_variance_def sd41_AB_mul h_exp_any ..

  show "\<lbrakk>mat8_trace Spec8 = 1; \<And>r c. \<not> (r < 4 \<and> c < 4) \<Longrightarrow> Rho4 r c = 0\<rbrakk>
        \<Longrightarrow> sd41_ptrace (sd41_prod_state Rho4 Spec8) = Rho4"
  proof (rule ext, rule ext)
    fix r c :: nat
    assume h_tr1: "mat8_trace Spec8 = 1"
      and h_out: "\<And>ra ca. \<not> (ra < 4 \<and> ca < 4) \<Longrightarrow> Rho4 ra ca = 0"
    show "sd41_ptrace (sd41_prod_state Rho4 Spec8) r c = Rho4 r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r < 4" and hc: "c < 4" using True by simp_all
      have h_cell: "\<And>s. s < 8 \<Longrightarrow>
        sd41_prod_state Rho4 Spec8 (sd41_compose_idx r s) (sd41_compose_idx c s) = Rho4 r c * Spec8 s s"
      proof -
        fix s :: nat
        assume hs: "s < 8"
        have hrs: "sd41_compose_idx r s < 32 \<and> sd41_ab_idx (sd41_compose_idx r s) = r
                   \<and> sd41_spec_idx (sd41_compose_idx r s) = s"
          by (rule sd41_index_bijection_and_ket_step(2)[OF hr hs])
        have hcs: "sd41_compose_idx c s < 32 \<and> sd41_ab_idx (sd41_compose_idx c s) = c
                   \<and> sd41_spec_idx (sd41_compose_idx c s) = s"
          by (rule sd41_index_bijection_and_ket_step(2)[OF hc hs])
        show "sd41_prod_state Rho4 Spec8 (sd41_compose_idx r s) (sd41_compose_idx c s)
              = Rho4 r c * Spec8 s s"
          unfolding sd41_prod_state_def using hrs hcs by simp
      qed
      have h_fac: "sum8_idx (\<lambda>s. Rho4 r c * Spec8 s s) = Rho4 r c * mat8_trace Spec8"
        unfolding mat8_trace_def sum8_idx_def by (simp only: distrib_left)
      have h_ev: "sd41_ptrace (sd41_prod_state Rho4 Spec8) r c = sum8_idx (\<lambda>s. Rho4 r c * Spec8 s s)"
        unfolding sd41_ptrace_def sum8_idx_def using True by (simp add: h_cell)
      show ?thesis unfolding h_ev h_fac h_tr1 by simp
    next
      case False
      have h_lhs: "sd41_ptrace (sd41_prod_state Rho4 Spec8) r c = 0"
        unfolding sd41_ptrace_def by (rule if_not_P[OF False])
      have h_z: "Rho4 r c = 0" by (rule h_out[OF False])
      show ?thesis unfolding h_lhs h_z ..
    qed
  qed
qed

(* --- 2. CPASS Teil 2B auf dem 32er-Register (Spin-Zuschauer q0 <-> +-zeeman) --- *)

definition sd41_oam_val :: "nat \<Rightarrow> real" where
  "sd41_oam_val r = (if r < 2 then 1 else - 1)"

definition sd41_sam_val :: "nat \<Rightarrow> real" where
  "sd41_sam_val r = (if r mod 2 = 0 then 1 else - 1)"

definition sd41_jz_val :: "nat \<Rightarrow> real" where
  "sd41_jz_val r = beth_jz_hbar (sd41_oam_val r) (sd41_sam_val r)"

definition sd41_zeeman_branch :: "real \<Rightarrow> nat \<Rightarrow> real" where
  "sd41_zeeman_branch zeeman i32 = (if (i32 div 16) = 0 then zeeman else - zeeman)"

definition sd41_W_2b :: "real \<Rightarrow> nat \<Rightarrow> real" where
  "sd41_W_2b W_base i32 = W_base * ((1 / 2) * abs (sd41_jz_val (sd41_ab_idx i32)))"

definition sd41_dyson_abs_G_sq_2b ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> real"
where
  "sd41_dyson_abs_G_sq_2b E t_hop ed_shift zeeman W_base omega mu_e kT_L kT_R_in i32 =
     (let z_eff = sd41_zeeman_branch zeeman i32;
          w_eff = sd41_W_2b W_base i32;
          sig_r = kb_sigma_ph_born_guarded E t_hop 0 0 0 w_eff omega mu_e kT_L kT_R_in
      in (cmod (dyson_G_up_r E (H_dot_up t_hop ed_shift z_eff)
                  (Re_Sigma_L_1d_full E t_hop) (Gamma_L_1d_full E t_hop) sig_r)) ^ 2)"

theorem sd41_cpass_2b_dyson_pos_and_beth_silence:
  fixes E t_hop ed_shift zeeman W_base omega mu_e kT_L kT_R_in :: real and i32 :: nat
  assumes ht: "0 < t_hop"
    and h_gap: "abs ed_shift + (1 / 2) * abs zeeman < t_hop"
  shows "0 < sd41_dyson_abs_G_sq_2b E t_hop ed_shift zeeman W_base omega mu_e kT_L kT_R_in i32"
    and "sd41_ab_idx i32 \<in> {1, 2} \<Longrightarrow> sd41_W_2b W_base i32 = 0"
    and "sd41_ab_idx i32 \<in> {0, 3} \<Longrightarrow> sd41_W_2b W_base i32 = W_base"
proof -
  let ?z = "sd41_zeeman_branch zeeman i32"
  have hz_abs: "abs ?z = abs zeeman" unfolding sd41_zeeman_branch_def by simp
  have h_tri: "abs (ed_shift - (1 / 2) * ?z) \<le> abs ed_shift + (1 / 2) * abs ?z" by linarith
  have h_nb: "abs (ed_shift - (1 / 2) * ?z) < t_hop"
    using h_tri h_gap unfolding hz_abs by linarith
  show "0 < sd41_dyson_abs_G_sq_2b E t_hop ed_shift zeeman W_base omega mu_e kT_L kT_R_in i32"
    unfolding sd41_dyson_abs_G_sq_2b_def Let_def
    by (rule cpass_dyson_full_axis_abs_G_sq_positive[OF ht h_nb])
  show "sd41_ab_idx i32 \<in> {1, 2} \<Longrightarrow> sd41_W_2b W_base i32 = 0"
    unfolding sd41_W_2b_def sd41_jz_val_def beth_jz_hbar_def sd41_oam_val_def sd41_sam_val_def by auto
  show "sd41_ab_idx i32 \<in> {0, 3} \<Longrightarrow> sd41_W_2b W_base i32 = W_base"
    unfolding sd41_W_2b_def sd41_jz_val_def beth_jz_hbar_def sd41_oam_val_def sd41_sam_val_def by auto
qed

lemma kobalt_50c_2b_both_spin_branches_out_of_band_ceilings:
  shows "cmod (dyson_G_up_r (- 724 / 5) (H_dot_up (23023 / 25) (- 135) (7 / 80))
               (Re_Sigma_L_1d_full (- 724 / 5) (23023 / 25))
               (Gamma_L_1d_full (- 724 / 5) (23023 / 25)) 0) ^ 2 \<le> (800 / 628701) ^ 2"
    and "cmod (dyson_G_up_r (- 724 / 5) (H_dot_up (23023 / 25) (- 135) (- (7 / 80)))
               (Re_Sigma_L_1d_full (- 724 / 5) (23023 / 25))
               (Gamma_L_1d_full (- 724 / 5) (23023 / 25)) 0) ^ 2 \<le> (800 / 628771) ^ 2"
proof -
  have ht: "(0 :: real) < 23023 / 25" by simp
  have hout: "\<not> in_open_band_1d (- 724 / 5) (23023 / 25)"
    unfolding in_open_band_1d_def by simp
  have hnb_up: "abs ((- 135 :: real) - (1 / 2) * (7 / 80)) < 23023 / 25" by simp
  have hnb_dn: "abs ((- 135 :: real) - (1 / 2) * (- (7 / 80))) < 23023 / 25" by simp
  have h_sig0: "kb_sigma_ph_born_guarded (- 724 / 5) (23023 / 25) 0 0 0 0 (181 / 5) 15 1 1 = 0"
    by (rule cpass_dyson_out_of_band_bounded(1)[OF ht hout hnb_up])
  have b_up:
    "cmod (dyson_G_up_r (- 724 / 5) (H_dot_up (23023 / 25) (- 135) (7 / 80))
           (Re_Sigma_L_1d_full (- 724 / 5) (23023 / 25))
           (Gamma_L_1d_full (- 724 / 5) (23023 / 25))
           (kb_sigma_ph_born_guarded (- 724 / 5) (23023 / 25) 0 0 0 0 (181 / 5) 15 1 1)) ^ 2
     \<le> 1 / ((23023 / 25 :: real) - abs ((- 135) - (1 / 2) * (7 / 80))) ^ 2"
    by (rule cpass_dyson_out_of_band_bounded(4)[OF ht hout hnb_up])
  show "cmod (dyson_G_up_r (- 724 / 5) (H_dot_up (23023 / 25) (- 135) (7 / 80))
              (Re_Sigma_L_1d_full (- 724 / 5) (23023 / 25))
              (Gamma_L_1d_full (- 724 / 5) (23023 / 25)) 0) ^ 2 \<le> (800 / 628701) ^ 2"
    using b_up unfolding h_sig0 by (simp add: power_divide)
  have b_dn:
    "cmod (dyson_G_up_r (- 724 / 5) (H_dot_up (23023 / 25) (- 135) (- (7 / 80)))
           (Re_Sigma_L_1d_full (- 724 / 5) (23023 / 25))
           (Gamma_L_1d_full (- 724 / 5) (23023 / 25))
           (kb_sigma_ph_born_guarded (- 724 / 5) (23023 / 25) 0 0 0 0 (181 / 5) 15 1 1)) ^ 2
     \<le> 1 / ((23023 / 25 :: real) - abs ((- 135) - (1 / 2) * (- (7 / 80)))) ^ 2"
    by (rule cpass_dyson_out_of_band_bounded(4)[OF ht hout hnb_dn])
  show "cmod (dyson_G_up_r (- 724 / 5) (H_dot_up (23023 / 25) (- 135) (- (7 / 80)))
              (Re_Sigma_L_1d_full (- 724 / 5) (23023 / 25))
              (Gamma_L_1d_full (- 724 / 5) (23023 / 25)) 0) ^ 2 \<le> (800 / 628771) ^ 2"
    using b_dn unfolding h_sig0 by (simp add: power_divide)
qed

(* --- 3. Phononendrehimpuls <-> Landauer-Quantenport & SAM/OAM-Aufteilung --- *)

definition port_I_V_oam :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "port_I_V_oam I_V1 chi_pol ell = (I_V1 * chi_pol) * ell"

definition port_I_V_sam :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "port_I_V_sam I_V1 chi_pol sigma_sam = (I_V1 * chi_pol) * sigma_sam"

definition port_I_V_spin_orbit :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "port_I_V_spin_orbit I_V1 chi_pol ell sigma_sam = (I_V1 * chi_pol) * beth_jz_hbar ell sigma_sam"

theorem phonon_drehimpuls_landauer_sam_oam_split:
  fixes abs_G_sq Gamma_L f_L re_part :: real
    and Sigma_lt Sigma_gt :: complex
    and I_V1 chi_pol ell sigma_sam e_ch hbar A_chan :: real
  assumes hhb: "0 < hbar" and he: "0 < e_ch" and hA: "0 < A_chan"
  defines "I_V_tot \<equiv> port_I_V_spin_orbit I_V1 chi_pol ell sigma_sam"
    and "I_V_ell \<equiv> port_I_V_oam I_V1 chi_pol ell"
    and "I_V_sig \<equiv> port_I_V_sam I_V1 chi_pol sigma_sam"
  shows "drehimpuls_stromdichte_explizit
           (kb_J_ph_spec abs_G_sq Gamma_L f_L (kb_sigma_retarded re_part Sigma_lt Sigma_gt) Sigma_lt)
           e_ch hbar A_chan
         = drehimpuls_stromdichte_py (kb_J_s_spec abs_G_sq Gamma_L f_L Sigma_lt Sigma_gt) e_ch A_chan"
    and "ishe_stromdichte_explizit I_V_tot e_ch hbar A_chan
         = ishe_stromdichte_landauer_G0 I_V_tot e_ch hbar A_chan"
    and "drehimpuls_stromdichte_py I_V_tot e_ch A_chan
         = drehimpuls_stromdichte_py I_V_ell e_ch A_chan
           + drehimpuls_stromdichte_py I_V_sig e_ch A_chan"
    and "ishe_stromdichte_landauer_G0 I_V_tot e_ch hbar A_chan
         = ishe_stromdichte_landauer_G0 I_V_ell e_ch hbar A_chan
           + ishe_stromdichte_landauer_G0 I_V_sig e_ch hbar A_chan"
    and "ishe_stromdichte_landauer_G0 (port_I_V_spin_orbit I_V1 chi_pol 1 (- 1)) e_ch hbar A_chan = 0
         \<and> ishe_stromdichte_landauer_G0 (port_I_V_spin_orbit I_V1 chi_pol (- 1) 1) e_ch hbar A_chan = 0"
proof -
  have h_kb:
    "kb_J_ph_spec abs_G_sq Gamma_L f_L (kb_sigma_retarded re_part Sigma_lt Sigma_gt) Sigma_lt
     = kb_J_s_spec abs_G_sq Gamma_L f_L Sigma_lt Sigma_gt"
    by (rule kadanoff_baym_spin_phonon_conservation)
  show "drehimpuls_stromdichte_explizit
          (kb_J_ph_spec abs_G_sq Gamma_L f_L (kb_sigma_retarded re_part Sigma_lt Sigma_gt) Sigma_lt)
          e_ch hbar A_chan
        = drehimpuls_stromdichte_py (kb_J_s_spec abs_G_sq Gamma_L f_L Sigma_lt Sigma_gt) e_ch A_chan"
    unfolding h_kb by (rule cpass_drehimpuls_landauer_port_isomorphism(1)[OF hhb he hA])

  have h12: "ishe_stromdichte_explizit I_V_tot e_ch hbar A_chan = ishe_stromdichte_py I_V_tot e_ch hbar A_chan"
    by (rule cpass_drehimpuls_landauer_port_isomorphism(2)[OF hhb he hA])
  have h23: "ishe_stromdichte_py I_V_tot e_ch hbar A_chan = ishe_stromdichte_landauer_G0 I_V_tot e_ch hbar A_chan"
    by (rule cpass_drehimpuls_landauer_port_isomorphism(3)[OF hhb he hA])
  show "ishe_stromdichte_explizit I_V_tot e_ch hbar A_chan
        = ishe_stromdichte_landauer_G0 I_V_tot e_ch hbar A_chan"
    by (rule trans[OF h12 h23])

  have h_iv_sum: "I_V_tot = I_V_ell + I_V_sig"
    unfolding I_V_tot_def I_V_ell_def I_V_sig_def
              port_I_V_spin_orbit_def port_I_V_oam_def port_I_V_sam_def beth_jz_hbar_def
    by (simp add: distrib_left)
  show "drehimpuls_stromdichte_py I_V_tot e_ch A_chan
        = drehimpuls_stromdichte_py I_V_ell e_ch A_chan
          + drehimpuls_stromdichte_py I_V_sig e_ch A_chan"
    unfolding h_iv_sum drehimpuls_stromdichte_py_def i_s_kanal_drehmoment_py_def
    by (simp add: add_divide_distrib distrib_right)
  show "ishe_stromdichte_landauer_G0 I_V_tot e_ch hbar A_chan
        = ishe_stromdichte_landauer_G0 I_V_ell e_ch hbar A_chan
          + ishe_stromdichte_landauer_G0 I_V_sig e_ch hbar A_chan"
    unfolding h_iv_sum ishe_stromdichte_landauer_G0_def
    by (simp add: add_divide_distrib distrib_left)
  show "ishe_stromdichte_landauer_G0 (port_I_V_spin_orbit I_V1 chi_pol 1 (- 1)) e_ch hbar A_chan = 0
        \<and> ishe_stromdichte_landauer_G0 (port_I_V_spin_orbit I_V1 chi_pol (- 1) 1) e_ch hbar A_chan = 0"
    unfolding port_I_V_spin_orbit_def beth_jz_hbar_def ishe_stromdichte_landauer_G0_def by simp
qed

(* --- 4. Exaktes Farkas-LP (eps_col mit e_0=0 Beth-Nullpunkt) & 32x32-Bell-Invarianz --- *)

definition c0_so_oam_ka :: real where "c0_so_oam_ka = 872041 / 1375"
definition c1_so_sam_ka :: real where "c1_so_sam_ka = 872041 / 1375"
definition eps_so_port_ka :: real where "eps_so_port_ka = 1053 / 11000"

definition so_port_lin :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "so_port_lin c0 c1 s3 = c0 + c1 * s3"

definition so_lp_slack :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "so_lp_slack a0 a1 e_i rhs c0 c1 eps = a0 * c0 + a1 * c1 + e_i * eps - rhs"

lemma weight_so_lp_slack:
  fixes y a0 a1 e_i rhs c0 c1 eps :: real
  shows "y * so_lp_slack a0 a1 e_i rhs c0 c1 eps
         = (y * a0) * c0 + (y * a1) * c1 + (y * e_i) * eps - y * rhs"
  unfolding so_lp_slack_def
  by (simp add: distrib_left right_diff_distrib mult.assoc)

lemma so_farkas_3pt_epscol_weak_duality:
  fixes y0 y1 y2 a0_0 a1_0 e0 r0 a0_1 a1_1 e1 r1 a0_2 a1_2 e2 r2 c0 c1 eps :: real
  assumes hy: "0 \<le> y0" "0 \<le> y1" "0 \<le> y2"
    and hm0: "y0 * a0_0 + y1 * a0_1 + y2 * a0_2 = 0"
    and hm1: "y0 * a1_0 + y1 * a1_1 + y2 * a1_2 = 0"
    and he:  "y0 * e0 + y1 * e1 + y2 * e2 = 1"
    and hf:  "0 \<le> so_lp_slack a0_0 a1_0 e0 r0 c0 c1 eps"
             "0 \<le> so_lp_slack a0_1 a1_1 e1 r1 c0 c1 eps"
             "0 \<le> so_lp_slack a0_2 a1_2 e2 r2 c0 c1 eps"
  shows "y0 * r0 + y1 * r1 + y2 * r2 \<le> eps"
proof -
  have p0: "0 \<le> y0 * so_lp_slack a0_0 a1_0 e0 r0 c0 c1 eps" by (rule mult_nonneg_nonneg[OF hy(1) hf(1)])
  have p1: "0 \<le> y1 * so_lp_slack a0_1 a1_1 e1 r1 c0 c1 eps" by (rule mult_nonneg_nonneg[OF hy(2) hf(2)])
  have p2: "0 \<le> y2 * so_lp_slack a0_2 a1_2 e2 r2 c0 c1 eps" by (rule mult_nonneg_nonneg[OF hy(3) hf(3)])
  have hc0: "(y0 * a0_0) * c0 + (y1 * a0_1) * c0 + (y2 * a0_2) * c0 = 0"
  proof -
    have "(y0 * a0_0) * c0 + (y1 * a0_1) * c0 + (y2 * a0_2) * c0
          = (y0 * a0_0 + y1 * a0_1 + y2 * a0_2) * c0"
      by (simp add: distrib_right)
    also have "... = 0" unfolding hm0 by simp
    finally show ?thesis .
  qed
  have hc1: "(y0 * a1_0) * c1 + (y1 * a1_1) * c1 + (y2 * a1_2) * c1 = 0"
  proof -
    have "(y0 * a1_0) * c1 + (y1 * a1_1) * c1 + (y2 * a1_2) * c1
          = (y0 * a1_0 + y1 * a1_1 + y2 * a1_2) * c1"
      by (simp add: distrib_right)
    also have "... = 0" unfolding hm1 by simp
    finally show ?thesis .
  qed
  have hep: "(y0 * e0) * eps + (y1 * e1) * eps + (y2 * e2) * eps = eps"
  proof -
    have "(y0 * e0) * eps + (y1 * e1) * eps + (y2 * e2) * eps
          = (y0 * e0 + y1 * e1 + y2 * e2) * eps"
      by (simp add: distrib_right)
    also have "... = eps" unfolding he by simp
    finally show ?thesis .
  qed
  have h_id:
    "y0 * so_lp_slack a0_0 a1_0 e0 r0 c0 c1 eps
     + y1 * so_lp_slack a0_1 a1_1 e1 r1 c0 c1 eps
     + y2 * so_lp_slack a0_2 a1_2 e2 r2 c0 c1 eps
     = eps - (y0 * r0 + y1 * r1 + y2 * r2)"
    unfolding weight_so_lp_slack using hc0 hc1 hep by linarith
  show ?thesis using p0 p1 p2 h_id by linarith
qed

lemma kobalt_50c_so_port_primal_19rows:
  shows "c0_so_oam_ka - c1_so_sam_ka = 0"
    and "0 - so_port_lin c0_so_oam_ka c1_so_sam_ka (- 1) \<le> eps_so_port_ka"
    and "- eps_so_port_ka \<le> 0 - so_port_lin c0_so_oam_ka c1_so_sam_ka (- 1)"
    and "(158503 / 1000) - so_port_lin c0_so_oam_ka c1_so_sam_ka (- (3 / 4)) \<le> eps_so_port_ka"
    and "- eps_so_port_ka \<le> (158503 / 1000) - so_port_lin c0_so_oam_ka c1_so_sam_ka (- (3 / 4))"
    and "(39628 / 125) - so_port_lin c0_so_oam_ka c1_so_sam_ka (- (1 / 2)) \<le> eps_so_port_ka"
    and "- eps_so_port_ka \<le> (39628 / 125) - so_port_lin c0_so_oam_ka c1_so_sam_ka (- (1 / 2))"
    and "(475563 / 1000) - so_port_lin c0_so_oam_ka c1_so_sam_ka (- (1 / 4)) \<le> eps_so_port_ka"
    and "- eps_so_port_ka \<le> (475563 / 1000) - so_port_lin c0_so_oam_ka c1_so_sam_ka (- (1 / 4))"
    and "(15853 / 25) - so_port_lin c0_so_oam_ka c1_so_sam_ka 0 \<le> eps_so_port_ka"
    and "- eps_so_port_ka \<le> (15853 / 25) - so_port_lin c0_so_oam_ka c1_so_sam_ka 0"
    and "(792693 / 1000) - so_port_lin c0_so_oam_ka c1_so_sam_ka (1 / 4) \<le> eps_so_port_ka"
    and "- eps_so_port_ka \<le> (792693 / 1000) - so_port_lin c0_so_oam_ka c1_so_sam_ka (1 / 4)"
    and "(475643 / 500) - so_port_lin c0_so_oam_ka c1_so_sam_ka (1 / 2) \<le> eps_so_port_ka"
    and "- eps_so_port_ka \<le> (475643 / 500) - so_port_lin c0_so_oam_ka c1_so_sam_ka (1 / 2)"
    and "(554947 / 500) - so_port_lin c0_so_oam_ka c1_so_sam_ka (3 / 4) \<le> eps_so_port_ka"
    and "- eps_so_port_ka \<le> (554947 / 500) - so_port_lin c0_so_oam_ka c1_so_sam_ka (3 / 4)"
    and "(1268519 / 1000) - so_port_lin c0_so_oam_ka c1_so_sam_ka 1 \<le> eps_so_port_ka"
    and "- eps_so_port_ka \<le> (1268519 / 1000) - so_port_lin c0_so_oam_ka c1_so_sam_ka 1"
  unfolding so_port_lin_def c0_so_oam_ka_def c1_so_sam_ka_def eps_so_port_ka_def
  by simp_all

lemma kobalt_50c_so_port_farkas_optimal:
  fixes c0 c1 eps :: real
  assumes hw0: "- eps \<le> (475563 / 1000) - so_port_lin c0 c1 (- (1 / 4))"
      and hw1: "c0 - c1 = 0"
      and hw2: "(1268519 / 1000) - so_port_lin c0 c1 1 \<le> eps"
  shows "eps_so_port_ka \<le> eps"
proof -
  let ?y0 = "8 / 11 :: real"
  let ?y1 = "5 / 11 :: real"
  let ?y2 = "3 / 11 :: real"
  have hy0: "0 \<le> ?y0" by simp
  have hy1: "0 \<le> ?y1" by simp
  have hy2: "0 \<le> ?y2" by simp
  have hf0_eq: "so_lp_slack (- 1) (1 / 4) 1 (- (475563 / 1000)) c0 c1 eps = ((475563 / 1000) - so_port_lin c0 c1 (- (1 / 4))) + eps"
    unfolding so_lp_slack_def so_port_lin_def by (simp add: algebra_simps)
  have hf0: "0 \<le> so_lp_slack (- 1) (1 / 4) 1 (- (475563 / 1000)) c0 c1 eps"
    using hw0 unfolding hf0_eq by linarith
  have hf1_eq: "so_lp_slack 1 (- 1) 0 0 c0 c1 eps = c0 - c1"
    unfolding so_lp_slack_def by (simp add: algebra_simps)
  have hf1: "0 \<le> so_lp_slack 1 (- 1) 0 0 c0 c1 eps"
    using hw1 unfolding hf1_eq by linarith
  have hf2_eq: "so_lp_slack 1 1 1 (1268519 / 1000) c0 c1 eps = eps - ((1268519 / 1000) - so_port_lin c0 c1 1)"
    unfolding so_lp_slack_def so_port_lin_def by (simp add: algebra_simps)
  have hf2: "0 \<le> so_lp_slack 1 1 1 (1268519 / 1000) c0 c1 eps"
    using hw2 unfolding hf2_eq by linarith
  have hm0: "?y0 * (- 1) + ?y1 * 1 + ?y2 * 1 = 0" by simp
  have hm1: "?y0 * (1 / 4) + ?y1 * (- 1) + ?y2 * 1 = 0" by simp
  have he1: "?y0 * 1 + ?y1 * 0 + ?y2 * 1 = 1" by simp
  have h_dual: "?y0 * (- (475563 / 1000)) + ?y1 * 0 + ?y2 * (1268519 / 1000) \<le> eps"
    by (rule so_farkas_3pt_epscol_weak_duality[OF hy0 hy1 hy2 hm0 hm1 he1 hf0 hf1 hf2])
  have h_eq: "?y0 * (- (475563 / 1000)) + ?y1 * 0 + ?y2 * (1268519 / 1000) = eps_so_port_ka"
    unfolding eps_so_port_ka_def by simp
  show ?thesis using h_dual unfolding h_eq .
qed

definition sd41_bell_signature_32 :: "real \<Rightarrow> mat32_real \<Rightarrow> real \<times> real" where
  "sd41_bell_signature_32 j_sp R32 =
     (mat32_variance R32 (sd41_AB (bell_U_op j_sp)), mat32_expect R32 (sd41_AB bell_W_so))"

lemma rho4_bell_outside_zero:
  fixes r c :: nat
  assumes "\<not> (r < 4 \<and> c < 4)"
  shows "rho_psi_plus_beth r c = 0"
    and "rho_psi_minus_beth r c = 0"
    and "rho_mix_beth r c = 0"
    and "rho_phi_plus_hel r c = 0"
    and "rho_phi_minus_hel r c = 0"
    and "rho_mix_hel r c = 0"
  using assms
  unfolding rho_psi_plus_beth_def rho_psi_minus_beth_def rho_mix_beth_def
            rho_phi_plus_hel_def rho_phi_minus_hel_def rho_mix_hel_def
            mat4_half_outer_def mat4_diag_def vec4_at_def
  by auto

lemma sd41_bell_moments_32_eq_4:
  fixes Spec8 :: mat8_real and j_sp :: real
  assumes h_spec: "mat8_trace Spec8 = 1"
  shows "mat32_variance (sd41_prod_state rho_psi_plus_beth Spec8) (sd41_AB (bell_U_op j_sp)) = 0"
    and "mat32_variance (sd41_prod_state rho_phi_plus_hel Spec8) (sd41_AB (bell_U_op j_sp)) = j_sp ^ 2"
    and "mat32_expect (sd41_prod_state rho_psi_plus_beth Spec8) (sd41_AB bell_W_so) = 1"
    and "mat32_expect (sd41_prod_state rho_psi_minus_beth Spec8) (sd41_AB bell_W_so) = - 1"
    and "mat32_expect (sd41_prod_state rho_mix_beth Spec8) (sd41_AB bell_W_so) = 0"
proof -
  have pt_pp: "sd41_ptrace (sd41_prod_state rho_psi_plus_beth Spec8) = rho_psi_plus_beth"
    by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_spec rho4_bell_outside_zero(1)])
  have pt_pm: "sd41_ptrace (sd41_prod_state rho_psi_minus_beth Spec8) = rho_psi_minus_beth"
    by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_spec rho4_bell_outside_zero(2)])
  have pt_mb: "sd41_ptrace (sd41_prod_state rho_mix_beth Spec8) = rho_mix_beth"
    by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_spec rho4_bell_outside_zero(3)])
  have pt_hp: "sd41_ptrace (sd41_prod_state rho_phi_plus_hel Spec8) = rho_phi_plus_hel"
    by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_spec rho4_bell_outside_zero(4)])

  have s_pp: "bell_tomo_signature j_sp rho_psi_plus_beth = (0, 1)"
    by (rule bell_four_states_and_mixtures_complete_separation(2))
  have s_pm: "bell_tomo_signature j_sp rho_psi_minus_beth = (0, - 1)"
    by (rule bell_four_states_and_mixtures_complete_separation(3))
  have s_mb: "bell_tomo_signature j_sp rho_mix_beth = (0, 0)"
    by (rule bell_four_states_and_mixtures_complete_separation(4))
  have s_hp: "bell_tomo_signature j_sp rho_phi_plus_hel = (j_sp ^ 2, 1)"
    by (rule bell_four_states_and_mixtures_complete_separation(5))

  show "mat32_variance (sd41_prod_state rho_psi_plus_beth Spec8) (sd41_AB (bell_U_op j_sp)) = 0"
    unfolding sd41_AB_mul_and_trace_reduction(3) pt_pp
    using s_pp by (simp add: bell_tomo_signature_def)
  show "mat32_variance (sd41_prod_state rho_phi_plus_hel Spec8) (sd41_AB (bell_U_op j_sp)) = j_sp ^ 2"
    unfolding sd41_AB_mul_and_trace_reduction(3) pt_hp
    using s_hp by (simp add: bell_tomo_signature_def)
  show "mat32_expect (sd41_prod_state rho_psi_plus_beth Spec8) (sd41_AB bell_W_so) = 1"
    unfolding sd41_AB_mul_and_trace_reduction(2) pt_pp
    using s_pp by (simp add: bell_tomo_signature_def)
  show "mat32_expect (sd41_prod_state rho_psi_minus_beth Spec8) (sd41_AB bell_W_so) = - 1"
    unfolding sd41_AB_mul_and_trace_reduction(2) pt_pm
    using s_pm by (simp add: bell_tomo_signature_def)
  show "mat32_expect (sd41_prod_state rho_mix_beth Spec8) (sd41_AB bell_W_so) = 0"
    unfolding sd41_AB_mul_and_trace_reduction(2) pt_mb
    using s_mb by (simp add: bell_tomo_signature_def)
qed

theorem sd41_32x32_bell_port_complete_separation:
  fixes Spec8 :: mat8_real and j_sp :: real
  assumes h_spec: "mat8_trace Spec8 = 1"
    and hj_nz: "j_sp \<noteq> 0"
  shows "distinct
           [sd41_bell_signature_32 j_sp (sd41_prod_state rho_psi_plus_beth Spec8),
            sd41_bell_signature_32 j_sp (sd41_prod_state rho_psi_minus_beth Spec8),
            sd41_bell_signature_32 j_sp (sd41_prod_state rho_mix_beth Spec8),
            sd41_bell_signature_32 j_sp (sd41_prod_state rho_phi_plus_hel Spec8),
            sd41_bell_signature_32 j_sp (sd41_prod_state rho_phi_minus_hel Spec8),
            sd41_bell_signature_32 j_sp (sd41_prod_state rho_mix_hel Spec8)]"
proof -
  have pt1: "sd41_ptrace (sd41_prod_state rho_psi_plus_beth Spec8) = rho_psi_plus_beth"
    by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_spec rho4_bell_outside_zero(1)])
  have pt2: "sd41_ptrace (sd41_prod_state rho_psi_minus_beth Spec8) = rho_psi_minus_beth"
    by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_spec rho4_bell_outside_zero(2)])
  have pt3: "sd41_ptrace (sd41_prod_state rho_mix_beth Spec8) = rho_mix_beth"
    by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_spec rho4_bell_outside_zero(3)])
  have pt4: "sd41_ptrace (sd41_prod_state rho_phi_plus_hel Spec8) = rho_phi_plus_hel"
    by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_spec rho4_bell_outside_zero(4)])
  have pt5: "sd41_ptrace (sd41_prod_state rho_phi_minus_hel Spec8) = rho_phi_minus_hel"
    by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_spec rho4_bell_outside_zero(5)])
  have pt6: "sd41_ptrace (sd41_prod_state rho_mix_hel Spec8) = rho_mix_hel"
    by (rule sd41_AB_mul_and_trace_reduction(4)[OF h_spec rho4_bell_outside_zero(6)])

  have s1: "sd41_bell_signature_32 j_sp (sd41_prod_state rho_psi_plus_beth Spec8)
            = bell_tomo_signature j_sp rho_psi_plus_beth"
    unfolding sd41_bell_signature_32_def bell_tomo_signature_def
              sd41_AB_mul_and_trace_reduction(2) sd41_AB_mul_and_trace_reduction(3) pt1 ..
  have s2: "sd41_bell_signature_32 j_sp (sd41_prod_state rho_psi_minus_beth Spec8)
            = bell_tomo_signature j_sp rho_psi_minus_beth"
    unfolding sd41_bell_signature_32_def bell_tomo_signature_def
              sd41_AB_mul_and_trace_reduction(2) sd41_AB_mul_and_trace_reduction(3) pt2 ..
  have s3: "sd41_bell_signature_32 j_sp (sd41_prod_state rho_mix_beth Spec8)
            = bell_tomo_signature j_sp rho_mix_beth"
    unfolding sd41_bell_signature_32_def bell_tomo_signature_def
              sd41_AB_mul_and_trace_reduction(2) sd41_AB_mul_and_trace_reduction(3) pt3 ..
  have s4: "sd41_bell_signature_32 j_sp (sd41_prod_state rho_phi_plus_hel Spec8)
            = bell_tomo_signature j_sp rho_phi_plus_hel"
    unfolding sd41_bell_signature_32_def bell_tomo_signature_def
              sd41_AB_mul_and_trace_reduction(2) sd41_AB_mul_and_trace_reduction(3) pt4 ..
  have s5: "sd41_bell_signature_32 j_sp (sd41_prod_state rho_phi_minus_hel Spec8)
            = bell_tomo_signature j_sp rho_phi_minus_hel"
    unfolding sd41_bell_signature_32_def bell_tomo_signature_def
              sd41_AB_mul_and_trace_reduction(2) sd41_AB_mul_and_trace_reduction(3) pt5 ..
  have s6: "sd41_bell_signature_32 j_sp (sd41_prod_state rho_mix_hel Spec8)
            = bell_tomo_signature j_sp rho_mix_hel"
    unfolding sd41_bell_signature_32_def bell_tomo_signature_def
              sd41_AB_mul_and_trace_reduction(2) sd41_AB_mul_and_trace_reduction(3) pt6 ..

  show ?thesis
    unfolding s1 s2 s3 s4 s5 s6
    by (rule bell_four_states_and_mixtures_complete_separation(9)[OF hj_nz])
qed

(* --- 5. Rationales Uebergabe-Register (synchron zu Fidelity_Gate) --- *)

record register_2b_quantenport_uebergabe =
  r2b_fidelity_reg  :: fidelity_gate_register
  r2b_t_hop_mev     :: real
  r2b_ed_shift_mev  :: real
  r2b_zeeman_mev    :: real
  r2b_c0_oam_ka     :: real
  r2b_c1_sam_ka     :: real
  r2b_eps_so_ka     :: real

definition reg_2b_quantenport_kobalt_50c :: register_2b_quantenport_uebergabe where
  "reg_2b_quantenport_kobalt_50c = \<lparr>
     r2b_fidelity_reg = reg_fidelity_kobalt_50c,
     r2b_t_hop_mev    = 23023 / 25,
     r2b_ed_shift_mev = - 135,
     r2b_zeeman_mev   = 7 / 80,
     r2b_c0_oam_ka    = c0_so_oam_ka,
     r2b_c1_sam_ka    = c1_so_sam_ka,
     r2b_eps_so_ka    = eps_so_port_ka \<rparr>"

lemma reg_2b_fidelity_anchor_sync:
  shows "reg_eps (fg_lp_ecpass (r2b_fidelity_reg reg_2b_quantenport_kobalt_50c)) = eps_fg_kobalt_50c"
    and "600 < r2b_c0_oam_ka reg_2b_quantenport_kobalt_50c"
    and "r2b_c0_oam_ka reg_2b_quantenport_kobalt_50c = r2b_c1_sam_ka reg_2b_quantenport_kobalt_50c"
    and "0 < r2b_eps_so_ka reg_2b_quantenport_kobalt_50c
         \<and> r2b_eps_so_ka reg_2b_quantenport_kobalt_50c < 1 / 10"
  unfolding reg_2b_quantenport_kobalt_50c_def reg_fidelity_kobalt_50c_def
            reg_fg_lp_kobalt_50c_def c0_so_oam_ka_def c1_so_sam_ka_def eps_so_port_ka_def
  by simp_all

end
