theory Vertex_Slot_Tensor_Mbob_Four_Rail
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Werte_Uebergabe_Grin_Faser
    Holstermann_Four_Rail_Arithmetic_Bridge
begin

(* =========================================================================
   THEORIE 3 VON 3 (BAUSTEIN 4 & SCHICHT-3-VERTEX):
   REINER C-ORDER-(2,)*N-TENSORKERN, M_bob-RANG-4-PULLBACK, 1-TAKT-6-WEGE-
   BELL-DEKODER, 4D-WERNER-TOMOGRAPHIE & ANNAHMENFREIER ENDPUNKT execute_task
   Formale Isabelle/HOL-Bruecke zu tensor_mbob_4rail_analyzer.py (Schritt 4/4).
   Vereint transitiv alle 4 Bausteine:
     - Baustein 1 & 2: Co_Ir_Four_Rail_Lockin_Bus_Bridge.thy
     - Baustein 3:     Holstermann_Four_Rail_Arithmetic_Bridge.thy
     - Baustein 4:     Vertex_Slot_Tensor_Mbob_Four_Rail.thy
   Reines 7-Bit-ASCII fuer Session Toolbar_Tests.
   ========================================================================= *)

(* --- 1. C-Order-Tensorkern (N = 2..5) & Gram-Spur fuer verschraenkte Zuschauer --- *)

lemma tm4_sum4_cong_lt:
  fixes f g :: "nat \<Rightarrow> real"
  assumes "\<And>r. r < 4 \<Longrightarrow> f r = g r"
  shows "sum4_idx f = sum4_idx g"
  unfolding sum4_idx_def using assms by simp

lemma tm4_rho4_bell_outside_zero:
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

locale tm4_corder_stage =
  fixes D    :: nat
    and S    :: nat
    and sumD :: "(nat \<Rightarrow> real) \<Rightarrow> real"
    and sumS :: "(nat \<Rightarrow> real) \<Rightarrow> real"
    and ab_f :: "nat \<Rightarrow> nat"
    and sp_f :: "nat \<Rightarrow> nat"
    and cp_f :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes h_to_pair:
      "\<And>i. i < D \<Longrightarrow> ab_f i < 4 \<and> sp_f i < S \<and> cp_f (ab_f i) (sp_f i) = i"
    and h_from_pair:
      "\<And>r s. \<lbrakk>r < 4; s < S\<rbrakk> \<Longrightarrow> cp_f r s < D \<and> ab_f (cp_f r s) = r \<and> sp_f (cp_f r s) = s"
    and h_sumD_zero:
      "\<And>f. (\<And>k. f k = 0) \<Longrightarrow> sumD f = 0"
    and h_sumD_rearr:
      "\<And>f. sumD f = sum4_idx (\<lambda>r. sumS (\<lambda>s. f (cp_f r s)))"
    and h_sumS_cong:
      "\<And>f g. (\<And>s. s < S \<Longrightarrow> f s = g s) \<Longrightarrow> sumS f = sumS g"
    and h_sumS_delta_l:
      "\<And>s0 val. s0 < S \<Longrightarrow> sumS (\<lambda>s. if s0 = s then val else 0) = val"
    and h_sumS_delta_r:
      "\<And>s0 val. s0 < S \<Longrightarrow> sumS (\<lambda>s. if s = s0 then val else 0) = val"
    and h_sumS_dist_l:
      "\<And>c f. sumS (\<lambda>s. c * f s) = c * sumS f"
    and h_sumS_dist_r:
      "\<And>f x. sumS f * x = sumS (\<lambda>s. f s * x)"
    and h_sumS_sum4_swap:
      "\<And>H. sumS (\<lambda>s. sum4_idx (\<lambda>c. H c s)) = sum4_idx (\<lambda>c. sumS (\<lambda>s. H c s))"
begin

definition tm4_spec_trace :: "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> real" where
  "tm4_spec_trace Sp = sumS (\<lambda>s. Sp s s)"

definition tm4_matD_mul ::
  "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)"
where
  "tm4_matD_mul A B i j = sumD (\<lambda>k. A i k * B k j)"

definition tm4_matD_trace :: "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> real" where
  "tm4_matD_trace A = sumD (\<lambda>i. A i i)"

definition tm4_matD_expect ::
  "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> real"
where
  "tm4_matD_expect RD OpD = tm4_matD_trace (tm4_matD_mul RD OpD)"

definition tm4_lift_AB :: "mat4_real \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)" where
  "tm4_lift_AB M i j = (if i < D \<and> j < D \<and> sp_f i = sp_f j then M (ab_f i) (ab_f j) else 0)"

definition tm4_prod_state ::
  "mat4_real \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)"
where
  "tm4_prod_state Rho4 Sp i j =
     (if i < D \<and> j < D then Rho4 (ab_f i) (ab_f j) * Sp (sp_f i) (sp_f j) else 0)"

definition tm4_ptrace_AB :: "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> mat4_real" where
  "tm4_ptrace_AB RD r c = (if r < 4 \<and> c < 4 then sumS (\<lambda>s. RD (cp_f r s) (cp_f c s)) else 0)"

lemma tm4_sum4_sumS_fubini:
  fixes G :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" and Op :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "sum4_idx (\<lambda>r. sumS (\<lambda>s. sum4_idx (\<lambda>c. G r c s * Op c r)))
         = sum4_idx (\<lambda>r. sum4_idx (\<lambda>c. sumS (\<lambda>s. G r c s) * Op c r))"
  by (simp add: h_sumS_dist_r h_sumS_sum4_swap)

lemma tm4_row_dot_lift_AB:
  fixes RD :: "nat \<Rightarrow> nat \<Rightarrow> real" and Op4 :: mat4_real and r s :: nat
  assumes hr: "r < 4" and hs: "s < S"
  shows "sumD (\<lambda>j. RD (cp_f r s) j * tm4_lift_AB Op4 j (cp_f r s))
         = sum4_idx (\<lambda>c. RD (cp_f r s) (cp_f c s) * Op4 c r)"
proof -
  have hi: "cp_f r s < D \<and> ab_f (cp_f r s) = r \<and> sp_f (cp_f r s) = s"
    by (rule h_from_pair[OF hr hs])
  have h_prod: "\<And>c sc. \<lbrakk>c < 4; sc < S\<rbrakk> \<Longrightarrow>
    RD (cp_f r s) (cp_f c sc) * tm4_lift_AB Op4 (cp_f c sc) (cp_f r s)
    = (if sc = s then RD (cp_f r s) (cp_f c s) * Op4 c r else 0)"
  proof -
    fix c sc :: nat
    assume hc: "c < 4" and hsc: "sc < S"
    have hj: "cp_f c sc < D \<and> ab_f (cp_f c sc) = c \<and> sp_f (cp_f c sc) = sc"
      by (rule h_from_pair[OF hc hsc])
    show "RD (cp_f r s) (cp_f c sc) * tm4_lift_AB Op4 (cp_f c sc) (cp_f r s)
          = (if sc = s then RD (cp_f r s) (cp_f c s) * Op4 c r else 0)"
    proof (cases "sc = s")
      case True
      then show ?thesis unfolding tm4_lift_AB_def using hi hj by simp
    next
      case False
      then show ?thesis unfolding tm4_lift_AB_def using hi hj by simp
    qed
  qed
  have "sumD (\<lambda>j. RD (cp_f r s) j * tm4_lift_AB Op4 j (cp_f r s))
        = sum4_idx (\<lambda>c. sumS (\<lambda>sc. RD (cp_f r s) (cp_f c sc)
                                     * tm4_lift_AB Op4 (cp_f c sc) (cp_f r s)))"
    by (rule h_sumD_rearr)
  also have "... = sum4_idx (\<lambda>c. sumS (\<lambda>sc.
                     if sc = s then RD (cp_f r s) (cp_f c s) * Op4 c r else 0))"
    by (intro tm4_sum4_cong_lt h_sumS_cong h_prod)
  also have "... = sum4_idx (\<lambda>c. RD (cp_f r s) (cp_f c s) * Op4 c r)"
    unfolding h_sumS_delta_r[OF hs] ..
  finally show ?thesis .
qed

lemma tm4_lift_AB_mul:
  fixes M N :: mat4_real
  shows "tm4_matD_mul (tm4_lift_AB M) (tm4_lift_AB N) = tm4_lift_AB (mat4_mul M N)"
proof (rule ext, rule ext)
  fix i j :: nat
  have h_out0: "\<And>k. \<not> (i < D \<and> j < D) \<Longrightarrow> tm4_lift_AB M i k * tm4_lift_AB N k j = 0"
    unfolding tm4_lift_AB_def by auto
  have h_ort0: "\<And>k. sp_f i \<noteq> sp_f j \<Longrightarrow> tm4_lift_AB M i k * tm4_lift_AB N k j = 0"
    unfolding tm4_lift_AB_def by auto
  show "tm4_matD_mul (tm4_lift_AB M) (tm4_lift_AB N) i j = tm4_lift_AB (mat4_mul M N) i j"
  proof (cases "i < D \<and> j < D")
    case True
    have hi: "i < D" and hj: "j < D" using True by simp_all
    have hbi: "ab_f i < 4 \<and> sp_f i < S \<and> cp_f (ab_f i) (sp_f i) = i" by (rule h_to_pair[OF hi])
    have hsi: "sp_f i < S" using hbi by simp
    show ?thesis
    proof (cases "sp_f i = sp_f j")
      case True
      have h_sp_ij: "sp_f i = sp_f j" by (rule True)
      have hk_eval: "\<And>m s. \<lbrakk>m < 4; s < S\<rbrakk> \<Longrightarrow>
        tm4_lift_AB M i (cp_f m s) * tm4_lift_AB N (cp_f m s) j
        = (if sp_f i = s then M (ab_f i) m * N m (ab_f j) else 0)"
      proof -
        fix m s :: nat assume hm: "m < 4" and hs: "s < S"
        have hms: "cp_f m s < D \<and> ab_f (cp_f m s) = m \<and> sp_f (cp_f m s) = s"
          by (rule h_from_pair[OF hm hs])
        show "tm4_lift_AB M i (cp_f m s) * tm4_lift_AB N (cp_f m s) j
              = (if sp_f i = s then M (ab_f i) m * N m (ab_f j) else 0)"
        proof (cases "sp_f i = s")
          case True then show ?thesis unfolding tm4_lift_AB_def using hi hj h_sp_ij hms by simp
        next
          case False then show ?thesis unfolding tm4_lift_AB_def using hi hj h_sp_ij hms by simp
        qed
      qed
      have h_rhs: "tm4_lift_AB (mat4_mul M N) i j = mat4_mul M N (ab_f i) (ab_f j)"
        unfolding tm4_lift_AB_def using hi hj h_sp_ij by simp
      have "tm4_matD_mul (tm4_lift_AB M) (tm4_lift_AB N) i j
            = sum4_idx (\<lambda>m. sumS (\<lambda>s. tm4_lift_AB M i (cp_f m s) * tm4_lift_AB N (cp_f m s) j))"
        unfolding tm4_matD_mul_def by (rule h_sumD_rearr)
      also have "... = sum4_idx (\<lambda>m. sumS (\<lambda>s.
                         if sp_f i = s then M (ab_f i) m * N m (ab_f j) else 0))"
        by (intro tm4_sum4_cong_lt h_sumS_cong hk_eval)
      also have "... = sum4_idx (\<lambda>m. M (ab_f i) m * N m (ab_f j))"
        unfolding h_sumS_delta_l[OF hsi] ..
      also have "... = tm4_lift_AB (mat4_mul M N) i j" unfolding h_rhs mat4_mul_def ..
      finally show ?thesis .
    next
      case False
      have h_ort_k: "\<And>k. tm4_lift_AB M i k * tm4_lift_AB N k j = 0" using False h_ort0 by blast
      have h_lhs0: "tm4_matD_mul (tm4_lift_AB M) (tm4_lift_AB N) i j = 0"
        unfolding tm4_matD_mul_def by (rule h_sumD_zero[OF h_ort_k])
      have h_not_c: "\<not> (i < D \<and> j < D \<and> sp_f i = sp_f j)" using False by blast
      have h_rhs0: "tm4_lift_AB (mat4_mul M N) i j = 0"
        unfolding tm4_lift_AB_def by (rule if_not_P[OF h_not_c])
      show ?thesis unfolding h_lhs0 h_rhs0 ..
    qed
  next
    case False
    have h_out_k: "\<And>k. tm4_lift_AB M i k * tm4_lift_AB N k j = 0" using False h_out0 by blast
    have h_lhs0: "tm4_matD_mul (tm4_lift_AB M) (tm4_lift_AB N) i j = 0"
      unfolding tm4_matD_mul_def by (rule h_sumD_zero[OF h_out_k])
    have h_not_c: "\<not> (i < D \<and> j < D \<and> sp_f i = sp_f j)" using False by blast
    have h_rhs0: "tm4_lift_AB (mat4_mul M N) i j = 0"
      unfolding tm4_lift_AB_def by (rule if_not_P[OF h_not_c])
    show ?thesis unfolding h_lhs0 h_rhs0 ..
  qed
qed

theorem tm4_expect_and_ptrace_reduction:
  fixes RD :: "nat \<Rightarrow> nat \<Rightarrow> real" and Rho4 M :: mat4_real and Sp :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "tm4_matD_expect RD (tm4_lift_AB M) = mat4_expect (tm4_ptrace_AB RD) M"
    and "\<lbrakk>tm4_spec_trace Sp = 1; \<And>r c. \<not> (r < 4 \<and> c < 4) \<Longrightarrow> Rho4 r c = 0\<rbrakk>
         \<Longrightarrow> tm4_ptrace_AB (tm4_prod_state Rho4 Sp) = Rho4"
proof -
  show "tm4_matD_expect RD (tm4_lift_AB M) = mat4_expect (tm4_ptrace_AB RD) M"
  proof -
    have "tm4_matD_expect RD (tm4_lift_AB M)
          = sum4_idx (\<lambda>r. sumS (\<lambda>s. sumD (\<lambda>j. RD (cp_f r s) j * tm4_lift_AB M j (cp_f r s))))"
      unfolding tm4_matD_expect_def tm4_matD_trace_def tm4_matD_mul_def by (rule h_sumD_rearr)
    also have "... = sum4_idx (\<lambda>r. sumS (\<lambda>s. sum4_idx (\<lambda>c. RD (cp_f r s) (cp_f c s) * M c r)))"
      by (intro tm4_sum4_cong_lt h_sumS_cong tm4_row_dot_lift_AB)
    also have "... = sum4_idx (\<lambda>r. sum4_idx (\<lambda>c. sumS (\<lambda>s. RD (cp_f r s) (cp_f c s)) * M c r))"
      by (rule tm4_sum4_sumS_fubini)
    also have "... = mat4_expect (tm4_ptrace_AB RD) M"
      unfolding mat4_expect_def mat4_trace_def mat4_mul_def tm4_ptrace_AB_def sum4_idx_def by simp
    finally show ?thesis .
  qed

  show "\<lbrakk>tm4_spec_trace Sp = 1; \<And>r c. \<not> (r < 4 \<and> c < 4) \<Longrightarrow> Rho4 r c = 0\<rbrakk>
        \<Longrightarrow> tm4_ptrace_AB (tm4_prod_state Rho4 Sp) = Rho4"
  proof (rule ext, rule ext)
    fix r c :: nat
    assume h_tr1: "tm4_spec_trace Sp = 1"
      and h_out: "\<And>ra ca. \<not> (ra < 4 \<and> ca < 4) \<Longrightarrow> Rho4 ra ca = 0"
    show "tm4_ptrace_AB (tm4_prod_state Rho4 Sp) r c = Rho4 r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r < 4" and hc: "c < 4" using True by simp_all
      have h_cell: "\<And>s. s < S \<Longrightarrow> tm4_prod_state Rho4 Sp (cp_f r s) (cp_f c s) = Rho4 r c * Sp s s"
      proof -
        fix s :: nat assume hs: "s < S"
        have hrs: "cp_f r s < D \<and> ab_f (cp_f r s) = r \<and> sp_f (cp_f r s) = s"
          by (rule h_from_pair[OF hr hs])
        have hcs: "cp_f c s < D \<and> ab_f (cp_f c s) = c \<and> sp_f (cp_f c s) = s"
          by (rule h_from_pair[OF hc hs])
        show "tm4_prod_state Rho4 Sp (cp_f r s) (cp_f c s) = Rho4 r c * Sp s s"
          unfolding tm4_prod_state_def using hrs hcs by simp
      qed
      have h_ptr_t: "tm4_ptrace_AB (tm4_prod_state Rho4 Sp) r c
                     = sumS (\<lambda>s. tm4_prod_state Rho4 Sp (cp_f r s) (cp_f c s))"
        unfolding tm4_ptrace_AB_def by (rule if_P[OF True])
      have h_sum_t: "sumS (\<lambda>s. tm4_prod_state Rho4 Sp (cp_f r s) (cp_f c s))
                     = sumS (\<lambda>s. Rho4 r c * Sp s s)"
        by (rule h_sumS_cong[OF h_cell])
      have h_fac: "sumS (\<lambda>s. Rho4 r c * Sp s s) = Rho4 r c * tm4_spec_trace Sp"
        unfolding tm4_spec_trace_def by (rule h_sumS_dist_l)
      show ?thesis unfolding h_ptr_t h_sum_t h_fac h_tr1 by simp
    next
      case False
      have h_lhs: "tm4_ptrace_AB (tm4_prod_state Rho4 Sp) r c = 0"
        unfolding tm4_ptrace_AB_def by (rule if_not_P[OF False])
      have h_z: "Rho4 r c = 0" by (rule h_out[OF False])
      show ?thesis unfolding h_lhs h_z ..
    qed
  qed
qed

end

lemma tm4_f_suc23:
  fixes f :: "nat \<Rightarrow> real"
  shows "f (Suc (Suc 0)) = f 2" and "f (Suc (Suc (Suc 0))) = f 3"
proof -
  have e2: "Suc (Suc 0) = (2 :: nat)" and e3: "Suc (Suc (Suc 0)) = (3 :: nat)" by simp_all
  show "f (Suc (Suc 0)) = f 2" and "f (Suc (Suc (Suc 0))) = f 3" unfolding e2 e3 by simp_all
qed

definition tm4_sum1 :: "(nat \<Rightarrow> real) \<Rightarrow> real" where "tm4_sum1 f = f 0"
definition tm4_sum2 :: "(nat \<Rightarrow> real) \<Rightarrow> real" where "tm4_sum2 f = f 0 + f 1"
definition tm4_sum8 :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "tm4_sum8 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7"
definition tm4_sum16 :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "tm4_sum16 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7
               + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15"
definition tm4_sum32 :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "tm4_sum32 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7
               + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15
               + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23
               + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31"

definition tm4_sd01_ab_idx :: "nat \<Rightarrow> nat" where "tm4_sd01_ab_idx i = i"
definition tm4_sd01_spec_idx :: "nat \<Rightarrow> nat" where "tm4_sd01_spec_idx i = 0"
definition tm4_sd01_compose_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "tm4_sd01_compose_idx r s = r"

definition tm4_sd02_ab_idx :: "nat \<Rightarrow> nat" where
  "tm4_sd02_ab_idx i = 2 * ((i div 4) mod 2) + (i mod 2)"
definition tm4_sd02_spec_idx :: "nat \<Rightarrow> nat" where
  "tm4_sd02_spec_idx i = (i div 2) mod 2"
definition tm4_sd02_compose_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "tm4_sd02_compose_idx r s = 4 * (r div 2) + 2 * (s mod 2) + (r mod 2)"

definition tm4_sd31_ab_idx :: "nat \<Rightarrow> nat" where
  "tm4_sd31_ab_idx i = 2 * (i mod 2) + ((i div 4) mod 2)"
definition tm4_sd31_spec_idx :: "nat \<Rightarrow> nat" where
  "tm4_sd31_spec_idx i = 2 * ((i div 8) mod 2) + ((i div 2) mod 2)"
definition tm4_sd31_compose_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "tm4_sd31_compose_idx r s = 8 * (s div 2) + 4 * (r mod 2) + 2 * (s mod 2) + (r div 2)"

definition tm4_sd41_ab_idx :: "nat \<Rightarrow> nat" where
  "tm4_sd41_ab_idx i = 2 * (i mod 2) + ((i div 8) mod 2)"
definition tm4_sd41_spec_idx :: "nat \<Rightarrow> nat" where
  "tm4_sd41_spec_idx i = 4 * (i div 16) + 2 * ((i div 4) mod 2) + ((i div 2) mod 2)"
definition tm4_sd41_compose_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "tm4_sd41_compose_idx r s = 16 * (s div 4) + 8 * (r mod 2) + 4 * ((s div 2) mod 2) + 2 * (s mod 2) + (r div 2)"

interpretation tm4_sd2_01: tm4_corder_stage
  where D = "4" and S = "1" and sumD = "sum4_idx" and sumS = "tm4_sum1"
    and ab_f = "tm4_sd01_ab_idx" and sp_f = "tm4_sd01_spec_idx" and cp_f = "tm4_sd01_compose_idx"
proof (unfold_locales)
  fix i :: nat assume hi: "i < 4"
  show "tm4_sd01_ab_idx i < 4 \<and> tm4_sd01_spec_idx i < 1
        \<and> tm4_sd01_compose_idx (tm4_sd01_ab_idx i) (tm4_sd01_spec_idx i) = i"
    using hi unfolding tm4_sd01_ab_idx_def tm4_sd01_spec_idx_def tm4_sd01_compose_idx_def by simp
next
  fix r s :: nat assume hr: "r < 4" and hs: "s < 1"
  have hs0: "s = 0" using hs by linarith
  show "tm4_sd01_compose_idx r s < 4 \<and> tm4_sd01_ab_idx (tm4_sd01_compose_idx r s) = r
        \<and> tm4_sd01_spec_idx (tm4_sd01_compose_idx r s) = s"
    using hr hs0 unfolding tm4_sd01_ab_idx_def tm4_sd01_spec_idx_def tm4_sd01_compose_idx_def by simp
next
  fix f :: "nat \<Rightarrow> real" assume "\<And>k. f k = 0"
  then show "sum4_idx f = 0" unfolding sum4_idx_def by simp
next
  fix f :: "nat \<Rightarrow> real"
  show "sum4_idx f = sum4_idx (\<lambda>r. tm4_sum1 (\<lambda>s. f (tm4_sd01_compose_idx r s)))"
    unfolding sum4_idx_def tm4_sum1_def tm4_sd01_compose_idx_def by simp
next
  fix f g :: "nat \<Rightarrow> real" assume "\<And>s. s < 1 \<Longrightarrow> f s = g s"
  then show "tm4_sum1 f = tm4_sum1 g" unfolding tm4_sum1_def by simp
next
  fix s0 :: nat and val :: real assume "s0 < 1" then have hc: "s0 = 0" by linarith
  show "tm4_sum1 (\<lambda>s. if s0 = s then val else 0) = val" unfolding tm4_sum1_def hc by simp
next
  fix s0 :: nat and val :: real assume "s0 < 1" then have hc: "s0 = 0" by linarith
  show "tm4_sum1 (\<lambda>s. if s = s0 then val else 0) = val" unfolding tm4_sum1_def hc by simp
next
  fix c :: real and f :: "nat \<Rightarrow> real"
  show "tm4_sum1 (\<lambda>s. c * f s) = c * tm4_sum1 f" unfolding tm4_sum1_def ..
next
  fix f :: "nat \<Rightarrow> real" and x :: real
  show "tm4_sum1 f * x = tm4_sum1 (\<lambda>s. f s * x)" unfolding tm4_sum1_def ..
next
  fix H :: "nat \<Rightarrow> nat \<Rightarrow> real"
  show "tm4_sum1 (\<lambda>s. sum4_idx (\<lambda>c. H c s)) = sum4_idx (\<lambda>c. tm4_sum1 (\<lambda>s. H c s))"
    unfolding tm4_sum1_def ..
qed

interpretation tm4_sd3_02: tm4_corder_stage
  where D = "8" and S = "2" and sumD = "tm4_sum8" and sumS = "tm4_sum2"
    and ab_f = "tm4_sd02_ab_idx" and sp_f = "tm4_sd02_spec_idx" and cp_f = "tm4_sd02_compose_idx"
proof (unfold_locales)
  fix i :: nat assume hi: "i < 8"
  have hc: "i = 0 \<or> i = 1 \<or> i = 2 \<or> i = 3 \<or> i = 4 \<or> i = 5 \<or> i = 6 \<or> i = 7" using hi by linarith
  show "tm4_sd02_ab_idx i < 4 \<and> tm4_sd02_spec_idx i < 2
        \<and> tm4_sd02_compose_idx (tm4_sd02_ab_idx i) (tm4_sd02_spec_idx i) = i"
    using hc by (elim disjE) (simp_all add: tm4_sd02_ab_idx_def tm4_sd02_spec_idx_def tm4_sd02_compose_idx_def)
next
  fix r s :: nat assume hr: "r < 4" and hs: "s < 2"
  have hrc: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using hr by linarith
  have hsc: "s = 0 \<or> s = 1" using hs by linarith
  show "tm4_sd02_compose_idx r s < 8 \<and> tm4_sd02_ab_idx (tm4_sd02_compose_idx r s) = r
        \<and> tm4_sd02_spec_idx (tm4_sd02_compose_idx r s) = s"
    using hrc hsc by (elim disjE) (simp_all add: tm4_sd02_ab_idx_def tm4_sd02_spec_idx_def tm4_sd02_compose_idx_def)
next
  fix f :: "nat \<Rightarrow> real" assume "\<And>k. f k = 0"
  then show "tm4_sum8 f = 0" unfolding tm4_sum8_def by simp
next
  fix f :: "nat \<Rightarrow> real"
  show "tm4_sum8 f = sum4_idx (\<lambda>r. tm4_sum2 (\<lambda>s. f (tm4_sd02_compose_idx r s)))"
    unfolding tm4_sum8_def sum4_idx_def tm4_sum2_def tm4_sd02_compose_idx_def
    by (simp add: tm4_f_suc23 ac_simps)
next
  fix f g :: "nat \<Rightarrow> real" assume "\<And>s. s < 2 \<Longrightarrow> f s = g s"
  then show "tm4_sum2 f = tm4_sum2 g" unfolding tm4_sum2_def by simp
next
  fix s0 :: nat and val :: real assume "s0 < 2" then have hc: "s0 = 0 \<or> s0 = 1" by linarith
  show "tm4_sum2 (\<lambda>s. if s0 = s then val else 0) = val"
    using hc by (elim disjE) (simp_all add: tm4_sum2_def)
next
  fix s0 :: nat and val :: real assume "s0 < 2" then have hc: "s0 = 0 \<or> s0 = 1" by linarith
  show "tm4_sum2 (\<lambda>s. if s = s0 then val else 0) = val"
    using hc by (elim disjE) (simp_all add: tm4_sum2_def)
next
  fix c :: real and f :: "nat \<Rightarrow> real"
  show "tm4_sum2 (\<lambda>s. c * f s) = c * tm4_sum2 f"
    unfolding tm4_sum2_def by (simp only: distrib_left)
next
  fix f :: "nat \<Rightarrow> real" and x :: real
  show "tm4_sum2 f * x = tm4_sum2 (\<lambda>s. f s * x)"
    unfolding tm4_sum2_def by (simp only: distrib_right)
next
  fix H :: "nat \<Rightarrow> nat \<Rightarrow> real"
  show "tm4_sum2 (\<lambda>s. sum4_idx (\<lambda>c. H c s)) = sum4_idx (\<lambda>c. tm4_sum2 (\<lambda>s. H c s))"
    unfolding tm4_sum2_def sum4_idx_def by (simp only: add.assoc add.commute add.left_commute)
qed

interpretation tm4_sd4_31: tm4_corder_stage
  where D = "16" and S = "4" and sumD = "tm4_sum16" and sumS = "sum4_idx"
    and ab_f = "tm4_sd31_ab_idx" and sp_f = "tm4_sd31_spec_idx" and cp_f = "tm4_sd31_compose_idx"
proof (unfold_locales)
  fix i :: nat assume hi: "i < 16"
  have h8: "i < 8 \<or> 8 \<le> i" by linarith
  show "tm4_sd31_ab_idx i < 4 \<and> tm4_sd31_spec_idx i < 4
        \<and> tm4_sd31_compose_idx (tm4_sd31_ab_idx i) (tm4_sd31_spec_idx i) = i"
  proof (rule disjE[OF h8])
    assume "i < 8"
    then have "i = 0 \<or> i = 1 \<or> i = 2 \<or> i = 3 \<or> i = 4 \<or> i = 5 \<or> i = 6 \<or> i = 7" by linarith
    then show ?thesis
      by (elim disjE) (simp_all add: tm4_sd31_ab_idx_def tm4_sd31_spec_idx_def tm4_sd31_compose_idx_def)
  next
    assume "8 \<le> i"
    then have "i = 8 \<or> i = 9 \<or> i = 10 \<or> i = 11 \<or> i = 12 \<or> i = 13 \<or> i = 14 \<or> i = 15"
      using hi by linarith
    then show ?thesis
      by (elim disjE) (simp_all add: tm4_sd31_ab_idx_def tm4_sd31_spec_idx_def tm4_sd31_compose_idx_def)
  qed
next
  fix r s :: nat assume hr: "r < 4" and hs: "s < 4"
  have hrc: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using hr by linarith
  have hsc: "s = 0 \<or> s = 1 \<or> s = 2 \<or> s = 3" using hs by linarith
  show "tm4_sd31_compose_idx r s < 16 \<and> tm4_sd31_ab_idx (tm4_sd31_compose_idx r s) = r
        \<and> tm4_sd31_spec_idx (tm4_sd31_compose_idx r s) = s"
    using hrc hsc
    by (elim disjE) (simp_all add: tm4_sd31_ab_idx_def tm4_sd31_spec_idx_def tm4_sd31_compose_idx_def)
next
  fix f :: "nat \<Rightarrow> real" assume "\<And>k. f k = 0"
  then show "tm4_sum16 f = 0" unfolding tm4_sum16_def by simp
next
  fix f :: "nat \<Rightarrow> real"
  show "tm4_sum16 f = sum4_idx (\<lambda>r. sum4_idx (\<lambda>s. f (tm4_sd31_compose_idx r s)))"
    unfolding tm4_sum16_def sum4_idx_def tm4_sd31_compose_idx_def
    by (simp add: tm4_f_suc23 ac_simps)
next
  fix f g :: "nat \<Rightarrow> real" assume "\<And>s. s < 4 \<Longrightarrow> f s = g s"
  then show "sum4_idx f = sum4_idx g" unfolding sum4_idx_def by simp
next
  fix s0 :: nat and val :: real assume "s0 < 4"
  then have hc: "s0 = 0 \<or> s0 = 1 \<or> s0 = 2 \<or> s0 = 3" by linarith
  show "sum4_idx (\<lambda>s. if s0 = s then val else 0) = val"
    using hc by (elim disjE) (simp_all add: sum4_idx_def)
next
  fix s0 :: nat and val :: real assume "s0 < 4"
  then have hc: "s0 = 0 \<or> s0 = 1 \<or> s0 = 2 \<or> s0 = 3" by linarith
  show "sum4_idx (\<lambda>s. if s = s0 then val else 0) = val"
    using hc by (elim disjE) (simp_all add: sum4_idx_def)
next
  fix c :: real and f :: "nat \<Rightarrow> real"
  show "sum4_idx (\<lambda>s. c * f s) = c * sum4_idx f"
    unfolding sum4_idx_def by (simp only: distrib_left)
next
  fix f :: "nat \<Rightarrow> real" and x :: real
  show "sum4_idx f * x = sum4_idx (\<lambda>s. f s * x)"
    unfolding sum4_idx_def by (simp only: distrib_right)
next
  fix H :: "nat \<Rightarrow> nat \<Rightarrow> real"
  show "sum4_idx (\<lambda>s. sum4_idx (\<lambda>c. H c s)) = sum4_idx (\<lambda>c. sum4_idx (\<lambda>s. H c s))"
    unfolding sum4_idx_def by (simp only: add.assoc add.commute add.left_commute)
qed

interpretation tm4_sd5_41: tm4_corder_stage
  where D = "32" and S = "8" and sumD = "tm4_sum32" and sumS = "tm4_sum8"
    and ab_f = "tm4_sd41_ab_idx" and sp_f = "tm4_sd41_spec_idx" and cp_f = "tm4_sd41_compose_idx"
proof (unfold_locales)
  fix i :: nat assume hi: "i < 32"
  have h16: "i < 16 \<or> 16 \<le> i" by linarith
  show "tm4_sd41_ab_idx i < 4 \<and> tm4_sd41_spec_idx i < 8
        \<and> tm4_sd41_compose_idx (tm4_sd41_ab_idx i) (tm4_sd41_spec_idx i) = i"
  proof (rule disjE[OF h16])
    assume h_lt16: "i < 16"
    have h08: "i < 8 \<or> 8 \<le> i" by linarith
    show ?thesis
    proof (rule disjE[OF h08])
      assume "i < 8"
      then have "i = 0 \<or> i = 1 \<or> i = 2 \<or> i = 3 \<or> i = 4 \<or> i = 5 \<or> i = 6 \<or> i = 7" by linarith
      then show ?thesis
        by (elim disjE) (simp_all add: tm4_sd41_ab_idx_def tm4_sd41_spec_idx_def tm4_sd41_compose_idx_def)
    next
      assume "8 \<le> i"
      then have "i = 8 \<or> i = 9 \<or> i = 10 \<or> i = 11 \<or> i = 12 \<or> i = 13 \<or> i = 14 \<or> i = 15"
        using h_lt16 by linarith
      then show ?thesis
        by (elim disjE) (simp_all add: tm4_sd41_ab_idx_def tm4_sd41_spec_idx_def tm4_sd41_compose_idx_def)
    qed
  next
    assume h_ge16: "16 \<le> i"
    have h24: "i < 24 \<or> 24 \<le> i" by linarith
    show ?thesis
    proof (rule disjE[OF h24])
      assume "i < 24"
      then have "i = 16 \<or> i = 17 \<or> i = 18 \<or> i = 19 \<or> i = 20 \<or> i = 21 \<or> i = 22 \<or> i = 23"
        using h_ge16 by linarith
      then show ?thesis
        by (elim disjE) (simp_all add: tm4_sd41_ab_idx_def tm4_sd41_spec_idx_def tm4_sd41_compose_idx_def)
    next
      assume "24 \<le> i"
      then have "i = 24 \<or> i = 25 \<or> i = 26 \<or> i = 27 \<or> i = 28 \<or> i = 29 \<or> i = 30 \<or> i = 31"
        using hi by linarith
      then show ?thesis
        by (elim disjE) (simp_all add: tm4_sd41_ab_idx_def tm4_sd41_spec_idx_def tm4_sd41_compose_idx_def)
    qed
  qed
next
  fix r s :: nat assume hr: "r < 4" and hs: "s < 8"
  have hrc: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using hr by linarith
  have hsc: "s = 0 \<or> s = 1 \<or> s = 2 \<or> s = 3 \<or> s = 4 \<or> s = 5 \<or> s = 6 \<or> s = 7" using hs by linarith
  show "tm4_sd41_compose_idx r s < 32 \<and> tm4_sd41_ab_idx (tm4_sd41_compose_idx r s) = r
        \<and> tm4_sd41_spec_idx (tm4_sd41_compose_idx r s) = s"
    using hrc hsc
    by (elim disjE) (simp_all add: tm4_sd41_ab_idx_def tm4_sd41_spec_idx_def tm4_sd41_compose_idx_def)
next
  fix f :: "nat \<Rightarrow> real" assume "\<And>k. f k = 0"
  then show "tm4_sum32 f = 0" unfolding tm4_sum32_def by simp
next
  fix f :: "nat \<Rightarrow> real"
  show "tm4_sum32 f = sum4_idx (\<lambda>r. tm4_sum8 (\<lambda>s. f (tm4_sd41_compose_idx r s)))"
    unfolding tm4_sum32_def sum4_idx_def tm4_sum8_def tm4_sd41_compose_idx_def
    by (simp add: tm4_f_suc23 ac_simps)
next
  fix f g :: "nat \<Rightarrow> real" assume "\<And>s. s < 8 \<Longrightarrow> f s = g s"
  then show "tm4_sum8 f = tm4_sum8 g" unfolding tm4_sum8_def by simp
next
  fix s0 :: nat and val :: real assume "s0 < 8"
  then have hc: "s0 = 0 \<or> s0 = 1 \<or> s0 = 2 \<or> s0 = 3 \<or> s0 = 4 \<or> s0 = 5 \<or> s0 = 6 \<or> s0 = 7" by linarith
  show "tm4_sum8 (\<lambda>s. if s0 = s then val else 0) = val"
    using hc by (elim disjE) (simp_all add: tm4_sum8_def)
next
  fix s0 :: nat and val :: real assume "s0 < 8"
  then have hc: "s0 = 0 \<or> s0 = 1 \<or> s0 = 2 \<or> s0 = 3 \<or> s0 = 4 \<or> s0 = 5 \<or> s0 = 6 \<or> s0 = 7" by linarith
  show "tm4_sum8 (\<lambda>s. if s = s0 then val else 0) = val"
    using hc by (elim disjE) (simp_all add: tm4_sum8_def)
next
  fix c :: real and f :: "nat \<Rightarrow> real"
  show "tm4_sum8 (\<lambda>s. c * f s) = c * tm4_sum8 f"
    unfolding tm4_sum8_def by (simp only: distrib_left)
next
  fix f :: "nat \<Rightarrow> real" and x :: real
  show "tm4_sum8 f * x = tm4_sum8 (\<lambda>s. f s * x)"
    unfolding tm4_sum8_def by (simp only: distrib_right)
next
  fix H :: "nat \<Rightarrow> nat \<Rightarrow> real"
  show "tm4_sum8 (\<lambda>s. sum4_idx (\<lambda>c. H c s)) = sum4_idx (\<lambda>c. tm4_sum8 (\<lambda>s. H c s))"
    unfolding tm4_sum8_def sum4_idx_def by (simp only: add.assoc add.commute add.left_commute)
qed

lemma tm4_superdense_ket_witnesses_n2_to_n5:
  shows "tm4_sd01_compose_idx 2 0 = 2"
    and "tm4_sd02_compose_idx 2 1 = 6"
    and "tm4_sd31_compose_idx 0 3 = 10 \<and> tm4_sd31_compose_idx 2 3 = 11"
    and "tm4_sd41_compose_idx 0 5 = 18 \<and> tm4_sd41_compose_idx 1 5 = 26"
  unfolding tm4_sd01_compose_idx_def tm4_sd02_compose_idx_def
            tm4_sd31_compose_idx_def tm4_sd41_compose_idx_def
  by simp_all

definition tm4_gram_ptrace ::
  "((nat \<Rightarrow> real) \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> mat4_real"
where
  "tm4_gram_ptrace sumS F r c =
     (if r < 4 \<and> c < 4 then sumS (\<lambda>s. F r s * F c s) else 0)"

theorem tm4_gram_ptrace_symmetric_sos_and_trace:
  fixes sumS :: "(nat \<Rightarrow> real) \<Rightarrow> real"
    and F :: "nat \<Rightarrow> nat \<Rightarrow> real"
    and x :: "nat \<Rightarrow> real"
  assumes h_dist_r: "\<And>f (a :: real). sumS f * a = sumS (\<lambda>s. f s * a)"
    and h_swap4: "\<And>H. sum4_idx (\<lambda>r. sumS (\<lambda>s. H r s)) = sumS (\<lambda>s. sum4_idx (\<lambda>r. H r s))"
    and h_nn: "\<And>f. (\<And>s. 0 \<le> f s) \<Longrightarrow> 0 \<le> sumS f"
  shows "tm4_gram_ptrace sumS F c r = tm4_gram_ptrace sumS F r c"
    and "mat4_quad_form (tm4_gram_ptrace sumS F) x
         = sumS (\<lambda>s. (sum4_idx (\<lambda>r. F r s * x r)) ^ 2)"
    and "0 \<le> mat4_quad_form (tm4_gram_ptrace sumS F) x"
    and "mat4_trace (tm4_gram_ptrace sumS F)
         = sumS (\<lambda>s. sum4_idx (\<lambda>r. (F r s) ^ 2))"
    and "0 \<le> mat4_trace (tm4_gram_ptrace sumS F)"
proof -
  show "tm4_gram_ptrace sumS F c r = tm4_gram_ptrace sumS F r c"
  proof (cases "r < 4 \<and> c < 4")
    case True
    have h_cr: "c < 4 \<and> r < 4" using True by simp
    have h_fn: "(\<lambda>s. F c s * F r s) = (\<lambda>s. F r s * F c s)"
      by (rule ext) (rule mult.commute)
    show ?thesis
      unfolding tm4_gram_ptrace_def if_P[OF h_cr] if_P[OF True] h_fn ..
  next
    case False
    have h_ncr: "\<not> (c < 4 \<and> r < 4)" using False by blast
    show ?thesis
      unfolding tm4_gram_ptrace_def if_not_P[OF h_ncr] if_not_P[OF False] ..
  qed

  have h_cell_lt:
    "\<And>r c. \<lbrakk>r < 4; c < 4\<rbrakk> \<Longrightarrow>
       tm4_gram_ptrace sumS F r c * (x r * x c)
       = sumS (\<lambda>s. (F r s * x r) * (F c s * x c))"
  proof -
    fix r c :: nat assume hr: "r < 4" and hc: "c < 4"
    have hrc: "r < 4 \<and> c < 4" by (rule conjI[OF hr hc])
    have "tm4_gram_ptrace sumS F r c * (x r * x c)
          = sumS (\<lambda>s. F r s * F c s) * (x r * x c)"
      unfolding tm4_gram_ptrace_def if_P[OF hrc] ..
    also have "... = sumS (\<lambda>s. (F r s * F c s) * (x r * x c))"
      by (rule h_dist_r)
    also have "... = sumS (\<lambda>s. (F r s * x r) * (F c s * x c))"
      by (simp only: mult.assoc mult.commute mult.left_commute)
    finally show "tm4_gram_ptrace sumS F r c * (x r * x c)
                  = sumS (\<lambda>s. (F r s * x r) * (F c s * x c))" .
  qed

  have "mat4_quad_form (tm4_gram_ptrace sumS F) x
        = sum4_idx (\<lambda>r. sum4_idx (\<lambda>c. sumS (\<lambda>s. (F r s * x r) * (F c s * x c))))"
    unfolding mat4_quad_form_def
    by (intro tm4_sum4_cong_lt h_cell_lt)
  also have "... = sum4_idx (\<lambda>r. sumS (\<lambda>s. sum4_idx (\<lambda>c. (F r s * x r) * (F c s * x c))))"
    by (simp only: h_swap4)
  also have "... = sumS (\<lambda>s. sum4_idx (\<lambda>r. sum4_idx (\<lambda>c. (F r s * x r) * (F c s * x c))))"
    by (rule h_swap4)
  also have "... = sumS (\<lambda>s. (sum4_idx (\<lambda>r. F r s * x r)) ^ 2)"
    unfolding sum4_idx_outer_sq ..
  finally show h_sos_id:
    "mat4_quad_form (tm4_gram_ptrace sumS F) x
     = sumS (\<lambda>s. (sum4_idx (\<lambda>r. F r s * x r)) ^ 2)" .

  show "0 \<le> mat4_quad_form (tm4_gram_ptrace sumS F) x"
    unfolding h_sos_id
  proof (rule h_nn)
    fix s :: nat
    show "0 \<le> (sum4_idx (\<lambda>r. F r s * x r)) ^ 2" by simp
  qed

  have h_diag_lt:
    "\<And>r. r < 4 \<Longrightarrow> tm4_gram_ptrace sumS F r r = sumS (\<lambda>s. (F r s) ^ 2)"
  proof -
    fix r :: nat assume hr: "r < 4"
    have hrr: "r < 4 \<and> r < 4" by (rule conjI[OF hr hr])
    show "tm4_gram_ptrace sumS F r r = sumS (\<lambda>s. (F r s) ^ 2)"
      unfolding tm4_gram_ptrace_def if_P[OF hrr] power2_eq_square ..
  qed
  have "mat4_trace (tm4_gram_ptrace sumS F) = sum4_idx (\<lambda>r. sumS (\<lambda>s. (F r s) ^ 2))"
    unfolding mat4_trace_def by (intro tm4_sum4_cong_lt h_diag_lt)
  also have "... = sumS (\<lambda>s. sum4_idx (\<lambda>r. (F r s) ^ 2))"
    by (rule h_swap4)
  finally show h_tr_id:
    "mat4_trace (tm4_gram_ptrace sumS F) = sumS (\<lambda>s. sum4_idx (\<lambda>r. (F r s) ^ 2))" .

  show "0 \<le> mat4_trace (tm4_gram_ptrace sumS F)"
    unfolding h_tr_id
  proof (rule h_nn)
    fix s :: nat
    have s0: "0 \<le> (F 0 s) ^ 2" and s1: "0 \<le> (F 1 s) ^ 2"
     and s2: "0 \<le> (F 2 s) ^ 2" and s3: "0 \<le> (F 3 s) ^ 2" by simp_all
    show "0 \<le> sum4_idx (\<lambda>r. (F r s) ^ 2)"
      unfolding sum4_idx_def using s0 s1 s2 s3 by linarith
  qed
qed

lemma tm4_gram_ptrace_5qubit_sum8_sos:
  fixes F :: "nat \<Rightarrow> nat \<Rightarrow> real" and x :: "nat \<Rightarrow> real"
  shows "0 \<le> mat4_quad_form (tm4_gram_ptrace tm4_sum8 F) x"
    and "0 \<le> mat4_trace (tm4_gram_ptrace tm4_sum8 F)"
proof -
  have hd: "\<And>f (a :: real). tm4_sum8 f * a = tm4_sum8 (\<lambda>s. f s * a)"
    unfolding tm4_sum8_def by (simp only: distrib_right)
  have hsw: "\<And>H. sum4_idx (\<lambda>r. tm4_sum8 (\<lambda>s. H r s)) = tm4_sum8 (\<lambda>s. sum4_idx (\<lambda>r. H r s))"
    unfolding tm4_sum8_def sum4_idx_def by (simp only: add.assoc add.commute add.left_commute)
  have hnn: "\<And>f. (\<And>s. 0 \<le> f s) \<Longrightarrow> 0 \<le> tm4_sum8 f"
  proof -
    fix f :: "nat \<Rightarrow> real" assume hf: "\<And>s. 0 \<le> f s"
    have f0: "0 \<le> f 0" and f1: "0 \<le> f 1" and f2: "0 \<le> f 2" and f3: "0 \<le> f 3"
     and f4: "0 \<le> f 4" and f5: "0 \<le> f 5" and f6: "0 \<le> f 6" and f7: "0 \<le> f 7"
      using hf by simp_all
    show "0 \<le> tm4_sum8 f"
      unfolding tm4_sum8_def using f0 f1 f2 f3 f4 f5 f6 f7 by linarith
  qed
  show "0 \<le> mat4_quad_form (tm4_gram_ptrace tm4_sum8 F) x"
    by (rule tm4_gram_ptrace_symmetric_sos_and_trace(3)[OF hd hsw hnn])
  show "0 \<le> mat4_trace (tm4_gram_ptrace tm4_sum8 F)"
    by (rule tm4_gram_ptrace_symmetric_sos_and_trace(5)[OF hd hsw hnn])
qed

(* --- 2. Passives M_bob-Sagnac-Frontend & Rang-4-Pullback der 4 Schienen --- *)

definition mat4_transpose :: "mat4_real \<Rightarrow> mat4_real" where
  "mat4_transpose A r c = A c r"

definition mat4_add :: "mat4_real \<Rightarrow> mat4_real \<Rightarrow> mat4_real" where
  "mat4_add A B r c = A r c + B r c"

definition mat4_sub :: "mat4_real \<Rightarrow> mat4_real \<Rightarrow> mat4_real" where
  "mat4_sub A B r c = A r c - B r c"

definition mat4_scale :: "real \<Rightarrow> mat4_real \<Rightarrow> mat4_real" where
  "mat4_scale a A r c = a * A r c"

definition tm4_inv_sqrt2 :: real where
  "tm4_inv_sqrt2 = 1 / sqrt (2 :: real)"

lemma tm4_inv_sqrt2_mul_self:
  shows "tm4_inv_sqrt2 * tm4_inv_sqrt2 = 1 / 2"
proof -
  have h_sq2: "(sqrt (2 :: real)) ^ 2 = 2" by simp
  have "tm4_inv_sqrt2 * tm4_inv_sqrt2 = tm4_inv_sqrt2 ^ 2"
    by (rule power2_eq_square[symmetric])
  also have "... = (1 ^ 2) / ((sqrt (2 :: real)) ^ 2)"
    unfolding tm4_inv_sqrt2_def by (rule power_divide)
  also have "... = 1 / 2"
    unfolding h_sq2 by simp
  finally show ?thesis .
qed

definition hadamard_two :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "hadamard_two r c =
     (if r = 0 \<and> c = 0 then tm4_inv_sqrt2
      else if r = 0 \<and> c = 1 then tm4_inv_sqrt2
      else if r = 1 \<and> c = 0 then tm4_inv_sqrt2
      else if r = 1 \<and> c = 1 then - tm4_inv_sqrt2
      else 0)"

definition id_two :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "id_two r c = (if r < 2 \<and> c < 2 \<and> r = c then 1 else 0)"

definition cnot_four :: mat4_real where
  "cnot_four =
     mat4_rows
       1 0 0 0
       0 1 0 0
       0 0 0 1
       0 0 1 0"

definition M_bob_sagnac :: mat4_real where
  "M_bob_sagnac =
     mat4_rows
       tm4_inv_sqrt2 0 0 tm4_inv_sqrt2
       0 tm4_inv_sqrt2 tm4_inv_sqrt2 0
       tm4_inv_sqrt2 0 0 (- tm4_inv_sqrt2)
       0 tm4_inv_sqrt2 (- tm4_inv_sqrt2) 0"

definition rail_op_S1 :: mat4_real where "rail_op_S1 = mat4_diag 1 0 0 (- 1)"
definition rail_op_S2 :: mat4_real where "rail_op_S2 = mat4_diag 0 1 (- 1) 0"
definition rail_op_S3 :: mat4_real where "rail_op_S3 = mat4_diag 1 (- 1) (- 1) 1"
definition rail_op_S4 :: mat4_real where "rail_op_S4 = mat4_diag 1 1 1 1"

definition pauli_zz_4 :: mat4_real where "pauli_zz_4 = mat4_diag 1 (- 1) (- 1) 1"

definition neg_pauli_yy_4 :: mat4_real where
  "neg_pauli_yy_4 =
     mat4_rows
       0 0 0 1
       0 0 (- 1) 0
       0 (- 1) 0 0
       1 0 0 0"

definition mbob_pullback_S1 :: mat4_real where
  "mbob_pullback_S1 =
     mat4_rows
       (1 / 2) 0 0 (1 / 2)
       0 (- (1 / 2)) (1 / 2) 0
       0 (1 / 2) (- (1 / 2)) 0
       (1 / 2) 0 0 (1 / 2)"

definition mbob_pullback_S2 :: mat4_real where
  "mbob_pullback_S2 =
     mat4_rows
       (- (1 / 2)) 0 0 (1 / 2)
       0 (1 / 2) (1 / 2) 0
       0 (1 / 2) (1 / 2) 0
       (1 / 2) 0 0 (- (1 / 2))"

definition mbob_pullback :: "mat4_real \<Rightarrow> mat4_real" where
  "mbob_pullback Op = mat4_mul (mat4_mul (mat4_transpose M_bob_sagnac) Op) M_bob_sagnac"

lemma mat4_diag_outside_zero:
  fixes d0 d1 d2 d3 :: real and r c :: nat
  assumes h_out: "\<not> (r < 4 \<and> c < 4)"
  shows "mat4_diag d0 d1 d2 d3 r c = 0"
proof (cases "r = c")
  case True
  have "\<not> (r < 4)" using h_out True by linarith
  then have "r \<noteq> 0 \<and> r \<noteq> 1 \<and> r \<noteq> 2 \<and> r \<noteq> 3" by linarith
  then show ?thesis unfolding mat4_diag_def vec4_at_def using True by simp
next
  case False
  show ?thesis unfolding mat4_diag_def by (rule if_not_P[OF False])
qed

lemma mat4_id_outside_zero:
  fixes r c :: nat
  assumes h_out: "\<not> (r < 4 \<and> c < 4)"
  shows "mat4_id r c = 0"
proof -
  have h_nc: "\<not> (r < 4 \<and> c < 4 \<and> r = c)" using h_out by blast
  show ?thesis unfolding mat4_id_def by (rule if_not_P[OF h_nc])
qed

lemma bell_W_so_outside_zero:
  fixes r c :: nat
  assumes h_out: "\<not> (r < 4 \<and> c < 4)"
  shows "bell_W_so r c = 0"
proof -
  have h_nw: "\<not> ((r = 0 \<and> c = 3) \<or> (r = 1 \<and> c = 2) \<or> (r = 2 \<and> c = 1) \<or> (r = 3 \<and> c = 0))"
    using h_out by linarith
  show ?thesis unfolding bell_W_so_def by (rule if_not_P[OF h_nw])
qed

lemma mbob_pullback_outside_zero:
  fixes Op :: mat4_real and r c :: nat
  assumes h_out: "\<not> (r < 4 \<and> c < 4)"
  shows "mbob_pullback Op r c = 0"
proof -
  have h_disj: "\<not> (r < 4) \<or> \<not> (c < 4)" using h_out by blast
  show ?thesis
  proof (rule disjE[OF h_disj])
    assume hr_out: "\<not> (r < 4)"
    have h_mt0: "\<And>m. mat4_transpose M_bob_sagnac r m = 0"
      unfolding mat4_transpose_def M_bob_sagnac_def
      by (rule mat4_rows_outside_zero[OF disjI2[OF hr_out]])
    show ?thesis unfolding mbob_pullback_def mat4_mul_def sum4_idx_def h_mt0 by simp
  next
    assume hc_out: "\<not> (c < 4)"
    have h_mr0: "\<And>k. M_bob_sagnac k c = 0"
      unfolding M_bob_sagnac_def
      by (rule mat4_rows_outside_zero[OF disjI2[OF hc_out]])
    show ?thesis unfolding mbob_pullback_def mat4_mul_def sum4_idx_def h_mr0 by simp
  qed
qed

theorem M_bob_orthogonal_and_four_rail_pauli_pullbacks:
  shows "mat4_mul (kron_two_by_two hadamard_two id_two) cnot_four = M_bob_sagnac"
    and "mat4_mul (mat4_transpose M_bob_sagnac) M_bob_sagnac = mat4_id"
    and "mat4_mul M_bob_sagnac (mat4_transpose M_bob_sagnac) = mat4_id"
    and "mbob_pullback rail_op_S1 = mbob_pullback_S1"
    and "mbob_pullback rail_op_S2 = mbob_pullback_S2"
    and "mbob_pullback (mat4_add rail_op_S1 rail_op_S2) = bell_W_so"
    and "mbob_pullback (mat4_sub rail_op_S1 rail_op_S2) = pauli_zz_4"
    and "mbob_pullback rail_op_S3 = neg_pauli_yy_4"
    and "mbob_pullback rail_op_S4 = mat4_id"
proof -
  show "mat4_mul (kron_two_by_two hadamard_two id_two) cnot_four = M_bob_sagnac"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "mat4_mul (kron_two_by_two hadamard_two id_two) cnot_four r c = M_bob_sagnac r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: mat4_mul_def sum4_idx_def kron_two_by_two_def
                          hadamard_two_def id_two_def cnot_four_def M_bob_sagnac_def
                          mat4_rows_def vec4_at_def)
    next
      case False
      have hd: "\<not> (r < 4) \<or> \<not> (c < 4)" using False by blast
      have h_rhs0: "M_bob_sagnac r c = 0"
        unfolding M_bob_sagnac_def by (rule mat4_rows_outside_zero[OF hd])
      have h_lhs0: "mat4_mul (kron_two_by_two hadamard_two id_two) cnot_four r c = 0"
      proof (rule disjE[OF hd])
        assume hr_out: "\<not> (r < 4)"
        have hk0: "\<And>k. kron_two_by_two hadamard_two id_two r k = 0"
        proof -
          fix k :: nat
          have hnc: "\<not> (r < 4 \<and> k < 4)" using hr_out by blast
          show "kron_two_by_two hadamard_two id_two r k = 0"
            unfolding kron_two_by_two_def by (rule if_not_P[OF hnc])
        qed
        show ?thesis unfolding mat4_mul_def sum4_idx_def hk0 by simp
      next
        assume hc_out: "\<not> (c < 4)"
        have hcn0: "\<And>k. cnot_four k c = 0"
          unfolding cnot_four_def by (rule mat4_rows_outside_zero[OF disjI2[OF hc_out]])
        show ?thesis unfolding mat4_mul_def sum4_idx_def hcn0 by simp
      qed
      show ?thesis unfolding h_lhs0 h_rhs0 ..
    qed
  qed

  show "mat4_mul (mat4_transpose M_bob_sagnac) M_bob_sagnac = mat4_id"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "mat4_mul (mat4_transpose M_bob_sagnac) M_bob_sagnac r c = mat4_id r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: mat4_mul_def mat4_transpose_def M_bob_sagnac_def
                          mat4_rows_def mat4_id_def sum4_idx_def vec4_at_def
                          tm4_inv_sqrt2_mul_self)
    next
      case False
      have hd: "\<not> (r < 4) \<or> \<not> (c < 4)" using False by blast
      have h_id0: "mat4_id r c = 0" by (rule mat4_id_outside_zero[OF False])
      have h_mul0: "mat4_mul (mat4_transpose M_bob_sagnac) M_bob_sagnac r c = 0"
      proof (rule disjE[OF hd])
        assume hr_out: "\<not> (r < 4)"
        have h0: "\<And>k. mat4_transpose M_bob_sagnac r k = 0"
          unfolding mat4_transpose_def M_bob_sagnac_def
          by (rule mat4_rows_outside_zero[OF disjI2[OF hr_out]])
        show ?thesis unfolding mat4_mul_def sum4_idx_def h0 by simp
      next
        assume hc_out: "\<not> (c < 4)"
        have h0: "\<And>k. M_bob_sagnac k c = 0"
          unfolding M_bob_sagnac_def by (rule mat4_rows_outside_zero[OF disjI2[OF hc_out]])
        show ?thesis unfolding mat4_mul_def sum4_idx_def h0 by simp
      qed
      show ?thesis unfolding h_mul0 h_id0 ..
    qed
  qed

  show "mat4_mul M_bob_sagnac (mat4_transpose M_bob_sagnac) = mat4_id"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "mat4_mul M_bob_sagnac (mat4_transpose M_bob_sagnac) r c = mat4_id r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: mat4_mul_def mat4_transpose_def M_bob_sagnac_def
                          mat4_rows_def mat4_id_def sum4_idx_def vec4_at_def
                          tm4_inv_sqrt2_mul_self)
    next
      case False
      have hd: "\<not> (r < 4) \<or> \<not> (c < 4)" using False by blast
      have h_id0: "mat4_id r c = 0" by (rule mat4_id_outside_zero[OF False])
      have h_mul0: "mat4_mul M_bob_sagnac (mat4_transpose M_bob_sagnac) r c = 0"
      proof (rule disjE[OF hd])
        assume hr_out: "\<not> (r < 4)"
        have h0: "\<And>k. M_bob_sagnac r k = 0"
          unfolding M_bob_sagnac_def by (rule mat4_rows_outside_zero[OF disjI1[OF hr_out]])
        show ?thesis unfolding mat4_mul_def sum4_idx_def h0 by simp
      next
        assume hc_out: "\<not> (c < 4)"
        have h0: "\<And>k. mat4_transpose M_bob_sagnac k c = 0"
          unfolding mat4_transpose_def M_bob_sagnac_def
          by (rule mat4_rows_outside_zero[OF disjI1[OF hc_out]])
        show ?thesis unfolding mat4_mul_def sum4_idx_def h0 by simp
      qed
      show ?thesis unfolding h_mul0 h_id0 ..
    qed
  qed

  show "mbob_pullback rail_op_S1 = mbob_pullback_S1"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "mbob_pullback rail_op_S1 r c = mbob_pullback_S1 r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: mbob_pullback_def mbob_pullback_S1_def rail_op_S1_def
                          mat4_mul_def mat4_transpose_def M_bob_sagnac_def
                          mat4_rows_def mat4_diag_def sum4_idx_def vec4_at_def
                          tm4_inv_sqrt2_mul_self)
    next
      case False
      have hd: "\<not> (r < 4) \<or> \<not> (c < 4)" using False by blast
      have hl: "mbob_pullback rail_op_S1 r c = 0" by (rule mbob_pullback_outside_zero[OF False])
      have hr0: "mbob_pullback_S1 r c = 0"
        unfolding mbob_pullback_S1_def by (rule mat4_rows_outside_zero[OF hd])
      show ?thesis unfolding hl hr0 ..
    qed
  qed

  show "mbob_pullback rail_op_S2 = mbob_pullback_S2"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "mbob_pullback rail_op_S2 r c = mbob_pullback_S2 r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: mbob_pullback_def mbob_pullback_S2_def rail_op_S2_def
                          mat4_mul_def mat4_transpose_def M_bob_sagnac_def
                          mat4_rows_def mat4_diag_def sum4_idx_def vec4_at_def
                          tm4_inv_sqrt2_mul_self)
    next
      case False
      have hd: "\<not> (r < 4) \<or> \<not> (c < 4)" using False by blast
      have hl: "mbob_pullback rail_op_S2 r c = 0" by (rule mbob_pullback_outside_zero[OF False])
      have hr0: "mbob_pullback_S2 r c = 0"
        unfolding mbob_pullback_S2_def by (rule mat4_rows_outside_zero[OF hd])
      show ?thesis unfolding hl hr0 ..
    qed
  qed

  show "mbob_pullback (mat4_add rail_op_S1 rail_op_S2) = bell_W_so"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "mbob_pullback (mat4_add rail_op_S1 rail_op_S2) r c = bell_W_so r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: mbob_pullback_def mat4_add_def rail_op_S1_def rail_op_S2_def
                          bell_W_so_def mat4_mul_def mat4_transpose_def M_bob_sagnac_def
                          mat4_rows_def mat4_diag_def sum4_idx_def vec4_at_def
                          tm4_inv_sqrt2_mul_self)
    next
      case False
      have hl: "mbob_pullback (mat4_add rail_op_S1 rail_op_S2) r c = 0"
        by (rule mbob_pullback_outside_zero[OF False])
      have hr0: "bell_W_so r c = 0" by (rule bell_W_so_outside_zero[OF False])
      show ?thesis unfolding hl hr0 ..
    qed
  qed

  show "mbob_pullback (mat4_sub rail_op_S1 rail_op_S2) = pauli_zz_4"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "mbob_pullback (mat4_sub rail_op_S1 rail_op_S2) r c = pauli_zz_4 r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: mbob_pullback_def mat4_sub_def rail_op_S1_def rail_op_S2_def
                          pauli_zz_4_def mat4_mul_def mat4_transpose_def M_bob_sagnac_def
                          mat4_rows_def mat4_diag_def sum4_idx_def vec4_at_def
                          tm4_inv_sqrt2_mul_self)
    next
      case False
      have hl: "mbob_pullback (mat4_sub rail_op_S1 rail_op_S2) r c = 0"
        by (rule mbob_pullback_outside_zero[OF False])
      have hr0: "pauli_zz_4 r c = 0"
        unfolding pauli_zz_4_def by (rule mat4_diag_outside_zero[OF False])
      show ?thesis unfolding hl hr0 ..
    qed
  qed

  show "mbob_pullback rail_op_S3 = neg_pauli_yy_4"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "mbob_pullback rail_op_S3 r c = neg_pauli_yy_4 r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: mbob_pullback_def rail_op_S3_def neg_pauli_yy_4_def
                          mat4_mul_def mat4_transpose_def M_bob_sagnac_def
                          mat4_rows_def mat4_diag_def sum4_idx_def vec4_at_def
                          tm4_inv_sqrt2_mul_self)
    next
      case False
      have hd: "\<not> (r < 4) \<or> \<not> (c < 4)" using False by blast
      have hl: "mbob_pullback rail_op_S3 r c = 0" by (rule mbob_pullback_outside_zero[OF False])
      have hr0: "neg_pauli_yy_4 r c = 0"
        unfolding neg_pauli_yy_4_def by (rule mat4_rows_outside_zero[OF hd])
      show ?thesis unfolding hl hr0 ..
    qed
  qed

  show "mbob_pullback rail_op_S4 = mat4_id"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "mbob_pullback rail_op_S4 r c = mat4_id r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: mbob_pullback_def rail_op_S4_def mat4_id_def
                          mat4_mul_def mat4_transpose_def M_bob_sagnac_def
                          mat4_rows_def mat4_diag_def sum4_idx_def vec4_at_def
                          tm4_inv_sqrt2_mul_self)
    next
      case False
      have hl: "mbob_pullback rail_op_S4 r c = 0" by (rule mbob_pullback_outside_zero[OF False])
      have hr0: "mat4_id r c = 0" by (rule mat4_id_outside_zero[OF False])
      show ?thesis unfolding hl hr0 ..
    qed
  qed
qed

(* --- 3. Drift- & zuschauerinvariante 1-Takt-6-Wege-Bell-Trennung --- *)

definition mbob_transform_rho4 :: "mat4_real \<Rightarrow> mat4_real" where
  "mbob_transform_rho4 Rho =
     mat4_mul (mat4_mul M_bob_sagnac Rho) (mat4_transpose M_bob_sagnac)"

lemma mat4_mul_assoc:
  fixes A B C :: mat4_real
  shows "mat4_mul (mat4_mul A B) C = mat4_mul A (mat4_mul B C)"
  by (rule ext, rule ext) (simp add: mat4_mul_def sum4_idx_def algebra_simps)

lemma mat4_trace_mul_comm:
  fixes A B :: mat4_real
  shows "mat4_trace (mat4_mul A B) = mat4_trace (mat4_mul B A)"
  by (simp add: mat4_trace_def mat4_mul_def sum4_idx_def algebra_simps)

lemma mat4_expect_mbob_eq_pullback:
  fixes Rho Op :: mat4_real
  shows "mat4_expect (mbob_transform_rho4 Rho) Op = mat4_expect Rho (mbob_pullback Op)"
proof -
  have "mat4_expect (mbob_transform_rho4 Rho) Op
        = mat4_trace (mat4_mul (mat4_mul M_bob_sagnac (mat4_mul Rho (mat4_transpose M_bob_sagnac))) Op)"
    unfolding mat4_expect_def mbob_transform_rho4_def mat4_mul_assoc ..
  also have "... = mat4_trace (mat4_mul M_bob_sagnac
                     (mat4_mul (mat4_mul Rho (mat4_transpose M_bob_sagnac)) Op))"
    unfolding mat4_mul_assoc ..
  also have "... = mat4_trace (mat4_mul
                     (mat4_mul (mat4_mul Rho (mat4_transpose M_bob_sagnac)) Op) M_bob_sagnac)"
    by (rule mat4_trace_mul_comm)
  also have "... = mat4_expect Rho (mbob_pullback Op)"
    unfolding mat4_expect_def mbob_pullback_def mat4_mul_assoc ..
  finally show ?thesis .
qed

definition mbob_ideal_rail_vec :: "mat4_real \<Rightarrow> nat \<Rightarrow> real" where
  "mbob_ideal_rail_vec Rho4 =
     mat4_vec_mul M_4rails_tomo (\<lambda>i. mbob_transform_rho4 Rho4 i i)"

definition mbob_raw_rail_vec :: "real \<Rightarrow> real \<Rightarrow> mat4_real \<Rightarrow> nat \<Rightarrow> real" where
  "mbob_raw_rail_vec G_env w_spec Rho4 r =
     (G_env * w_spec) * mbob_ideal_rail_vec Rho4 r"

definition mbob_norm_rail_vec ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> mat4_real \<Rightarrow> nat \<Rightarrow> real"
where
  "mbob_norm_rail_vec guard_min u_hel_ref gamma_env Rho4_unnorm r =
     (let raw_v = (\<lambda>k. (gamma_env * u_hel_ref) * mbob_ideal_rail_vec Rho4_unnorm k);
          g_cal = millikan_g_cal_guarded guard_min u_hel_ref (abs (raw_v 3))
      in pass1_i_red_true g_cal 1 (raw_v r) 1 / u_hel_ref)"

lemma mbob_ideal_rail_vec_pullback_eval:
  fixes Rho :: mat4_real and r :: nat
  shows "mbob_ideal_rail_vec Rho 0 = mat4_expect Rho mbob_pullback_S1"
    and "mbob_ideal_rail_vec Rho 1 = mat4_expect Rho mbob_pullback_S2"
    and "mbob_ideal_rail_vec Rho 2 = mat4_expect Rho neg_pauli_yy_4"
    and "mbob_ideal_rail_vec Rho 3 = mat4_expect Rho mat4_id"
    and "\<not> (r < 4) \<Longrightarrow> mbob_ideal_rail_vec Rho r = 0"
proof -
  have h0_b: "mbob_ideal_rail_vec Rho 0 = mat4_expect (mbob_transform_rho4 Rho) rail_op_S1"
    unfolding mbob_ideal_rail_vec_def mat4_vec_mul_def M_4rails_tomo_def rail_op_S1_def
              mat4_expect_diag_and_W_so_eval(1) mat4_rows_def sum4_idx_def vec4_at_def
    by simp
  show "mbob_ideal_rail_vec Rho 0 = mat4_expect Rho mbob_pullback_S1"
    unfolding h0_b mat4_expect_mbob_eq_pullback M_bob_orthogonal_and_four_rail_pauli_pullbacks(4) ..

  have h1_b: "mbob_ideal_rail_vec Rho 1 = mat4_expect (mbob_transform_rho4 Rho) rail_op_S2"
    unfolding mbob_ideal_rail_vec_def mat4_vec_mul_def M_4rails_tomo_def rail_op_S2_def
              mat4_expect_diag_and_W_so_eval(1) mat4_rows_def sum4_idx_def vec4_at_def
    by simp
  show "mbob_ideal_rail_vec Rho 1 = mat4_expect Rho mbob_pullback_S2"
    unfolding h1_b mat4_expect_mbob_eq_pullback M_bob_orthogonal_and_four_rail_pauli_pullbacks(5) ..

  have h2_b: "mbob_ideal_rail_vec Rho 2 = mat4_expect (mbob_transform_rho4 Rho) rail_op_S3"
    unfolding mbob_ideal_rail_vec_def mat4_vec_mul_def M_4rails_tomo_def rail_op_S3_def
              mat4_expect_diag_and_W_so_eval(1) mat4_rows_def sum4_idx_def vec4_at_def
    by simp
  show "mbob_ideal_rail_vec Rho 2 = mat4_expect Rho neg_pauli_yy_4"
    unfolding h2_b mat4_expect_mbob_eq_pullback M_bob_orthogonal_and_four_rail_pauli_pullbacks(8) ..

  have h3_b: "mbob_ideal_rail_vec Rho 3 = mat4_expect (mbob_transform_rho4 Rho) rail_op_S4"
    unfolding mbob_ideal_rail_vec_def mat4_vec_mul_def M_4rails_tomo_def rail_op_S4_def
              mat4_expect_diag_and_W_so_eval(1) mat4_rows_def sum4_idx_def vec4_at_def
    by simp
  show "mbob_ideal_rail_vec Rho 3 = mat4_expect Rho mat4_id"
    unfolding h3_b mat4_expect_mbob_eq_pullback M_bob_orthogonal_and_four_rail_pauli_pullbacks(9) ..

  assume hr_out: "\<not> (r < 4)"
  have h_m0: "\<And>k. M_4rails_tomo r k = 0"
    unfolding M_4rails_tomo_def by (rule mat4_rows_outside_zero[OF disjI1[OF hr_out]])
  show "mbob_ideal_rail_vec Rho r = 0"
    unfolding mbob_ideal_rail_vec_def mat4_vec_mul_def sum4_idx_def h_m0 by simp
qed

lemma mbob_ideal_rail_vec_linear:
  fixes a b :: real and A B :: mat4_real and r :: nat
  shows "mbob_ideal_rail_vec (mat4_scale a A) r = a * mbob_ideal_rail_vec A r"
    and "mbob_ideal_rail_vec (mat4_add A B) r
         = mbob_ideal_rail_vec A r + mbob_ideal_rail_vec B r"
  unfolding mbob_ideal_rail_vec_def mbob_transform_rho4_def mat4_vec_mul_def
            mat4_mul_def mat4_scale_def mat4_add_def sum4_idx_def
  by (simp_all add: algebra_simps)

lemma mbob_norm_rail_vec_drift_and_spectator_invariant:
  fixes guard_min u_hel_ref gamma_env w_spec :: real and Rho4 :: mat4_real
  assumes hu: "0 < u_hel_ref"
    and hgam: "0 < gamma_env"
    and hw: "0 < w_spec"
    and hguard: "guard_min \<le> gamma_env * w_spec * u_hel_ref"
    and h_s4_one: "mbob_ideal_rail_vec Rho4 3 = 1"
  shows "mbob_norm_rail_vec guard_min u_hel_ref gamma_env (mat4_scale w_spec Rho4)
         = mbob_ideal_rail_vec Rho4"
proof -
  let ?G = "gamma_env * w_spec * u_hel_ref"
  let ?g = "millikan_g_cal_guarded guard_min u_hel_ref (abs (?G * 1))"
  have h_raw_eq:
    "\<And>k. (gamma_env * u_hel_ref) * mbob_ideal_rail_vec (mat4_scale w_spec Rho4) k
         = ?G * mbob_ideal_rail_vec Rho4 k"
  proof -
    fix k :: nat
    have "(gamma_env * u_hel_ref) * mbob_ideal_rail_vec (mat4_scale w_spec Rho4) k
          = (gamma_env * u_hel_ref) * (w_spec * mbob_ideal_rail_vec Rho4 k)"
      unfolding mbob_ideal_rail_vec_linear(1) ..
    also have "... = ?G * mbob_ideal_rail_vec Rho4 k"
      by (simp only: mult.assoc mult.commute mult.left_commute)
    finally show "(gamma_env * u_hel_ref) * mbob_ideal_rail_vec (mat4_scale w_spec Rho4) k
                  = ?G * mbob_ideal_rail_vec Rho4 k" .
  qed
  have h_eval_any:
    "\<And>k. mbob_norm_rail_vec guard_min u_hel_ref gamma_env (mat4_scale w_spec Rho4) k
         = pass1_i_red_true ?g 1 (?G * mbob_ideal_rail_vec Rho4 k) 1 / u_hel_ref"
    unfolding mbob_norm_rail_vec_def Let_def h_raw_eq h_s4_one ..

  have n0: "pass1_i_red_true ?g 1 (?G * mbob_ideal_rail_vec Rho4 0) 1 / u_hel_ref
            = mbob_ideal_rail_vec Rho4 0"
    by (rule four_rail_simultaneous_sum_and_diff_driftfree_normalization(2)[OF hu hgam hw hguard])
  have n1: "pass1_i_red_true ?g 1 (?G * mbob_ideal_rail_vec Rho4 1) 1 / u_hel_ref
            = mbob_ideal_rail_vec Rho4 1"
    by (rule four_rail_simultaneous_sum_and_diff_driftfree_normalization(3)[OF hu hgam hw hguard])
  have n2: "pass1_i_red_true ?g 1 (?G * mbob_ideal_rail_vec Rho4 2) 1 / u_hel_ref
            = mbob_ideal_rail_vec Rho4 2"
    by (rule four_rail_simultaneous_sum_and_diff_driftfree_normalization(4)[OF hu hgam hw hguard])
  have hG_pos: "0 < ?G"
  proof -
    have hgw: "0 < gamma_env * w_spec" by (rule mult_pos_pos[OF hgam hw])
    show ?thesis by (rule mult_pos_pos[OF hgw hu])
  qed
  have hG_abs: "abs (?G * 1) = ?G * 1" using hG_pos by linarith
  have n3_abs: "pass1_i_red_true ?g 1 (abs (?G * 1)) 1 / u_hel_ref = 1"
    by (rule four_rail_simultaneous_sum_and_diff_driftfree_normalization(5)[OF hu hgam hw hguard])
  have h_p1_eq:
    "pass1_i_red_true ?g 1 (?G * 1) 1 / u_hel_ref
     = pass1_i_red_true ?g 1 (abs (?G * 1)) 1 / u_hel_ref"
    by (simp only: hG_abs)
  have n3_one: "pass1_i_red_true ?g 1 (?G * 1) 1 / u_hel_ref = 1"
    by (rule trans[OF h_p1_eq n3_abs])
  have n3: "pass1_i_red_true ?g 1 (?G * mbob_ideal_rail_vec Rho4 3) 1 / u_hel_ref
            = mbob_ideal_rail_vec Rho4 3"
    unfolding h_s4_one by (rule n3_one)

  have v0: "mbob_norm_rail_vec guard_min u_hel_ref gamma_env (mat4_scale w_spec Rho4) 0
            = mbob_ideal_rail_vec Rho4 0"
    unfolding h_eval_any by (rule n0)
  have v1: "mbob_norm_rail_vec guard_min u_hel_ref gamma_env (mat4_scale w_spec Rho4) 1
            = mbob_ideal_rail_vec Rho4 1"
    unfolding h_eval_any by (rule n1)
  have v2: "mbob_norm_rail_vec guard_min u_hel_ref gamma_env (mat4_scale w_spec Rho4) 2
            = mbob_ideal_rail_vec Rho4 2"
    unfolding h_eval_any by (rule n2)
  have v3: "mbob_norm_rail_vec guard_min u_hel_ref gamma_env (mat4_scale w_spec Rho4) 3
            = mbob_ideal_rail_vec Rho4 3"
    unfolding h_eval_any by (rule n3)

  show "mbob_norm_rail_vec guard_min u_hel_ref gamma_env (mat4_scale w_spec Rho4)
        = mbob_ideal_rail_vec Rho4"
  proof (rule ext)
    fix r :: nat
    show "mbob_norm_rail_vec guard_min u_hel_ref gamma_env (mat4_scale w_spec Rho4) r
          = mbob_ideal_rail_vec Rho4 r"
    proof (cases "r < 4")
      case True
      have h_lt4: "r < 4" by (rule True)
      show ?thesis
      proof (cases "r = 0")
        case True
        show ?thesis unfolding True by (rule v0)
      next
        case False
        have h_nz0: "r \<noteq> 0" by (rule False)
        show ?thesis
        proof (cases "r = 1")
          case True
          show ?thesis unfolding True by (rule v1)
        next
          case False
          have h_nz1: "r \<noteq> 1" by (rule False)
          show ?thesis
          proof (cases "r = 2")
            case True
            show ?thesis unfolding True by (rule v2)
          next
            case False
            have hr3: "r = 3" using h_lt4 h_nz0 h_nz1 False by linarith
            show ?thesis unfolding hr3 by (rule v3)
          qed
        qed
      qed
    next
      case False
      have h_id0: "mbob_ideal_rail_vec Rho4 r = 0"
        by (rule mbob_ideal_rail_vec_pullback_eval(5)[OF False])
      show ?thesis
        unfolding h_eval_any h_id0 pass1_i_red_true_def by simp
    qed
  qed
qed

lemma mbob_six_states_ideal_rail_vectors:
  shows "mbob_ideal_rail_vec rho_phi_plus_hel = vec4_at 1 0 1 1"
    and "mbob_ideal_rail_vec rho_psi_plus_beth = vec4_at 0 1 (- 1) 1"
    and "mbob_ideal_rail_vec rho_phi_minus_hel = vec4_at 0 (- 1) (- 1) 1"
    and "mbob_ideal_rail_vec rho_psi_minus_beth = vec4_at (- 1) 0 1 1"
    and "mbob_ideal_rail_vec rho_mix_hel = vec4_at (1 / 2) (- (1 / 2)) 0 1"
    and "mbob_ideal_rail_vec rho_mix_beth = vec4_at (- (1 / 2)) (1 / 2) 0 1"
proof -
  have h_eval_vec:
    "\<And>Rho v0 v1 v2 v3.
       \<lbrakk>mat4_expect Rho mbob_pullback_S1 = v0;
        mat4_expect Rho mbob_pullback_S2 = v1;
        mat4_expect Rho neg_pauli_yy_4 = v2;
        mat4_expect Rho mat4_id = v3\<rbrakk>
       \<Longrightarrow> mbob_ideal_rail_vec Rho = vec4_at v0 v1 v2 v3"
  proof -
    fix Rho :: mat4_real and v0 v1 v2 v3 :: real
    assume e0: "mat4_expect Rho mbob_pullback_S1 = v0"
       and e1: "mat4_expect Rho mbob_pullback_S2 = v1"
       and e2: "mat4_expect Rho neg_pauli_yy_4 = v2"
       and e3: "mat4_expect Rho mat4_id = v3"
    show "mbob_ideal_rail_vec Rho = vec4_at v0 v1 v2 v3"
    proof (rule ext)
      fix r :: nat
      show "mbob_ideal_rail_vec Rho r = vec4_at v0 v1 v2 v3 r"
      proof (cases "r < 4")
        case True
        have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
        show ?thesis
          using hr mbob_ideal_rail_vec_pullback_eval(1,2,3,4)[of Rho] e0 e1 e2 e3
          by (elim disjE) (simp_all add: vec4_at_def)
      next
        case False
        have hl: "mbob_ideal_rail_vec Rho r = 0"
          by (rule mbob_ideal_rail_vec_pullback_eval(5)[OF False])
        have "r \<noteq> 0 \<and> r \<noteq> 1 \<and> r \<noteq> 2 \<and> r \<noteq> 3" using False by linarith
        then have hr0: "vec4_at v0 v1 v2 v3 r = 0" unfolding vec4_at_def by simp
        show ?thesis unfolding hl hr0 ..
      qed
    qed
  qed

  show "mbob_ideal_rail_vec rho_phi_plus_hel = vec4_at 1 0 1 1"
    by (rule h_eval_vec)
       (simp_all add: rho_phi_plus_hel_def mat4_half_outer_def mbob_pullback_S1_def
                      mbob_pullback_S2_def neg_pauli_yy_4_def mat4_id_def mat4_rows_def
                      mat4_expect_def mat4_trace_def mat4_mul_def sum4_idx_def vec4_at_def)

  show "mbob_ideal_rail_vec rho_psi_plus_beth = vec4_at 0 1 (- 1) 1"
    by (rule h_eval_vec)
       (simp_all add: rho_psi_plus_beth_def mat4_half_outer_def mbob_pullback_S1_def
                      mbob_pullback_S2_def neg_pauli_yy_4_def mat4_id_def mat4_rows_def
                      mat4_expect_def mat4_trace_def mat4_mul_def sum4_idx_def vec4_at_def)

  show "mbob_ideal_rail_vec rho_phi_minus_hel = vec4_at 0 (- 1) (- 1) 1"
    by (rule h_eval_vec)
       (simp_all add: rho_phi_minus_hel_def mat4_half_outer_def mbob_pullback_S1_def
                      mbob_pullback_S2_def neg_pauli_yy_4_def mat4_id_def mat4_rows_def
                      mat4_expect_def mat4_trace_def mat4_mul_def sum4_idx_def vec4_at_def)

  show "mbob_ideal_rail_vec rho_psi_minus_beth = vec4_at (- 1) 0 1 1"
    by (rule h_eval_vec)
       (simp_all add: rho_psi_minus_beth_def mat4_half_outer_def mbob_pullback_S1_def
                      mbob_pullback_S2_def neg_pauli_yy_4_def mat4_id_def mat4_rows_def
                      mat4_expect_def mat4_trace_def mat4_mul_def sum4_idx_def vec4_at_def)

  show "mbob_ideal_rail_vec rho_mix_hel = vec4_at (1 / 2) (- (1 / 2)) 0 1"
    by (rule h_eval_vec)
       (simp_all add: rho_mix_hel_def mat4_diag_def mbob_pullback_S1_def
                      mbob_pullback_S2_def neg_pauli_yy_4_def mat4_id_def mat4_rows_def
                      mat4_expect_def mat4_trace_def mat4_mul_def sum4_idx_def vec4_at_def)

  show "mbob_ideal_rail_vec rho_mix_beth = vec4_at (- (1 / 2)) (1 / 2) 0 1"
    by (rule h_eval_vec)
       (simp_all add: rho_mix_beth_def mat4_diag_def mbob_pullback_S1_def
                      mbob_pullback_S2_def neg_pauli_yy_4_def mat4_id_def mat4_rows_def
                      mat4_expect_def mat4_trace_def mat4_mul_def sum4_idx_def vec4_at_def)
qed

theorem mbob_first_order_6way_bell_and_mixture_separation:
  fixes guard_min u_hel_ref gamma_env w_spec :: real
  assumes hu: "0 < u_hel_ref"
    and hgam: "0 < gamma_env"
    and hw: "0 < w_spec"
    and hguard: "guard_min \<le> gamma_env * w_spec * u_hel_ref"
  shows "mat4_expect rho_phi_plus_hel rail_op_S1 = 0
         \<and> mat4_expect rho_psi_plus_beth rail_op_S1 = 0
         \<and> mat4_expect rho_phi_minus_hel rail_op_S1 = 0
         \<and> mat4_expect rho_psi_minus_beth rail_op_S1 = 0"
    and "tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                           (mat4_scale w_spec rho_phi_plus_hel)) = (1, 1, 0)"
    and "tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                           (mat4_scale w_spec rho_psi_plus_beth)) = (0, 1, 0)"
    and "tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                           (mat4_scale w_spec rho_phi_minus_hel)) = (1, 0, 1)"
    and "tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                           (mat4_scale w_spec rho_psi_minus_beth)) = (0, 0, 1)"
    and "tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                           (mat4_scale w_spec rho_mix_hel)) = (1, 0, 0)"
    and "tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                           (mat4_scale w_spec rho_mix_beth)) = (0, 0, 0)"
    and "distinct
           [tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                              (mat4_scale w_spec rho_phi_plus_hel)),
            tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                              (mat4_scale w_spec rho_psi_plus_beth)),
            tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                              (mat4_scale w_spec rho_phi_minus_hel)),
            tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                              (mat4_scale w_spec rho_psi_minus_beth)),
            tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                              (mat4_scale w_spec rho_mix_hel)),
            tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                              (mat4_scale w_spec rho_mix_beth))]"
proof -
  show "mat4_expect rho_phi_plus_hel rail_op_S1 = 0
        \<and> mat4_expect rho_psi_plus_beth rail_op_S1 = 0
        \<and> mat4_expect rho_phi_minus_hel rail_op_S1 = 0
        \<and> mat4_expect rho_psi_minus_beth rail_op_S1 = 0"
    using bell_four_states_and_mixtures_complete_separation(1)[of 1]
    unfolding rail_op_S1_def bell_U_op_def by simp

  have s4_hp: "mbob_ideal_rail_vec rho_phi_plus_hel 3 = 1"
    unfolding mbob_six_states_ideal_rail_vectors(1) vec4_at_def by simp
  have s4_pp: "mbob_ideal_rail_vec rho_psi_plus_beth 3 = 1"
    unfolding mbob_six_states_ideal_rail_vectors(2) vec4_at_def by simp
  have s4_hm: "mbob_ideal_rail_vec rho_phi_minus_hel 3 = 1"
    unfolding mbob_six_states_ideal_rail_vectors(3) vec4_at_def by simp
  have s4_pm: "mbob_ideal_rail_vec rho_psi_minus_beth 3 = 1"
    unfolding mbob_six_states_ideal_rail_vectors(4) vec4_at_def by simp
  have s4_mh: "mbob_ideal_rail_vec rho_mix_hel 3 = 1"
    unfolding mbob_six_states_ideal_rail_vectors(5) vec4_at_def by simp
  have s4_mb: "mbob_ideal_rail_vec rho_mix_beth 3 = 1"
    unfolding mbob_six_states_ideal_rail_vectors(6) vec4_at_def by simp

  have n_hp: "mbob_norm_rail_vec guard_min u_hel_ref gamma_env (mat4_scale w_spec rho_phi_plus_hel)
              = vec4_at 1 0 1 1"
    unfolding mbob_norm_rail_vec_drift_and_spectator_invariant[OF hu hgam hw hguard s4_hp]
    by (rule mbob_six_states_ideal_rail_vectors(1))
  have n_pp: "mbob_norm_rail_vec guard_min u_hel_ref gamma_env (mat4_scale w_spec rho_psi_plus_beth)
              = vec4_at 0 1 (- 1) 1"
    unfolding mbob_norm_rail_vec_drift_and_spectator_invariant[OF hu hgam hw hguard s4_pp]
    by (rule mbob_six_states_ideal_rail_vectors(2))
  have n_hm: "mbob_norm_rail_vec guard_min u_hel_ref gamma_env (mat4_scale w_spec rho_phi_minus_hel)
              = vec4_at 0 (- 1) (- 1) 1"
    unfolding mbob_norm_rail_vec_drift_and_spectator_invariant[OF hu hgam hw hguard s4_hm]
    by (rule mbob_six_states_ideal_rail_vectors(3))
  have n_pm: "mbob_norm_rail_vec guard_min u_hel_ref gamma_env (mat4_scale w_spec rho_psi_minus_beth)
              = vec4_at (- 1) 0 1 1"
    unfolding mbob_norm_rail_vec_drift_and_spectator_invariant[OF hu hgam hw hguard s4_pm]
    by (rule mbob_six_states_ideal_rail_vectors(4))
  have n_mh: "mbob_norm_rail_vec guard_min u_hel_ref gamma_env (mat4_scale w_spec rho_mix_hel)
              = vec4_at (1 / 2) (- (1 / 2)) 0 1"
    unfolding mbob_norm_rail_vec_drift_and_spectator_invariant[OF hu hgam hw hguard s4_mh]
    by (rule mbob_six_states_ideal_rail_vectors(5))
  have n_mb: "mbob_norm_rail_vec guard_min u_hel_ref gamma_env (mat4_scale w_spec rho_mix_beth)
              = vec4_at (- (1 / 2)) (1 / 2) 0 1"
    unfolding mbob_norm_rail_vec_drift_and_spectator_invariant[OF hu hgam hw hguard s4_mb]
    by (rule mbob_six_states_ideal_rail_vectors(6))

  have h1_pos: "(0 :: real) < 1" and h0_le: "(0 :: real) \<le> 0" and h0_le1: "(0 :: real) \<le> 1"
    by simp_all
  have h_codes:
    "tap4_code_3bit (vec4_at 1 0 1 1) = (1, 1, 0)
     \<and> tap4_code_3bit (vec4_at 0 1 (- 1) 1) = (0, 1, 0)
     \<and> tap4_code_3bit (vec4_at 0 (- 1) (- 1) 1) = (1, 0, 1)
     \<and> tap4_code_3bit (vec4_at (- 1) 0 1 1) = (0, 0, 1)
     \<and> tap4_code_3bit (vec4_at (1 / 2) (- (1 / 2)) 0 1) = (1, 0, 0)
     \<and> tap4_code_3bit (vec4_at (- (1 / 2)) (1 / 2) 0 1) = (0, 0, 0)"
    by (rule single_clock_4rail_bell_codes_and_purity_exact(1)[OF h1_pos h0_le h0_le1])

  show "tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                          (mat4_scale w_spec rho_phi_plus_hel)) = (1, 1, 0)"
    unfolding n_hp using h_codes by simp
  show "tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                          (mat4_scale w_spec rho_psi_plus_beth)) = (0, 1, 0)"
    unfolding n_pp using h_codes by simp
  show "tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                          (mat4_scale w_spec rho_phi_minus_hel)) = (1, 0, 1)"
    unfolding n_hm using h_codes by simp
  show "tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                          (mat4_scale w_spec rho_psi_minus_beth)) = (0, 0, 1)"
    unfolding n_pm using h_codes by simp
  show "tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                          (mat4_scale w_spec rho_mix_hel)) = (1, 0, 0)"
    unfolding n_mh using h_codes by simp
  show "tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                          (mat4_scale w_spec rho_mix_beth)) = (0, 0, 0)"
    unfolding n_mb using h_codes by simp
  show "distinct
          [tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                             (mat4_scale w_spec rho_phi_plus_hel)),
           tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                             (mat4_scale w_spec rho_psi_plus_beth)),
           tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                             (mat4_scale w_spec rho_phi_minus_hel)),
           tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                             (mat4_scale w_spec rho_psi_minus_beth)),
           tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                             (mat4_scale w_spec rho_mix_hel)),
           tap4_code_3bit (mbob_norm_rail_vec guard_min u_hel_ref gamma_env
                             (mat4_scale w_spec rho_mix_beth))]"
    unfolding n_hp n_pp n_hm n_pm n_mh n_mb
    by (rule single_clock_4rail_bell_codes_and_purity_exact(2)[OF h1_pos h0_le h0_le1])
qed

(* --- 4. Vollstaendige 4D-Werner-Tomographie, Wootters-Schwelle & Reinheit --- *)

definition rho_werner_4d :: "real \<Rightarrow> mat4_real" where
  "rho_werner_4d p =
     mat4_add (mat4_scale p rho_psi_minus_beth)
              (mat4_scale ((1 / 4) * (1 - p)) mat4_id)"

definition werner_concurrence_1clock :: "real \<Rightarrow> real" where
  "werner_concurrence_1clock p = holst_relu ((1 / 2) * (3 * p - 1))"

definition werner_rail_vec_norm :: "real \<Rightarrow> nat \<Rightarrow> real" where
  "werner_rail_vec_norm p = vec4_at (- p) 0 p 1"

lemma mat4_quad_form_linear_comb:
  fixes a b :: real and A B :: mat4_real and x :: "nat \<Rightarrow> real"
  shows "mat4_quad_form (mat4_add (mat4_scale a A) (mat4_scale b B)) x
         = a * mat4_quad_form A x + b * mat4_quad_form B x"
  unfolding mat4_quad_form_def mat4_add_def mat4_scale_def sum4_idx_def
  by (simp add: algebra_simps)

lemma mat4_trace_linear_comb:
  fixes a b :: real and A B :: mat4_real
  shows "mat4_trace (mat4_add (mat4_scale a A) (mat4_scale b B))
         = a * mat4_trace A + b * mat4_trace B"
  unfolding mat4_trace_def mat4_add_def mat4_scale_def sum4_idx_def
  by (simp add: algebra_simps)

lemma mat4_purity_scale_add_id:
  fixes a b :: real and A :: mat4_real
  shows "mat4_purity (mat4_add (mat4_scale a A) (mat4_scale b mat4_id))
         = (a ^ 2) * mat4_purity A + (2 * a * b) * mat4_trace A + 4 * (b ^ 2)"
  unfolding mat4_purity_def mat4_trace_def mat4_mul_def mat4_add_def
            mat4_scale_def mat4_id_def sum4_idx_def
  by (simp add: power2_eq_square algebra_simps)

lemma vec4_at_sel0123:
  fixes a b c d :: real
  shows "vec4_at a b c d 0 = a"
    and "vec4_at a b c d 1 = b"
    and "vec4_at a b c d 2 = c"
    and "vec4_at a b c d 3 = d"
  unfolding vec4_at_def by simp_all

lemma mat4_rows_vec_mul_sel0123:
  fixes a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 v0 v1 v2 v3 :: real
  shows "mat4_vec_mul (mat4_rows a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33)
                      (vec4_at v0 v1 v2 v3) 0
         = a00 * v0 + a01 * v1 + a02 * v2 + a03 * v3"
    and "mat4_vec_mul (mat4_rows a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33)
                      (vec4_at v0 v1 v2 v3) 1
         = a10 * v0 + a11 * v1 + a12 * v2 + a13 * v3"
    and "mat4_vec_mul (mat4_rows a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33)
                      (vec4_at v0 v1 v2 v3) 2
         = a20 * v0 + a21 * v1 + a22 * v2 + a23 * v3"
    and "mat4_vec_mul (mat4_rows a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33)
                      (vec4_at v0 v1 v2 v3) 3
         = a30 * v0 + a31 * v1 + a32 * v2 + a33 * v3"
  unfolding mat4_vec_mul_def mat4_rows_def sum4_idx_def vec4_at_def
  by simp_all

lemma werner_ring_identities_no_div:
  fixes q p :: real
  shows "p * 1 + (4 * q) * (1 - p) = 1 + (4 * q - 1) * (1 - p)"
    and "(2 * q) * (- p) + 0 * 0 + q * p + q * 1 = q * (1 - p)"
    and "0 * (- p) + (2 * q) * 0 + (- q) * p + q * 1 = q * (1 - p)"
    and "0 * (- p) + (- (2 * q)) * 0 + (- q) * p + q * 1 = q * (1 - p)"
    and "(- (2 * q)) * (- p) + 0 * 0 + q * p + q * 1 = q * (1 + 3 * p)"
    and "(q * (1 - p)) ^ 2 + (q * (1 - p)) ^ 2 + (q * (1 - p)) ^ 2 + (q * (1 + 3 * p)) ^ 2
         = (4 * (q ^ 2)) * (1 + 3 * (p ^ 2))"
    and "((4 * q) * (p ^ 2)) * 1 + (2 * p * (q * (1 - p))) * 1 + 4 * ((q * (1 - p)) ^ 2)
         = q * (1 + 3 * (p ^ 2)) + (4 * (q ^ 2) - q) * ((1 - p) ^ 2)"
  by (simp_all add: power2_eq_square algebra_simps)

theorem werner_4d_rank4_tomography_purity_and_wootters_threshold:
  fixes p :: real and x :: "nat \<Rightarrow> real"
  assumes hp0: "0 \<le> p"
    and hp1: "p \<le> 1"
  shows "mat4_trace (rho_werner_4d p) = 1"
    and "0 \<le> mat4_quad_form (rho_werner_4d p) x"
    and "mbob_ideal_rail_vec (rho_werner_4d p) = werner_rail_vec_norm p"
    and "mat4_vec_mul inv_M_4rails_tomo (werner_rail_vec_norm p)
         = vec4_at ((1 / 4) * (1 - p)) ((1 / 4) * (1 - p))
                   ((1 / 4) * (1 - p)) ((1 / 4) * (1 + 3 * p))"
    and "tap4_purity_rank4 (werner_rail_vec_norm p) = (1 / 4) * (1 + 3 * (p ^ 2))"
    and "mat4_purity (rho_werner_4d p) = (1 / 4) * (1 + 3 * (p ^ 2))"
    and "p \<le> 1 / 3 \<Longrightarrow> werner_concurrence_1clock p = 0"
    and "1 / 3 < p \<Longrightarrow> werner_concurrence_1clock p = (1 / 2) * (3 * p - 1)
                        \<and> 0 < werner_concurrence_1clock p"
    and "(0 < werner_concurrence_1clock p) \<longleftrightarrow> (1 / 3 < p)"
proof -
  have h_4q_one: "(4 :: real) * (1 / 4) = 1" by simp
  have h_4q_sub: "(4 :: real) * (1 / 4) - 1 = 0" by simp
  have h_2q_half: "(2 :: real) * (1 / 4) = 1 / 2" by simp
  have h_4q2: "(4 :: real) * ((1 / 4) ^ 2) = 1 / 4" by (simp add: power2_eq_square)
  have h_4q2_sub: "(4 :: real) * ((1 / 4) ^ 2) - (1 / 4) = 0" by (simp add: power2_eq_square)

  have h_tr_pm: "mat4_trace rho_psi_minus_beth = 1"
    using bell_density_matrices_valid_and_purity_split(1) by simp
  have h_pur_pm: "mat4_purity rho_psi_minus_beth = 1"
    using bell_density_matrices_valid_and_purity_split(2) by simp
  have h_tr_id: "mat4_trace mat4_id = 4"
    unfolding mat4_trace_def mat4_id_def sum4_idx_def by simp
  have h_4mul: "((1 / 4) * (1 - p)) * 4 = ((4 :: real) * (1 / 4)) * (1 - p)"
    by (simp only: mult.assoc mult.commute mult.left_commute)

  have h_p_plus_id4: "p * 1 + ((1 / 4) * (1 - p)) * 4 = 1"
  proof -
    have "p * 1 + ((1 / 4) * (1 - p)) * 4 = 1 + ((4 :: real) * (1 / 4) - 1) * (1 - p)"
      unfolding h_4mul by (rule werner_ring_identities_no_div(1))
    also have "... = 1"
      unfolding h_4q_sub by simp
    finally show ?thesis .
  qed

  show "mat4_trace (rho_werner_4d p) = 1"
    unfolding rho_werner_4d_def mat4_trace_linear_comb h_tr_pm h_tr_id
    by (rule h_p_plus_id4)

  have h_q_pm: "0 \<le> mat4_quad_form rho_psi_minus_beth x"
    using bell_density_matrices_valid_and_purity_split(3)[of x] by simp
  have h_q_id: "0 \<le> mat4_quad_form mat4_id x"
  proof -
    have q0: "0 \<le> (x 0) ^ 2" and q1: "0 \<le> (x 1) ^ 2"
     and q2: "0 \<le> (x 2) ^ 2" and q3: "0 \<le> (x 3) ^ 2" by simp_all
    have h_id_ev: "mat4_quad_form mat4_id x = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2"
      unfolding mat4_quad_form_def mat4_id_def sum4_idx_def by (simp add: power2_eq_square)
    show ?thesis unfolding h_id_ev using q0 q1 q2 q3 by linarith
  qed
  have h_q4_nn: "(0 :: real) \<le> 1 / 4" by simp
  have h_1mp_nn: "0 \<le> 1 - p" using hp1 by linarith
  have h_c2_nn: "0 \<le> (1 / 4) * (1 - p)" by (rule mult_nonneg_nonneg[OF h_q4_nn h_1mp_nn])
  have h_t1_nn: "0 \<le> p * mat4_quad_form rho_psi_minus_beth x"
    by (rule mult_nonneg_nonneg[OF hp0 h_q_pm])
  have h_t2_nn: "0 \<le> ((1 / 4) * (1 - p)) * mat4_quad_form mat4_id x"
    by (rule mult_nonneg_nonneg[OF h_c2_nn h_q_id])
  show "0 \<le> mat4_quad_form (rho_werner_4d p) x"
    unfolding rho_werner_4d_def mat4_quad_form_linear_comb
    using h_t1_nn h_t2_nn by linarith

  have h_id_vec: "mbob_ideal_rail_vec mat4_id = vec4_at 0 0 0 4"
  proof (rule ext)
    fix r :: nat
    show "mbob_ideal_rail_vec mat4_id r = vec4_at 0 0 0 4 r"
    proof (cases "r < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      show ?thesis
        using hr mbob_ideal_rail_vec_pullback_eval(1,2,3,4)[of mat4_id]
        by (elim disjE)
           (simp_all add: mat4_id_def mbob_pullback_S1_def mbob_pullback_S2_def
                          neg_pauli_yy_4_def mat4_rows_def mat4_expect_def
                          mat4_trace_def mat4_mul_def sum4_idx_def vec4_at_def)
    next
      case False
      have hl: "mbob_ideal_rail_vec mat4_id r = 0"
        by (rule mbob_ideal_rail_vec_pullback_eval(5)[OF False])
      have "r \<noteq> 0 \<and> r \<noteq> 1 \<and> r \<noteq> 2 \<and> r \<noteq> 3" using False by linarith
      then have hr0: "vec4_at 0 0 0 4 r = 0" unfolding vec4_at_def by simp
      show ?thesis unfolding hl hr0 ..
    qed
  qed

  have h_lin:
    "\<And>k. mbob_ideal_rail_vec (rho_werner_4d p) k
         = p * mbob_ideal_rail_vec rho_psi_minus_beth k
           + ((1 / 4) * (1 - p)) * mbob_ideal_rail_vec mat4_id k"
    unfolding rho_werner_4d_def mbob_ideal_rail_vec_linear ..

  have u0: "mbob_ideal_rail_vec (rho_werner_4d p) 0 = werner_rail_vec_norm p 0"
    unfolding h_lin mbob_six_states_ideal_rail_vectors(4) h_id_vec
              werner_rail_vec_norm_def vec4_at_sel0123
    by simp
  have u1: "mbob_ideal_rail_vec (rho_werner_4d p) 1 = werner_rail_vec_norm p 1"
    unfolding h_lin mbob_six_states_ideal_rail_vectors(4) h_id_vec
              werner_rail_vec_norm_def vec4_at_sel0123
    by simp
  have u2: "mbob_ideal_rail_vec (rho_werner_4d p) 2 = werner_rail_vec_norm p 2"
    unfolding h_lin mbob_six_states_ideal_rail_vectors(4) h_id_vec
              werner_rail_vec_norm_def vec4_at_sel0123
    by simp
  have u3: "mbob_ideal_rail_vec (rho_werner_4d p) 3 = werner_rail_vec_norm p 3"
    unfolding h_lin mbob_six_states_ideal_rail_vectors(4) h_id_vec
              werner_rail_vec_norm_def vec4_at_sel0123
    by (rule h_p_plus_id4)

  show "mbob_ideal_rail_vec (rho_werner_4d p) = werner_rail_vec_norm p"
  proof (rule ext)
    fix r :: nat
    show "mbob_ideal_rail_vec (rho_werner_4d p) r = werner_rail_vec_norm p r"
    proof (cases "r < 4")
      case True
      have h_lt4: "r < 4" by (rule True)
      show ?thesis
      proof (cases "r = 0")
        case True
        show ?thesis unfolding True by (rule u0)
      next
        case False
        have h_nz0: "r \<noteq> 0" by (rule False)
        show ?thesis
        proof (cases "r = 1")
          case True
          show ?thesis unfolding True by (rule u1)
        next
          case False
          have h_nz1: "r \<noteq> 1" by (rule False)
          show ?thesis
          proof (cases "r = 2")
            case True
            show ?thesis unfolding True by (rule u2)
          next
            case False
            have hr3: "r = 3" using h_lt4 h_nz0 h_nz1 False by linarith
            show ?thesis unfolding hr3 by (rule u3)
          qed
        qed
      qed
    next
      case False
      have "r \<noteq> 0 \<and> r \<noteq> 1 \<and> r \<noteq> 2 \<and> r \<noteq> 3" using False by linarith
      then show ?thesis
        unfolding h_lin mbob_six_states_ideal_rail_vectors(4) h_id_vec
                  werner_rail_vec_norm_def vec4_at_def
        by simp
    qed
  qed

  have w_r0: "(1 / 2) * (- p) + 0 * 0 + (1 / 4) * p + (1 / 4) * 1 = (1 / 4) * (1 - p)"
    using werner_ring_identities_no_div(2)[where q = "1 / 4" and p = p] unfolding h_2q_half .
  have w_r1: "0 * (- p) + (1 / 2) * 0 + (- (1 / 4)) * p + (1 / 4) * 1 = (1 / 4) * (1 - p)"
    using werner_ring_identities_no_div(3)[where q = "1 / 4" and p = p] unfolding h_2q_half .
  have w_r2: "0 * (- p) + (- (1 / 2)) * 0 + (- (1 / 4)) * p + (1 / 4) * 1 = (1 / 4) * (1 - p)"
    using werner_ring_identities_no_div(4)[where q = "1 / 4" and p = p] unfolding h_2q_half .
  have w_r3: "(- (1 / 2)) * (- p) + 0 * 0 + (1 / 4) * p + (1 / 4) * 1 = (1 / 4) * (1 + 3 * p)"
    using werner_ring_identities_no_div(5)[where q = "1 / 4" and p = p] unfolding h_2q_half .

  let ?rec_w = "vec4_at ((1 / 4) * (1 - p)) ((1 / 4) * (1 - p))
                        ((1 / 4) * (1 - p)) ((1 / 4) * (1 + 3 * p))"
  have z0: "mat4_vec_mul inv_M_4rails_tomo (werner_rail_vec_norm p) 0 = ?rec_w 0"
    unfolding inv_M_4rails_tomo_def werner_rail_vec_norm_def
              mat4_rows_vec_mul_sel0123(1) vec4_at_sel0123(1)
    by (rule w_r0)
  have z1: "mat4_vec_mul inv_M_4rails_tomo (werner_rail_vec_norm p) 1 = ?rec_w 1"
    unfolding inv_M_4rails_tomo_def werner_rail_vec_norm_def
              mat4_rows_vec_mul_sel0123(2) vec4_at_sel0123(2)
    by (rule w_r1)
  have z2: "mat4_vec_mul inv_M_4rails_tomo (werner_rail_vec_norm p) 2 = ?rec_w 2"
    unfolding inv_M_4rails_tomo_def werner_rail_vec_norm_def
              mat4_rows_vec_mul_sel0123(3) vec4_at_sel0123(3)
    by (rule w_r2)
  have z3: "mat4_vec_mul inv_M_4rails_tomo (werner_rail_vec_norm p) 3 = ?rec_w 3"
    unfolding inv_M_4rails_tomo_def werner_rail_vec_norm_def
              mat4_rows_vec_mul_sel0123(4) vec4_at_sel0123(4)
    by (rule w_r3)

  show h_inv_w: "mat4_vec_mul inv_M_4rails_tomo (werner_rail_vec_norm p) = ?rec_w"
  proof (rule ext)
    fix r :: nat
    show "mat4_vec_mul inv_M_4rails_tomo (werner_rail_vec_norm p) r = ?rec_w r"
    proof (cases "r < 4")
      case True
      have h_lt4: "r < 4" by (rule True)
      show ?thesis
      proof (cases "r = 0")
        case True
        show ?thesis unfolding True by (rule z0)
      next
        case False
        have h_nz0: "r \<noteq> 0" by (rule False)
        show ?thesis
        proof (cases "r = 1")
          case True
          show ?thesis unfolding True by (rule z1)
        next
          case False
          have h_nz1: "r \<noteq> 1" by (rule False)
          show ?thesis
          proof (cases "r = 2")
            case True
            show ?thesis unfolding True by (rule z2)
          next
            case False
            have hr3: "r = 3" using h_lt4 h_nz0 h_nz1 False by linarith
            show ?thesis unfolding hr3 by (rule z3)
          qed
        qed
      qed
    next
      case False
      have h_m0: "\<And>k. inv_M_4rails_tomo r k = 0"
        unfolding inv_M_4rails_tomo_def by (rule mat4_rows_outside_zero[OF disjI1[OF False]])
      have hl: "mat4_vec_mul inv_M_4rails_tomo (werner_rail_vec_norm p) r = 0"
        unfolding mat4_vec_mul_def sum4_idx_def h_m0 by simp
      have "r \<noteq> 0 \<and> r \<noteq> 1 \<and> r \<noteq> 2 \<and> r \<noteq> 3" using False by linarith
      then have hr0: "?rec_w r = 0"
        unfolding vec4_at_def by simp
      show ?thesis unfolding hl hr0 ..
    qed
  qed

  have h_1mp_le1: "1 - p \<le> 1" using hp0 by linarith
  have "(1 / 4) * (1 - p) \<le> (1 / 4) * 1"
    by (rule mult_left_mono[OF h_1mp_le1 h_q4_nn])
  then have h_c_other_le1: "(1 / 4) * (1 - p) \<le> 1" by linarith
  have h_clip_other: "holst_clip01 ((1 / 4) * (1 - p)) = (1 / 4) * (1 - p)"
    by (rule holst_clip01_in_unit_interval[OF h_c2_nn h_c_other_le1])

  have h_1p3_nn: "0 \<le> 1 + 3 * p" using hp0 by linarith
  have h_c_dom_nn: "0 \<le> (1 / 4) * (1 + 3 * p)"
    by (rule mult_nonneg_nonneg[OF h_q4_nn h_1p3_nn])
  have h_1p3_le4: "1 + 3 * p \<le> 4" using hp1 by linarith
  have "(1 / 4) * (1 + 3 * p) \<le> (1 / 4) * 4"
    by (rule mult_left_mono[OF h_1p3_le4 h_q4_nn])
  then have h_c_dom_le1: "(1 / 4) * (1 + 3 * p) \<le> 1" by linarith
  have h_clip_dom: "holst_clip01 ((1 / 4) * (1 + 3 * p)) = (1 / 4) * (1 + 3 * p)"
    by (rule holst_clip01_in_unit_interval[OF h_c_dom_nn h_c_dom_le1])

  have w_pur_r4:
    "((1 / 4) * (1 - p)) ^ 2 + ((1 / 4) * (1 - p)) ^ 2
     + ((1 / 4) * (1 - p)) ^ 2 + ((1 / 4) * (1 + 3 * p)) ^ 2
     = (1 / 4) * (1 + 3 * (p ^ 2))"
    using werner_ring_identities_no_div(6)[where q = "1 / 4" and p = p] unfolding h_4q2 .

  show "tap4_purity_rank4 (werner_rail_vec_norm p) = (1 / 4) * (1 + 3 * (p ^ 2))"
    unfolding tap4_purity_rank4_def h_inv_w sum4_idx_def vec4_at_sel0123
              h_clip_other h_clip_dom
    by (rule w_pur_r4)

  have h_1mul_p2: "(1 :: real) * (p ^ 2) = p ^ 2" by simp
  have h_zero_tail: "(0 :: real) * ((1 - p) ^ 2) = 0" by simp
  have w_pur_mat:
    "(p ^ 2) * 1 + (2 * p * ((1 / 4) * (1 - p))) * 1 + 4 * (((1 / 4) * (1 - p)) ^ 2)
     = (1 / 4) * (1 + 3 * (p ^ 2))"
    using werner_ring_identities_no_div(7)[where q = "1 / 4" and p = p]
    unfolding h_4q_one h_1mul_p2 h_4q2_sub h_zero_tail add_0_right .

  show "mat4_purity (rho_werner_4d p) = (1 / 4) * (1 + 3 * (p ^ 2))"
    unfolding rho_werner_4d_def mat4_purity_scale_add_id h_pur_pm h_tr_pm
    by (rule w_pur_mat)

  have h_half_pos: "(0 :: real) < 1 / 2" by simp
  have h_half_nn: "(0 :: real) \<le> 1 / 2" by simp

  have h_le_zero: "p \<le> 1 / 3 \<Longrightarrow> werner_concurrence_1clock p = 0"
  proof -
    assume h_le: "p \<le> 1 / 3"
    have h3p: "3 * p - 1 \<le> 0" using h_le by linarith
    have "(1 / 2) * (3 * p - 1) \<le> (1 / 2) * 0"
      by (rule mult_left_mono[OF h3p h_half_nn])
    then have h_arg_np: "(1 / 2) * (3 * p - 1) \<le> 0" by linarith
    show "werner_concurrence_1clock p = 0"
      unfolding werner_concurrence_1clock_def by (rule holst_relu_nonpos[OF h_arg_np])
  qed
  show "p \<le> 1 / 3 \<Longrightarrow> werner_concurrence_1clock p = 0" by (rule h_le_zero)

  have h_gt_pos:
    "1 / 3 < p \<Longrightarrow> werner_concurrence_1clock p = (1 / 2) * (3 * p - 1)
                   \<and> 0 < werner_concurrence_1clock p"
  proof -
    assume h_gt: "1 / 3 < p"
    have h3p: "0 < 3 * p - 1" using h_gt by linarith
    have h_arg_pos: "0 < (1 / 2) * (3 * p - 1)"
      by (rule mult_pos_pos[OF h_half_pos h3p])
    have h_arg_nn: "0 \<le> (1 / 2) * (3 * p - 1)" using h_arg_pos by linarith
    have h_eq: "werner_concurrence_1clock p = (1 / 2) * (3 * p - 1)"
      unfolding werner_concurrence_1clock_def by (rule holst_relu_nonneg[OF h_arg_nn])
    have h_pos: "0 < werner_concurrence_1clock p"
      unfolding h_eq by (rule h_arg_pos)
    show "werner_concurrence_1clock p = (1 / 2) * (3 * p - 1)
          \<and> 0 < werner_concurrence_1clock p"
      by (rule conjI[OF h_eq h_pos])
  qed
  show "1 / 3 < p \<Longrightarrow> werner_concurrence_1clock p = (1 / 2) * (3 * p - 1)
                      \<and> 0 < werner_concurrence_1clock p"
    by (rule h_gt_pos)

  show "(0 < werner_concurrence_1clock p) \<longleftrightarrow> (1 / 3 < p)"
  proof
    assume hc_pos: "0 < werner_concurrence_1clock p"
    show "1 / 3 < p"
    proof (rule ccontr)
      assume "\<not> (1 / 3 < p)"
      then have "p \<le> 1 / 3" by linarith
      then have "werner_concurrence_1clock p = 0" by (rule h_le_zero)
      then show False using hc_pos by linarith
    qed
  next
    assume "1 / 3 < p"
    then show "0 < werner_concurrence_1clock p"
      using h_gt_pos by blast
  qed
qed

(* --- 5. Annahmenfreier Schicht-3-Endpunkt fuer Session Toolbar_Tests --- *)

record tensor_mbob_4rail_register =
  tmr_ku_j_m3         :: real
  tmr_ks_tot_j_m3_nm  :: real
  tmr_e_demag_j_m3    :: real
  tmr_d_co_wafer_nm   :: real
  tmr_d_co_bad_nm     :: real
  tmr_u_hel_ref_uV    :: real
  tmr_gamma_env       :: real
  tmr_w_spec          :: real
  tmr_guard_ratio     :: real
  tmr_p_werner_ent    :: real
  tmr_p_werner_sep    :: real

definition reg_tensor_mbob_sputter_0T :: tensor_mbob_4rail_register where
  "reg_tensor_mbob_sputter_0T = \<lparr>
     tmr_ku_j_m3        = 50000,
     tmr_ks_tot_j_m3_nm = 1148500,
     tmr_e_demag_j_m3   = 1061900,
     tmr_d_co_wafer_nm  = 19 / 20,
     tmr_d_co_bad_nm    = 3 / 2,
     tmr_u_hel_ref_uV   = 232436 / 10000,
     tmr_gamma_env      = 17 / 25,
     tmr_w_spec         = 37 / 5,
     tmr_guard_ratio    = 3 / 20,
     tmr_p_werner_ent   = 3 / 5,
     tmr_p_werner_sep   = 1 / 3 \<rparr>"

record vertex_tensor_mbob_4rail_ausgabe =
  out_tm4_keff_0p95nm    :: real
  out_tm4_keff_1p50nm    :: real
  out_tm4_det_4rails     :: real
  out_tm4_collapse_gcal  :: real
  out_tm4_eps_sq_u2      :: real
  out_tm4_eps_w3         :: real
  out_tm4_eps_w2         :: real
  out_tm4_mul_test       :: real
  out_tm4_pwa6_diff      :: real
  out_tm4_r9_cycles      :: nat
  out_tm4_ket_n2_out     :: nat
  out_tm4_ket_n3_out     :: nat
  out_tm4_ket_n4_out     :: nat
  out_tm4_ket_n5_in      :: nat
  out_tm4_ket_n5_out     :: nat
  out_tm4_code_phi_p     :: "nat \<times> nat \<times> nat"
  out_tm4_code_psi_p     :: "nat \<times> nat \<times> nat"
  out_tm4_code_phi_m     :: "nat \<times> nat \<times> nat"
  out_tm4_code_psi_m     :: "nat \<times> nat \<times> nat"
  out_tm4_code_mix_h     :: "nat \<times> nat \<times> nat"
  out_tm4_code_mix_b     :: "nat \<times> nat \<times> nat"
  out_tm4_werner_c_ent   :: real
  out_tm4_werner_c_sep   :: real
  out_tm4_werner_pur_ent :: real

definition eval_vertex_tensor_mbob_4rail ::
  "tensor_mbob_4rail_register \<Rightarrow> vertex_tensor_mbob_4rail_ausgabe"
where
  "eval_vertex_tensor_mbob_4rail reg =
     (let ku    = tmr_ku_j_m3 reg;
          ks    = tmr_ks_tot_j_m3_nm reg;
          edem  = tmr_e_demag_j_m3 reg;
          uhel  = tmr_u_hel_ref_uV reg;
          gam   = tmr_gamma_env reg;
          wsp   = tmr_w_spec reg;
          gmin  = tmr_guard_ratio reg * uhel;
          pent  = tmr_p_werner_ent reg;
          psep  = tmr_p_werner_sep reg
      in \<lparr>
         out_tm4_keff_0p95nm    = strip_k_eff ku ks edem (tmr_d_co_wafer_nm reg),
         out_tm4_keff_1p50nm    = strip_k_eff ku ks edem (tmr_d_co_bad_nm reg),
         out_tm4_det_4rails     = det4_laplace M_4rails_tomo,
         out_tm4_collapse_gcal  = millikan_g_cal_guarded gmin uhel ((3 / 100) * uhel),
         out_tm4_eps_sq_u2      = eps_sq_sputter,
         out_tm4_eps_w3         = eps_w3_tile,
         out_tm4_eps_w2         = eps_w2_bottleneck,
         out_tm4_mul_test       = (four_quad_u_plus (3 / 5) (- (7 / 10))) ^ 2
                                  - (four_quad_u_minus (3 / 5) (- (7 / 10))) ^ 2,
         out_tm4_pwa6_diff      = pwa6_thm1_12_4rail_sum (13 / 20) - pwa6_thm1_11_cascade (13 / 20),
         out_tm4_r9_cycles      = newman_buffered_4rail_cycles 9 34,
         out_tm4_ket_n2_out     = tm4_sd01_compose_idx 2 0,
         out_tm4_ket_n3_out     = tm4_sd02_compose_idx 2 1,
         out_tm4_ket_n4_out     = tm4_sd31_compose_idx 2 3,
         out_tm4_ket_n5_in      = tm4_sd41_compose_idx 0 5,
         out_tm4_ket_n5_out     = tm4_sd41_compose_idx 1 5,
         out_tm4_code_phi_p     = tap4_code_3bit (mbob_norm_rail_vec gmin uhel gam
                                    (mat4_scale wsp rho_phi_plus_hel)),
         out_tm4_code_psi_p     = tap4_code_3bit (mbob_norm_rail_vec gmin uhel gam
                                    (mat4_scale wsp rho_psi_plus_beth)),
         out_tm4_code_phi_m     = tap4_code_3bit (mbob_norm_rail_vec gmin uhel gam
                                    (mat4_scale wsp rho_phi_minus_hel)),
         out_tm4_code_psi_m     = tap4_code_3bit (mbob_norm_rail_vec gmin uhel gam
                                    (mat4_scale wsp rho_psi_minus_beth)),
         out_tm4_code_mix_h     = tap4_code_3bit (mbob_norm_rail_vec gmin uhel gam
                                    (mat4_scale wsp rho_mix_hel)),
         out_tm4_code_mix_b     = tap4_code_3bit (mbob_norm_rail_vec gmin uhel gam
                                    (mat4_scale wsp rho_mix_beth)),
         out_tm4_werner_c_ent   = werner_concurrence_1clock pent,
         out_tm4_werner_c_sep   = werner_concurrence_1clock psep,
         out_tm4_werner_pur_ent = tap4_purity_rank4 (werner_rail_vec_norm pent) \<rparr>)"

definition TOOL_ID :: string where
  "TOOL_ID = ''vertex_tensor_mbob_4rail_sputter_0T''"

definition INPUT_VARS :: tensor_mbob_4rail_register where
  "INPUT_VARS = reg_tensor_mbob_sputter_0T"

definition OUTPUT_CERT :: vertex_tensor_mbob_4rail_ausgabe where
  "OUTPUT_CERT = eval_vertex_tensor_mbob_4rail INPUT_VARS"

lemma tm4_cert_selectors:
  shows "out_tm4_keff_0p95nm OUTPUT_CERT = strip_k_eff 50000 1148500 1061900 (19 / 20)"
    and "out_tm4_keff_1p50nm OUTPUT_CERT = strip_k_eff 50000 1148500 1061900 (3 / 2)"
    and "out_tm4_det_4rails OUTPUT_CERT = det4_laplace M_4rails_tomo"
    and "out_tm4_collapse_gcal OUTPUT_CERT
         = millikan_g_cal_guarded ((3 / 20) * (232436 / 10000)) (232436 / 10000)
             ((3 / 100) * (232436 / 10000))"
    and "out_tm4_eps_sq_u2 OUTPUT_CERT = eps_sq_sputter"
    and "out_tm4_eps_w3 OUTPUT_CERT = eps_w3_tile"
    and "out_tm4_eps_w2 OUTPUT_CERT = eps_w2_bottleneck"
    and "out_tm4_mul_test OUTPUT_CERT
         = (four_quad_u_plus (3 / 5) (- (7 / 10))) ^ 2
           - (four_quad_u_minus (3 / 5) (- (7 / 10))) ^ 2"
    and "out_tm4_pwa6_diff OUTPUT_CERT
         = pwa6_thm1_12_4rail_sum (13 / 20) - pwa6_thm1_11_cascade (13 / 20)"
    and "out_tm4_r9_cycles OUTPUT_CERT = newman_buffered_4rail_cycles 9 34"
    and "out_tm4_ket_n2_out OUTPUT_CERT = tm4_sd01_compose_idx 2 0"
    and "out_tm4_ket_n3_out OUTPUT_CERT = tm4_sd02_compose_idx 2 1"
    and "out_tm4_ket_n4_out OUTPUT_CERT = tm4_sd31_compose_idx 2 3"
    and "out_tm4_ket_n5_in OUTPUT_CERT = tm4_sd41_compose_idx 0 5"
    and "out_tm4_ket_n5_out OUTPUT_CERT = tm4_sd41_compose_idx 1 5"
    and "out_tm4_code_phi_p OUTPUT_CERT
         = tap4_code_3bit (mbob_norm_rail_vec ((3 / 20) * (232436 / 10000)) (232436 / 10000)
             (17 / 25) (mat4_scale (37 / 5) rho_phi_plus_hel))"
    and "out_tm4_code_psi_p OUTPUT_CERT
         = tap4_code_3bit (mbob_norm_rail_vec ((3 / 20) * (232436 / 10000)) (232436 / 10000)
             (17 / 25) (mat4_scale (37 / 5) rho_psi_plus_beth))"
    and "out_tm4_code_phi_m OUTPUT_CERT
         = tap4_code_3bit (mbob_norm_rail_vec ((3 / 20) * (232436 / 10000)) (232436 / 10000)
             (17 / 25) (mat4_scale (37 / 5) rho_phi_minus_hel))"
    and "out_tm4_code_psi_m OUTPUT_CERT
         = tap4_code_3bit (mbob_norm_rail_vec ((3 / 20) * (232436 / 10000)) (232436 / 10000)
             (17 / 25) (mat4_scale (37 / 5) rho_psi_minus_beth))"
    and "out_tm4_code_mix_h OUTPUT_CERT
         = tap4_code_3bit (mbob_norm_rail_vec ((3 / 20) * (232436 / 10000)) (232436 / 10000)
             (17 / 25) (mat4_scale (37 / 5) rho_mix_hel))"
    and "out_tm4_code_mix_b OUTPUT_CERT
         = tap4_code_3bit (mbob_norm_rail_vec ((3 / 20) * (232436 / 10000)) (232436 / 10000)
             (17 / 25) (mat4_scale (37 / 5) rho_mix_beth))"
    and "out_tm4_werner_c_ent OUTPUT_CERT = werner_concurrence_1clock (3 / 5)"
    and "out_tm4_werner_c_sep OUTPUT_CERT = werner_concurrence_1clock (1 / 3)"
    and "out_tm4_werner_pur_ent OUTPUT_CERT = tap4_purity_rank4 (werner_rail_vec_norm (3 / 5))"
  unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_tensor_mbob_4rail_def
            reg_tensor_mbob_sputter_0T_def Let_def
  by simp_all

theorem execute_task:
  shows "0 < out_tm4_keff_0p95nm OUTPUT_CERT \<and> out_tm4_keff_1p50nm OUTPUT_CERT < 0"
    and "out_tm4_det_4rails OUTPUT_CERT = - 8"
    and "out_tm4_collapse_gcal OUTPUT_CERT = 0"
    and "0 < out_tm4_eps_sq_u2 OUTPUT_CERT \<and> out_tm4_eps_sq_u2 OUTPUT_CERT < 1 / 1000000"
    and "58 * out_tm4_eps_w3 OUTPUT_CERT < out_tm4_eps_w2 OUTPUT_CERT"
    and "out_tm4_mul_test OUTPUT_CERT = - (21 / 50)"
    and "out_tm4_pwa6_diff OUTPUT_CERT = 0"
    and "out_tm4_r9_cycles OUTPUT_CERT = 87"
    and "out_tm4_ket_n2_out OUTPUT_CERT = 2
         \<and> out_tm4_ket_n3_out OUTPUT_CERT = 6
         \<and> out_tm4_ket_n4_out OUTPUT_CERT = 11
         \<and> out_tm4_ket_n5_in OUTPUT_CERT = 18
         \<and> out_tm4_ket_n5_out OUTPUT_CERT = 26"
    and "mbob_pullback (mat4_add rail_op_S1 rail_op_S2) = bell_W_so
         \<and> mbob_pullback (mat4_sub rail_op_S1 rail_op_S2) = pauli_zz_4
         \<and> mbob_pullback rail_op_S3 = neg_pauli_yy_4
         \<and> mbob_pullback rail_op_S4 = mat4_id"
    and "out_tm4_code_phi_p OUTPUT_CERT = (1, 1, 0)
         \<and> out_tm4_code_psi_p OUTPUT_CERT = (0, 1, 0)
         \<and> out_tm4_code_phi_m OUTPUT_CERT = (1, 0, 1)
         \<and> out_tm4_code_psi_m OUTPUT_CERT = (0, 0, 1)
         \<and> out_tm4_code_mix_h OUTPUT_CERT = (1, 0, 0)
         \<and> out_tm4_code_mix_b OUTPUT_CERT = (0, 0, 0)"
    and "distinct
           [out_tm4_code_phi_p OUTPUT_CERT,
            out_tm4_code_psi_p OUTPUT_CERT,
            out_tm4_code_phi_m OUTPUT_CERT,
            out_tm4_code_psi_m OUTPUT_CERT,
            out_tm4_code_mix_h OUTPUT_CERT,
            out_tm4_code_mix_b OUTPUT_CERT]"
    and "out_tm4_werner_c_ent OUTPUT_CERT = 2 / 5
         \<and> out_tm4_werner_c_sep OUTPUT_CERT = 0
         \<and> out_tm4_werner_pur_ent OUTPUT_CERT = 13 / 25"
    and "\<And>F x. 0 \<le> mat4_quad_form (tm4_gram_ptrace tm4_sum8 F) x
                \<and> 0 \<le> mat4_trace (tm4_gram_ptrace tm4_sum8 F)"
    and "\<And>p. \<lbrakk>0 \<le> p; p \<le> 1\<rbrakk>
              \<Longrightarrow> (0 < werner_concurrence_1clock p) \<longleftrightarrow> (1 / 3 < p)"
proof -
  show "0 < out_tm4_keff_0p95nm OUTPUT_CERT \<and> out_tm4_keff_1p50nm OUTPUT_CERT < 0"
    unfolding tm4_cert_selectors(1) tm4_cert_selectors(2) strip_k_eff_def by simp

  show "out_tm4_det_4rails OUTPUT_CERT = - 8"
    unfolding tm4_cert_selectors(3) by (rule M_4rails_tomo_rank4_det_and_exact_inverse(1))

  have hu_pos: "(0 :: real) < 232436 / 10000" by simp
  show "out_tm4_collapse_gcal OUTPUT_CERT = 0"
    unfolding tm4_cert_selectors(4)
    by (rule multidomain_1p5nm_labyrinth_collapse_blocked(2)[OF hu_pos])

  show "0 < out_tm4_eps_sq_u2 OUTPUT_CERT \<and> out_tm4_eps_sq_u2 OUTPUT_CERT < 1 / 1000000"
    unfolding tm4_cert_selectors(5) eps_sq_sputter_def by simp

  show "58 * out_tm4_eps_w3 OUTPUT_CERT < out_tm4_eps_w2 OUTPUT_CERT"
    unfolding tm4_cert_selectors(6) tm4_cert_selectors(7)
              eps_w3_tile_def eps_w2_bottleneck_def by simp

  have h1_pos: "(0 :: real) < 1" and h1_nz: "(1 :: real) \<noteq> 0" by simp_all
  have h_mul_id:
    "(four_quad_u_plus (3 / 5) (- (7 / 10))) ^ 2 - (four_quad_u_minus (3 / 5) (- (7 / 10))) ^ 2
     = (3 / 5 :: real) * (- (7 / 10))"
    by (rule four_quadrant_4rail_multiplier_exact_and_trimmed(1)[OF h1_pos h1_nz h1_nz])
  show "out_tm4_mul_test OUTPUT_CERT = - (21 / 50)"
    unfolding tm4_cert_selectors(8) h_mul_id by simp

  have h_pwa_eq: "pwa6_thm1_12_4rail_sum (13 / 20) = pwa6_thm1_11_cascade (13 / 20)"
    by (rule holstermann_thm1_12_and_thm1_11_exact_equivalence(3))
  show "out_tm4_pwa6_diff OUTPUT_CERT = 0"
    unfolding tm4_cert_selectors(9) h_pwa_eq by simp

  show "out_tm4_r9_cycles OUTPUT_CERT = 87"
    unfolding tm4_cert_selectors(10) newman_buffered_4rail_cycles_def by simp

  show "out_tm4_ket_n2_out OUTPUT_CERT = 2
        \<and> out_tm4_ket_n3_out OUTPUT_CERT = 6
        \<and> out_tm4_ket_n4_out OUTPUT_CERT = 11
        \<and> out_tm4_ket_n5_in OUTPUT_CERT = 18
        \<and> out_tm4_ket_n5_out OUTPUT_CERT = 26"
    unfolding tm4_cert_selectors(11) tm4_cert_selectors(12) tm4_cert_selectors(13)
              tm4_cert_selectors(14) tm4_cert_selectors(15)
    using tm4_superdense_ket_witnesses_n2_to_n5 by simp

  show "mbob_pullback (mat4_add rail_op_S1 rail_op_S2) = bell_W_so
        \<and> mbob_pullback (mat4_sub rail_op_S1 rail_op_S2) = pauli_zz_4
        \<and> mbob_pullback rail_op_S3 = neg_pauli_yy_4
        \<and> mbob_pullback rail_op_S4 = mat4_id"
    using M_bob_orthogonal_and_four_rail_pauli_pullbacks(6,7,8,9) by simp

  have hgam_pos: "(0 :: real) < 17 / 25" by simp
  have hwsp_pos: "(0 :: real) < 37 / 5" by simp
  have hguard_ok: "(3 / 20 :: real) * (232436 / 10000) \<le> (17 / 25) * (37 / 5) * (232436 / 10000)"
    by simp

  have c_hp: "out_tm4_code_phi_p OUTPUT_CERT = (1, 1, 0)"
    unfolding tm4_cert_selectors(16)
    by (rule mbob_first_order_6way_bell_and_mixture_separation(2)[OF hu_pos hgam_pos hwsp_pos hguard_ok])
  have c_pp: "out_tm4_code_psi_p OUTPUT_CERT = (0, 1, 0)"
    unfolding tm4_cert_selectors(17)
    by (rule mbob_first_order_6way_bell_and_mixture_separation(3)[OF hu_pos hgam_pos hwsp_pos hguard_ok])
  have c_hm: "out_tm4_code_phi_m OUTPUT_CERT = (1, 0, 1)"
    unfolding tm4_cert_selectors(18)
    by (rule mbob_first_order_6way_bell_and_mixture_separation(4)[OF hu_pos hgam_pos hwsp_pos hguard_ok])
  have c_pm: "out_tm4_code_psi_m OUTPUT_CERT = (0, 0, 1)"
    unfolding tm4_cert_selectors(19)
    by (rule mbob_first_order_6way_bell_and_mixture_separation(5)[OF hu_pos hgam_pos hwsp_pos hguard_ok])
  have c_mh: "out_tm4_code_mix_h OUTPUT_CERT = (1, 0, 0)"
    unfolding tm4_cert_selectors(20)
    by (rule mbob_first_order_6way_bell_and_mixture_separation(6)[OF hu_pos hgam_pos hwsp_pos hguard_ok])
  have c_mb: "out_tm4_code_mix_b OUTPUT_CERT = (0, 0, 0)"
    unfolding tm4_cert_selectors(21)
    by (rule mbob_first_order_6way_bell_and_mixture_separation(7)[OF hu_pos hgam_pos hwsp_pos hguard_ok])

  show "out_tm4_code_phi_p OUTPUT_CERT = (1, 1, 0)
        \<and> out_tm4_code_psi_p OUTPUT_CERT = (0, 1, 0)
        \<and> out_tm4_code_phi_m OUTPUT_CERT = (1, 0, 1)
        \<and> out_tm4_code_psi_m OUTPUT_CERT = (0, 0, 1)
        \<and> out_tm4_code_mix_h OUTPUT_CERT = (1, 0, 0)
        \<and> out_tm4_code_mix_b OUTPUT_CERT = (0, 0, 0)"
    using c_hp c_pp c_hm c_pm c_mh c_mb by simp

  show "distinct
          [out_tm4_code_phi_p OUTPUT_CERT,
           out_tm4_code_psi_p OUTPUT_CERT,
           out_tm4_code_phi_m OUTPUT_CERT,
           out_tm4_code_psi_m OUTPUT_CERT,
           out_tm4_code_mix_h OUTPUT_CERT,
           out_tm4_code_mix_b OUTPUT_CERT]"
    unfolding c_hp c_pp c_hm c_pm c_mh c_mb by simp

  have hp_ent0: "(0 :: real) \<le> 3 / 5" and hp_ent1: "(3 / 5 :: real) \<le> 1"
   and hp_ent_gt: "(1 / 3 :: real) < 3 / 5" by simp_all
  have hp_sep0: "(0 :: real) \<le> 1 / 3" and hp_sep1: "(1 / 3 :: real) \<le> 1"
   and hp_sep_le: "(1 / 3 :: real) \<le> 1 / 3" by simp_all

  have hw_c_ent_pair:
    "werner_concurrence_1clock (3 / 5) = (1 / 2) * (3 * (3 / 5) - 1)
     \<and> 0 < werner_concurrence_1clock (3 / 5)"
    by (rule werner_4d_rank4_tomography_purity_and_wootters_threshold(8)[OF hp_ent0 hp_ent1 hp_ent_gt])
  have hw_c_ent: "out_tm4_werner_c_ent OUTPUT_CERT = 2 / 5"
    unfolding tm4_cert_selectors(22) conjunct1[OF hw_c_ent_pair] by simp
  have hw_c_sep: "out_tm4_werner_c_sep OUTPUT_CERT = 0"
    unfolding tm4_cert_selectors(23)
    by (rule werner_4d_rank4_tomography_purity_and_wootters_threshold(7)[OF hp_sep0 hp_sep1 hp_sep_le])
  have hw_pur_ent: "out_tm4_werner_pur_ent OUTPUT_CERT = 13 / 25"
  proof -
    have "out_tm4_werner_pur_ent OUTPUT_CERT = (1 / 4) * (1 + 3 * ((3 / 5 :: real) ^ 2))"
      unfolding tm4_cert_selectors(24)
      by (rule werner_4d_rank4_tomography_purity_and_wootters_threshold(5)[OF hp_ent0 hp_ent1])
    also have "... = 13 / 25"
      by (simp add: power2_eq_square)
    finally show ?thesis .
  qed
  show "out_tm4_werner_c_ent OUTPUT_CERT = 2 / 5
        \<and> out_tm4_werner_c_sep OUTPUT_CERT = 0
        \<and> out_tm4_werner_pur_ent OUTPUT_CERT = 13 / 25"
    using hw_c_ent hw_c_sep hw_pur_ent by simp

  show "\<And>F x. 0 \<le> mat4_quad_form (tm4_gram_ptrace tm4_sum8 F) x
               \<and> 0 \<le> mat4_trace (tm4_gram_ptrace tm4_sum8 F)"
  proof -
    fix F :: "nat \<Rightarrow> nat \<Rightarrow> real" and x :: "nat \<Rightarrow> real"
    show "0 \<le> mat4_quad_form (tm4_gram_ptrace tm4_sum8 F) x
          \<and> 0 \<le> mat4_trace (tm4_gram_ptrace tm4_sum8 F)"
      by (rule conjI[OF tm4_gram_ptrace_5qubit_sum8_sos(1) tm4_gram_ptrace_5qubit_sum8_sos(2)])
  qed

  show "\<And>p. \<lbrakk>0 \<le> p; p \<le> 1\<rbrakk>
             \<Longrightarrow> (0 < werner_concurrence_1clock p) \<longleftrightarrow> (1 / 3 < p)"
  proof -
    fix p :: real assume h0: "0 \<le> p" and h1: "p \<le> 1"
    show "(0 < werner_concurrence_1clock p) \<longleftrightarrow> (1 / 3 < p)"
      by (rule werner_4d_rank4_tomography_purity_and_wootters_threshold(9)[OF h0 h1])
  qed
qed

end
