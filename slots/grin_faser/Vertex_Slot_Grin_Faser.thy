theory Vertex_Slot_Grin_Faser
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Werte_Uebergabe_Grin_Faser
    Beth_Qudit_Tomographie_Bridge
begin

(* =========================================================================
   SCHICHT 3 (SUBSLOT GRIN_FASER & CARBONSYMNQUBITS N=2..5 LEITER):
   Verbindet die iridiumfreie Quarzglas-GRIN-Faser (Saito 2023, Schicht 2)
   mit Bausteinen 3 bis 5 aus Beth_Qudit_Tomographie_Bridge (ohne Lissajous /
   ohne Tensor_Rahmen_Check) ueber alle vier CarbonSymnqubits-Stufen:
     - N = 2 (4x4,  sd_0_1): Baustein 5 (reiner Spin-Bahn-Bell-Kern)
     - N = 3 (8x8,  sd_0_2): Baustein 4 (Spinmodul->Port CPT & Poincare-Kugel)
     - N = 4 (16x16,sd_3_1): Baustein 3 (32-Pt-Ringparitaet hat_spp=False/True)
     - N = 5 (32x32,sd_4_1): Gesamtregister inkl. Medium-Bit hat_spp.
   Reines 7-Bit-ASCII fuer Session Toolbar_Tests.
   ========================================================================= *)

(* --- 1. Parametrische Register-Leiter 2^N -> 4x4 fuer N in {2, 3, 4, 5} --- *)

lemma gf_sum4_cong_lt:
  fixes f g :: "nat \<Rightarrow> real"
  assumes "\<And>r. r < 4 \<Longrightarrow> f r = g r"
  shows "sum4_idx f = sum4_idx g"
  unfolding sum4_idx_def using assms by simp

lemma gf_rho4_bell_outside_zero:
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

locale gf_sd_register_stage =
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

definition spec_trace :: "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> real" where
  "spec_trace Sp = sumS (\<lambda>s. Sp s s)"

definition matD_mul ::
  "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)"
where
  "matD_mul A B i j = sumD (\<lambda>k. A i k * B k j)"

definition matD_trace :: "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> real" where
  "matD_trace A = sumD (\<lambda>i. A i i)"

definition matD_expect :: "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> real" where
  "matD_expect RD OpD = matD_trace (matD_mul RD OpD)"

definition matD_variance :: "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> real" where
  "matD_variance RD OpD = matD_expect RD (matD_mul OpD OpD) - (matD_expect RD OpD) ^ 2"

definition lift_AB :: "mat4_real \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)" where
  "lift_AB M i j = (if i < D \<and> j < D \<and> sp_f i = sp_f j then M (ab_f i) (ab_f j) else 0)"

definition prod_state :: "mat4_real \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)" where
  "prod_state Rho4 Sp i j =
     (if i < D \<and> j < D then Rho4 (ab_f i) (ab_f j) * Sp (sp_f i) (sp_f j) else 0)"

definition ptrace_to4 :: "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> mat4_real" where
  "ptrace_to4 RD r c = (if r < 4 \<and> c < 4 then sumS (\<lambda>s. RD (cp_f r s) (cp_f c s)) else 0)"

definition bell_sig_D :: "real \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> real \<times> real" where
  "bell_sig_D u_hel RD =
     (matD_variance RD (lift_AB (bell_U_op u_hel)), matD_expect RD (lift_AB bell_W_so))"

lemma sum4_sumS_fubini:
  fixes G :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" and Op :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "sum4_idx (\<lambda>r. sumS (\<lambda>s. sum4_idx (\<lambda>c. G r c s * Op c r)))
         = sum4_idx (\<lambda>r. sum4_idx (\<lambda>c. sumS (\<lambda>s. G r c s) * Op c r))"
  by (simp add: h_sumS_dist_r h_sumS_sum4_swap)

lemma row_dot_lift_AB:
  fixes RD :: "nat \<Rightarrow> nat \<Rightarrow> real" and Op4 :: mat4_real and r s :: nat
  assumes hr: "r < 4" and hs: "s < S"
  shows "sumD (\<lambda>j. RD (cp_f r s) j * lift_AB Op4 j (cp_f r s))
         = sum4_idx (\<lambda>c. RD (cp_f r s) (cp_f c s) * Op4 c r)"
proof -
  have hi: "cp_f r s < D \<and> ab_f (cp_f r s) = r \<and> sp_f (cp_f r s) = s"
    by (rule h_from_pair[OF hr hs])
  have h_prod: "\<And>c sc. \<lbrakk>c < 4; sc < S\<rbrakk> \<Longrightarrow>
    RD (cp_f r s) (cp_f c sc) * lift_AB Op4 (cp_f c sc) (cp_f r s)
    = (if sc = s then RD (cp_f r s) (cp_f c s) * Op4 c r else 0)"
  proof -
    fix c sc :: nat
    assume hc: "c < 4" and hsc: "sc < S"
    have hj: "cp_f c sc < D \<and> ab_f (cp_f c sc) = c \<and> sp_f (cp_f c sc) = sc"
      by (rule h_from_pair[OF hc hsc])
    show "RD (cp_f r s) (cp_f c sc) * lift_AB Op4 (cp_f c sc) (cp_f r s)
          = (if sc = s then RD (cp_f r s) (cp_f c s) * Op4 c r else 0)"
    proof (cases "sc = s")
      case True
      then show ?thesis unfolding lift_AB_def using hi hj by simp
    next
      case False
      then show ?thesis unfolding lift_AB_def using hi hj by simp
    qed
  qed
  have "sumD (\<lambda>j. RD (cp_f r s) j * lift_AB Op4 j (cp_f r s))
        = sum4_idx (\<lambda>c. sumS (\<lambda>sc. RD (cp_f r s) (cp_f c sc)
                                     * lift_AB Op4 (cp_f c sc) (cp_f r s)))"
    by (rule h_sumD_rearr)
  also have "... = sum4_idx (\<lambda>c. sumS (\<lambda>sc.
                     if sc = s then RD (cp_f r s) (cp_f c s) * Op4 c r else 0))"
    by (intro gf_sum4_cong_lt h_sumS_cong h_prod)
  also have "... = sum4_idx (\<lambda>c. RD (cp_f r s) (cp_f c s) * Op4 c r)"
    unfolding h_sumS_delta_r[OF hs] ..
  finally show ?thesis .
qed

lemma lift_AB_mul:
  fixes M N :: mat4_real
  shows "matD_mul (lift_AB M) (lift_AB N) = lift_AB (mat4_mul M N)"
proof (rule ext, rule ext)
  fix i j :: nat
  have h_out0: "\<And>k. \<not> (i < D \<and> j < D) \<Longrightarrow> lift_AB M i k * lift_AB N k j = 0"
    unfolding lift_AB_def by auto
  have h_ort0: "\<And>k. sp_f i \<noteq> sp_f j \<Longrightarrow> lift_AB M i k * lift_AB N k j = 0"
    unfolding lift_AB_def by auto
  show "matD_mul (lift_AB M) (lift_AB N) i j = lift_AB (mat4_mul M N) i j"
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
        lift_AB M i (cp_f m s) * lift_AB N (cp_f m s) j
        = (if sp_f i = s then M (ab_f i) m * N m (ab_f j) else 0)"
      proof -
        fix m s :: nat assume hm: "m < 4" and hs: "s < S"
        have hms: "cp_f m s < D \<and> ab_f (cp_f m s) = m \<and> sp_f (cp_f m s) = s"
          by (rule h_from_pair[OF hm hs])
        show "lift_AB M i (cp_f m s) * lift_AB N (cp_f m s) j
              = (if sp_f i = s then M (ab_f i) m * N m (ab_f j) else 0)"
        proof (cases "sp_f i = s")
          case True then show ?thesis unfolding lift_AB_def using hi hj h_sp_ij hms by simp
        next
          case False then show ?thesis unfolding lift_AB_def using hi hj h_sp_ij hms by simp
        qed
      qed
      have h_rhs: "lift_AB (mat4_mul M N) i j = mat4_mul M N (ab_f i) (ab_f j)"
        unfolding lift_AB_def using hi hj h_sp_ij by simp
      have "matD_mul (lift_AB M) (lift_AB N) i j
            = sum4_idx (\<lambda>m. sumS (\<lambda>s. lift_AB M i (cp_f m s) * lift_AB N (cp_f m s) j))"
        unfolding matD_mul_def by (rule h_sumD_rearr)
      also have "... = sum4_idx (\<lambda>m. sumS (\<lambda>s.
                         if sp_f i = s then M (ab_f i) m * N m (ab_f j) else 0))"
        by (intro gf_sum4_cong_lt h_sumS_cong hk_eval)
      also have "... = sum4_idx (\<lambda>m. M (ab_f i) m * N m (ab_f j))"
        unfolding h_sumS_delta_l[OF hsi] ..
      also have "... = lift_AB (mat4_mul M N) i j" unfolding h_rhs mat4_mul_def ..
      finally show ?thesis .
    next
      case False
      have h_ort_k: "\<And>k. lift_AB M i k * lift_AB N k j = 0" using False h_ort0 by blast
      have h_lhs0: "matD_mul (lift_AB M) (lift_AB N) i j = 0"
        unfolding matD_mul_def by (rule h_sumD_zero[OF h_ort_k])
      have h_not_c: "\<not> (i < D \<and> j < D \<and> sp_f i = sp_f j)" using False by blast
      have h_rhs0: "lift_AB (mat4_mul M N) i j = 0"
        unfolding lift_AB_def by (rule if_not_P[OF h_not_c])
      show ?thesis unfolding h_lhs0 h_rhs0 ..
    qed
  next
    case False
    have h_out_k: "\<And>k. lift_AB M i k * lift_AB N k j = 0" using False h_out0 by blast
    have h_lhs0: "matD_mul (lift_AB M) (lift_AB N) i j = 0"
      unfolding matD_mul_def by (rule h_sumD_zero[OF h_out_k])
    have h_not_c: "\<not> (i < D \<and> j < D \<and> sp_f i = sp_f j)" using False by blast
    have h_rhs0: "lift_AB (mat4_mul M N) i j = 0"
      unfolding lift_AB_def by (rule if_not_P[OF h_not_c])
    show ?thesis unfolding h_lhs0 h_rhs0 ..
  qed
qed

theorem trace_and_ptrace_reduction:
  fixes RD :: "nat \<Rightarrow> nat \<Rightarrow> real" and Rho4 M :: mat4_real and Sp :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "matD_expect RD (lift_AB M) = mat4_expect (ptrace_to4 RD) M"
    and "matD_variance RD (lift_AB M) = mat4_variance (ptrace_to4 RD) M"
    and "\<lbrakk>spec_trace Sp = 1; \<And>r c. \<not> (r < 4 \<and> c < 4) \<Longrightarrow> Rho4 r c = 0\<rbrakk>
         \<Longrightarrow> ptrace_to4 (prod_state Rho4 Sp) = Rho4"
proof -
  have h_exp_any: "\<And>Op :: mat4_real. matD_expect RD (lift_AB Op) = mat4_expect (ptrace_to4 RD) Op"
  proof -
    fix Op :: mat4_real
    have "matD_expect RD (lift_AB Op)
          = sum4_idx (\<lambda>r. sumS (\<lambda>s. sumD (\<lambda>j. RD (cp_f r s) j * lift_AB Op j (cp_f r s))))"
      unfolding matD_expect_def matD_trace_def matD_mul_def by (rule h_sumD_rearr)
    also have "... = sum4_idx (\<lambda>r. sumS (\<lambda>s. sum4_idx (\<lambda>c. RD (cp_f r s) (cp_f c s) * Op c r)))"
      by (intro gf_sum4_cong_lt h_sumS_cong row_dot_lift_AB)
    also have "... = sum4_idx (\<lambda>r. sum4_idx (\<lambda>c. sumS (\<lambda>s. RD (cp_f r s) (cp_f c s)) * Op c r))"
      by (rule sum4_sumS_fubini)
    also have "... = mat4_expect (ptrace_to4 RD) Op"
      unfolding mat4_expect_def mat4_trace_def mat4_mul_def ptrace_to4_def sum4_idx_def by simp
    finally show "matD_expect RD (lift_AB Op) = mat4_expect (ptrace_to4 RD) Op" .
  qed
  show "matD_expect RD (lift_AB M) = mat4_expect (ptrace_to4 RD) M" by (rule h_exp_any)
  show "matD_variance RD (lift_AB M) = mat4_variance (ptrace_to4 RD) M"
    unfolding matD_variance_def mat4_variance_def lift_AB_mul h_exp_any ..
  show "\<lbrakk>spec_trace Sp = 1; \<And>r c. \<not> (r < 4 \<and> c < 4) \<Longrightarrow> Rho4 r c = 0\<rbrakk>
        \<Longrightarrow> ptrace_to4 (prod_state Rho4 Sp) = Rho4"
  proof (rule ext, rule ext)
    fix r c :: nat
    assume h_tr1: "spec_trace Sp = 1" and h_out: "\<And>ra ca. \<not> (ra < 4 \<and> ca < 4) \<Longrightarrow> Rho4 ra ca = 0"
    show "ptrace_to4 (prod_state Rho4 Sp) r c = Rho4 r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r < 4" and hc: "c < 4" using True by simp_all
      have h_cell: "\<And>s. s < S \<Longrightarrow> prod_state Rho4 Sp (cp_f r s) (cp_f c s) = Rho4 r c * Sp s s"
      proof -
        fix s :: nat assume hs: "s < S"
        have hrs: "cp_f r s < D \<and> ab_f (cp_f r s) = r \<and> sp_f (cp_f r s) = s"
          by (rule h_from_pair[OF hr hs])
        have hcs: "cp_f c s < D \<and> ab_f (cp_f c s) = c \<and> sp_f (cp_f c s) = s"
          by (rule h_from_pair[OF hc hs])
        show "prod_state Rho4 Sp (cp_f r s) (cp_f c s) = Rho4 r c * Sp s s"
          unfolding prod_state_def using hrs hcs by simp
      qed
      have h_ptr_t: "ptrace_to4 (prod_state Rho4 Sp) r c = sumS (\<lambda>s. prod_state Rho4 Sp (cp_f r s) (cp_f c s))"
        unfolding ptrace_to4_def by (rule if_P[OF True])
      have h_sum_t: "sumS (\<lambda>s. prod_state Rho4 Sp (cp_f r s) (cp_f c s)) = sumS (\<lambda>s. Rho4 r c * Sp s s)"
        by (rule h_sumS_cong[OF h_cell])
      have h_fac: "sumS (\<lambda>s. Rho4 r c * Sp s s) = Rho4 r c * spec_trace Sp"
        unfolding spec_trace_def by (rule h_sumS_dist_l)
      show ?thesis unfolding h_ptr_t h_sum_t h_fac h_tr1 by simp
    next
      case False
      have h_lhs: "ptrace_to4 (prod_state Rho4 Sp) r c = 0"
        unfolding ptrace_to4_def by (rule if_not_P[OF False])
      have h_z: "Rho4 r c = 0" by (rule h_out[OF False])
      show ?thesis unfolding h_lhs h_z ..
    qed
  qed
qed

definition bell_sig_list_D :: "real \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (real \<times> real) list" where
  "bell_sig_list_D u_hel Sp =
     [bell_sig_D u_hel (prod_state rho_psi_plus_beth Sp),
      bell_sig_D u_hel (prod_state rho_psi_minus_beth Sp),
      bell_sig_D u_hel (prod_state rho_mix_beth Sp),
      bell_sig_D u_hel (prod_state rho_phi_plus_hel Sp),
      bell_sig_D u_hel (prod_state rho_phi_minus_hel Sp),
      bell_sig_D u_hel (prod_state rho_mix_hel Sp)]"

theorem bell_moments_and_complete_separation_D:
  fixes Sp :: "nat \<Rightarrow> nat \<Rightarrow> real" and u_hel :: real
  assumes h_sp: "spec_trace Sp = 1"
  shows "matD_variance (prod_state rho_psi_plus_beth Sp) (lift_AB (bell_U_op u_hel)) = 0"
    and "matD_variance (prod_state rho_phi_plus_hel Sp) (lift_AB (bell_U_op u_hel)) = u_hel ^ 2"
    and "matD_expect (prod_state rho_psi_plus_beth Sp) (lift_AB bell_W_so) = 1"
    and "matD_expect (prod_state rho_psi_minus_beth Sp) (lift_AB bell_W_so) = - 1"
    and "matD_expect (prod_state rho_mix_beth Sp) (lift_AB bell_W_so) = 0"
    and "u_hel \<noteq> 0 \<Longrightarrow> distinct (bell_sig_list_D u_hel Sp)"
proof -
  have pt1: "ptrace_to4 (prod_state rho_psi_plus_beth Sp) = rho_psi_plus_beth"
    by (rule trace_and_ptrace_reduction(3)[OF h_sp gf_rho4_bell_outside_zero(1)])
  have pt2: "ptrace_to4 (prod_state rho_psi_minus_beth Sp) = rho_psi_minus_beth"
    by (rule trace_and_ptrace_reduction(3)[OF h_sp gf_rho4_bell_outside_zero(2)])
  have pt3: "ptrace_to4 (prod_state rho_mix_beth Sp) = rho_mix_beth"
    by (rule trace_and_ptrace_reduction(3)[OF h_sp gf_rho4_bell_outside_zero(3)])
  have pt4: "ptrace_to4 (prod_state rho_phi_plus_hel Sp) = rho_phi_plus_hel"
    by (rule trace_and_ptrace_reduction(3)[OF h_sp gf_rho4_bell_outside_zero(4)])
  have pt5: "ptrace_to4 (prod_state rho_phi_minus_hel Sp) = rho_phi_minus_hel"
    by (rule trace_and_ptrace_reduction(3)[OF h_sp gf_rho4_bell_outside_zero(5)])
  have pt6: "ptrace_to4 (prod_state rho_mix_hel Sp) = rho_mix_hel"
    by (rule trace_and_ptrace_reduction(3)[OF h_sp gf_rho4_bell_outside_zero(6)])
  have b1: "bell_tomo_signature u_hel rho_psi_plus_beth = (0, 1)"
    by (rule bell_four_states_and_mixtures_complete_separation(2))
  have b2: "bell_tomo_signature u_hel rho_psi_minus_beth = (0, - 1)"
    by (rule bell_four_states_and_mixtures_complete_separation(3))
  have b3: "bell_tomo_signature u_hel rho_mix_beth = (0, 0)"
    by (rule bell_four_states_and_mixtures_complete_separation(4))
  have b4: "bell_tomo_signature u_hel rho_phi_plus_hel = (u_hel ^ 2, 1)"
    by (rule bell_four_states_and_mixtures_complete_separation(5))

  show "matD_variance (prod_state rho_psi_plus_beth Sp) (lift_AB (bell_U_op u_hel)) = 0"
    unfolding trace_and_ptrace_reduction(2) pt1 using b1 by (simp add: bell_tomo_signature_def)
  show "matD_variance (prod_state rho_phi_plus_hel Sp) (lift_AB (bell_U_op u_hel)) = u_hel ^ 2"
    unfolding trace_and_ptrace_reduction(2) pt4 using b4 by (simp add: bell_tomo_signature_def)
  show "matD_expect (prod_state rho_psi_plus_beth Sp) (lift_AB bell_W_so) = 1"
    unfolding trace_and_ptrace_reduction(1) pt1 using b1 by (simp add: bell_tomo_signature_def)
  show "matD_expect (prod_state rho_psi_minus_beth Sp) (lift_AB bell_W_so) = - 1"
    unfolding trace_and_ptrace_reduction(1) pt2 using b2 by (simp add: bell_tomo_signature_def)
  show "matD_expect (prod_state rho_mix_beth Sp) (lift_AB bell_W_so) = 0"
    unfolding trace_and_ptrace_reduction(1) pt3 using b3 by (simp add: bell_tomo_signature_def)

  have s1: "bell_sig_D u_hel (prod_state rho_psi_plus_beth Sp) = bell_tomo_signature u_hel rho_psi_plus_beth"
    unfolding bell_sig_D_def bell_tomo_signature_def trace_and_ptrace_reduction(1) trace_and_ptrace_reduction(2) pt1 ..
  have s2: "bell_sig_D u_hel (prod_state rho_psi_minus_beth Sp) = bell_tomo_signature u_hel rho_psi_minus_beth"
    unfolding bell_sig_D_def bell_tomo_signature_def trace_and_ptrace_reduction(1) trace_and_ptrace_reduction(2) pt2 ..
  have s3: "bell_sig_D u_hel (prod_state rho_mix_beth Sp) = bell_tomo_signature u_hel rho_mix_beth"
    unfolding bell_sig_D_def bell_tomo_signature_def trace_and_ptrace_reduction(1) trace_and_ptrace_reduction(2) pt3 ..
  have s4: "bell_sig_D u_hel (prod_state rho_phi_plus_hel Sp) = bell_tomo_signature u_hel rho_phi_plus_hel"
    unfolding bell_sig_D_def bell_tomo_signature_def trace_and_ptrace_reduction(1) trace_and_ptrace_reduction(2) pt4 ..
  have s5: "bell_sig_D u_hel (prod_state rho_phi_minus_hel Sp) = bell_tomo_signature u_hel rho_phi_minus_hel"
    unfolding bell_sig_D_def bell_tomo_signature_def trace_and_ptrace_reduction(1) trace_and_ptrace_reduction(2) pt5 ..
  have s6: "bell_sig_D u_hel (prod_state rho_mix_hel Sp) = bell_tomo_signature u_hel rho_mix_hel"
    unfolding bell_sig_D_def bell_tomo_signature_def trace_and_ptrace_reduction(1) trace_and_ptrace_reduction(2) pt6 ..
  show "u_hel \<noteq> 0 \<Longrightarrow> distinct (bell_sig_list_D u_hel Sp)"
  proof -
    assume hu: "u_hel \<noteq> 0"
    show "distinct (bell_sig_list_D u_hel Sp)"
      unfolding bell_sig_list_D_def s1 s2 s3 s4 s5 s6
      by (rule bell_four_states_and_mixtures_complete_separation(9)[OF hu])
  qed
qed

end

(* --- 2. Konkrete CarbonSymnqubits-Instanzen N = 2, 3, 4, 5 --- *)

lemma gf_f_suc23:
  fixes f :: "nat \<Rightarrow> real"
  shows "f (Suc (Suc 0)) = f 2" and "f (Suc (Suc (Suc 0))) = f 3"
proof -
  have e2: "Suc (Suc 0) = (2 :: nat)" and e3: "Suc (Suc (Suc 0)) = (3 :: nat)" by simp_all
  show "f (Suc (Suc 0)) = f 2" and "f (Suc (Suc (Suc 0))) = f 3" unfolding e2 e3 by simp_all
qed

definition gf_sum1 :: "(nat \<Rightarrow> real) \<Rightarrow> real" where "gf_sum1 f = f 0"
definition gf_sum2 :: "(nat \<Rightarrow> real) \<Rightarrow> real" where "gf_sum2 f = f 0 + f 1"
definition gf_sum8 :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "gf_sum8 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7"
definition gf_sum16 :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "gf_sum16 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7
              + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15"
definition gf_sum32 :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "gf_sum32 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7
              + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15
              + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23
              + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31"

definition gf_sd01_ab_idx :: "nat \<Rightarrow> nat" where "gf_sd01_ab_idx i = i"
definition gf_sd01_spec_idx :: "nat \<Rightarrow> nat" where "gf_sd01_spec_idx i = 0"
definition gf_sd01_compose_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "gf_sd01_compose_idx r s = r"

definition gf_sd02_ab_idx :: "nat \<Rightarrow> nat" where "gf_sd02_ab_idx i = 2 * ((i div 4) mod 2) + (i mod 2)"
definition gf_sd02_spec_idx :: "nat \<Rightarrow> nat" where "gf_sd02_spec_idx i = (i div 2) mod 2"
definition gf_sd02_compose_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "gf_sd02_compose_idx r s = 4 * (r div 2) + 2 * (s mod 2) + (r mod 2)"

definition gf_sd31_ab_idx :: "nat \<Rightarrow> nat" where "gf_sd31_ab_idx i = 2 * (i mod 2) + ((i div 4) mod 2)"
definition gf_sd31_spec_idx :: "nat \<Rightarrow> nat" where "gf_sd31_spec_idx i = 2 * ((i div 8) mod 2) + ((i div 2) mod 2)"
definition gf_sd31_compose_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "gf_sd31_compose_idx r s = 8 * (s div 2) + 4 * (r mod 2) + 2 * (s mod 2) + (r div 2)"

definition gf_sd41_ab_idx :: "nat \<Rightarrow> nat" where "gf_sd41_ab_idx i = 2 * (i mod 2) + ((i div 8) mod 2)"
definition gf_sd41_spec_idx :: "nat \<Rightarrow> nat" where
  "gf_sd41_spec_idx i = 4 * (i div 16) + 2 * ((i div 4) mod 2) + ((i div 2) mod 2)"
definition gf_sd41_compose_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "gf_sd41_compose_idx r s = 16 * (s div 4) + 8 * (r mod 2) + 4 * ((s div 2) mod 2) + 2 * (s mod 2) + (r div 2)"

definition gf_spec1_u :: "nat \<Rightarrow> nat \<Rightarrow> real" where "gf_spec1_u s1 s2 = (if s1 < 1 \<and> s1 = s2 then 1 else 0)"
definition gf_spec2_u :: "nat \<Rightarrow> nat \<Rightarrow> real" where "gf_spec2_u s1 s2 = (if s1 < 2 \<and> s1 = s2 then 1 / 2 else 0)"
definition gf_spec4_u :: "nat \<Rightarrow> nat \<Rightarrow> real" where "gf_spec4_u s1 s2 = (if s1 < 4 \<and> s1 = s2 then 1 / 4 else 0)"
definition gf_spec8_u :: "nat \<Rightarrow> nat \<Rightarrow> real" where "gf_spec8_u s1 s2 = (if s1 < 8 \<and> s1 = s2 then 1 / 8 else 0)"

interpretation gf_sd2_01: gf_sd_register_stage
  where D = "4" and S = "1" and sumD = "sum4_idx" and sumS = "gf_sum1"
    and ab_f = "gf_sd01_ab_idx" and sp_f = "gf_sd01_spec_idx" and cp_f = "gf_sd01_compose_idx"
proof (unfold_locales)
  fix i :: nat assume hi: "i < 4"
  show "gf_sd01_ab_idx i < 4 \<and> gf_sd01_spec_idx i < 1
        \<and> gf_sd01_compose_idx (gf_sd01_ab_idx i) (gf_sd01_spec_idx i) = i"
    using hi unfolding gf_sd01_ab_idx_def gf_sd01_spec_idx_def gf_sd01_compose_idx_def by simp
next
  fix r s :: nat assume hr: "r < 4" and hs: "s < 1"
  have hs0: "s = 0" using hs by linarith
  show "gf_sd01_compose_idx r s < 4 \<and> gf_sd01_ab_idx (gf_sd01_compose_idx r s) = r
        \<and> gf_sd01_spec_idx (gf_sd01_compose_idx r s) = s"
    using hr hs0 unfolding gf_sd01_ab_idx_def gf_sd01_spec_idx_def gf_sd01_compose_idx_def by simp
next
  fix f :: "nat \<Rightarrow> real" assume "\<And>k. f k = 0"
  then show "sum4_idx f = 0" unfolding sum4_idx_def by simp
next
  fix f :: "nat \<Rightarrow> real"
  show "sum4_idx f = sum4_idx (\<lambda>r. gf_sum1 (\<lambda>s. f (gf_sd01_compose_idx r s)))"
    unfolding sum4_idx_def gf_sum1_def gf_sd01_compose_idx_def by simp
next
  fix f g :: "nat \<Rightarrow> real" assume "\<And>s. s < 1 \<Longrightarrow> f s = g s"
  then show "gf_sum1 f = gf_sum1 g" unfolding gf_sum1_def by simp
next
  fix s0 :: nat and val :: real assume "s0 < 1" then have hc: "s0 = 0" by linarith
  show "gf_sum1 (\<lambda>s. if s0 = s then val else 0) = val" unfolding gf_sum1_def hc by simp
next
  fix s0 :: nat and val :: real assume "s0 < 1" then have hc: "s0 = 0" by linarith
  show "gf_sum1 (\<lambda>s. if s = s0 then val else 0) = val" unfolding gf_sum1_def hc by simp
next
  fix c :: real and f :: "nat \<Rightarrow> real" show "gf_sum1 (\<lambda>s. c * f s) = c * gf_sum1 f" unfolding gf_sum1_def ..
next
  fix f :: "nat \<Rightarrow> real" and x :: real show "gf_sum1 f * x = gf_sum1 (\<lambda>s. f s * x)" unfolding gf_sum1_def ..
next
  fix H :: "nat \<Rightarrow> nat \<Rightarrow> real"
  show "gf_sum1 (\<lambda>s. sum4_idx (\<lambda>c. H c s)) = sum4_idx (\<lambda>c. gf_sum1 (\<lambda>s. H c s))" unfolding gf_sum1_def ..
qed

interpretation gf_sd3_02: gf_sd_register_stage
  where D = "8" and S = "2" and sumD = "gf_sum8" and sumS = "gf_sum2"
    and ab_f = "gf_sd02_ab_idx" and sp_f = "gf_sd02_spec_idx" and cp_f = "gf_sd02_compose_idx"
proof (unfold_locales)
  fix i :: nat assume hi: "i < 8"
  have hc: "i = 0 \<or> i = 1 \<or> i = 2 \<or> i = 3 \<or> i = 4 \<or> i = 5 \<or> i = 6 \<or> i = 7" using hi by linarith
  show "gf_sd02_ab_idx i < 4 \<and> gf_sd02_spec_idx i < 2
        \<and> gf_sd02_compose_idx (gf_sd02_ab_idx i) (gf_sd02_spec_idx i) = i"
    using hc by (elim disjE) (simp_all add: gf_sd02_ab_idx_def gf_sd02_spec_idx_def gf_sd02_compose_idx_def)
next
  fix r s :: nat assume hr: "r < 4" and hs: "s < 2"
  have hrc: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using hr by linarith
  have hsc: "s = 0 \<or> s = 1" using hs by linarith
  show "gf_sd02_compose_idx r s < 8 \<and> gf_sd02_ab_idx (gf_sd02_compose_idx r s) = r
        \<and> gf_sd02_spec_idx (gf_sd02_compose_idx r s) = s"
    using hrc hsc by (elim disjE) (simp_all add: gf_sd02_ab_idx_def gf_sd02_spec_idx_def gf_sd02_compose_idx_def)
next
  fix f :: "nat \<Rightarrow> real" assume "\<And>k. f k = 0"
  then show "gf_sum8 f = 0" unfolding gf_sum8_def by simp
next
  fix f :: "nat \<Rightarrow> real"
  show "gf_sum8 f = sum4_idx (\<lambda>r. gf_sum2 (\<lambda>s. f (gf_sd02_compose_idx r s)))"
    unfolding gf_sum8_def sum4_idx_def gf_sum2_def gf_sd02_compose_idx_def by (simp add: gf_f_suc23 ac_simps)
next
  fix f g :: "nat \<Rightarrow> real" assume "\<And>s. s < 2 \<Longrightarrow> f s = g s"
  then show "gf_sum2 f = gf_sum2 g" unfolding gf_sum2_def by simp
next
  fix s0 :: nat and val :: real assume "s0 < 2" then have hc: "s0 = 0 \<or> s0 = 1" by linarith
  show "gf_sum2 (\<lambda>s. if s0 = s then val else 0) = val" using hc by (elim disjE) (simp_all add: gf_sum2_def)
next
  fix s0 :: nat and val :: real assume "s0 < 2" then have hc: "s0 = 0 \<or> s0 = 1" by linarith
  show "gf_sum2 (\<lambda>s. if s = s0 then val else 0) = val" using hc by (elim disjE) (simp_all add: gf_sum2_def)
next
  fix c :: real and f :: "nat \<Rightarrow> real"
  show "gf_sum2 (\<lambda>s. c * f s) = c * gf_sum2 f" unfolding gf_sum2_def by (simp only: distrib_left)
next
  fix f :: "nat \<Rightarrow> real" and x :: real
  show "gf_sum2 f * x = gf_sum2 (\<lambda>s. f s * x)" unfolding gf_sum2_def by (simp only: distrib_right)
next
  fix H :: "nat \<Rightarrow> nat \<Rightarrow> real"
  show "gf_sum2 (\<lambda>s. sum4_idx (\<lambda>c. H c s)) = sum4_idx (\<lambda>c. gf_sum2 (\<lambda>s. H c s))"
    unfolding gf_sum2_def sum4_idx_def by (simp only: add.assoc add.commute add.left_commute)
qed

interpretation gf_sd4_31: gf_sd_register_stage
  where D = "16" and S = "4" and sumD = "gf_sum16" and sumS = "sum4_idx"
    and ab_f = "gf_sd31_ab_idx" and sp_f = "gf_sd31_spec_idx" and cp_f = "gf_sd31_compose_idx"
proof (unfold_locales)
  fix i :: nat assume hi: "i < 16"
  have h8: "i < 8 \<or> 8 \<le> i" by linarith
  show "gf_sd31_ab_idx i < 4 \<and> gf_sd31_spec_idx i < 4
        \<and> gf_sd31_compose_idx (gf_sd31_ab_idx i) (gf_sd31_spec_idx i) = i"
  proof (rule disjE[OF h8])
    assume "i < 8"
    then have "i = 0 \<or> i = 1 \<or> i = 2 \<or> i = 3 \<or> i = 4 \<or> i = 5 \<or> i = 6 \<or> i = 7" by linarith
    then show ?thesis by (elim disjE) (simp_all add: gf_sd31_ab_idx_def gf_sd31_spec_idx_def gf_sd31_compose_idx_def)
  next
    assume "8 \<le> i"
    then have "i = 8 \<or> i = 9 \<or> i = 10 \<or> i = 11 \<or> i = 12 \<or> i = 13 \<or> i = 14 \<or> i = 15" using hi by linarith
    then show ?thesis by (elim disjE) (simp_all add: gf_sd31_ab_idx_def gf_sd31_spec_idx_def gf_sd31_compose_idx_def)
  qed
next
  fix r s :: nat assume hr: "r < 4" and hs: "s < 4"
  have hrc: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using hr by linarith
  have hsc: "s = 0 \<or> s = 1 \<or> s = 2 \<or> s = 3" using hs by linarith
  show "gf_sd31_compose_idx r s < 16 \<and> gf_sd31_ab_idx (gf_sd31_compose_idx r s) = r
        \<and> gf_sd31_spec_idx (gf_sd31_compose_idx r s) = s"
    using hrc hsc by (elim disjE) (simp_all add: gf_sd31_ab_idx_def gf_sd31_spec_idx_def gf_sd31_compose_idx_def)
next
  fix f :: "nat \<Rightarrow> real" assume "\<And>k. f k = 0"
  then show "gf_sum16 f = 0" unfolding gf_sum16_def by simp
next
  fix f :: "nat \<Rightarrow> real"
  show "gf_sum16 f = sum4_idx (\<lambda>r. sum4_idx (\<lambda>s. f (gf_sd31_compose_idx r s)))"
    unfolding gf_sum16_def sum4_idx_def gf_sd31_compose_idx_def by (simp add: gf_f_suc23 ac_simps)
next
  fix f g :: "nat \<Rightarrow> real" assume "\<And>s. s < 4 \<Longrightarrow> f s = g s"
  then show "sum4_idx f = sum4_idx g" unfolding sum4_idx_def by simp
next
  fix s0 :: nat and val :: real assume "s0 < 4"
  then have hc: "s0 = 0 \<or> s0 = 1 \<or> s0 = 2 \<or> s0 = 3" by linarith
  show "sum4_idx (\<lambda>s. if s0 = s then val else 0) = val" using hc by (elim disjE) (simp_all add: sum4_idx_def)
next
  fix s0 :: nat and val :: real assume "s0 < 4"
  then have hc: "s0 = 0 \<or> s0 = 1 \<or> s0 = 2 \<or> s0 = 3" by linarith
  show "sum4_idx (\<lambda>s. if s = s0 then val else 0) = val" using hc by (elim disjE) (simp_all add: sum4_idx_def)
next
  fix c :: real and f :: "nat \<Rightarrow> real"
  show "sum4_idx (\<lambda>s. c * f s) = c * sum4_idx f" unfolding sum4_idx_def by (simp only: distrib_left)
next
  fix f :: "nat \<Rightarrow> real" and x :: real
  show "sum4_idx f * x = sum4_idx (\<lambda>s. f s * x)" unfolding sum4_idx_def by (simp only: distrib_right)
next
  fix H :: "nat \<Rightarrow> nat \<Rightarrow> real"
  show "sum4_idx (\<lambda>s. sum4_idx (\<lambda>c. H c s)) = sum4_idx (\<lambda>c. sum4_idx (\<lambda>s. H c s))"
    unfolding sum4_idx_def by (simp only: add.assoc add.commute add.left_commute)
qed

interpretation gf_sd5_41: gf_sd_register_stage
  where D = "32" and S = "8" and sumD = "gf_sum32" and sumS = "gf_sum8"
    and ab_f = "gf_sd41_ab_idx" and sp_f = "gf_sd41_spec_idx" and cp_f = "gf_sd41_compose_idx"
proof (unfold_locales)
  fix i :: nat assume hi: "i < 32"
  have h16: "i < 16 \<or> 16 \<le> i" by linarith
  show "gf_sd41_ab_idx i < 4 \<and> gf_sd41_spec_idx i < 8
        \<and> gf_sd41_compose_idx (gf_sd41_ab_idx i) (gf_sd41_spec_idx i) = i"
  proof (rule disjE[OF h16])
    assume h_lt16: "i < 16"
    have h08: "i < 8 \<or> 8 \<le> i" by linarith
    show ?thesis
    proof (rule disjE[OF h08])
      assume "i < 8"
      then have "i = 0 \<or> i = 1 \<or> i = 2 \<or> i = 3 \<or> i = 4 \<or> i = 5 \<or> i = 6 \<or> i = 7" by linarith
      then show ?thesis by (elim disjE) (simp_all add: gf_sd41_ab_idx_def gf_sd41_spec_idx_def gf_sd41_compose_idx_def)
    next
      assume "8 \<le> i"
      then have "i = 8 \<or> i = 9 \<or> i = 10 \<or> i = 11 \<or> i = 12 \<or> i = 13 \<or> i = 14 \<or> i = 15" using h_lt16 by linarith
      then show ?thesis by (elim disjE) (simp_all add: gf_sd41_ab_idx_def gf_sd41_spec_idx_def gf_sd41_compose_idx_def)
    qed
  next
    assume h_ge16: "16 \<le> i"
    have h24: "i < 24 \<or> 24 \<le> i" by linarith
    show ?thesis
    proof (rule disjE[OF h24])
      assume "i < 24"
      then have "i = 16 \<or> i = 17 \<or> i = 18 \<or> i = 19 \<or> i = 20 \<or> i = 21 \<or> i = 22 \<or> i = 23" using h_ge16 by linarith
      then show ?thesis by (elim disjE) (simp_all add: gf_sd41_ab_idx_def gf_sd41_spec_idx_def gf_sd41_compose_idx_def)
    next
      assume "24 \<le> i"
      then have "i = 24 \<or> i = 25 \<or> i = 26 \<or> i = 27 \<or> i = 28 \<or> i = 29 \<or> i = 30 \<or> i = 31" using hi by linarith
      then show ?thesis by (elim disjE) (simp_all add: gf_sd41_ab_idx_def gf_sd41_spec_idx_def gf_sd41_compose_idx_def)
    qed
  qed
next
  fix r s :: nat assume hr: "r < 4" and hs: "s < 8"
  have hrc: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using hr by linarith
  have hsc: "s = 0 \<or> s = 1 \<or> s = 2 \<or> s = 3 \<or> s = 4 \<or> s = 5 \<or> s = 6 \<or> s = 7" using hs by linarith
  show "gf_sd41_compose_idx r s < 32 \<and> gf_sd41_ab_idx (gf_sd41_compose_idx r s) = r
        \<and> gf_sd41_spec_idx (gf_sd41_compose_idx r s) = s"
    using hrc hsc by (elim disjE) (simp_all add: gf_sd41_ab_idx_def gf_sd41_spec_idx_def gf_sd41_compose_idx_def)
next
  fix f :: "nat \<Rightarrow> real" assume "\<And>k. f k = 0"
  then show "gf_sum32 f = 0" unfolding gf_sum32_def by simp
next
  fix f :: "nat \<Rightarrow> real"
  show "gf_sum32 f = sum4_idx (\<lambda>r. gf_sum8 (\<lambda>s. f (gf_sd41_compose_idx r s)))"
    unfolding gf_sum32_def sum4_idx_def gf_sum8_def gf_sd41_compose_idx_def by (simp add: gf_f_suc23 ac_simps)
next
  fix f g :: "nat \<Rightarrow> real" assume "\<And>s. s < 8 \<Longrightarrow> f s = g s"
  then show "gf_sum8 f = gf_sum8 g" unfolding gf_sum8_def by simp
next
  fix s0 :: nat and val :: real assume "s0 < 8"
  then have hc: "s0 = 0 \<or> s0 = 1 \<or> s0 = 2 \<or> s0 = 3 \<or> s0 = 4 \<or> s0 = 5 \<or> s0 = 6 \<or> s0 = 7" by linarith
  show "gf_sum8 (\<lambda>s. if s0 = s then val else 0) = val" using hc by (elim disjE) (simp_all add: gf_sum8_def)
next
  fix s0 :: nat and val :: real assume "s0 < 8"
  then have hc: "s0 = 0 \<or> s0 = 1 \<or> s0 = 2 \<or> s0 = 3 \<or> s0 = 4 \<or> s0 = 5 \<or> s0 = 6 \<or> s0 = 7" by linarith
  show "gf_sum8 (\<lambda>s. if s = s0 then val else 0) = val" using hc by (elim disjE) (simp_all add: gf_sum8_def)
next
  fix c :: real and f :: "nat \<Rightarrow> real"
  show "gf_sum8 (\<lambda>s. c * f s) = c * gf_sum8 f" unfolding gf_sum8_def by (simp only: distrib_left)
next
  fix f :: "nat \<Rightarrow> real" and x :: real
  show "gf_sum8 f * x = gf_sum8 (\<lambda>s. f s * x)" unfolding gf_sum8_def by (simp only: distrib_right)
next
  fix H :: "nat \<Rightarrow> nat \<Rightarrow> real"
  show "gf_sum8 (\<lambda>s. sum4_idx (\<lambda>c. H c s)) = sum4_idx (\<lambda>c. gf_sum8 (\<lambda>s. H c s))"
    unfolding gf_sum8_def sum4_idx_def by (simp only: add.assoc add.commute add.left_commute)
qed

lemma gf_spec_uniform_traces_one:
  shows "gf_sd2_01.spec_trace gf_spec1_u = 1"
    and "gf_sd3_02.spec_trace gf_spec2_u = 1"
    and "gf_sd4_31.spec_trace gf_spec4_u = 1"
    and "gf_sd5_41.spec_trace gf_spec8_u = 1"
  unfolding gf_sd2_01.spec_trace_def gf_sd3_02.spec_trace_def
            gf_sd4_31.spec_trace_def gf_sd5_41.spec_trace_def
            gf_spec1_u_def gf_spec2_u_def gf_spec4_u_def gf_spec8_u_def
            gf_sum1_def gf_sum2_def sum4_idx_def gf_sum8_def
  by simp_all

lemma gf_superdense_ket_witnesses_n2_to_n5:
  shows "gf_sd01_compose_idx 0 0 = 0 \<and> gf_sd01_compose_idx 2 0 = 2"
    and "gf_sd02_compose_idx 0 1 = 2 \<and> gf_sd02_compose_idx 2 1 = 6"
    and "gf_sd31_compose_idx 0 3 = 10 \<and> gf_sd31_compose_idx 2 3 = 11"
    and "gf_sd41_compose_idx 0 5 = 18 \<and> gf_sd41_compose_idx 1 5 = 26"
  unfolding gf_sd01_compose_idx_def gf_sd02_compose_idx_def
            gf_sd31_compose_idx_def gf_sd41_compose_idx_def
  by simp_all

(* --- 3. Iridiumfreie 32-Pt-GRIN-Ringparitaet (Baustein 3, hat_spp = False) --- *)

theorem grin_dielectric_32pt_all_modes_odd_channel_separation:
  fixes A_rad om_tau k_tr_r :: real and m :: nat
  assumes hA: "A_rad \<noteq> 0"
    and hk_gt: "0 < k_tr_r"
    and hk_lt: "2 * k_tr_r < pi"
    and hm_lo: "1 \<le> m"
    and hm_hi: "m \<le> 5"
  defines "I_pos \<equiv> spintronic_jf_ring 32 False A_rad om_tau k_tr_r (int m)"
    and "I_neg \<equiv> spintronic_jf_ring 32 False A_rad om_tau k_tr_r (- int m)"
  shows "0 < ring_inner_prod 32 (ring_odd_part 32 I_pos) (ring_odd_part 32 I_pos)"
    and "ring_inner_prod 32 (ring_odd_part 32 I_neg) (ring_odd_part 32 I_pos) < 0"
proof -
  have hm15: "m \<le> 15" using hm_hi by linarith
  have h_no_spp: "even m \<or> \<not> False" by simp
  show "0 < ring_inner_prod 32 (ring_odd_part 32 I_pos) (ring_odd_part 32 I_pos)"
    unfolding I_pos_def
    by (rule spintronic_32pt_oam_sign_correlator_separation(2)[OF hA hk_gt hk_lt hm_lo hm15])
  show "ring_inner_prod 32 (ring_odd_part 32 I_neg) (ring_odd_part 32 I_pos) < 0"
    unfolding I_pos_def I_neg_def
    by (rule spintronic_32pt_oam_sign_correlator_separation(4)[OF hA hk_gt hk_lt hm_lo hm15 h_no_spp])
qed

(* --- 4. Annahmenfreier Schicht-3-Endpunkt fuer Session Toolbar_Tests --- *)

record vertex_grin_faser_ausgabe =
  out_gf_ket_n2_out     :: nat
  out_gf_ket_n3_out     :: nat
  out_gf_ket_n4_out     :: nat
  out_gf_ket_n5_out     :: nat
  out_gf_caustic_ell5   :: real
  out_gf_caustic_ell6   :: real
  out_gf_rcore_sq       :: real
  out_gf_lg_peak_ell2   :: real
  out_gf_bessel_sq_ell2 :: real
  out_gf_dbeta_beth1    :: real
  out_gf_dbeta_beth2    :: real
  out_gf_jz_beth1       :: real
  out_gf_jz_parallel    :: real
  out_gf_poincare_norm  :: real
  out_gf_sam_dec_neg    :: int
  out_gf_sam_dec_zero   :: int
  out_gf_sam_dec_pos    :: int
  out_gf_var16_beth     :: real
  out_gf_var16_hel      :: real
  out_gf_w8_psi_p       :: real
  out_gf_w16_psi_m      :: real
  out_gf_w32_mix        :: real

definition eval_vertex_grin_faser :: "grin_faser_register \<Rightarrow> vertex_grin_faser_ausgabe" where
  "eval_vertex_grin_faser reg =
     (let w0   = gf_w_0_m reg;
          rc   = gf_r_core_m reg;
          nph  = gf_n_photons reg;
          j_p  = saito_total_jz nph 1 1;
          op16 = gf_sd4_31.lift_AB (bell_U_op j_p);
          r8p  = gf_sd3_02.prod_state rho_psi_plus_beth gf_spec2_u;
          r16p = gf_sd4_31.prod_state rho_psi_plus_beth gf_spec4_u;
          r16m = gf_sd4_31.prod_state rho_psi_minus_beth gf_spec4_u;
          r16h = gf_sd4_31.prod_state rho_phi_plus_hel gf_spec4_u;
          r32x = gf_sd5_41.prod_state rho_mix_beth gf_spec8_u
      in \<lparr>
         out_gf_ket_n2_out     = gf_sd01_compose_idx 2 0,
         out_gf_ket_n3_out     = gf_sd02_compose_idx 2 1,
         out_gf_ket_n4_out     = gf_sd31_compose_idx 2 3,
         out_gf_ket_n5_out     = gf_sd41_compose_idx 1 5,
         out_gf_caustic_ell5   = grin_caustic_r_sq w0 0 5,
         out_gf_caustic_ell6   = grin_caustic_r_sq w0 0 6,
         out_gf_rcore_sq       = rc ^ 2,
         out_gf_lg_peak_ell2   = grin_lg_peak_r_sq w0 2,
         out_gf_bessel_sq_ell2 = grin_bessel_matched_r_sq w0 2,
         out_gf_dbeta_beth1    = grin_vec_dbeta_sq 1 1 (- 1),
         out_gf_dbeta_beth2    = grin_vec_dbeta_sq 1 (- 1) 1,
         out_gf_jz_beth1       = saito_total_jz nph 1 (- 1),
         out_gf_jz_parallel    = j_p,
         out_gf_poincare_norm  = poincare_norm_sq (pi / 4) (1 / 2),
         out_gf_sam_dec_neg    = tomo_decode_sam_disc (- 1) 0 1 (- 1),
         out_gf_sam_dec_zero   = tomo_decode_sam_disc (- 1) 0 1 0,
         out_gf_sam_dec_pos    = tomo_decode_sam_disc (- 1) 0 1 1,
         out_gf_var16_beth     = gf_sd4_31.matD_variance r16p op16,
         out_gf_var16_hel      = gf_sd4_31.matD_variance r16h op16,
         out_gf_w8_psi_p       = gf_sd3_02.matD_expect r8p (gf_sd3_02.lift_AB bell_W_so),
         out_gf_w16_psi_m      = gf_sd4_31.matD_expect r16m (gf_sd4_31.lift_AB bell_W_so),
         out_gf_w32_mix        = gf_sd5_41.matD_expect r32x (gf_sd5_41.lift_AB bell_W_so) \<rparr>)"

definition TOOL_ID :: string where
  "TOOL_ID = ''vertex_grin_faser_silica_1550_n2_5''"

definition INPUT_VARS :: grin_faser_register where
  "INPUT_VARS = reg_grin_silica_1550"

definition OUTPUT_CERT :: vertex_grin_faser_ausgabe where
  "OUTPUT_CERT = eval_vertex_grin_faser INPUT_VARS"

lemma gf_cert_selectors:
  shows "out_gf_ket_n2_out OUTPUT_CERT = gf_sd01_compose_idx 2 0"
    and "out_gf_ket_n3_out OUTPUT_CERT = gf_sd02_compose_idx 2 1"
    and "out_gf_ket_n4_out OUTPUT_CERT = gf_sd31_compose_idx 2 3"
    and "out_gf_ket_n5_out OUTPUT_CERT = gf_sd41_compose_idx 1 5"
    and "out_gf_caustic_ell5 OUTPUT_CERT = grin_caustic_r_sq (gf_w_0_m reg_grin_silica_1550) 0 5"
    and "out_gf_caustic_ell6 OUTPUT_CERT = grin_caustic_r_sq (gf_w_0_m reg_grin_silica_1550) 0 6"
    and "out_gf_rcore_sq OUTPUT_CERT = (gf_r_core_m reg_grin_silica_1550) ^ 2"
    and "out_gf_lg_peak_ell2 OUTPUT_CERT = grin_lg_peak_r_sq (11 / 2000000) 2"
    and "out_gf_bessel_sq_ell2 OUTPUT_CERT = grin_bessel_matched_r_sq (11 / 2000000) 2"
    and "out_gf_dbeta_beth1 OUTPUT_CERT = grin_vec_dbeta_sq 1 1 (- 1)"
    and "out_gf_dbeta_beth2 OUTPUT_CERT = grin_vec_dbeta_sq 1 (- 1) 1"
    and "out_gf_jz_beth1 OUTPUT_CERT = saito_total_jz 1 1 (- 1)"
    and "out_gf_jz_parallel OUTPUT_CERT = saito_total_jz 1 1 1"
    and "out_gf_poincare_norm OUTPUT_CERT = poincare_norm_sq (pi / 4) (1 / 2)"
    and "out_gf_sam_dec_neg OUTPUT_CERT = tomo_decode_sam_disc (- 1) 0 1 (- 1)"
    and "out_gf_sam_dec_zero OUTPUT_CERT = tomo_decode_sam_disc (- 1) 0 1 0"
    and "out_gf_sam_dec_pos OUTPUT_CERT = tomo_decode_sam_disc (- 1) 0 1 1"
    and "out_gf_var16_beth OUTPUT_CERT
         = gf_sd4_31.matD_variance (gf_sd4_31.prod_state rho_psi_plus_beth gf_spec4_u)
             (gf_sd4_31.lift_AB (bell_U_op (saito_total_jz 1 1 1)))"
    and "out_gf_var16_hel OUTPUT_CERT
         = gf_sd4_31.matD_variance (gf_sd4_31.prod_state rho_phi_plus_hel gf_spec4_u)
             (gf_sd4_31.lift_AB (bell_U_op (saito_total_jz 1 1 1)))"
    and "out_gf_w8_psi_p OUTPUT_CERT
         = gf_sd3_02.matD_expect (gf_sd3_02.prod_state rho_psi_plus_beth gf_spec2_u)
             (gf_sd3_02.lift_AB bell_W_so)"
    and "out_gf_w16_psi_m OUTPUT_CERT
         = gf_sd4_31.matD_expect (gf_sd4_31.prod_state rho_psi_minus_beth gf_spec4_u)
             (gf_sd4_31.lift_AB bell_W_so)"
    and "out_gf_w32_mix OUTPUT_CERT
         = gf_sd5_41.matD_expect (gf_sd5_41.prod_state rho_mix_beth gf_spec8_u)
             (gf_sd5_41.lift_AB bell_W_so)"
  unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_grin_faser_def
            reg_grin_silica_1550_def Let_def
  by simp_all

theorem execute_task:
  shows "out_gf_ket_n2_out OUTPUT_CERT = 2 \<and> out_gf_ket_n3_out OUTPUT_CERT = 6
         \<and> out_gf_ket_n4_out OUTPUT_CERT = 11 \<and> out_gf_ket_n5_out OUTPUT_CERT = 26"
    and "out_gf_caustic_ell5 OUTPUT_CERT < out_gf_rcore_sq OUTPUT_CERT"
    and "out_gf_rcore_sq OUTPUT_CERT < out_gf_caustic_ell6 OUTPUT_CERT"
    and "out_gf_lg_peak_ell2 OUTPUT_CERT < out_gf_bessel_sq_ell2 OUTPUT_CERT"
    and "out_gf_dbeta_beth1 OUTPUT_CERT = 0 \<and> out_gf_dbeta_beth2 OUTPUT_CERT = 0"
    and "out_gf_jz_beth1 OUTPUT_CERT = 0 \<and> out_gf_jz_parallel OUTPUT_CERT = 2"
    and "out_gf_poincare_norm OUTPUT_CERT = 1"
    and "out_gf_sam_dec_neg OUTPUT_CERT = - 1
         \<and> out_gf_sam_dec_zero OUTPUT_CERT = 0
         \<and> out_gf_sam_dec_pos OUTPUT_CERT = 1"
    and "out_gf_var16_beth OUTPUT_CERT = 0 \<and> out_gf_var16_hel OUTPUT_CERT = 4"
    and "out_gf_w8_psi_p OUTPUT_CERT = 1
         \<and> out_gf_w16_psi_m OUTPUT_CERT = - 1
         \<and> out_gf_w32_mix OUTPUT_CERT = 0"
    and "\<And>A_rad om_tau k_tr_r m.
           \<lbrakk>A_rad \<noteq> 0; 0 < k_tr_r; 2 * k_tr_r < pi; 1 \<le> m; m \<le> 5\<rbrakk> \<Longrightarrow>
           ring_inner_prod 32
             (ring_odd_part 32 (spintronic_jf_ring 32 False A_rad om_tau k_tr_r (- int m)))
             (ring_odd_part 32 (spintronic_jf_ring 32 False A_rad om_tau k_tr_r (int m))) < 0"
    and "distinct (gf_sd2_01.bell_sig_list_D (out_gf_jz_parallel OUTPUT_CERT) gf_spec1_u)"
    and "distinct (gf_sd3_02.bell_sig_list_D (out_gf_jz_parallel OUTPUT_CERT) gf_spec2_u)"
    and "distinct (gf_sd4_31.bell_sig_list_D (out_gf_jz_parallel OUTPUT_CERT) gf_spec4_u)"
    and "distinct (gf_sd5_41.bell_sig_list_D (out_gf_jz_parallel OUTPUT_CERT) gf_spec8_u)"
proof -
  show "out_gf_ket_n2_out OUTPUT_CERT = 2 \<and> out_gf_ket_n3_out OUTPUT_CERT = 6
        \<and> out_gf_ket_n4_out OUTPUT_CERT = 11 \<and> out_gf_ket_n5_out OUTPUT_CERT = 26"
    unfolding gf_cert_selectors(1) gf_cert_selectors(2) gf_cert_selectors(3) gf_cert_selectors(4)
    using gf_superdense_ket_witnesses_n2_to_n5 by simp

  have h5_bd: "abs (5 :: int) \<le> 5" and h6_bd: "6 \<le> abs (6 :: int)" by simp_all
  show "out_gf_caustic_ell5 OUTPUT_CERT < out_gf_rcore_sq OUTPUT_CERT"
    unfolding gf_cert_selectors(5) gf_cert_selectors(7)
    by (rule silica_1550_core_aperture_cutoff(1)[OF h5_bd])
  show "out_gf_rcore_sq OUTPUT_CERT < out_gf_caustic_ell6 OUTPUT_CERT"
    unfolding gf_cert_selectors(6) gf_cert_selectors(7)
    by (rule silica_1550_core_aperture_cutoff(2)[OF h6_bd])

  have hw0_pos: "(0 :: real) < 11 / 2000000" and h2_ge2: "2 \<le> abs (2 :: int)" by simp_all
  show "out_gf_lg_peak_ell2 OUTPUT_CERT < out_gf_bessel_sq_ell2 OUTPUT_CERT"
    unfolding gf_cert_selectors(8) gf_cert_selectors(9)
    by (rule grin_lg_sublinear_vs_bessel_sq(3)[OF hw0_pos h2_ge2])

  have hg1: "(0 :: real) < 1" by simp
  show "out_gf_dbeta_beth1 OUTPUT_CERT = 0 \<and> out_gf_dbeta_beth2 OUTPUT_CERT = 0"
    unfolding gf_cert_selectors(10) gf_cert_selectors(11)
    by (rule grin_soi_splitting_and_beth_degeneracy(2)[OF hg1])

  have hj_eq2: "saito_total_jz 1 1 1 = (2 :: real)" unfolding saito_total_jz_def by simp
  show "out_gf_jz_beth1 OUTPUT_CERT = 0 \<and> out_gf_jz_parallel OUTPUT_CERT = 2"
    unfolding gf_cert_selectors(12) gf_cert_selectors(13) saito_total_jz_def by simp

  have hs3_half: "abs (1 / 2 :: real) \<le> 1" by simp
  show "out_gf_poincare_norm OUTPUT_CERT = 1"
    unfolding gf_cert_selectors(14) by (rule poincare_stokes_sphere_and_equator_guard(1)[OF hs3_half])

  show "out_gf_sam_dec_neg OUTPUT_CERT = - 1
        \<and> out_gf_sam_dec_zero OUTPUT_CERT = 0
        \<and> out_gf_sam_dec_pos OUTPUT_CERT = 1"
    unfolding gf_cert_selectors(15) gf_cert_selectors(16) gf_cert_selectors(17)
              tomo_decode_sam_disc_def by simp

  have hv16b: "out_gf_var16_beth OUTPUT_CERT = 0"
    unfolding gf_cert_selectors(18)
    by (rule gf_sd4_31.bell_moments_and_complete_separation_D(1)[OF gf_spec_uniform_traces_one(3)])
  have hv16h: "out_gf_var16_hel OUTPUT_CERT = (saito_total_jz 1 1 1) ^ 2"
    unfolding gf_cert_selectors(19)
    by (rule gf_sd4_31.bell_moments_and_complete_separation_D(2)[OF gf_spec_uniform_traces_one(3)])
  show "out_gf_var16_beth OUTPUT_CERT = 0 \<and> out_gf_var16_hel OUTPUT_CERT = 4"
    using hv16b hv16h unfolding hj_eq2 by simp

  have hw8: "out_gf_w8_psi_p OUTPUT_CERT = 1"
    unfolding gf_cert_selectors(20)
    by (rule gf_sd3_02.bell_moments_and_complete_separation_D(3)[OF gf_spec_uniform_traces_one(2)])
  have hw16: "out_gf_w16_psi_m OUTPUT_CERT = - 1"
    unfolding gf_cert_selectors(21)
    by (rule gf_sd4_31.bell_moments_and_complete_separation_D(4)[OF gf_spec_uniform_traces_one(3)])
  have hw32: "out_gf_w32_mix OUTPUT_CERT = 0"
    unfolding gf_cert_selectors(22)
    by (rule gf_sd5_41.bell_moments_and_complete_separation_D(5)[OF gf_spec_uniform_traces_one(4)])
  show "out_gf_w8_psi_p OUTPUT_CERT = 1
        \<and> out_gf_w16_psi_m OUTPUT_CERT = - 1
        \<and> out_gf_w32_mix OUTPUT_CERT = 0"
    using hw8 hw16 hw32 by simp

  show "\<And>A_rad om_tau k_tr_r m.
          \<lbrakk>A_rad \<noteq> 0; 0 < k_tr_r; 2 * k_tr_r < pi; 1 \<le> m; m \<le> 5\<rbrakk> \<Longrightarrow>
          ring_inner_prod 32
            (ring_odd_part 32 (spintronic_jf_ring 32 False A_rad om_tau k_tr_r (- int m)))
            (ring_odd_part 32 (spintronic_jf_ring 32 False A_rad om_tau k_tr_r (int m))) < 0"
    by (rule grin_dielectric_32pt_all_modes_odd_channel_separation(2))

  have hj_nz: "out_gf_jz_parallel OUTPUT_CERT \<noteq> 0"
    unfolding gf_cert_selectors(13) hj_eq2 by simp
  show "distinct (gf_sd2_01.bell_sig_list_D (out_gf_jz_parallel OUTPUT_CERT) gf_spec1_u)"
    by (rule gf_sd2_01.bell_moments_and_complete_separation_D(6)[OF gf_spec_uniform_traces_one(1) hj_nz])
  show "distinct (gf_sd3_02.bell_sig_list_D (out_gf_jz_parallel OUTPUT_CERT) gf_spec2_u)"
    by (rule gf_sd3_02.bell_moments_and_complete_separation_D(6)[OF gf_spec_uniform_traces_one(2) hj_nz])
  show "distinct (gf_sd4_31.bell_sig_list_D (out_gf_jz_parallel OUTPUT_CERT) gf_spec4_u)"
    by (rule gf_sd4_31.bell_moments_and_complete_separation_D(6)[OF gf_spec_uniform_traces_one(3) hj_nz])
  show "distinct (gf_sd5_41.bell_sig_list_D (out_gf_jz_parallel OUTPUT_CERT) gf_spec8_u)"
    by (rule gf_sd5_41.bell_moments_and_complete_separation_D(6)[OF gf_spec_uniform_traces_one(4) hj_nz])
qed

end
