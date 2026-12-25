theory Qudit_Ladder_Five_Shell_Demux
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Werte_Uebergabe_Grin_Faser
    Holstermann_Four_Rail_Arithmetic_Bridge
begin

(* =========================================================================
   QUANTENREGISTER- & OPTIK-ENDPUNKT (SCHRITT 6 -- EIGENSTAENDIGER VERTEX):
   Datei: Qudit_Ladder_Five_Shell_Demux.thy

   Formale Isabelle/HOL-Bruecke zu Abschnitt 3 (Panel D) aus
   gauge_muon_holstermann_4rail_lab.py (v2), frei von ML-Imports:
     - Baustein 1 (AKTIV & VOLL BEWIESEN):
         1. Explizite schrittweise Reduktions-Kaskade N=5 -> N=4 -> N=3 -> N=2
            (32x32 -> 16x16 -> 8x8 -> 4x4) ueber qld6_step_ptrace_5_to_4,
            qld6_step_ptrace_4_to_3 und qld6_step_ptrace_3_to_2:
            Exakte Uebereinstimmung mit der Direktspur sowie Invarianz aller
            gelifteten 4x4-Observablen (insb. W_SO) auf allen vier Stufen.
         2. Dimensionskonsistenter, redundanzfreier 10-Register-Qudit-Raum
            (2 x 2 x 5 x 2 x 2 x 11 x 2 x 2 x 3 x 2 -> 21.120 = 4 x 5.280
            = 32 x 660 ohne 11x33-OAM-Doppelzaehlung), C-Order-Registerbijektion
            sowie zweistufige Bad+Leiter-Reduktion (21.120 -> 32 -> 16 -> 8 -> 4).
         3. Disjunkte 33-GRIN-Spin-Bahn-Partition (20 aktive Bell-Zustaende
            auf 5 OAM-Schalen m in {1..5} + 10 lineare s3=0-Moden + 3 Gauss-
            Kernzustaende ell=0 = 33) inkl. bijektiver 5x4-Schalen-Indizierung.
     - Baustein 2 (AKTIV & VOLL BEWIESEN):
         GRIN-Unterraum-Entartung (Delta_beta^2) fuer alle 5 gefuehrten OAM-
         Schalen m in {1..5}, Silica-1550-Aperturschranke |m| <= 5 < 6 sowie
         Beth-Null-Alleinstellung (J_z(m, -1) = 0 <-> m = 1).
     - Baustein 3 (AKTIV & VOLL BEWIESEN):
         Aktiver 5x(4x4)-OAM-Schalen-Demultiplexer mit m_z = -1-Vorzeichenrouting
         W_mz_align = diag(+1, -1, +1, +1) auf Streifen 1 und driftfreier
         S_4-Normierung fuer alle 20 Superdense-Qudit-Bell-Kanaele.
     - Schicht-3-Endpunkt (AKTIV):
         TOOL_ID / INPUT_VARS / OUTPUT_CERT / theorem execute_task.

   Reines 7-Bit-ASCII fuer Session Toolbar_Tests (ohne +-Kombinatoren, ohne sorry).
   ========================================================================= *)


(* =========================================================================
   BAUSTEIN 1A: C-ORDER-STUFEN-LOCALE & REGISTER-INTERPRETER FUER N = 2..5
   ========================================================================= *)

lemma qld6_sum4_cong_lt:
  fixes f g :: "nat \<Rightarrow> real"
  assumes "\<And>r. r < 4 \<Longrightarrow> f r = g r"
  shows "sum4_idx f = sum4_idx g"
  unfolding sum4_idx_def using assms by simp

locale qld6_corder_stage =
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

definition qld6_spec_trace :: "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> real" where
  "qld6_spec_trace Sp = sumS (\<lambda>s. Sp s s)"

definition qld6_matD_mul ::
  "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)"
where
  "qld6_matD_mul A B i j = sumD (\<lambda>k. A i k * B k j)"

definition qld6_matD_trace :: "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> real" where
  "qld6_matD_trace A = sumD (\<lambda>i. A i i)"

definition qld6_matD_expect ::
  "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> real"
where
  "qld6_matD_expect RD OpD = qld6_matD_trace (qld6_matD_mul RD OpD)"

definition qld6_lift_AB :: "mat4_real \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)" where
  "qld6_lift_AB M i j = (if i < D \<and> j < D \<and> sp_f i = sp_f j then M (ab_f i) (ab_f j) else 0)"

definition qld6_prod_state ::
  "mat4_real \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)"
where
  "qld6_prod_state Rho4 Sp i j =
     (if i < D \<and> j < D then Rho4 (ab_f i) (ab_f j) * Sp (sp_f i) (sp_f j) else 0)"

definition qld6_ptrace_AB :: "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> mat4_real" where
  "qld6_ptrace_AB RD r c = (if r < 4 \<and> c < 4 then sumS (\<lambda>s. RD (cp_f r s) (cp_f c s)) else 0)"

lemma qld6_sum4_sumS_fubini:
  fixes G :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" and Op :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "sum4_idx (\<lambda>r. sumS (\<lambda>s. sum4_idx (\<lambda>c. G r c s * Op c r)))
         = sum4_idx (\<lambda>r. sum4_idx (\<lambda>c. sumS (\<lambda>s. G r c s) * Op c r))"
  by (simp add: h_sumS_dist_r h_sumS_sum4_swap)

lemma qld6_row_dot_lift_AB:
  fixes RD :: "nat \<Rightarrow> nat \<Rightarrow> real" and Op4 :: mat4_real and r s :: nat
  assumes hr: "r < 4" and hs: "s < S"
  shows "sumD (\<lambda>j. RD (cp_f r s) j * qld6_lift_AB Op4 j (cp_f r s))
         = sum4_idx (\<lambda>c. RD (cp_f r s) (cp_f c s) * Op4 c r)"
proof -
  have hi: "cp_f r s < D \<and> ab_f (cp_f r s) = r \<and> sp_f (cp_f r s) = s"
    by (rule h_from_pair[OF hr hs])
  have h_prod: "\<And>c sc. \<lbrakk>c < 4; sc < S\<rbrakk> \<Longrightarrow>
    RD (cp_f r s) (cp_f c sc) * qld6_lift_AB Op4 (cp_f c sc) (cp_f r s)
    = (if sc = s then RD (cp_f r s) (cp_f c s) * Op4 c r else 0)"
  proof -
    fix c sc :: nat
    assume hc: "c < 4" and hsc: "sc < S"
    have hj: "cp_f c sc < D \<and> ab_f (cp_f c sc) = c \<and> sp_f (cp_f c sc) = sc"
      by (rule h_from_pair[OF hc hsc])
    show "RD (cp_f r s) (cp_f c sc) * qld6_lift_AB Op4 (cp_f c sc) (cp_f r s)
          = (if sc = s then RD (cp_f r s) (cp_f c s) * Op4 c r else 0)"
    proof (cases "sc = s")
      case True
      then show ?thesis unfolding qld6_lift_AB_def using hi hj by simp
    next
      case False
      then show ?thesis unfolding qld6_lift_AB_def using hi hj by simp
    qed
  qed
  have "sumD (\<lambda>j. RD (cp_f r s) j * qld6_lift_AB Op4 j (cp_f r s))
        = sum4_idx (\<lambda>c. sumS (\<lambda>sc. RD (cp_f r s) (cp_f c sc)
                                     * qld6_lift_AB Op4 (cp_f c sc) (cp_f r s)))"
    by (rule h_sumD_rearr)
  also have "... = sum4_idx (\<lambda>c. sumS (\<lambda>sc.
                     if sc = s then RD (cp_f r s) (cp_f c s) * Op4 c r else 0))"
    by (intro qld6_sum4_cong_lt h_sumS_cong h_prod)
  also have "... = sum4_idx (\<lambda>c. RD (cp_f r s) (cp_f c s) * Op4 c r)"
    unfolding h_sumS_delta_r[OF hs] ..
  finally show ?thesis .
qed

theorem qld6_expect_and_ptrace_reduction:
  fixes RD :: "nat \<Rightarrow> nat \<Rightarrow> real" and Rho4 M :: mat4_real and Sp :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "qld6_matD_expect RD (qld6_lift_AB M) = mat4_expect (qld6_ptrace_AB RD) M"
    and "\<lbrakk>qld6_spec_trace Sp = 1; \<And>r c. \<not> (r < 4 \<and> c < 4) \<Longrightarrow> Rho4 r c = 0\<rbrakk>
         \<Longrightarrow> qld6_ptrace_AB (qld6_prod_state Rho4 Sp) = Rho4"
proof -
  show "qld6_matD_expect RD (qld6_lift_AB M) = mat4_expect (qld6_ptrace_AB RD) M"
  proof -
    have "qld6_matD_expect RD (qld6_lift_AB M)
          = sum4_idx (\<lambda>r. sumS (\<lambda>s. sumD (\<lambda>j. RD (cp_f r s) j * qld6_lift_AB M j (cp_f r s))))"
      unfolding qld6_matD_expect_def qld6_matD_trace_def qld6_matD_mul_def by (rule h_sumD_rearr)
    also have "... = sum4_idx (\<lambda>r. sumS (\<lambda>s. sum4_idx (\<lambda>c. RD (cp_f r s) (cp_f c s) * M c r)))"
      by (intro qld6_sum4_cong_lt h_sumS_cong qld6_row_dot_lift_AB)
    also have "... = sum4_idx (\<lambda>r. sum4_idx (\<lambda>c. sumS (\<lambda>s. RD (cp_f r s) (cp_f c s)) * M c r))"
      by (rule qld6_sum4_sumS_fubini)
    also have "... = mat4_expect (qld6_ptrace_AB RD) M"
      unfolding mat4_expect_def mat4_trace_def mat4_mul_def qld6_ptrace_AB_def sum4_idx_def by simp
    finally show ?thesis .
  qed

  show "\<lbrakk>qld6_spec_trace Sp = 1; \<And>r c. \<not> (r < 4 \<and> c < 4) \<Longrightarrow> Rho4 r c = 0\<rbrakk>
        \<Longrightarrow> qld6_ptrace_AB (qld6_prod_state Rho4 Sp) = Rho4"
  proof (rule ext, rule ext)
    fix r c :: nat
    assume h_tr1: "qld6_spec_trace Sp = 1"
      and h_out: "\<And>ra ca. \<not> (ra < 4 \<and> ca < 4) \<Longrightarrow> Rho4 ra ca = 0"
    show "qld6_ptrace_AB (qld6_prod_state Rho4 Sp) r c = Rho4 r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r < 4" and hc: "c < 4" using True by simp_all
      have h_cell: "\<And>s. s < S \<Longrightarrow> qld6_prod_state Rho4 Sp (cp_f r s) (cp_f c s) = Rho4 r c * Sp s s"
      proof -
        fix s :: nat assume hs: "s < S"
        have hrs: "cp_f r s < D \<and> ab_f (cp_f r s) = r \<and> sp_f (cp_f r s) = s"
          by (rule h_from_pair[OF hr hs])
        have hcs: "cp_f c s < D \<and> ab_f (cp_f c s) = c \<and> sp_f (cp_f c s) = s"
          by (rule h_from_pair[OF hc hs])
        show "qld6_prod_state Rho4 Sp (cp_f r s) (cp_f c s) = Rho4 r c * Sp s s"
          unfolding qld6_prod_state_def using hrs hcs by simp
      qed
      have h_ptr_t: "qld6_ptrace_AB (qld6_prod_state Rho4 Sp) r c
                     = sumS (\<lambda>s. qld6_prod_state Rho4 Sp (cp_f r s) (cp_f c s))"
        unfolding qld6_ptrace_AB_def by (rule if_P[OF True])
      have h_sum_t: "sumS (\<lambda>s. qld6_prod_state Rho4 Sp (cp_f r s) (cp_f c s))
                     = sumS (\<lambda>s. Rho4 r c * Sp s s)"
        by (rule h_sumS_cong[OF h_cell])
      have h_fac: "sumS (\<lambda>s. Rho4 r c * Sp s s) = Rho4 r c * qld6_spec_trace Sp"
        unfolding qld6_spec_trace_def by (rule h_sumS_dist_l)
      show ?thesis unfolding h_ptr_t h_sum_t h_fac h_tr1 by simp
    next
      case False
      have h_lhs: "qld6_ptrace_AB (qld6_prod_state Rho4 Sp) r c = 0"
        unfolding qld6_ptrace_AB_def by (rule if_not_P[OF False])
      have h_z: "Rho4 r c = 0" by (rule h_out[OF False])
      show ?thesis unfolding h_lhs h_z ..
    qed
  qed
qed

end

lemma qld6_f_suc23:
  fixes f :: "nat \<Rightarrow> real"
  shows "f (Suc (Suc 0)) = f 2" and "f (Suc (Suc (Suc 0))) = f 3"
proof -
  have e2: "Suc (Suc 0) = (2 :: nat)" and e3: "Suc (Suc (Suc 0)) = (3 :: nat)" by simp_all
  show "f (Suc (Suc 0)) = f 2" and "f (Suc (Suc (Suc 0))) = f 3" unfolding e2 e3 by simp_all
qed

definition qld6_sum1 :: "(nat \<Rightarrow> real) \<Rightarrow> real" where "qld6_sum1 f = f 0"
definition qld6_sum2 :: "(nat \<Rightarrow> real) \<Rightarrow> real" where "qld6_sum2 f = f 0 + f 1"
definition qld6_sum8 :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "qld6_sum8 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7"
definition qld6_sum16 :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "qld6_sum16 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7
                + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15"
definition qld6_sum32 :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "qld6_sum32 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7
                + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15
                + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23
                + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31"

definition qld6_sd01_ab_idx :: "nat \<Rightarrow> nat" where "qld6_sd01_ab_idx i = i"
definition qld6_sd01_spec_idx :: "nat \<Rightarrow> nat" where "qld6_sd01_spec_idx i = 0"
definition qld6_sd01_compose_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "qld6_sd01_compose_idx r s = r"

definition qld6_sd02_ab_idx :: "nat \<Rightarrow> nat" where
  "qld6_sd02_ab_idx i = 2 * ((i div 4) mod 2) + (i mod 2)"
definition qld6_sd02_spec_idx :: "nat \<Rightarrow> nat" where
  "qld6_sd02_spec_idx i = (i div 2) mod 2"
definition qld6_sd02_compose_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "qld6_sd02_compose_idx r s = 4 * (r div 2) + 2 * (s mod 2) + (r mod 2)"

definition qld6_sd31_ab_idx :: "nat \<Rightarrow> nat" where
  "qld6_sd31_ab_idx i = 2 * (i mod 2) + ((i div 4) mod 2)"
definition qld6_sd31_spec_idx :: "nat \<Rightarrow> nat" where
  "qld6_sd31_spec_idx i = 2 * ((i div 8) mod 2) + ((i div 2) mod 2)"
definition qld6_sd31_compose_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "qld6_sd31_compose_idx r s = 8 * (s div 2) + 4 * (r mod 2) + 2 * (s mod 2) + (r div 2)"

definition qld6_sd41_ab_idx :: "nat \<Rightarrow> nat" where
  "qld6_sd41_ab_idx i = 2 * (i mod 2) + ((i div 8) mod 2)"
definition qld6_sd41_spec_idx :: "nat \<Rightarrow> nat" where
  "qld6_sd41_spec_idx i = 4 * (i div 16) + 2 * ((i div 4) mod 2) + ((i div 2) mod 2)"
definition qld6_sd41_compose_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "qld6_sd41_compose_idx r s =
     16 * (s div 4) + 8 * (r mod 2) + 4 * ((s div 2) mod 2) + 2 * (s mod 2) + (r div 2)"

interpretation qld6_sd2_01: qld6_corder_stage
  where D = "4" and S = "1" and sumD = "sum4_idx" and sumS = "qld6_sum1"
    and ab_f = "qld6_sd01_ab_idx" and sp_f = "qld6_sd01_spec_idx" and cp_f = "qld6_sd01_compose_idx"
proof (unfold_locales)
  fix i :: nat assume hi: "i < 4"
  show "qld6_sd01_ab_idx i < 4 \<and> qld6_sd01_spec_idx i < 1
        \<and> qld6_sd01_compose_idx (qld6_sd01_ab_idx i) (qld6_sd01_spec_idx i) = i"
    using hi unfolding qld6_sd01_ab_idx_def qld6_sd01_spec_idx_def qld6_sd01_compose_idx_def by simp
next
  fix r s :: nat assume hr: "r < 4" and hs: "s < 1"
  have hs0: "s = 0" using hs by linarith
  show "qld6_sd01_compose_idx r s < 4 \<and> qld6_sd01_ab_idx (qld6_sd01_compose_idx r s) = r
        \<and> qld6_sd01_spec_idx (qld6_sd01_compose_idx r s) = s"
    using hr hs0 unfolding qld6_sd01_ab_idx_def qld6_sd01_spec_idx_def qld6_sd01_compose_idx_def by simp
next
  fix f :: "nat \<Rightarrow> real" assume "\<And>k. f k = 0"
  then show "sum4_idx f = 0" unfolding sum4_idx_def by simp
next
  fix f :: "nat \<Rightarrow> real"
  show "sum4_idx f = sum4_idx (\<lambda>r. qld6_sum1 (\<lambda>s. f (qld6_sd01_compose_idx r s)))"
    unfolding sum4_idx_def qld6_sum1_def qld6_sd01_compose_idx_def by simp
next
  fix f g :: "nat \<Rightarrow> real" assume "\<And>s. s < 1 \<Longrightarrow> f s = g s"
  then show "qld6_sum1 f = qld6_sum1 g" unfolding qld6_sum1_def by simp
next
  fix s0 :: nat and val :: real assume "s0 < 1" then have hc: "s0 = 0" by linarith
  show "qld6_sum1 (\<lambda>s. if s0 = s then val else 0) = val" unfolding qld6_sum1_def hc by simp
next
  fix s0 :: nat and val :: real assume "s0 < 1" then have hc: "s0 = 0" by linarith
  show "qld6_sum1 (\<lambda>s. if s = s0 then val else 0) = val" unfolding qld6_sum1_def hc by simp
next
  fix c :: real and f :: "nat \<Rightarrow> real"
  show "qld6_sum1 (\<lambda>s. c * f s) = c * qld6_sum1 f" unfolding qld6_sum1_def ..
next
  fix f :: "nat \<Rightarrow> real" and x :: real
  show "qld6_sum1 f * x = qld6_sum1 (\<lambda>s. f s * x)" unfolding qld6_sum1_def ..
next
  fix H :: "nat \<Rightarrow> nat \<Rightarrow> real"
  show "qld6_sum1 (\<lambda>s. sum4_idx (\<lambda>c. H c s)) = sum4_idx (\<lambda>c. qld6_sum1 (\<lambda>s. H c s))"
    unfolding qld6_sum1_def ..
qed

interpretation qld6_sd3_02: qld6_corder_stage
  where D = "8" and S = "2" and sumD = "qld6_sum8" and sumS = "qld6_sum2"
    and ab_f = "qld6_sd02_ab_idx" and sp_f = "qld6_sd02_spec_idx" and cp_f = "qld6_sd02_compose_idx"
proof (unfold_locales)
  fix i :: nat assume hi: "i < 8"
  have hc: "i = 0 \<or> i = 1 \<or> i = 2 \<or> i = 3 \<or> i = 4 \<or> i = 5 \<or> i = 6 \<or> i = 7" using hi by linarith
  show "qld6_sd02_ab_idx i < 4 \<and> qld6_sd02_spec_idx i < 2
        \<and> qld6_sd02_compose_idx (qld6_sd02_ab_idx i) (qld6_sd02_spec_idx i) = i"
    using hc by (elim disjE) (simp_all add: qld6_sd02_ab_idx_def qld6_sd02_spec_idx_def qld6_sd02_compose_idx_def)
next
  fix r s :: nat assume hr: "r < 4" and hs: "s < 2"
  have hrc: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using hr by linarith
  have hsc: "s = 0 \<or> s = 1" using hs by linarith
  show "qld6_sd02_compose_idx r s < 8 \<and> qld6_sd02_ab_idx (qld6_sd02_compose_idx r s) = r
        \<and> qld6_sd02_spec_idx (qld6_sd02_compose_idx r s) = s"
    using hrc hsc by (elim disjE) (simp_all add: qld6_sd02_ab_idx_def qld6_sd02_spec_idx_def qld6_sd02_compose_idx_def)
next
  fix f :: "nat \<Rightarrow> real" assume "\<And>k. f k = 0"
  then show "qld6_sum8 f = 0" unfolding qld6_sum8_def by simp
next
  fix f :: "nat \<Rightarrow> real"
  show "qld6_sum8 f = sum4_idx (\<lambda>r. qld6_sum2 (\<lambda>s. f (qld6_sd02_compose_idx r s)))"
    unfolding qld6_sum8_def sum4_idx_def qld6_sum2_def qld6_sd02_compose_idx_def
    by (simp add: qld6_f_suc23 ac_simps)
next
  fix f g :: "nat \<Rightarrow> real" assume "\<And>s. s < 2 \<Longrightarrow> f s = g s"
  then show "qld6_sum2 f = qld6_sum2 g" unfolding qld6_sum2_def by simp
next
  fix s0 :: nat and val :: real assume "s0 < 2" then have hc: "s0 = 0 \<or> s0 = 1" by linarith
  show "qld6_sum2 (\<lambda>s. if s0 = s then val else 0) = val"
    using hc by (elim disjE) (simp_all add: qld6_sum2_def)
next
  fix s0 :: nat and val :: real assume "s0 < 2" then have hc: "s0 = 0 \<or> s0 = 1" by linarith
  show "qld6_sum2 (\<lambda>s. if s = s0 then val else 0) = val"
    using hc by (elim disjE) (simp_all add: qld6_sum2_def)
next
  fix c :: real and f :: "nat \<Rightarrow> real"
  show "qld6_sum2 (\<lambda>s. c * f s) = c * qld6_sum2 f"
    unfolding qld6_sum2_def by (simp only: distrib_left)
next
  fix f :: "nat \<Rightarrow> real" and x :: real
  show "qld6_sum2 f * x = qld6_sum2 (\<lambda>s. f s * x)"
    unfolding qld6_sum2_def by (simp only: distrib_right)
next
  fix H :: "nat \<Rightarrow> nat \<Rightarrow> real"
  show "qld6_sum2 (\<lambda>s. sum4_idx (\<lambda>c. H c s)) = sum4_idx (\<lambda>c. qld6_sum2 (\<lambda>s. H c s))"
    unfolding qld6_sum2_def sum4_idx_def by (simp only: add.assoc add.commute add.left_commute)
qed

interpretation qld6_sd4_31: qld6_corder_stage
  where D = "16" and S = "4" and sumD = "qld6_sum16" and sumS = "sum4_idx"
    and ab_f = "qld6_sd31_ab_idx" and sp_f = "qld6_sd31_spec_idx" and cp_f = "qld6_sd31_compose_idx"
proof (unfold_locales)
  fix i :: nat assume hi: "i < 16"
  have h8: "i < 8 \<or> 8 \<le> i" by linarith
  show "qld6_sd31_ab_idx i < 4 \<and> qld6_sd31_spec_idx i < 4
        \<and> qld6_sd31_compose_idx (qld6_sd31_ab_idx i) (qld6_sd31_spec_idx i) = i"
  proof (rule disjE[OF h8])
    assume "i < 8"
    then have "i = 0 \<or> i = 1 \<or> i = 2 \<or> i = 3 \<or> i = 4 \<or> i = 5 \<or> i = 6 \<or> i = 7" by linarith
    then show ?thesis
      by (elim disjE) (simp_all add: qld6_sd31_ab_idx_def qld6_sd31_spec_idx_def qld6_sd31_compose_idx_def)
  next
    assume "8 \<le> i"
    then have "i = 8 \<or> i = 9 \<or> i = 10 \<or> i = 11 \<or> i = 12 \<or> i = 13 \<or> i = 14 \<or> i = 15"
      using hi by linarith
    then show ?thesis
      by (elim disjE) (simp_all add: qld6_sd31_ab_idx_def qld6_sd31_spec_idx_def qld6_sd31_compose_idx_def)
  qed
next
  fix r s :: nat assume hr: "r < 4" and hs: "s < 4"
  have hrc: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using hr by linarith
  have hsc: "s = 0 \<or> s = 1 \<or> s = 2 \<or> s = 3" using hs by linarith
  show "qld6_sd31_compose_idx r s < 16 \<and> qld6_sd31_ab_idx (qld6_sd31_compose_idx r s) = r
        \<and> qld6_sd31_spec_idx (qld6_sd31_compose_idx r s) = s"
    using hrc hsc
    by (elim disjE) (simp_all add: qld6_sd31_ab_idx_def qld6_sd31_spec_idx_def qld6_sd31_compose_idx_def)
next
  fix f :: "nat \<Rightarrow> real" assume "\<And>k. f k = 0"
  then show "qld6_sum16 f = 0" unfolding qld6_sum16_def by simp
next
  fix f :: "nat \<Rightarrow> real"
  show "qld6_sum16 f = sum4_idx (\<lambda>r. sum4_idx (\<lambda>s. f (qld6_sd31_compose_idx r s)))"
    unfolding qld6_sum16_def sum4_idx_def qld6_sd31_compose_idx_def
    by (simp add: qld6_f_suc23 ac_simps)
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

interpretation qld6_sd5_41: qld6_corder_stage
  where D = "32" and S = "8" and sumD = "qld6_sum32" and sumS = "qld6_sum8"
    and ab_f = "qld6_sd41_ab_idx" and sp_f = "qld6_sd41_spec_idx" and cp_f = "qld6_sd41_compose_idx"
proof (unfold_locales)
  fix i :: nat assume hi: "i < 32"
  have h16: "i < 16 \<or> 16 \<le> i" by linarith
  show "qld6_sd41_ab_idx i < 4 \<and> qld6_sd41_spec_idx i < 8
        \<and> qld6_sd41_compose_idx (qld6_sd41_ab_idx i) (qld6_sd41_spec_idx i) = i"
  proof (rule disjE[OF h16])
    assume h_lt16: "i < 16"
    have h08: "i < 8 \<or> 8 \<le> i" by linarith
    show ?thesis
    proof (rule disjE[OF h08])
      assume "i < 8"
      then have "i = 0 \<or> i = 1 \<or> i = 2 \<or> i = 3 \<or> i = 4 \<or> i = 5 \<or> i = 6 \<or> i = 7" by linarith
      then show ?thesis
        by (elim disjE) (simp_all add: qld6_sd41_ab_idx_def qld6_sd41_spec_idx_def qld6_sd41_compose_idx_def)
    next
      assume "8 \<le> i"
      then have "i = 8 \<or> i = 9 \<or> i = 10 \<or> i = 11 \<or> i = 12 \<or> i = 13 \<or> i = 14 \<or> i = 15"
        using h_lt16 by linarith
      then show ?thesis
        by (elim disjE) (simp_all add: qld6_sd41_ab_idx_def qld6_sd41_spec_idx_def qld6_sd41_compose_idx_def)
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
        by (elim disjE) (simp_all add: qld6_sd41_ab_idx_def qld6_sd41_spec_idx_def qld6_sd41_compose_idx_def)
    next
      assume "24 \<le> i"
      then have "i = 24 \<or> i = 25 \<or> i = 26 \<or> i = 27 \<or> i = 28 \<or> i = 29 \<or> i = 30 \<or> i = 31"
        using hi by linarith
      then show ?thesis
        by (elim disjE) (simp_all add: qld6_sd41_ab_idx_def qld6_sd41_spec_idx_def qld6_sd41_compose_idx_def)
    qed
  qed
next
  fix r s :: nat assume hr: "r < 4" and hs: "s < 8"
  have hrc: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using hr by linarith
  have hsc: "s = 0 \<or> s = 1 \<or> s = 2 \<or> s = 3 \<or> s = 4 \<or> s = 5 \<or> s = 6 \<or> s = 7" using hs by linarith
  show "qld6_sd41_compose_idx r s < 32 \<and> qld6_sd41_ab_idx (qld6_sd41_compose_idx r s) = r
        \<and> qld6_sd41_spec_idx (qld6_sd41_compose_idx r s) = s"
    using hrc hsc
    by (elim disjE) (simp_all add: qld6_sd41_ab_idx_def qld6_sd41_spec_idx_def qld6_sd41_compose_idx_def)
next
  fix f :: "nat \<Rightarrow> real" assume "\<And>k. f k = 0"
  then show "qld6_sum32 f = 0" unfolding qld6_sum32_def by simp
next
  fix f :: "nat \<Rightarrow> real"
  show "qld6_sum32 f = sum4_idx (\<lambda>r. qld6_sum8 (\<lambda>s. f (qld6_sd41_compose_idx r s)))"
    unfolding qld6_sum32_def sum4_idx_def qld6_sum8_def qld6_sd41_compose_idx_def
    by (simp add: qld6_f_suc23 ac_simps)
next
  fix f g :: "nat \<Rightarrow> real" assume "\<And>s. s < 8 \<Longrightarrow> f s = g s"
  then show "qld6_sum8 f = qld6_sum8 g" unfolding qld6_sum8_def by simp
next
  fix s0 :: nat and val :: real assume "s0 < 8"
  then have hc: "s0 = 0 \<or> s0 = 1 \<or> s0 = 2 \<or> s0 = 3 \<or> s0 = 4 \<or> s0 = 5 \<or> s0 = 6 \<or> s0 = 7" by linarith
  show "qld6_sum8 (\<lambda>s. if s0 = s then val else 0) = val"
    using hc by (elim disjE) (simp_all add: qld6_sum8_def)
next
  fix s0 :: nat and val :: real assume "s0 < 8"
  then have hc: "s0 = 0 \<or> s0 = 1 \<or> s0 = 2 \<or> s0 = 3 \<or> s0 = 4 \<or> s0 = 5 \<or> s0 = 6 \<or> s0 = 7" by linarith
  show "qld6_sum8 (\<lambda>s. if s = s0 then val else 0) = val"
    using hc by (elim disjE) (simp_all add: qld6_sum8_def)
next
  fix c :: real and f :: "nat \<Rightarrow> real"
  show "qld6_sum8 (\<lambda>s. c * f s) = c * qld6_sum8 f"
    unfolding qld6_sum8_def by (simp only: distrib_left)
next
  fix f :: "nat \<Rightarrow> real" and x :: real
  show "qld6_sum8 f * x = qld6_sum8 (\<lambda>s. f s * x)"
    unfolding qld6_sum8_def by (simp only: distrib_right)
next
  fix H :: "nat \<Rightarrow> nat \<Rightarrow> real"
  show "qld6_sum8 (\<lambda>s. sum4_idx (\<lambda>c. H c s)) = sum4_idx (\<lambda>c. qld6_sum8 (\<lambda>s. H c s))"
    unfolding qld6_sum8_def sum4_idx_def by (simp only: add.assoc add.commute add.left_commute)
qed


(* =========================================================================
   BAUSTEIN 1B: EXPLIZITE SCHRITTWEISE REDUKTIONS-KASKADE N=5 -> N=4 -> N=3 -> N=2
   (32x32 -> 16x16 -> 8x8 -> 4x4, Python: `_reduziere_isabelle_leiter_n5_auf_n2`)
   ========================================================================= *)

definition qld6_embed_s4_b1 :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "qld6_embed_s4_b1 s4 b1 = 4 * (s4 div 2) + 2 * (b1 mod 2) + (s4 mod 2)"

definition qld6_embed_s3_b2 :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "qld6_embed_s3_b2 s3 b2 = 2 * (b2 mod 2) + (s3 mod 2)"

lemma qld6_sum8_rearr_5_to_4:
  fixes f :: "nat \<Rightarrow> real"
  shows "sum4_idx (\<lambda>s4. qld6_sum2 (\<lambda>b1. f (qld6_embed_s4_b1 s4 b1))) = qld6_sum8 f"
proof -
  have e00: "qld6_embed_s4_b1 0 0 = 0"
    and e01: "qld6_embed_s4_b1 0 1 = 2"
    and e10: "qld6_embed_s4_b1 1 0 = 1"
    and e11: "qld6_embed_s4_b1 1 1 = 3"
    and e20: "qld6_embed_s4_b1 2 0 = 4"
    and e21: "qld6_embed_s4_b1 2 1 = 6"
    and e30: "qld6_embed_s4_b1 3 0 = 5"
    and e31: "qld6_embed_s4_b1 3 1 = 7"
    unfolding qld6_embed_s4_b1_def by simp_all
  show ?thesis
    unfolding sum4_idx_def qld6_sum2_def qld6_sum8_def
              e00 e01 e10 e11 e20 e21 e30 e31
    by (simp only: add.assoc add.commute add.left_commute)
qed

lemma qld6_sum4_rearr_4_to_3:
  fixes f :: "nat \<Rightarrow> real"
  shows "qld6_sum2 (\<lambda>s3. qld6_sum2 (\<lambda>b2. f (qld6_embed_s3_b2 s3 b2))) = sum4_idx f"
proof -
  have e00: "qld6_embed_s3_b2 0 0 = 0"
    and e01: "qld6_embed_s3_b2 0 1 = 2"
    and e10: "qld6_embed_s3_b2 1 0 = 1"
    and e11: "qld6_embed_s3_b2 1 1 = 3"
    unfolding qld6_embed_s3_b2_def by simp_all
  show ?thesis
    unfolding qld6_sum2_def sum4_idx_def e00 e01 e10 e11
    by (simp only: add.assoc add.commute add.left_commute)
qed

definition qld6_step_ptrace_5_to_4 ::
  "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)"
where
  "qld6_step_ptrace_5_to_4 RD32 i4 j4 =
     (if i4 < 16 \<and> j4 < 16
      then qld6_sum2 (\<lambda>b1.
             RD32 (qld6_sd41_compose_idx (qld6_sd31_ab_idx i4)
                     (qld6_embed_s4_b1 (qld6_sd31_spec_idx i4) b1))
                  (qld6_sd41_compose_idx (qld6_sd31_ab_idx j4)
                     (qld6_embed_s4_b1 (qld6_sd31_spec_idx j4) b1)))
      else 0)"

definition qld6_step_ptrace_4_to_3 ::
  "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)"
where
  "qld6_step_ptrace_4_to_3 RD16 i3 j3 =
     (if i3 < 8 \<and> j3 < 8
      then qld6_sum2 (\<lambda>b2.
             RD16 (qld6_sd31_compose_idx (qld6_sd02_ab_idx i3)
                     (qld6_embed_s3_b2 (qld6_sd02_spec_idx i3) b2))
                  (qld6_sd31_compose_idx (qld6_sd02_ab_idx j3)
                     (qld6_embed_s3_b2 (qld6_sd02_spec_idx j3) b2)))
      else 0)"

definition qld6_step_ptrace_3_to_2 ::
  "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> mat4_real"
where
  "qld6_step_ptrace_3_to_2 RD8 r c =
     (if r < 4 \<and> c < 4
      then qld6_sum2 (\<lambda>s3. RD8 (qld6_sd02_compose_idx r s3) (qld6_sd02_compose_idx c s3))
      else 0)"

definition qld6_cascade_n5_to_n2 ::
  "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> mat4_real"
where
  "qld6_cascade_n5_to_n2 RD32 =
     qld6_step_ptrace_3_to_2
       (qld6_step_ptrace_4_to_3
         (qld6_step_ptrace_5_to_4 RD32))"

lemma qld6_ptrace_step_5_to_4_commutes:
  fixes RD32 :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "qld6_sd4_31.qld6_ptrace_AB (qld6_step_ptrace_5_to_4 RD32)
         = qld6_sd5_41.qld6_ptrace_AB RD32"
proof (rule ext, rule ext)
  fix r c :: nat
  show "qld6_sd4_31.qld6_ptrace_AB (qld6_step_ptrace_5_to_4 RD32) r c
        = qld6_sd5_41.qld6_ptrace_AB RD32 r c"
  proof (cases "r < 4 \<and> c < 4")
    case True
    have hr: "r < 4" and hc: "c < 4" using True by simp_all
    have h_cell:
      "\<And>s4. s4 < 4 \<Longrightarrow>
         qld6_step_ptrace_5_to_4 RD32
           (qld6_sd31_compose_idx r s4) (qld6_sd31_compose_idx c s4)
         = qld6_sum2 (\<lambda>b1.
             RD32 (qld6_sd41_compose_idx r (qld6_embed_s4_b1 s4 b1))
                  (qld6_sd41_compose_idx c (qld6_embed_s4_b1 s4 b1)))"
    proof -
      fix s4 :: nat assume hs4: "s4 < 4"
      have hi: "qld6_sd31_compose_idx r s4 < 16
                \<and> qld6_sd31_ab_idx (qld6_sd31_compose_idx r s4) = r
                \<and> qld6_sd31_spec_idx (qld6_sd31_compose_idx r s4) = s4"
        by (rule qld6_sd4_31.h_from_pair[OF hr hs4])
      have hj: "qld6_sd31_compose_idx c s4 < 16
                \<and> qld6_sd31_ab_idx (qld6_sd31_compose_idx c s4) = c
                \<and> qld6_sd31_spec_idx (qld6_sd31_compose_idx c s4) = s4"
        by (rule qld6_sd4_31.h_from_pair[OF hc hs4])
      have hij_lt: "qld6_sd31_compose_idx r s4 < 16 \<and> qld6_sd31_compose_idx c s4 < 16"
        using hi hj by simp
      have hi_ab: "qld6_sd31_ab_idx (qld6_sd31_compose_idx r s4) = r"
        and hi_sp: "qld6_sd31_spec_idx (qld6_sd31_compose_idx r s4) = s4"
        using hi by simp_all
      have hj_ab: "qld6_sd31_ab_idx (qld6_sd31_compose_idx c s4) = c"
        and hj_sp: "qld6_sd31_spec_idx (qld6_sd31_compose_idx c s4) = s4"
        using hj by simp_all
      have "qld6_step_ptrace_5_to_4 RD32
              (qld6_sd31_compose_idx r s4) (qld6_sd31_compose_idx c s4)
            = qld6_sum2 (\<lambda>b1.
                RD32 (qld6_sd41_compose_idx
                        (qld6_sd31_ab_idx (qld6_sd31_compose_idx r s4))
                        (qld6_embed_s4_b1 (qld6_sd31_spec_idx (qld6_sd31_compose_idx r s4)) b1))
                     (qld6_sd41_compose_idx
                        (qld6_sd31_ab_idx (qld6_sd31_compose_idx c s4))
                        (qld6_embed_s4_b1 (qld6_sd31_spec_idx (qld6_sd31_compose_idx c s4)) b1)))"
        unfolding qld6_step_ptrace_5_to_4_def by (rule if_P[OF hij_lt])
      also have "... = qld6_sum2 (\<lambda>b1.
                         RD32 (qld6_sd41_compose_idx r (qld6_embed_s4_b1 s4 b1))
                              (qld6_sd41_compose_idx c (qld6_embed_s4_b1 s4 b1)))"
        unfolding hi_ab hi_sp hj_ab hj_sp ..
      finally show "qld6_step_ptrace_5_to_4 RD32
                      (qld6_sd31_compose_idx r s4) (qld6_sd31_compose_idx c s4)
                    = qld6_sum2 (\<lambda>b1.
                        RD32 (qld6_sd41_compose_idx r (qld6_embed_s4_b1 s4 b1))
                             (qld6_sd41_compose_idx c (qld6_embed_s4_b1 s4 b1)))" .
    qed
    have h_lhs:
      "qld6_sd4_31.qld6_ptrace_AB (qld6_step_ptrace_5_to_4 RD32) r c
       = sum4_idx (\<lambda>s4. qld6_step_ptrace_5_to_4 RD32
                          (qld6_sd31_compose_idx r s4) (qld6_sd31_compose_idx c s4))"
      unfolding qld6_sd4_31.qld6_ptrace_AB_def by (rule if_P[OF True])
    have h_rhs:
      "qld6_sd5_41.qld6_ptrace_AB RD32 r c
       = qld6_sum8 (\<lambda>s5. RD32 (qld6_sd41_compose_idx r s5) (qld6_sd41_compose_idx c s5))"
      unfolding qld6_sd5_41.qld6_ptrace_AB_def by (rule if_P[OF True])
    have "qld6_sd4_31.qld6_ptrace_AB (qld6_step_ptrace_5_to_4 RD32) r c
          = sum4_idx (\<lambda>s4. qld6_sum2 (\<lambda>b1.
              RD32 (qld6_sd41_compose_idx r (qld6_embed_s4_b1 s4 b1))
                   (qld6_sd41_compose_idx c (qld6_embed_s4_b1 s4 b1))))"
      unfolding h_lhs by (rule qld6_sd4_31.h_sumS_cong[OF h_cell])
    also have "... = qld6_sum8 (\<lambda>s5. RD32 (qld6_sd41_compose_idx r s5) (qld6_sd41_compose_idx c s5))"
      by (rule qld6_sum8_rearr_5_to_4)
    also have "... = qld6_sd5_41.qld6_ptrace_AB RD32 r c"
      unfolding h_rhs ..
    finally show ?thesis .
  next
    case False
    have hl: "qld6_sd4_31.qld6_ptrace_AB (qld6_step_ptrace_5_to_4 RD32) r c = 0"
      unfolding qld6_sd4_31.qld6_ptrace_AB_def by (rule if_not_P[OF False])
    have hr0: "qld6_sd5_41.qld6_ptrace_AB RD32 r c = 0"
      unfolding qld6_sd5_41.qld6_ptrace_AB_def by (rule if_not_P[OF False])
    show ?thesis unfolding hl hr0 ..
  qed
qed

lemma qld6_ptrace_step_4_to_3_commutes:
  fixes RD16 :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "qld6_sd3_02.qld6_ptrace_AB (qld6_step_ptrace_4_to_3 RD16)
         = qld6_sd4_31.qld6_ptrace_AB RD16"
proof (rule ext, rule ext)
  fix r c :: nat
  show "qld6_sd3_02.qld6_ptrace_AB (qld6_step_ptrace_4_to_3 RD16) r c
        = qld6_sd4_31.qld6_ptrace_AB RD16 r c"
  proof (cases "r < 4 \<and> c < 4")
    case True
    have hr: "r < 4" and hc: "c < 4" using True by simp_all
    have h_cell:
      "\<And>s3. s3 < 2 \<Longrightarrow>
         qld6_step_ptrace_4_to_3 RD16
           (qld6_sd02_compose_idx r s3) (qld6_sd02_compose_idx c s3)
         = qld6_sum2 (\<lambda>b2.
             RD16 (qld6_sd31_compose_idx r (qld6_embed_s3_b2 s3 b2))
                  (qld6_sd31_compose_idx c (qld6_embed_s3_b2 s3 b2)))"
    proof -
      fix s3 :: nat assume hs3: "s3 < 2"
      have hi: "qld6_sd02_compose_idx r s3 < 8
                \<and> qld6_sd02_ab_idx (qld6_sd02_compose_idx r s3) = r
                \<and> qld6_sd02_spec_idx (qld6_sd02_compose_idx r s3) = s3"
        by (rule qld6_sd3_02.h_from_pair[OF hr hs3])
      have hj: "qld6_sd02_compose_idx c s3 < 8
                \<and> qld6_sd02_ab_idx (qld6_sd02_compose_idx c s3) = c
                \<and> qld6_sd02_spec_idx (qld6_sd02_compose_idx c s3) = s3"
        by (rule qld6_sd3_02.h_from_pair[OF hc hs3])
      have hij_lt: "qld6_sd02_compose_idx r s3 < 8 \<and> qld6_sd02_compose_idx c s3 < 8"
        using hi hj by simp
      have hi_ab: "qld6_sd02_ab_idx (qld6_sd02_compose_idx r s3) = r"
        and hi_sp: "qld6_sd02_spec_idx (qld6_sd02_compose_idx r s3) = s3"
        using hi by simp_all
      have hj_ab: "qld6_sd02_ab_idx (qld6_sd02_compose_idx c s3) = c"
        and hj_sp: "qld6_sd02_spec_idx (qld6_sd02_compose_idx c s3) = s3"
        using hj by simp_all
      have "qld6_step_ptrace_4_to_3 RD16
              (qld6_sd02_compose_idx r s3) (qld6_sd02_compose_idx c s3)
            = qld6_sum2 (\<lambda>b2.
                RD16 (qld6_sd31_compose_idx
                        (qld6_sd02_ab_idx (qld6_sd02_compose_idx r s3))
                        (qld6_embed_s3_b2 (qld6_sd02_spec_idx (qld6_sd02_compose_idx r s3)) b2))
                     (qld6_sd31_compose_idx
                        (qld6_sd02_ab_idx (qld6_sd02_compose_idx c s3))
                        (qld6_embed_s3_b2 (qld6_sd02_spec_idx (qld6_sd02_compose_idx c s3)) b2)))"
        unfolding qld6_step_ptrace_4_to_3_def by (rule if_P[OF hij_lt])
      also have "... = qld6_sum2 (\<lambda>b2.
                         RD16 (qld6_sd31_compose_idx r (qld6_embed_s3_b2 s3 b2))
                              (qld6_sd31_compose_idx c (qld6_embed_s3_b2 s3 b2)))"
        unfolding hi_ab hi_sp hj_ab hj_sp ..
      finally show "qld6_step_ptrace_4_to_3 RD16
                      (qld6_sd02_compose_idx r s3) (qld6_sd02_compose_idx c s3)
                    = qld6_sum2 (\<lambda>b2.
                        RD16 (qld6_sd31_compose_idx r (qld6_embed_s3_b2 s3 b2))
                             (qld6_sd31_compose_idx c (qld6_embed_s3_b2 s3 b2)))" .
    qed
    have h_lhs:
      "qld6_sd3_02.qld6_ptrace_AB (qld6_step_ptrace_4_to_3 RD16) r c
       = qld6_sum2 (\<lambda>s3. qld6_step_ptrace_4_to_3 RD16
                           (qld6_sd02_compose_idx r s3) (qld6_sd02_compose_idx c s3))"
      unfolding qld6_sd3_02.qld6_ptrace_AB_def by (rule if_P[OF True])
    have h_rhs:
      "qld6_sd4_31.qld6_ptrace_AB RD16 r c
       = sum4_idx (\<lambda>s4. RD16 (qld6_sd31_compose_idx r s4) (qld6_sd31_compose_idx c s4))"
      unfolding qld6_sd4_31.qld6_ptrace_AB_def by (rule if_P[OF True])
    have "qld6_sd3_02.qld6_ptrace_AB (qld6_step_ptrace_4_to_3 RD16) r c
          = qld6_sum2 (\<lambda>s3. qld6_sum2 (\<lambda>b2.
              RD16 (qld6_sd31_compose_idx r (qld6_embed_s3_b2 s3 b2))
                   (qld6_sd31_compose_idx c (qld6_embed_s3_b2 s3 b2))))"
      unfolding h_lhs by (rule qld6_sd3_02.h_sumS_cong[OF h_cell])
    also have "... = sum4_idx (\<lambda>s4. RD16 (qld6_sd31_compose_idx r s4) (qld6_sd31_compose_idx c s4))"
      by (rule qld6_sum4_rearr_4_to_3)
    also have "... = qld6_sd4_31.qld6_ptrace_AB RD16 r c"
      unfolding h_rhs ..
    finally show ?thesis .
  next
    case False
    have hl: "qld6_sd3_02.qld6_ptrace_AB (qld6_step_ptrace_4_to_3 RD16) r c = 0"
      unfolding qld6_sd3_02.qld6_ptrace_AB_def by (rule if_not_P[OF False])
    have hr0: "qld6_sd4_31.qld6_ptrace_AB RD16 r c = 0"
      unfolding qld6_sd4_31.qld6_ptrace_AB_def by (rule if_not_P[OF False])
    show ?thesis unfolding hl hr0 ..
  qed
qed

lemma qld6_ptrace_step_3_to_2_eq:
  fixes RD8 :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "qld6_step_ptrace_3_to_2 RD8 = qld6_sd3_02.qld6_ptrace_AB RD8"
  by (rule ext, rule ext)
     (simp add: qld6_step_ptrace_3_to_2_def qld6_sd3_02.qld6_ptrace_AB_def)

lemma qld6_sd2_01_ptrace_outside_zero_id:
  fixes Rho4 :: mat4_real
  assumes h_out: "\<And>r c. \<not> (r < 4 \<and> c < 4) \<Longrightarrow> Rho4 r c = 0"
  shows "qld6_sd2_01.qld6_ptrace_AB Rho4 = Rho4"
proof (rule ext, rule ext)
  fix r c :: nat
  show "qld6_sd2_01.qld6_ptrace_AB Rho4 r c = Rho4 r c"
  proof (cases "r < 4 \<and> c < 4")
    case True
    have "qld6_sd2_01.qld6_ptrace_AB Rho4 r c
          = qld6_sum1 (\<lambda>s. Rho4 (qld6_sd01_compose_idx r s) (qld6_sd01_compose_idx c s))"
      unfolding qld6_sd2_01.qld6_ptrace_AB_def by (rule if_P[OF True])
    also have "... = Rho4 r c"
      unfolding qld6_sum1_def qld6_sd01_compose_idx_def ..
    finally show ?thesis .
  next
    case False
    have hl: "qld6_sd2_01.qld6_ptrace_AB Rho4 r c = 0"
      unfolding qld6_sd2_01.qld6_ptrace_AB_def by (rule if_not_P[OF False])
    have hr0: "Rho4 r c = 0"
      by (rule h_out[OF False])
    show ?thesis unfolding hl hr0 ..
  qed
qed

theorem qld6_n5_to_n2_stepwise_cascade_and_expect_invariance:
  fixes RD32 :: "nat \<Rightarrow> nat \<Rightarrow> real" and M :: mat4_real
  defines "RD16 \<equiv> qld6_step_ptrace_5_to_4 RD32"
    and "RD8 \<equiv> qld6_step_ptrace_4_to_3 (qld6_step_ptrace_5_to_4 RD32)"
    and "Rho4 \<equiv> qld6_cascade_n5_to_n2 RD32"
  shows "Rho4 = qld6_sd5_41.qld6_ptrace_AB RD32"
    and "qld6_sd5_41.qld6_matD_expect RD32 (qld6_sd5_41.qld6_lift_AB M)
         = mat4_expect Rho4 M"
    and "qld6_sd4_31.qld6_matD_expect RD16 (qld6_sd4_31.qld6_lift_AB M)
         = mat4_expect Rho4 M"
    and "qld6_sd3_02.qld6_matD_expect RD8 (qld6_sd3_02.qld6_lift_AB M)
         = mat4_expect Rho4 M"
    and "qld6_sd2_01.qld6_matD_expect Rho4 (qld6_sd2_01.qld6_lift_AB M)
         = mat4_expect Rho4 M"
proof -
  have "Rho4 = qld6_sd3_02.qld6_ptrace_AB (qld6_step_ptrace_4_to_3 (qld6_step_ptrace_5_to_4 RD32))"
    unfolding Rho4_def qld6_cascade_n5_to_n2_def qld6_ptrace_step_3_to_2_eq ..
  also have "... = qld6_sd4_31.qld6_ptrace_AB (qld6_step_ptrace_5_to_4 RD32)"
    by (rule qld6_ptrace_step_4_to_3_commutes)
  also have "... = qld6_sd5_41.qld6_ptrace_AB RD32"
    by (rule qld6_ptrace_step_5_to_4_commutes)
  finally show h_casc: "Rho4 = qld6_sd5_41.qld6_ptrace_AB RD32" .

  show "qld6_sd5_41.qld6_matD_expect RD32 (qld6_sd5_41.qld6_lift_AB M) = mat4_expect Rho4 M"
    unfolding qld6_sd5_41.qld6_expect_and_ptrace_reduction(1) h_casc ..

  have h_p16: "qld6_sd4_31.qld6_ptrace_AB RD16 = Rho4"
    unfolding RD16_def qld6_ptrace_step_5_to_4_commutes h_casc ..
  show "qld6_sd4_31.qld6_matD_expect RD16 (qld6_sd4_31.qld6_lift_AB M) = mat4_expect Rho4 M"
    unfolding qld6_sd4_31.qld6_expect_and_ptrace_reduction(1) h_p16 ..

  have h_p8: "qld6_sd3_02.qld6_ptrace_AB RD8 = Rho4"
    unfolding RD8_def qld6_ptrace_step_4_to_3_commutes qld6_ptrace_step_5_to_4_commutes h_casc ..
  show "qld6_sd3_02.qld6_matD_expect RD8 (qld6_sd3_02.qld6_lift_AB M) = mat4_expect Rho4 M"
    unfolding qld6_sd3_02.qld6_expect_and_ptrace_reduction(1) h_p8 ..

  have h_out4: "\<And>r c. \<not> (r < 4 \<and> c < 4) \<Longrightarrow> Rho4 r c = 0"
  proof -
    fix r c :: nat assume h_nc: "\<not> (r < 4 \<and> c < 4)"
    show "Rho4 r c = 0"
      unfolding h_casc qld6_sd5_41.qld6_ptrace_AB_def
      by (rule if_not_P[OF h_nc])
  qed
  have h_p4: "qld6_sd2_01.qld6_ptrace_AB Rho4 = Rho4"
    by (rule qld6_sd2_01_ptrace_outside_zero_id[OF h_out4])
  show "qld6_sd2_01.qld6_matD_expect Rho4 (qld6_sd2_01.qld6_lift_AB M) = mat4_expect Rho4 M"
    unfolding qld6_sd2_01.qld6_expect_and_ptrace_reduction(1) h_p4 ..
qed


(* =========================================================================
   BAUSTEIN 1C: REDUNDANZFREIER 10-REGISTER-QUDIT-RAUM (21.120 = 4 x 5.280
   = 32 x 660), ZWEISTUFIGE BAD+LEITER-REDUKTION & 33-GRIN-PARTITION
   ========================================================================= *)

definition qld6_mid7_qudit_dim :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "qld6_mid7_qudit_dim d_fock d_oam d_sam = 16 * d_fock * d_oam * d_sam"

definition qld6_spec_qudit_dim :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "qld6_spec_qudit_dim d_fock d_oam d_sam = 32 * d_fock * d_oam * d_sam"

definition qld6_ten_reg_qudit_dim :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "qld6_ten_reg_qudit_dim d_fock d_oam d_sam = 128 * d_fock * d_oam * d_sam"

definition qld6_bath_fock_oam_sam_dim :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "qld6_bath_fock_oam_sam_dim d_fock d_oam d_sam = 4 * d_fock * d_oam * d_sam"

definition qld6_gen_ab_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "qld6_gen_ab_idx Amid i = 2 * (i mod 2) + ((i div (2 * Amid)) mod 2)"

definition qld6_gen_sp_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "qld6_gen_sp_idx Amid i = Amid * (i div (4 * Amid)) + ((i div 2) mod Amid)"

definition qld6_gen_cp_idx :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "qld6_gen_cp_idx Amid r s =
     (4 * Amid) * (s div Amid) + (2 * Amid) * (r mod 2) + 2 * (s mod Amid) + (r div 2)"

definition qld6_qudit_reg_bijective ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> nat) \<Rightarrow> bool"
where
  "qld6_qudit_reg_bijective S ab_f sp_f cp_f \<longleftrightarrow>
     (\<forall>i < 4 * S. ab_f i < 4 \<and> sp_f i < S \<and> cp_f (ab_f i) (sp_f i) = i) \<and>
     (\<forall>r < 4. \<forall>s < S. cp_f r s < 4 * S \<and> ab_f (cp_f r s) = r \<and> sp_f (cp_f r s) = s)"

lemma qld6_div_mod_linear:
  fixes M q m :: nat
  assumes hm: "m < M"
  shows "(M * q + m) div M = q"
    and "(M * q + m) mod M = m"
proof -
  have hM_nz: "M \<noteq> 0" using hm by linarith
  show "(M * q + m) div M = q" using hm hM_nz by simp
  show "(M * q + m) mod M = m" using hm by simp
qed

lemma qld6_gen_cp_ring_id:
  fixes Amid q0 b m a :: nat
  shows "(4 * Amid) * q0 + (2 * Amid) * b + 2 * m + a =
         2 * (Amid * (2 * q0 + b) + m) + a"
  by (simp add: algebra_simps)

lemma qld6_div_4mult_eq:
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

lemma qld6_gen_corder_bijective:
  fixes A0 Amid :: nat
  assumes hA0: "0 < A0"
    and hAmid: "0 < Amid"
  shows "qld6_qudit_reg_bijective (A0 * Amid)
           (qld6_gen_ab_idx Amid) (qld6_gen_sp_idx Amid) (qld6_gen_cp_idx Amid)"
proof -
  have h_fwd:
    "\<And>i. i < 4 * (A0 * Amid) \<Longrightarrow>
       qld6_gen_ab_idx Amid i < 4
       \<and> qld6_gen_sp_idx Amid i < A0 * Amid
       \<and> qld6_gen_cp_idx Amid (qld6_gen_ab_idx Amid i) (qld6_gen_sp_idx Amid i) = i"
  proof -
    fix i :: nat assume hi: "i < 4 * (A0 * Amid)"
    let ?a = "i mod 2"
    let ?u1 = "i div 2"
    let ?m = "?u1 mod Amid"
    let ?u2 = "?u1 div Amid"
    let ?b = "?u2 mod 2"
    let ?q0 = "?u2 div 2"
    have ha_lt: "?a < 2" by simp
    have hm_lt: "?m < Amid" using hAmid by simp
    have hb_lt: "?b < 2" by simp
    have h_u2_eq: "i div (2 * Amid) = ?u2" by (rule div_mult2_eq)
    have h_q0_eq: "i div (4 * Amid) = ?q0" by (rule qld6_div_4mult_eq)
    have h_ab_lt: "qld6_gen_ab_idx Amid i < 4"
      unfolding qld6_gen_ab_idx_def h_u2_eq using ha_lt hb_lt by linarith
    have hq0_lt: "?q0 < A0"
    proof (rule ccontr)
      assume "\<not> (?q0 < A0)"
      then have h_ge: "A0 \<le> ?q0" by linarith
      have h4A_nn: "(0 :: nat) \<le> 4 * Amid" by simp
      have "A0 * (4 * Amid) \<le> ?q0 * (4 * Amid)"
        by (rule mult_right_mono[OF h_ge h4A_nn])
      also have "... = (i div (4 * Amid)) * (4 * Amid)"
        unfolding h_q0_eq ..
      also have "... \<le> i" by simp
      finally show False using hi by linarith
    qed
    have hq0_le: "?q0 + 1 \<le> A0" using hq0_lt by linarith
    have hAmid_nn: "(0 :: nat) \<le> Amid" by simp
    have h_q0A_le: "(?q0 + 1) * Amid \<le> A0 * Amid"
      by (rule mult_right_mono[OF hq0_le hAmid_nn])
    have "qld6_gen_sp_idx Amid i = Amid * ?q0 + ?m"
      unfolding qld6_gen_sp_idx_def h_q0_eq ..
    also have "... < Amid * ?q0 + Amid" using hm_lt by linarith
    also have "... = (?q0 + 1) * Amid" by (simp add: algebra_simps)
    also have "... \<le> A0 * Amid" by (rule h_q0A_le)
    finally have h_sp_lt: "qld6_gen_sp_idx Amid i < A0 * Amid" .

    have hr_div: "(2 * ?a + ?b) div 2 = ?a" by (rule qld6_div_mod_linear(1)[OF hb_lt])
    have hr_mod: "(2 * ?a + ?b) mod 2 = ?b" by (rule qld6_div_mod_linear(2)[OF hb_lt])
    have hs_div: "(Amid * ?q0 + ?m) div Amid = ?q0" by (rule qld6_div_mod_linear(1)[OF hm_lt])
    have hs_mod: "(Amid * ?q0 + ?m) mod Amid = ?m" by (rule qld6_div_mod_linear(2)[OF hm_lt])
    have hu2_rec: "2 * ?q0 + ?b = ?u2" by simp
    have hu1_rec: "Amid * ?u2 + ?m = ?u1" by simp
    have hi_rec: "2 * ?u1 + ?a = i" by simp
    have "(4 * Amid) * ?q0 + (2 * Amid) * ?b + 2 * ?m + ?a =
          2 * (Amid * (2 * ?q0 + ?b) + ?m) + ?a"
      by (rule qld6_gen_cp_ring_id)
    also have "... = i" unfolding hu2_rec hu1_rec hi_rec ..
    finally have h_cp_i: "(4 * Amid) * ?q0 + (2 * Amid) * ?b + 2 * ?m + ?a = i" .

    have h_cp_eq: "qld6_gen_cp_idx Amid (qld6_gen_ab_idx Amid i) (qld6_gen_sp_idx Amid i) = i"
      unfolding qld6_gen_cp_idx_def qld6_gen_ab_idx_def qld6_gen_sp_idx_def h_u2_eq h_q0_eq
                hr_div hr_mod hs_div hs_mod
      by (rule h_cp_i)
    show "qld6_gen_ab_idx Amid i < 4
          \<and> qld6_gen_sp_idx Amid i < A0 * Amid
          \<and> qld6_gen_cp_idx Amid (qld6_gen_ab_idx Amid i) (qld6_gen_sp_idx Amid i) = i"
      using h_ab_lt h_sp_lt h_cp_eq by simp
  qed

  have h_bwd:
    "\<And>r s. \<lbrakk>r < 4; s < A0 * Amid\<rbrakk> \<Longrightarrow>
       qld6_gen_cp_idx Amid r s < 4 * (A0 * Amid)
       \<and> qld6_gen_ab_idx Amid (qld6_gen_cp_idx Amid r s) = r
       \<and> qld6_gen_sp_idx Amid (qld6_gen_cp_idx Amid r s) = s"
  proof -
    fix r s :: nat assume hr: "r < 4" and hs: "s < A0 * Amid"
    let ?a = "r div 2"
    let ?b = "r mod 2"
    let ?q0 = "s div Amid"
    let ?m = "s mod Amid"
    let ?i = "qld6_gen_cp_idx Amid r s"
    have ha_lt: "?a < 2" using hr by linarith
    have hb_lt: "?b < 2" by simp
    have hm_lt: "?m < Amid" using hAmid by simp
    have hq0_lt: "?q0 < A0"
    proof (rule ccontr)
      assume "\<not> (?q0 < A0)"
      then have h_ge: "A0 \<le> ?q0" by linarith
      have hAmid_nn: "(0 :: nat) \<le> Amid" by simp
      have "A0 * Amid \<le> ?q0 * Amid" by (rule mult_right_mono[OF h_ge hAmid_nn])
      also have "... \<le> s" by simp
      finally show False using hs by linarith
    qed
    have hq0_le: "?q0 + 1 \<le> A0" using hq0_lt by linarith
    have h4A_nn: "(0 :: nat) \<le> 4 * Amid" by simp
    have ha_le1: "?a \<le> 1" using ha_lt by linarith
    have hb_le1: "?b \<le> 1" using hb_lt by linarith
    have h_b_term: "(2 * Amid) * ?b \<le> 2 * Amid"
    proof -
      have "(2 * Amid) * ?b \<le> (2 * Amid) * 1" by (rule mult_left_mono[OF hb_le1]) simp
      then show ?thesis by simp
    qed
    have h_ma_term: "2 * ?m + ?a < 2 * Amid" using hm_lt ha_le1 by linarith
    have h_q0_4A: "(?q0 + 1) * (4 * Amid) \<le> A0 * (4 * Amid)"
      by (rule mult_right_mono[OF hq0_le h4A_nn])
    have "?i = (4 * Amid) * ?q0 + (2 * Amid) * ?b + (2 * ?m + ?a)"
      unfolding qld6_gen_cp_idx_def by simp
    also have "... < (4 * Amid) * ?q0 + (2 * Amid) + (2 * Amid)"
      using h_b_term h_ma_term by linarith
    also have "... = (?q0 + 1) * (4 * Amid)" by (simp add: algebra_simps)
    also have "... \<le> A0 * (4 * Amid)" by (rule h_q0_4A)
    also have "... = 4 * (A0 * Amid)" by (simp add: algebra_simps)
    finally have h_i_lt: "?i < 4 * (A0 * Amid)" .

    have hi_grp: "?i = 2 * (Amid * (2 * ?q0 + ?b) + ?m) + ?a"
      unfolding qld6_gen_cp_idx_def by (rule qld6_gen_cp_ring_id)
    have h_imod2: "?i mod 2 = ?a"
      unfolding hi_grp by (rule qld6_div_mod_linear(2)[OF ha_lt])
    have h_idiv2: "?i div 2 = Amid * (2 * ?q0 + ?b) + ?m"
      unfolding hi_grp by (rule qld6_div_mod_linear(1)[OF ha_lt])
    have h_m_rec: "(?i div 2) mod Amid = ?m"
      unfolding h_idiv2 by (rule qld6_div_mod_linear(2)[OF hm_lt])
    have h_u2_rec: "?i div (2 * Amid) = 2 * ?q0 + ?b"
      unfolding div_mult2_eq h_idiv2 by (rule qld6_div_mod_linear(1)[OF hm_lt])
    have h_b_rec: "(?i div (2 * Amid)) mod 2 = ?b"
      unfolding h_u2_rec by (rule qld6_div_mod_linear(2)[OF hb_lt])
    have h_q0_rec: "?i div (4 * Amid) = ?q0"
      unfolding qld6_div_4mult_eq h_idiv2 qld6_div_mod_linear(1)[OF hm_lt]
      by (rule qld6_div_mod_linear(1)[OF hb_lt])
    have h_ab_rec: "qld6_gen_ab_idx Amid ?i = r"
      unfolding qld6_gen_ab_idx_def h_imod2 h_b_rec by simp
    have h_sp_rec: "qld6_gen_sp_idx Amid ?i = s"
      unfolding qld6_gen_sp_idx_def h_q0_rec h_m_rec by simp
    show "?i < 4 * (A0 * Amid)
          \<and> qld6_gen_ab_idx Amid ?i = r
          \<and> qld6_gen_sp_idx Amid ?i = s"
      using h_i_lt h_ab_rec h_sp_rec by simp
  qed
  show ?thesis unfolding qld6_qudit_reg_bijective_def using h_fwd h_bwd by blast
qed

definition qld6_bath_gram32 ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)"
where
  "qld6_bath_gram32 E Psi i5 j5 =
     (if i5 < 32 \<and> j5 < 32 then (\<Sum>e<E. Psi i5 e * Psi j5 e) else 0)"

definition qld6_direct_gram4 ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> mat4_real"
where
  "qld6_direct_gram4 E Psi r c =
     (if r < 4 \<and> c < 4
      then qld6_sum8 (\<lambda>s5. (\<Sum>e<E.
             Psi (qld6_sd41_compose_idx r s5) e * Psi (qld6_sd41_compose_idx c s5) e))
      else 0)"

theorem qld6_qudit_21120_bath_and_ladder_cascade_exact:
  fixes E :: nat and Psi :: "nat \<Rightarrow> nat \<Rightarrow> real" and M :: mat4_real
  shows "qld6_mid7_qudit_dim 5 11 3 = 2640
         \<and> qld6_spec_qudit_dim 5 11 3 = 5280
         \<and> qld6_bath_fock_oam_sam_dim 5 11 3 = 660
         \<and> qld6_ten_reg_qudit_dim 5 11 3 = 21120
         \<and> 4 * qld6_spec_qudit_dim 5 11 3 = 21120
         \<and> 32 * qld6_bath_fock_oam_sam_dim 5 11 3 = 21120"
    and "qld6_qudit_reg_bijective 5280
           (qld6_gen_ab_idx 2640) (qld6_gen_sp_idx 2640) (qld6_gen_cp_idx 2640)"
    and "qld6_cascade_n5_to_n2 (qld6_bath_gram32 E Psi) = qld6_direct_gram4 E Psi"
    and "qld6_sd5_41.qld6_matD_expect (qld6_bath_gram32 E Psi) (qld6_sd5_41.qld6_lift_AB M)
         = mat4_expect (qld6_direct_gram4 E Psi) M"
    and "0 \<le> mat4_trace (qld6_direct_gram4 E Psi)"
proof -
  show "qld6_mid7_qudit_dim 5 11 3 = 2640
        \<and> qld6_spec_qudit_dim 5 11 3 = 5280
        \<and> qld6_bath_fock_oam_sam_dim 5 11 3 = 660
        \<and> qld6_ten_reg_qudit_dim 5 11 3 = 21120
        \<and> 4 * qld6_spec_qudit_dim 5 11 3 = 21120
        \<and> 32 * qld6_bath_fock_oam_sam_dim 5 11 3 = 21120"
    unfolding qld6_mid7_qudit_dim_def qld6_spec_qudit_dim_def
              qld6_bath_fock_oam_sam_dim_def qld6_ten_reg_qudit_dim_def
    by simp

  have h2_pos: "(0 :: nat) < 2" and h2640_pos: "(0 :: nat) < 2640" by simp_all
  have h_prod_5280: "(2 :: nat) * 2640 = 5280" by simp
  show "qld6_qudit_reg_bijective 5280
          (qld6_gen_ab_idx 2640) (qld6_gen_sp_idx 2640) (qld6_gen_cp_idx 2640)"
    using qld6_gen_corder_bijective[OF h2_pos h2640_pos] unfolding h_prod_5280 .

  show h_bath_casc:
    "qld6_cascade_n5_to_n2 (qld6_bath_gram32 E Psi) = qld6_direct_gram4 E Psi"
  proof (rule ext, rule ext)
    fix r c :: nat
    have h_c5:
      "qld6_cascade_n5_to_n2 (qld6_bath_gram32 E Psi) r c
       = qld6_sd5_41.qld6_ptrace_AB (qld6_bath_gram32 E Psi) r c"
      unfolding qld6_n5_to_n2_stepwise_cascade_and_expect_invariance(1) ..
    show "qld6_cascade_n5_to_n2 (qld6_bath_gram32 E Psi) r c = qld6_direct_gram4 E Psi r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r < 4" and hc: "c < 4" using True by simp_all
      have h_cell:
        "\<And>s5. s5 < 8 \<Longrightarrow>
           qld6_bath_gram32 E Psi (qld6_sd41_compose_idx r s5) (qld6_sd41_compose_idx c s5)
           = (\<Sum>e<E. Psi (qld6_sd41_compose_idx r s5) e * Psi (qld6_sd41_compose_idx c s5) e)"
      proof -
        fix s5 :: nat assume hs5: "s5 < 8"
        have hi: "qld6_sd41_compose_idx r s5 < 32
                  \<and> qld6_sd41_ab_idx (qld6_sd41_compose_idx r s5) = r
                  \<and> qld6_sd41_spec_idx (qld6_sd41_compose_idx r s5) = s5"
          by (rule qld6_sd5_41.h_from_pair[OF hr hs5])
        have hj: "qld6_sd41_compose_idx c s5 < 32
                  \<and> qld6_sd41_ab_idx (qld6_sd41_compose_idx c s5) = c
                  \<and> qld6_sd41_spec_idx (qld6_sd41_compose_idx c s5) = s5"
          by (rule qld6_sd5_41.h_from_pair[OF hc hs5])
        have hij: "qld6_sd41_compose_idx r s5 < 32 \<and> qld6_sd41_compose_idx c s5 < 32"
          using hi hj by simp
        show "qld6_bath_gram32 E Psi (qld6_sd41_compose_idx r s5) (qld6_sd41_compose_idx c s5)
              = (\<Sum>e<E. Psi (qld6_sd41_compose_idx r s5) e * Psi (qld6_sd41_compose_idx c s5) e)"
          unfolding qld6_bath_gram32_def by (rule if_P[OF hij])
      qed
      have hl:
        "qld6_sd5_41.qld6_ptrace_AB (qld6_bath_gram32 E Psi) r c
         = qld6_sum8 (\<lambda>s5. qld6_bath_gram32 E Psi
                             (qld6_sd41_compose_idx r s5) (qld6_sd41_compose_idx c s5))"
        unfolding qld6_sd5_41.qld6_ptrace_AB_def by (rule if_P[OF True])
      have hr_eq:
        "qld6_direct_gram4 E Psi r c
         = qld6_sum8 (\<lambda>s5. (\<Sum>e<E.
             Psi (qld6_sd41_compose_idx r s5) e * Psi (qld6_sd41_compose_idx c s5) e))"
        unfolding qld6_direct_gram4_def by (rule if_P[OF True])
      show ?thesis
        unfolding h_c5 hl hr_eq by (rule qld6_sd5_41.h_sumS_cong[OF h_cell])
    next
      case False
      have hl0: "qld6_sd5_41.qld6_ptrace_AB (qld6_bath_gram32 E Psi) r c = 0"
        unfolding qld6_sd5_41.qld6_ptrace_AB_def by (rule if_not_P[OF False])
      have hr0: "qld6_direct_gram4 E Psi r c = 0"
        unfolding qld6_direct_gram4_def by (rule if_not_P[OF False])
      show ?thesis unfolding h_c5 hl0 hr0 ..
    qed
  qed

  show "qld6_sd5_41.qld6_matD_expect (qld6_bath_gram32 E Psi) (qld6_sd5_41.qld6_lift_AB M)
        = mat4_expect (qld6_direct_gram4 E Psi) M"
    unfolding qld6_n5_to_n2_stepwise_cascade_and_expect_invariance(2) h_bath_casc ..

  have h_e_nn: "\<And>r s5. 0 \<le> (\<Sum>e<E. Psi (qld6_sd41_compose_idx r s5) e * Psi (qld6_sd41_compose_idx r s5) e)"
  proof -
    fix r s5 :: nat
    show "0 \<le> (\<Sum>e<E. Psi (qld6_sd41_compose_idx r s5) e * Psi (qld6_sd41_compose_idx r s5) e)"
      by (rule sum_nonneg) simp
  qed
  have h_s8_nn: "\<And>r. 0 \<le> qld6_sum8 (\<lambda>s5. (\<Sum>e<E.
                  Psi (qld6_sd41_compose_idx r s5) e * Psi (qld6_sd41_compose_idx r s5) e))"
  proof -
    fix r :: nat
    have p0: "0 \<le> (\<Sum>e<E. Psi (qld6_sd41_compose_idx r 0) e * Psi (qld6_sd41_compose_idx r 0) e)"
     and p1: "0 \<le> (\<Sum>e<E. Psi (qld6_sd41_compose_idx r 1) e * Psi (qld6_sd41_compose_idx r 1) e)"
     and p2: "0 \<le> (\<Sum>e<E. Psi (qld6_sd41_compose_idx r 2) e * Psi (qld6_sd41_compose_idx r 2) e)"
     and p3: "0 \<le> (\<Sum>e<E. Psi (qld6_sd41_compose_idx r 3) e * Psi (qld6_sd41_compose_idx r 3) e)"
     and p4: "0 \<le> (\<Sum>e<E. Psi (qld6_sd41_compose_idx r 4) e * Psi (qld6_sd41_compose_idx r 4) e)"
     and p5: "0 \<le> (\<Sum>e<E. Psi (qld6_sd41_compose_idx r 5) e * Psi (qld6_sd41_compose_idx r 5) e)"
     and p6: "0 \<le> (\<Sum>e<E. Psi (qld6_sd41_compose_idx r 6) e * Psi (qld6_sd41_compose_idx r 6) e)"
     and p7: "0 \<le> (\<Sum>e<E. Psi (qld6_sd41_compose_idx r 7) e * Psi (qld6_sd41_compose_idx r 7) e)"
      using h_e_nn by simp_all
    show "0 \<le> qld6_sum8 (\<lambda>s5. (\<Sum>e<E.
            Psi (qld6_sd41_compose_idx r s5) e * Psi (qld6_sd41_compose_idx r s5) e))"
      unfolding qld6_sum8_def using p0 p1 p2 p3 p4 p5 p6 p7 by linarith
  qed
  have d0: "0 \<le> qld6_direct_gram4 E Psi 0 0"
   and d1: "0 \<le> qld6_direct_gram4 E Psi 1 1"
   and d2: "0 \<le> qld6_direct_gram4 E Psi 2 2"
   and d3: "0 \<le> qld6_direct_gram4 E Psi 3 3"
    unfolding qld6_direct_gram4_def using h_s8_nn by simp_all
  show "0 \<le> mat4_trace (qld6_direct_gram4 E Psi)"
    unfolding mat4_trace_def sum4_idx_def using d0 d1 d2 d3 by linarith
qed

(* --- Disjunkte 33-GRIN-Spin-Bahn-Partition (5x4 + 10 + 3 = 33) --- *)

definition qld6_grin33_idx :: "int \<Rightarrow> int \<Rightarrow> nat" where
  "qld6_grin33_idx ell s3 = 3 * nat (ell + 5) + nat (s3 + 1)"

definition qld6_grin33_ell :: "nat \<Rightarrow> int" where
  "qld6_grin33_ell k = int (k div 3) - 5"

definition qld6_grin33_s3 :: "nat \<Rightarrow> int" where
  "qld6_grin33_s3 k = int (k mod 3) - 1"

definition qld6_is_active_bell_shell33 :: "nat \<Rightarrow> bool" where
  "qld6_is_active_bell_shell33 k \<longleftrightarrow>
     (k < 33 \<and> 1 \<le> abs (qld6_grin33_ell k) \<and> abs (qld6_grin33_s3 k) = 1)"

definition qld6_is_linear_oam33 :: "nat \<Rightarrow> bool" where
  "qld6_is_linear_oam33 k \<longleftrightarrow>
     (k < 33 \<and> 1 \<le> abs (qld6_grin33_ell k) \<and> qld6_grin33_s3 k = 0)"

definition qld6_is_gauss_core33 :: "nat \<Rightarrow> bool" where
  "qld6_is_gauss_core33 k \<longleftrightarrow>
     (k < 33 \<and> qld6_grin33_ell k = 0)"

definition qld6_shell_bell_ell :: "nat \<Rightarrow> nat \<Rightarrow> int" where
  "qld6_shell_bell_ell m q = (if q < 2 then int m else - int m)"

definition qld6_shell_bell_s3 :: "nat \<Rightarrow> int" where
  "qld6_shell_bell_s3 q = (if q mod 2 = 0 then 1 else - 1)"

definition qld6_shell_bell_to_grin33 :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "qld6_shell_bell_to_grin33 m q =
     qld6_grin33_idx (qld6_shell_bell_ell m q) (qld6_shell_bell_s3 q)"

definition qld6_idx_list_33 :: "nat list" where
  "qld6_idx_list_33 =
     [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10,
      11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
      22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]"

theorem qld6_grin33_five_shell_partition_and_bijection:
  shows "\<And>k. k < 33 \<Longrightarrow>
           - 5 \<le> qld6_grin33_ell k \<and> qld6_grin33_ell k \<le> 5
           \<and> - 1 \<le> qld6_grin33_s3 k \<and> qld6_grin33_s3 k \<le> 1
           \<and> qld6_grin33_idx (qld6_grin33_ell k) (qld6_grin33_s3 k) = k"
    and "\<And>k. k < 33 \<Longrightarrow>
           (qld6_is_active_bell_shell33 k \<or> qld6_is_linear_oam33 k \<or> qld6_is_gauss_core33 k)"
    and "\<And>k. \<not> (qld6_is_active_bell_shell33 k \<and> qld6_is_linear_oam33 k)
             \<and> \<not> (qld6_is_active_bell_shell33 k \<and> qld6_is_gauss_core33 k)
             \<and> \<not> (qld6_is_linear_oam33 k \<and> qld6_is_gauss_core33 k)"
    and "\<And>m q. \<lbrakk>1 \<le> m; m \<le> 5; q < 4\<rbrakk> \<Longrightarrow>
           qld6_is_active_bell_shell33 (qld6_shell_bell_to_grin33 m q)
           \<and> qld6_grin33_ell (qld6_shell_bell_to_grin33 m q) = qld6_shell_bell_ell m q
           \<and> qld6_grin33_s3 (qld6_shell_bell_to_grin33 m q) = qld6_shell_bell_s3 q"
    and "length qld6_idx_list_33 = 33 \<and> distinct qld6_idx_list_33
         \<and> length (filter qld6_is_active_bell_shell33 qld6_idx_list_33) = 20
         \<and> length (filter qld6_is_linear_oam33 qld6_idx_list_33) = 10
         \<and> length (filter qld6_is_gauss_core33 qld6_idx_list_33) = 3"
proof -
  have h_bounds:
    "\<And>k. k < 33 \<Longrightarrow>
       - 5 \<le> qld6_grin33_ell k \<and> qld6_grin33_ell k \<le> 5
       \<and> - 1 \<le> qld6_grin33_s3 k \<and> qld6_grin33_s3 k \<le> 1
       \<and> qld6_grin33_idx (qld6_grin33_ell k) (qld6_grin33_s3 k) = k"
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
    have h_mod: "k mod 3 < 3" by simp
    have hq_int0: "(0 :: int) \<le> int (k div 3)" by simp
    have hq_int11: "int (k div 3) < 11" using h_div by simp
    have hb1a: "- 5 \<le> qld6_grin33_ell k"
      unfolding qld6_grin33_ell_def using hq_int0 by linarith
    have hb1b: "qld6_grin33_ell k \<le> 5"
      unfolding qld6_grin33_ell_def using hq_int11 by linarith
    have hr_int0: "(0 :: int) \<le> int (k mod 3)" by simp
    have hr_int3: "int (k mod 3) < 3" using h_mod by simp
    have hb2a: "- 1 \<le> qld6_grin33_s3 k"
      unfolding qld6_grin33_s3_def using hr_int0 by linarith
    have hb2b: "qld6_grin33_s3 k \<le> 1"
      unfolding qld6_grin33_s3_def using hr_int3 by linarith
    have h_e5: "qld6_grin33_ell k + 5 = int (k div 3)"
      unfolding qld6_grin33_ell_def by linarith
    have h_s1: "qld6_grin33_s3 k + 1 = int (k mod 3)"
      unfolding qld6_grin33_s3_def by linarith
    have hb3: "qld6_grin33_idx (qld6_grin33_ell k) (qld6_grin33_s3 k) = k"
      unfolding qld6_grin33_idx_def h_e5 h_s1 by simp
    show "- 5 \<le> qld6_grin33_ell k \<and> qld6_grin33_ell k \<le> 5
          \<and> - 1 \<le> qld6_grin33_s3 k \<and> qld6_grin33_s3 k \<le> 1
          \<and> qld6_grin33_idx (qld6_grin33_ell k) (qld6_grin33_s3 k) = k"
      using hb1a hb1b hb2a hb2b hb3 by simp
  qed
  show "\<And>k. k < 33 \<Longrightarrow>
          - 5 \<le> qld6_grin33_ell k \<and> qld6_grin33_ell k \<le> 5
          \<and> - 1 \<le> qld6_grin33_s3 k \<and> qld6_grin33_s3 k \<le> 1
          \<and> qld6_grin33_idx (qld6_grin33_ell k) (qld6_grin33_s3 k) = k"
    by (rule h_bounds)

  show "\<And>k. k < 33 \<Longrightarrow>
          (qld6_is_active_bell_shell33 k \<or> qld6_is_linear_oam33 k \<or> qld6_is_gauss_core33 k)"
  proof -
    fix k :: nat assume hk: "k < 33"
    have hb: "- 1 \<le> qld6_grin33_s3 k \<and> qld6_grin33_s3 k \<le> 1"
      using h_bounds[OF hk] by simp
    have hs_cases: "qld6_grin33_s3 k = 0 \<or> abs (qld6_grin33_s3 k) = 1"
      using hb by linarith
    have he_cases: "qld6_grin33_ell k = 0 \<or> 1 \<le> abs (qld6_grin33_ell k)"
      by linarith
    show "qld6_is_active_bell_shell33 k \<or> qld6_is_linear_oam33 k \<or> qld6_is_gauss_core33 k"
      unfolding qld6_is_active_bell_shell33_def qld6_is_linear_oam33_def qld6_is_gauss_core33_def
      using hk hs_cases he_cases by blast
  qed

  show "\<And>k. \<not> (qld6_is_active_bell_shell33 k \<and> qld6_is_linear_oam33 k)
            \<and> \<not> (qld6_is_active_bell_shell33 k \<and> qld6_is_gauss_core33 k)
            \<and> \<not> (qld6_is_linear_oam33 k \<and> qld6_is_gauss_core33 k)"
    unfolding qld6_is_active_bell_shell33_def qld6_is_linear_oam33_def qld6_is_gauss_core33_def
    by auto

  show "\<And>m q. \<lbrakk>1 \<le> m; m \<le> 5; q < 4\<rbrakk> \<Longrightarrow>
          qld6_is_active_bell_shell33 (qld6_shell_bell_to_grin33 m q)
          \<and> qld6_grin33_ell (qld6_shell_bell_to_grin33 m q) = qld6_shell_bell_ell m q
          \<and> qld6_grin33_s3 (qld6_shell_bell_to_grin33 m q) = qld6_shell_bell_s3 q"
  proof -
    fix m q :: nat assume hm1: "1 \<le> m" and hm5: "m \<le> 5" and hq4: "q < 4"
    have hm_c: "m = 1 \<or> m = 2 \<or> m = 3 \<or> m = 4 \<or> m = 5" using hm1 hm5 by linarith
    have hq_c: "q = 0 \<or> q = 1 \<or> q = 2 \<or> q = 3" using hq4 by linarith
    show "qld6_is_active_bell_shell33 (qld6_shell_bell_to_grin33 m q)
          \<and> qld6_grin33_ell (qld6_shell_bell_to_grin33 m q) = qld6_shell_bell_ell m q
          \<and> qld6_grin33_s3 (qld6_shell_bell_to_grin33 m q) = qld6_shell_bell_s3 q"
      using hm_c hq_c
      by (elim disjE)
         (simp_all add: qld6_is_active_bell_shell33_def qld6_shell_bell_to_grin33_def
                        qld6_grin33_idx_def qld6_grin33_ell_def qld6_grin33_s3_def
                        qld6_shell_bell_ell_def qld6_shell_bell_s3_def)
  qed

  show "length qld6_idx_list_33 = 33 \<and> distinct qld6_idx_list_33
        \<and> length (filter qld6_is_active_bell_shell33 qld6_idx_list_33) = 20
        \<and> length (filter qld6_is_linear_oam33 qld6_idx_list_33) = 10
        \<and> length (filter qld6_is_gauss_core33 qld6_idx_list_33) = 3"
    unfolding qld6_idx_list_33_def qld6_is_active_bell_shell33_def
              qld6_is_linear_oam33_def qld6_is_gauss_core33_def
              qld6_grin33_ell_def qld6_grin33_s3_def
    by simp
qed


(* =========================================================================
   BAUSTEIN 2: GRIN-UNTERRAUM-ENTARTUNG FUER ALLE 5 OAM-SCHALEN m IN {1..5},
   SILICA-1550-APERTURSCHRANKE, DISPERSIONSFREIE BELL-PROPAGATION & BETH-NULL
   (Python: `interpretiere_33grin_qudit_als_5x4x4_oam_bell_schalen`)
   ========================================================================= *)

lemma qld6_rho4_bell_outside_zero:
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

definition qld6_shell_alpha_negf :: "nat \<Rightarrow> real" where
  "qld6_shell_alpha_negf m = (5 / 2) * (real m + 1)"

definition qld6_shell_jz_parallel :: "nat \<Rightarrow> real" where
  "qld6_shell_jz_parallel m = qudit_jz_total (int m) 1"

definition qld6_shell_jz_antiparallel :: "nat \<Rightarrow> real" where
  "qld6_shell_jz_antiparallel m = qudit_jz_total (int m) (- 1)"

lemma qld6_shell_observables_eval_and_monotone:
  fixes m m1 m2 :: nat
  shows "qld6_shell_jz_parallel m = real m + 1"
    and "qld6_shell_jz_antiparallel m = real m - 1"
    and "saito_total_jz 1 (int m) 1 = qld6_shell_jz_parallel m"
    and "saito_total_jz 1 (int m) (- 1) = qld6_shell_jz_antiparallel m"
    and "qld6_shell_alpha_negf 1 = 5
         \<and> qld6_shell_alpha_negf 2 = 15 / 2
         \<and> qld6_shell_alpha_negf 3 = 10
         \<and> qld6_shell_alpha_negf 4 = 25 / 2
         \<and> qld6_shell_alpha_negf 5 = 15"
    and "m1 < m2 \<Longrightarrow> qld6_shell_alpha_negf m1 < qld6_shell_alpha_negf m2"
proof -
  show "qld6_shell_jz_parallel m = real m + 1"
    unfolding qld6_shell_jz_parallel_def qudit_jz_total_def by simp
  show "qld6_shell_jz_antiparallel m = real m - 1"
    unfolding qld6_shell_jz_antiparallel_def qudit_jz_total_def by simp
  show "saito_total_jz 1 (int m) 1 = qld6_shell_jz_parallel m"
    unfolding saito_total_jz_def qld6_shell_jz_parallel_def qudit_jz_total_def by simp
  show "saito_total_jz 1 (int m) (- 1) = qld6_shell_jz_antiparallel m"
    unfolding saito_total_jz_def qld6_shell_jz_antiparallel_def qudit_jz_total_def by simp
  show "qld6_shell_alpha_negf 1 = 5
        \<and> qld6_shell_alpha_negf 2 = 15 / 2
        \<and> qld6_shell_alpha_negf 3 = 10
        \<and> qld6_shell_alpha_negf 4 = 25 / 2
        \<and> qld6_shell_alpha_negf 5 = 15"
    unfolding qld6_shell_alpha_negf_def by simp
  show "m1 < m2 \<Longrightarrow> qld6_shell_alpha_negf m1 < qld6_shell_alpha_negf m2"
  proof -
    assume hm12: "m1 < m2"
    have hm2_eq: "m2 = Suc (m1 + (m2 - Suc m1))"
      using hm12 by linarith
    have "real m2 = real (Suc (m1 + (m2 - Suc m1)))"
      by (rule arg_cong[where f = real, OF hm2_eq])
    also have "... = 1 + real m1 + real (m2 - Suc m1)"
      by (simp add: algebra_simps)
    finally have hr_m2: "real m2 = 1 + real m1 + real (m2 - Suc m1)" .
    have hd_nn: "(0 :: real) \<le> real (m2 - Suc m1)"
      by simp
    have h_c_pos: "(0 :: real) < 5 / 2"
      by simp
    have h_arg_lt: "real m1 + 1 < (1 + real m1 + real (m2 - Suc m1)) + 1"
      using hd_nn by linarith
    show "qld6_shell_alpha_negf m1 < qld6_shell_alpha_negf m2"
      unfolding qld6_shell_alpha_negf_def hr_m2
      by (rule mult_strict_left_mono[OF h_arg_lt h_c_pos])
  qed
qed

lemma qld6_nat_ge1_neq1_real_sub1_pos:
  fixes m :: nat
  assumes hm1: "1 \<le> m"
    and hneq: "m \<noteq> 1"
  shows "1 \<le> real m - 1"
    and "0 < real m - 1"
    and "real m - 1 \<noteq> 0"
proof -
  have hm_eq: "m = Suc (Suc (m - 2))"
    using hm1 hneq by linarith
  have "real m = real (Suc (Suc (m - 2)))"
    by (rule arg_cong[where f = real, OF hm_eq])
  also have "... = 2 + real (m - 2)"
    by (simp add: algebra_simps)
  finally have hr_m: "real m = 2 + real (m - 2)" .
  have hk_nn: "(0 :: real) \<le> real (m - 2)"
    by simp
  show h_ge1: "1 \<le> real m - 1"
    using hr_m hk_nn by linarith
  show "0 < real m - 1"
    using h_ge1 by linarith
  show "real m - 1 \<noteq> 0"
    using h_ge1 by linarith
qed

theorem qld6_five_shells_grin_dispersion_free_and_beth_m1_iff:
  fixes g w0 q_chi s2th :: real
    and m q :: nat
  shows "grin_vec_dbeta_sq g (int m) 1 = grin_vec_dbeta_sq g (- int m) (- 1)"
    and "grin_vec_dbeta_sq g (int m) (- 1) = grin_vec_dbeta_sq g (- int m) 1"
    and "grin_vec_dbeta_sq g (qld6_shell_bell_ell m 0) (real_of_int (qld6_shell_bell_s3 0))
         = grin_vec_dbeta_sq g (qld6_shell_bell_ell m 3) (real_of_int (qld6_shell_bell_s3 3))"
    and "grin_vec_dbeta_sq g (qld6_shell_bell_ell m 1) (real_of_int (qld6_shell_bell_s3 1))
         = grin_vec_dbeta_sq g (qld6_shell_bell_ell m 2) (real_of_int (qld6_shell_bell_s3 2))"
    and "grin_vec_dbeta_sq g (int m) (- 1) - grin_vec_dbeta_sq g (int m) 1
         = 2 * (g ^ 2) * real m"
    and "\<lbrakk>0 < g; 1 \<le> m\<rbrakk>
         \<Longrightarrow> grin_vec_dbeta_sq g (int m) 1 < grin_vec_dbeta_sq g (int m) (- 1)"
    and "\<lbrakk>1 \<le> m; m \<le> 5; q < 4\<rbrakk>
         \<Longrightarrow> grin_caustic_r_sq (gf_w_0_m reg_grin_silica_1550) 0 (qld6_shell_bell_ell m q)
             < (gf_r_core_m reg_grin_silica_1550) ^ 2"
    and "6 \<le> m
         \<Longrightarrow> (gf_r_core_m reg_grin_silica_1550) ^ 2
             < grin_caustic_r_sq (gf_w_0_m reg_grin_silica_1550) 0 (int m)"
    and "\<lbrakk>0 < w0; 2 \<le> m\<rbrakk>
         \<Longrightarrow> grin_lg_peak_r_sq w0 (int m) < grin_bessel_matched_r_sq w0 (int m)"
    and "1 \<le> m \<Longrightarrow> (qld6_shell_jz_antiparallel m = 0 \<longleftrightarrow> m = 1)"
    and "\<lbrakk>0 < g; 1 \<le> m\<rbrakk> \<Longrightarrow> (grin_vec_dbeta_sq g (int m) (- 1) = 0 \<longleftrightarrow> m = 1)"
    and "\<lbrakk>q_chi \<noteq> 0; s2th \<noteq> 0; 1 \<le> m\<rbrakk>
         \<Longrightarrow> (strip_chiral_drive q_chi s2th (int m) (- 1) = 0 \<longleftrightarrow> m = 1)"
    and "\<lbrakk>q_chi \<noteq> 0; s2th \<noteq> 0; 1 \<le> m\<rbrakk>
         \<Longrightarrow> (strip_chiral_drive q_chi s2th (- int m) 1 = 0 \<longleftrightarrow> m = 1)"
    and "\<lbrakk>q_chi \<noteq> 0; s2th \<noteq> 0; 1 \<le> m\<rbrakk>
         \<Longrightarrow> strip_chiral_drive q_chi s2th (int m) 1 \<noteq> 0
             \<and> strip_chiral_drive q_chi s2th (- int m) (- 1) \<noteq> 0"
proof -
  show "grin_vec_dbeta_sq g (int m) 1 = grin_vec_dbeta_sq g (- int m) (- 1)"
    unfolding grin_vec_dbeta_sq_def by (simp add: algebra_simps)

  show "grin_vec_dbeta_sq g (int m) (- 1) = grin_vec_dbeta_sq g (- int m) 1"
    unfolding grin_vec_dbeta_sq_def by (simp add: algebra_simps)

  show "grin_vec_dbeta_sq g (qld6_shell_bell_ell m 0) (real_of_int (qld6_shell_bell_s3 0))
        = grin_vec_dbeta_sq g (qld6_shell_bell_ell m 3) (real_of_int (qld6_shell_bell_s3 3))"
    unfolding qld6_shell_bell_ell_def qld6_shell_bell_s3_def grin_vec_dbeta_sq_def
    by (simp add: algebra_simps)

  show "grin_vec_dbeta_sq g (qld6_shell_bell_ell m 1) (real_of_int (qld6_shell_bell_s3 1))
        = grin_vec_dbeta_sq g (qld6_shell_bell_ell m 2) (real_of_int (qld6_shell_bell_s3 2))"
    unfolding qld6_shell_bell_ell_def qld6_shell_bell_s3_def grin_vec_dbeta_sq_def
    by (simp add: algebra_simps)

  show "grin_vec_dbeta_sq g (int m) (- 1) - grin_vec_dbeta_sq g (int m) 1
        = 2 * (g ^ 2) * real m"
    unfolding grin_vec_dbeta_sq_def by (simp add: algebra_simps)

  show "\<lbrakk>0 < g; 1 \<le> m\<rbrakk>
        \<Longrightarrow> grin_vec_dbeta_sq g (int m) 1 < grin_vec_dbeta_sq g (int m) (- 1)"
  proof -
    assume hg: "0 < g" and hm1: "1 \<le> m"
    have hm_pos: "0 < m"
      using hm1 by linarith
    have hm_int: "(0 :: int) < int m"
      using hm_pos by simp
    show "grin_vec_dbeta_sq g (int m) 1 < grin_vec_dbeta_sq g (int m) (- 1)"
      by (rule grin_soi_splitting_and_beth_degeneracy(4)[OF hg hm_int])
  qed

  show "\<lbrakk>1 \<le> m; m \<le> 5; q < 4\<rbrakk>
        \<Longrightarrow> grin_caustic_r_sq (gf_w_0_m reg_grin_silica_1550) 0 (qld6_shell_bell_ell m q)
            < (gf_r_core_m reg_grin_silica_1550) ^ 2"
  proof -
    assume hm1: "1 \<le> m" and hm5: "m \<le> 5" and hq4: "q < 4"
    have hm_i5: "int m \<le> (5 :: int)"
      using hm5 by simp
    have h_abs_pos: "abs (int m) = int m"
      by simp
    have h_abs_neg: "abs (- int m) = int m"
      by simp
    have h_abs5: "abs (qld6_shell_bell_ell m q) \<le> 5"
    proof (cases "q < 2")
      case True
      have h_el: "qld6_shell_bell_ell m q = int m"
        unfolding qld6_shell_bell_ell_def by (rule if_P[OF True])
      show ?thesis
        unfolding h_el h_abs_pos by (rule hm_i5)
    next
      case False
      have h_el: "qld6_shell_bell_ell m q = - int m"
        unfolding qld6_shell_bell_ell_def by (rule if_not_P[OF False])
      show ?thesis
        unfolding h_el h_abs_neg by (rule hm_i5)
    qed
    show "grin_caustic_r_sq (gf_w_0_m reg_grin_silica_1550) 0 (qld6_shell_bell_ell m q)
          < (gf_r_core_m reg_grin_silica_1550) ^ 2"
      by (rule silica_1550_core_aperture_cutoff(1)[OF h_abs5])
  qed

  show "6 \<le> m
        \<Longrightarrow> (gf_r_core_m reg_grin_silica_1550) ^ 2
            < grin_caustic_r_sq (gf_w_0_m reg_grin_silica_1550) 0 (int m)"
  proof -
    assume hm6: "6 \<le> m"
    have h_abs6: "6 \<le> abs (int m)"
      using hm6 by simp
    show "(gf_r_core_m reg_grin_silica_1550) ^ 2
          < grin_caustic_r_sq (gf_w_0_m reg_grin_silica_1550) 0 (int m)"
      by (rule silica_1550_core_aperture_cutoff(2)[OF h_abs6])
  qed

  show "\<lbrakk>0 < w0; 2 \<le> m\<rbrakk>
        \<Longrightarrow> grin_lg_peak_r_sq w0 (int m) < grin_bessel_matched_r_sq w0 (int m)"
  proof -
    assume hw0: "0 < w0" and hm2: "2 \<le> m"
    have h_abs2: "2 \<le> abs (int m)"
      using hm2 by simp
    show "grin_lg_peak_r_sq w0 (int m) < grin_bessel_matched_r_sq w0 (int m)"
      by (rule grin_lg_sublinear_vs_bessel_sq(3)[OF hw0 h_abs2])
  qed

  show "1 \<le> m \<Longrightarrow> (qld6_shell_jz_antiparallel m = 0 \<longleftrightarrow> m = 1)"
  proof -
    assume hm1: "1 \<le> m"
    show "(qld6_shell_jz_antiparallel m = 0) \<longleftrightarrow> (m = 1)"
    proof (cases "m = 1")
      case True
      show ?thesis
        unfolding qld6_shell_observables_eval_and_monotone(2)
        unfolding True by simp
    next
      case False
      have h_nz: "real m - 1 \<noteq> 0"
        by (rule qld6_nat_ge1_neq1_real_sub1_pos(3)[OF hm1 False])
      show ?thesis
        unfolding qld6_shell_observables_eval_and_monotone(2)
        using False h_nz by simp
    qed
  qed

  show "\<lbrakk>0 < g; 1 \<le> m\<rbrakk> \<Longrightarrow> (grin_vec_dbeta_sq g (int m) (- 1) = 0 \<longleftrightarrow> m = 1)"
  proof -
    assume hg: "0 < g" and hm1: "1 \<le> m"
    have h_db_anti: "grin_vec_dbeta_sq g (int m) (- 1) = (g ^ 2) * (real m - 1)"
      unfolding grin_vec_dbeta_sq_def by (simp add: algebra_simps)
    show "(grin_vec_dbeta_sq g (int m) (- 1) = 0) \<longleftrightarrow> (m = 1)"
    proof (cases "m = 1")
      case True
      show ?thesis
        unfolding h_db_anti
        unfolding True by simp
    next
      case False
      have hg2_pos: "0 < g ^ 2"
        using hg by simp
      have h_rm_pos: "0 < real m - 1"
        by (rule qld6_nat_ge1_neq1_real_sub1_pos(2)[OF hm1 False])
      have h_prod_pos: "0 < (g ^ 2) * (real m - 1)"
        by (rule mult_pos_pos[OF hg2_pos h_rm_pos])
      have h_db_nz: "grin_vec_dbeta_sq g (int m) (- 1) \<noteq> 0"
        unfolding h_db_anti using h_prod_pos by linarith
      show ?thesis
        using False h_db_nz by simp
    qed
  qed

  show "\<lbrakk>q_chi \<noteq> 0; s2th \<noteq> 0; 1 \<le> m\<rbrakk>
        \<Longrightarrow> (strip_chiral_drive q_chi s2th (int m) (- 1) = 0 \<longleftrightarrow> m = 1)"
  proof -
    assume hq: "q_chi \<noteq> 0" and hs: "s2th \<noteq> 0" and hm1: "1 \<le> m"
    have h_drv:
      "strip_chiral_drive q_chi s2th (int m) (- 1)
       = ((q_chi * s2th) * (1 / 2)) * (real m - 1)"
      unfolding strip_chiral_drive_def qudit_jz_total_def by (simp add: algebra_simps)
    show "(strip_chiral_drive q_chi s2th (int m) (- 1) = 0) \<longleftrightarrow> (m = 1)"
    proof (cases "m = 1")
      case True
      show ?thesis
        unfolding h_drv
        unfolding True by simp
    next
      case False
      have h_rm_nz: "real m - 1 \<noteq> 0"
        by (rule qld6_nat_ge1_neq1_real_sub1_pos(3)[OF hm1 False])
      have h_half_nz: "(1 / 2 :: real) \<noteq> 0"
        by simp
      have h_qs_nz: "q_chi * s2th \<noteq> 0"
        using hq hs by simp
      have h_qsh_nz: "(q_chi * s2th) * (1 / 2) \<noteq> 0"
        using h_qs_nz h_half_nz by simp
      have h_prod_nz: "((q_chi * s2th) * (1 / 2)) * (real m - 1) \<noteq> 0"
        using h_qsh_nz h_rm_nz by simp
      show ?thesis
        unfolding h_drv using False h_prod_nz by simp
    qed
  qed

  show "\<lbrakk>q_chi \<noteq> 0; s2th \<noteq> 0; 1 \<le> m\<rbrakk>
        \<Longrightarrow> (strip_chiral_drive q_chi s2th (- int m) 1 = 0 \<longleftrightarrow> m = 1)"
  proof -
    assume hq: "q_chi \<noteq> 0" and hs: "s2th \<noteq> 0" and hm1: "1 \<le> m"
    have h_jz_neg: "qudit_jz_total (- int m) 1 = - (real m - 1)"
      unfolding qudit_jz_total_def by simp
    have "strip_chiral_drive q_chi s2th (- int m) 1
          = (q_chi * s2th) * ((1 / 2) * (- (real m - 1)))"
      unfolding strip_chiral_drive_def
      unfolding h_jz_neg ..
    also have "... = - (((q_chi * s2th) * (1 / 2)) * (real m - 1))"
      by (simp only: mult_minus_right mult.assoc)
    finally have h_drv:
      "strip_chiral_drive q_chi s2th (- int m) 1
       = - (((q_chi * s2th) * (1 / 2)) * (real m - 1))" .
    show "(strip_chiral_drive q_chi s2th (- int m) 1 = 0) \<longleftrightarrow> (m = 1)"
    proof (cases "m = 1")
      case True
      show ?thesis
        unfolding h_drv
        unfolding True by simp
    next
      case False
      have h_rm_nz: "real m - 1 \<noteq> 0"
        by (rule qld6_nat_ge1_neq1_real_sub1_pos(3)[OF hm1 False])
      have h_half_nz: "(1 / 2 :: real) \<noteq> 0"
        by simp
      have h_qs_nz: "q_chi * s2th \<noteq> 0"
        using hq hs by simp
      have h_qsh_nz: "(q_chi * s2th) * (1 / 2) \<noteq> 0"
        using h_qs_nz h_half_nz by simp
      have h_prod_nz: "((q_chi * s2th) * (1 / 2)) * (real m - 1) \<noteq> 0"
        using h_qsh_nz h_rm_nz by simp
      show ?thesis
        unfolding h_drv using False h_prod_nz by simp
    qed
  qed

  show "\<lbrakk>q_chi \<noteq> 0; s2th \<noteq> 0; 1 \<le> m\<rbrakk>
        \<Longrightarrow> strip_chiral_drive q_chi s2th (int m) 1 \<noteq> 0
            \<and> strip_chiral_drive q_chi s2th (- int m) (- 1) \<noteq> 0"
  proof -
    assume hq: "q_chi \<noteq> 0" and hs: "s2th \<noteq> 0" and hm1: "1 \<le> m"
    have hm_nn: "(0 :: real) \<le> real m"
      by simp
    have h_rp_nz: "real m + 1 \<noteq> 0"
      using hm_nn by linarith
    have h_half_nz: "(1 / 2 :: real) \<noteq> 0"
      by simp
    have h_qs_nz: "q_chi * s2th \<noteq> 0"
      using hq hs by simp
    have h_qsh_nz: "(q_chi * s2th) * (1 / 2) \<noteq> 0"
      using h_qs_nz h_half_nz by simp
    have h_prod_nz: "((q_chi * s2th) * (1 / 2)) * (real m + 1) \<noteq> 0"
      using h_qsh_nz h_rp_nz by simp
    have h_p1:
      "strip_chiral_drive q_chi s2th (int m) 1
       = ((q_chi * s2th) * (1 / 2)) * (real m + 1)"
      unfolding strip_chiral_drive_def qudit_jz_total_def by (simp add: algebra_simps)
    have h_m1:
      "strip_chiral_drive q_chi s2th (- int m) (- 1)
       = - (((q_chi * s2th) * (1 / 2)) * (real m + 1))"
      unfolding strip_chiral_drive_def qudit_jz_total_def by (simp add: algebra_simps)
    show "strip_chiral_drive q_chi s2th (int m) 1 \<noteq> 0
          \<and> strip_chiral_drive q_chi s2th (- int m) (- 1) \<noteq> 0"
      unfolding h_p1 h_m1 using h_prod_nz by simp
  qed
qed

(* --- Dispersionsfreie GRIN-Faserpropagation U_grin_m auf allen Bell-Zustaenden --- *)

definition qld6_shell_phase_at :: "real \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> real" where
  "qld6_shell_phase_at phi_hel phi_anti r =
     (if r = 0 then phi_hel
      else if r = 1 then phi_anti
      else if r = 2 then phi_anti
      else if r = 3 then phi_hel
      else 0)"

definition qld6_grin_prop_re :: "real \<Rightarrow> real \<Rightarrow> mat4_real \<Rightarrow> mat4_real" where
  "qld6_grin_prop_re phi_hel phi_anti Rho r c =
     (if r < 4 \<and> c < 4
      then cos (qld6_shell_phase_at phi_hel phi_anti r
                - qld6_shell_phase_at phi_hel phi_anti c) * Rho r c
      else 0)"

definition qld6_grin_prop_im :: "real \<Rightarrow> real \<Rightarrow> mat4_real \<Rightarrow> mat4_real" where
  "qld6_grin_prop_im phi_hel phi_anti Rho r c =
     (if r < 4 \<and> c < 4
      then sin (qld6_shell_phase_at phi_hel phi_anti r
                - qld6_shell_phase_at phi_hel phi_anti c) * Rho r c
      else 0)"

lemma qld6_unit_phasor_diff_re_im:
  fixes p1 p2 :: real
  shows "Re (exp (\<i> * complex_of_real p1) * exp (- (\<i> * complex_of_real p2)))
         = cos (p1 - p2)"
    and "Im (exp (\<i> * complex_of_real p1) * exp (- (\<i> * complex_of_real p2)))
         = sin (p1 - p2)"
proof -
  have h_arg:
    "\<i> * complex_of_real p1 + (- (\<i> * complex_of_real p2))
     = \<i> * complex_of_real (p1 - p2)"
    by (simp add: algebra_simps)
  have "exp (\<i> * complex_of_real p1) * exp (- (\<i> * complex_of_real p2))
        = exp (\<i> * complex_of_real p1 + (- (\<i> * complex_of_real p2)))"
    by (rule exp_add[symmetric])
  also have "... = exp (\<i> * complex_of_real (p1 - p2))"
    unfolding h_arg ..
  finally have h_mul:
    "exp (\<i> * complex_of_real p1) * exp (- (\<i> * complex_of_real p2))
     = exp (\<i> * complex_of_real (p1 - p2))" .
  show "Re (exp (\<i> * complex_of_real p1) * exp (- (\<i> * complex_of_real p2)))
        = cos (p1 - p2)"
    unfolding h_mul by (simp add: Re_exp)
  show "Im (exp (\<i> * complex_of_real p1) * exp (- (\<i> * complex_of_real p2)))
        = sin (p1 - p2)"
    unfolding h_mul by (simp add: Im_exp)
qed

theorem qld6_grin_shell_propagator_preserves_all_bell_states_and_W_so:
  fixes phi_hel phi_anti w_m :: real and Rho :: mat4_real
  shows "qld6_grin_prop_re phi_hel phi_anti (\<lambda>r c. w_m * Rho r c)
         = (\<lambda>r c. w_m * qld6_grin_prop_re phi_hel phi_anti Rho r c)"
    and "qld6_grin_prop_re phi_hel phi_anti rho_phi_plus_hel = rho_phi_plus_hel
         \<and> qld6_grin_prop_im phi_hel phi_anti rho_phi_plus_hel = (\<lambda>r c. 0)"
    and "qld6_grin_prop_re phi_hel phi_anti rho_phi_minus_hel = rho_phi_minus_hel
         \<and> qld6_grin_prop_im phi_hel phi_anti rho_phi_minus_hel = (\<lambda>r c. 0)"
    and "qld6_grin_prop_re phi_hel phi_anti rho_psi_plus_beth = rho_psi_plus_beth
         \<and> qld6_grin_prop_im phi_hel phi_anti rho_psi_plus_beth = (\<lambda>r c. 0)"
    and "qld6_grin_prop_re phi_hel phi_anti rho_psi_minus_beth = rho_psi_minus_beth
         \<and> qld6_grin_prop_im phi_hel phi_anti rho_psi_minus_beth = (\<lambda>r c. 0)"
    and "qld6_grin_prop_re phi_hel phi_anti rho_mix_hel = rho_mix_hel
         \<and> qld6_grin_prop_im phi_hel phi_anti rho_mix_hel = (\<lambda>r c. 0)"
    and "qld6_grin_prop_re phi_hel phi_anti rho_mix_beth = rho_mix_beth
         \<and> qld6_grin_prop_im phi_hel phi_anti rho_mix_beth = (\<lambda>r c. 0)"
    and "mat4_expect (qld6_grin_prop_re phi_hel phi_anti rho_phi_plus_hel) bell_W_so = 1
         \<and> mat4_expect (qld6_grin_prop_re phi_hel phi_anti rho_psi_plus_beth) bell_W_so = 1
         \<and> mat4_expect (qld6_grin_prop_re phi_hel phi_anti rho_phi_minus_hel) bell_W_so = - 1
         \<and> mat4_expect (qld6_grin_prop_re phi_hel phi_anti rho_psi_minus_beth) bell_W_so = - 1
         \<and> mat4_expect (qld6_grin_prop_re phi_hel phi_anti rho_mix_hel) bell_W_so = 0
         \<and> mat4_expect (qld6_grin_prop_re phi_hel phi_anti rho_mix_beth) bell_W_so = 0"
proof -
  show "qld6_grin_prop_re phi_hel phi_anti (\<lambda>r c. w_m * Rho r c)
        = (\<lambda>r c. w_m * qld6_grin_prop_re phi_hel phi_anti Rho r c)"
    by (rule ext, rule ext) (simp add: qld6_grin_prop_re_def algebra_simps)

  have h_re_hp: "qld6_grin_prop_re phi_hel phi_anti rho_phi_plus_hel = rho_phi_plus_hel"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "qld6_grin_prop_re phi_hel phi_anti rho_phi_plus_hel r c = rho_phi_plus_hel r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: qld6_grin_prop_re_def qld6_shell_phase_at_def
                          rho_phi_plus_hel_def mat4_half_outer_def vec4_at_def)
    next
      case False
      have hl: "qld6_grin_prop_re phi_hel phi_anti rho_phi_plus_hel r c = 0"
        unfolding qld6_grin_prop_re_def by (rule if_not_P[OF False])
      have hr0: "rho_phi_plus_hel r c = 0"
        by (rule qld6_rho4_bell_outside_zero(4)[OF False])
      show ?thesis unfolding hl hr0 ..
    qed
  qed
  have h_im_hp: "qld6_grin_prop_im phi_hel phi_anti rho_phi_plus_hel = (\<lambda>r c. 0)"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "qld6_grin_prop_im phi_hel phi_anti rho_phi_plus_hel r c = 0"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: qld6_grin_prop_im_def qld6_shell_phase_at_def
                          rho_phi_plus_hel_def mat4_half_outer_def vec4_at_def)
    next
      case False
      show ?thesis
        unfolding qld6_grin_prop_im_def by (rule if_not_P[OF False])
    qed
  qed
  show "qld6_grin_prop_re phi_hel phi_anti rho_phi_plus_hel = rho_phi_plus_hel
        \<and> qld6_grin_prop_im phi_hel phi_anti rho_phi_plus_hel = (\<lambda>r c. 0)"
    by (rule conjI[OF h_re_hp h_im_hp])

  have h_re_hm: "qld6_grin_prop_re phi_hel phi_anti rho_phi_minus_hel = rho_phi_minus_hel"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "qld6_grin_prop_re phi_hel phi_anti rho_phi_minus_hel r c = rho_phi_minus_hel r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: qld6_grin_prop_re_def qld6_shell_phase_at_def
                          rho_phi_minus_hel_def mat4_half_outer_def vec4_at_def)
    next
      case False
      have hl: "qld6_grin_prop_re phi_hel phi_anti rho_phi_minus_hel r c = 0"
        unfolding qld6_grin_prop_re_def by (rule if_not_P[OF False])
      have hr0: "rho_phi_minus_hel r c = 0"
        by (rule qld6_rho4_bell_outside_zero(5)[OF False])
      show ?thesis unfolding hl hr0 ..
    qed
  qed
  have h_im_hm: "qld6_grin_prop_im phi_hel phi_anti rho_phi_minus_hel = (\<lambda>r c. 0)"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "qld6_grin_prop_im phi_hel phi_anti rho_phi_minus_hel r c = 0"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: qld6_grin_prop_im_def qld6_shell_phase_at_def
                          rho_phi_minus_hel_def mat4_half_outer_def vec4_at_def)
    next
      case False
      show ?thesis
        unfolding qld6_grin_prop_im_def by (rule if_not_P[OF False])
    qed
  qed
  show "qld6_grin_prop_re phi_hel phi_anti rho_phi_minus_hel = rho_phi_minus_hel
        \<and> qld6_grin_prop_im phi_hel phi_anti rho_phi_minus_hel = (\<lambda>r c. 0)"
    by (rule conjI[OF h_re_hm h_im_hm])

  have h_re_pp: "qld6_grin_prop_re phi_hel phi_anti rho_psi_plus_beth = rho_psi_plus_beth"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "qld6_grin_prop_re phi_hel phi_anti rho_psi_plus_beth r c = rho_psi_plus_beth r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: qld6_grin_prop_re_def qld6_shell_phase_at_def
                          rho_psi_plus_beth_def mat4_half_outer_def vec4_at_def)
    next
      case False
      have hl: "qld6_grin_prop_re phi_hel phi_anti rho_psi_plus_beth r c = 0"
        unfolding qld6_grin_prop_re_def by (rule if_not_P[OF False])
      have hr0: "rho_psi_plus_beth r c = 0"
        by (rule qld6_rho4_bell_outside_zero(1)[OF False])
      show ?thesis unfolding hl hr0 ..
    qed
  qed
  have h_im_pp: "qld6_grin_prop_im phi_hel phi_anti rho_psi_plus_beth = (\<lambda>r c. 0)"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "qld6_grin_prop_im phi_hel phi_anti rho_psi_plus_beth r c = 0"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: qld6_grin_prop_im_def qld6_shell_phase_at_def
                          rho_psi_plus_beth_def mat4_half_outer_def vec4_at_def)
    next
      case False
      show ?thesis
        unfolding qld6_grin_prop_im_def by (rule if_not_P[OF False])
    qed
  qed
  show "qld6_grin_prop_re phi_hel phi_anti rho_psi_plus_beth = rho_psi_plus_beth
        \<and> qld6_grin_prop_im phi_hel phi_anti rho_psi_plus_beth = (\<lambda>r c. 0)"
    by (rule conjI[OF h_re_pp h_im_pp])

  have h_re_pm: "qld6_grin_prop_re phi_hel phi_anti rho_psi_minus_beth = rho_psi_minus_beth"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "qld6_grin_prop_re phi_hel phi_anti rho_psi_minus_beth r c = rho_psi_minus_beth r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: qld6_grin_prop_re_def qld6_shell_phase_at_def
                          rho_psi_minus_beth_def mat4_half_outer_def vec4_at_def)
    next
      case False
      have hl: "qld6_grin_prop_re phi_hel phi_anti rho_psi_minus_beth r c = 0"
        unfolding qld6_grin_prop_re_def by (rule if_not_P[OF False])
      have hr0: "rho_psi_minus_beth r c = 0"
        by (rule qld6_rho4_bell_outside_zero(2)[OF False])
      show ?thesis unfolding hl hr0 ..
    qed
  qed
  have h_im_pm: "qld6_grin_prop_im phi_hel phi_anti rho_psi_minus_beth = (\<lambda>r c. 0)"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "qld6_grin_prop_im phi_hel phi_anti rho_psi_minus_beth r c = 0"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: qld6_grin_prop_im_def qld6_shell_phase_at_def
                          rho_psi_minus_beth_def mat4_half_outer_def vec4_at_def)
    next
      case False
      show ?thesis
        unfolding qld6_grin_prop_im_def by (rule if_not_P[OF False])
    qed
  qed
  show "qld6_grin_prop_re phi_hel phi_anti rho_psi_minus_beth = rho_psi_minus_beth
        \<and> qld6_grin_prop_im phi_hel phi_anti rho_psi_minus_beth = (\<lambda>r c. 0)"
    by (rule conjI[OF h_re_pm h_im_pm])

  have h_re_mh: "qld6_grin_prop_re phi_hel phi_anti rho_mix_hel = rho_mix_hel"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "qld6_grin_prop_re phi_hel phi_anti rho_mix_hel r c = rho_mix_hel r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: qld6_grin_prop_re_def qld6_shell_phase_at_def
                          rho_mix_hel_def mat4_diag_def vec4_at_def)
    next
      case False
      have hl: "qld6_grin_prop_re phi_hel phi_anti rho_mix_hel r c = 0"
        unfolding qld6_grin_prop_re_def by (rule if_not_P[OF False])
      have hr0: "rho_mix_hel r c = 0"
        by (rule qld6_rho4_bell_outside_zero(6)[OF False])
      show ?thesis unfolding hl hr0 ..
    qed
  qed
  have h_im_mh: "qld6_grin_prop_im phi_hel phi_anti rho_mix_hel = (\<lambda>r c. 0)"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "qld6_grin_prop_im phi_hel phi_anti rho_mix_hel r c = 0"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: qld6_grin_prop_im_def qld6_shell_phase_at_def
                          rho_mix_hel_def mat4_diag_def vec4_at_def)
    next
      case False
      show ?thesis
        unfolding qld6_grin_prop_im_def by (rule if_not_P[OF False])
    qed
  qed
  show "qld6_grin_prop_re phi_hel phi_anti rho_mix_hel = rho_mix_hel
        \<and> qld6_grin_prop_im phi_hel phi_anti rho_mix_hel = (\<lambda>r c. 0)"
    by (rule conjI[OF h_re_mh h_im_mh])

  have h_re_mb: "qld6_grin_prop_re phi_hel phi_anti rho_mix_beth = rho_mix_beth"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "qld6_grin_prop_re phi_hel phi_anti rho_mix_beth r c = rho_mix_beth r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: qld6_grin_prop_re_def qld6_shell_phase_at_def
                          rho_mix_beth_def mat4_diag_def vec4_at_def)
    next
      case False
      have hl: "qld6_grin_prop_re phi_hel phi_anti rho_mix_beth r c = 0"
        unfolding qld6_grin_prop_re_def by (rule if_not_P[OF False])
      have hr0: "rho_mix_beth r c = 0"
        by (rule qld6_rho4_bell_outside_zero(3)[OF False])
      show ?thesis unfolding hl hr0 ..
    qed
  qed
  have h_im_mb: "qld6_grin_prop_im phi_hel phi_anti rho_mix_beth = (\<lambda>r c. 0)"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "qld6_grin_prop_im phi_hel phi_anti rho_mix_beth r c = 0"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: qld6_grin_prop_im_def qld6_shell_phase_at_def
                          rho_mix_beth_def mat4_diag_def vec4_at_def)
    next
      case False
      show ?thesis
        unfolding qld6_grin_prop_im_def by (rule if_not_P[OF False])
    qed
  qed
  show "qld6_grin_prop_re phi_hel phi_anti rho_mix_beth = rho_mix_beth
        \<and> qld6_grin_prop_im phi_hel phi_anti rho_mix_beth = (\<lambda>r c. 0)"
    by (rule conjI[OF h_re_mb h_im_mb])

  have w_hp: "mat4_expect rho_phi_plus_hel bell_W_so = 1"
    unfolding mat4_expect_def mat4_trace_def mat4_mul_def sum4_idx_def bell_W_so_def
              rho_phi_plus_hel_def mat4_half_outer_def vec4_at_def
    by simp
  have w_pp: "mat4_expect rho_psi_plus_beth bell_W_so = 1"
    unfolding mat4_expect_def mat4_trace_def mat4_mul_def sum4_idx_def bell_W_so_def
              rho_psi_plus_beth_def mat4_half_outer_def vec4_at_def
    by simp
  have w_hm: "mat4_expect rho_phi_minus_hel bell_W_so = - 1"
    unfolding mat4_expect_def mat4_trace_def mat4_mul_def sum4_idx_def bell_W_so_def
              rho_phi_minus_hel_def mat4_half_outer_def vec4_at_def
    by simp
  have w_pm: "mat4_expect rho_psi_minus_beth bell_W_so = - 1"
    unfolding mat4_expect_def mat4_trace_def mat4_mul_def sum4_idx_def bell_W_so_def
              rho_psi_minus_beth_def mat4_half_outer_def vec4_at_def
    by simp
  have w_mh: "mat4_expect rho_mix_hel bell_W_so = 0"
    unfolding mat4_expect_def mat4_trace_def mat4_mul_def sum4_idx_def bell_W_so_def
              rho_mix_hel_def mat4_diag_def vec4_at_def
    by simp
  have w_mb: "mat4_expect rho_mix_beth bell_W_so = 0"
    unfolding mat4_expect_def mat4_trace_def mat4_mul_def sum4_idx_def bell_W_so_def
              rho_mix_beth_def mat4_diag_def vec4_at_def
    by simp

  show "mat4_expect (qld6_grin_prop_re phi_hel phi_anti rho_phi_plus_hel) bell_W_so = 1
        \<and> mat4_expect (qld6_grin_prop_re phi_hel phi_anti rho_psi_plus_beth) bell_W_so = 1
        \<and> mat4_expect (qld6_grin_prop_re phi_hel phi_anti rho_phi_minus_hel) bell_W_so = - 1
        \<and> mat4_expect (qld6_grin_prop_re phi_hel phi_anti rho_psi_minus_beth) bell_W_so = - 1
        \<and> mat4_expect (qld6_grin_prop_re phi_hel phi_anti rho_mix_hel) bell_W_so = 0
        \<and> mat4_expect (qld6_grin_prop_re phi_hel phi_anti rho_mix_beth) bell_W_so = 0"
    unfolding h_re_hp h_re_pp h_re_hm h_re_pm h_re_mh h_re_mb
    using w_hp w_pp w_hm w_pm w_mh w_mb by simp
qed


(* =========================================================================
   BAUSTEIN 3: AKTIVER 5x(4x4)-OAM-SCHALEN-DEMULTIPLEXER (20 BELL-KANAELE),
   VORZEICHENGETRENNTE (+m,+1)/(-m,-1)-ANSTEUERUNG MIT BETH-NULL-ANKER &
   m_z = -1-ROUTING `qld6_W_mz_align` AUF STREIFEN 1 (0.95 nm Co / 4.0 nm Ir)
   (Python: `interpretiere_33grin_qudit_als_5x4x4_oam_bell_schalen`)
   ========================================================================= *)

(* --- 3A. Passives Sagnac-M_bob-Frontend & Rang-4-Pullback je OAM-Schale --- *)

definition qld6_mat4_transpose :: "mat4_real \<Rightarrow> mat4_real" where
  "qld6_mat4_transpose A r c = A c r"

definition qld6_mat4_scale :: "real \<Rightarrow> mat4_real \<Rightarrow> mat4_real" where
  "qld6_mat4_scale a A r c = a * A r c"

lemma qld6_grin_prop_re_scale:
  fixes phi_hel phi_anti w_m :: real and Rho :: mat4_real
  shows "qld6_grin_prop_re phi_hel phi_anti (qld6_mat4_scale w_m Rho)
         = qld6_mat4_scale w_m (qld6_grin_prop_re phi_hel phi_anti Rho)"
  by (rule ext, rule ext)
     (simp add: qld6_grin_prop_re_def qld6_mat4_scale_def algebra_simps)

definition qld6_inv_sqrt2 :: real where
  "qld6_inv_sqrt2 = 1 / sqrt (2 :: real)"

lemma qld6_inv_sqrt2_mul_self:
  shows "qld6_inv_sqrt2 * qld6_inv_sqrt2 = 1 / 2"
proof -
  have h_sq2: "(sqrt (2 :: real)) ^ 2 = 2"
    by simp
  have "qld6_inv_sqrt2 * qld6_inv_sqrt2 = qld6_inv_sqrt2 ^ 2"
    by (rule power2_eq_square[symmetric])
  also have "... = (1 ^ 2) / ((sqrt (2 :: real)) ^ 2)"
    unfolding qld6_inv_sqrt2_def by (rule power_divide)
  also have "... = 1 / 2"
    unfolding h_sq2 by simp
  finally show ?thesis .
qed

definition qld6_M_bob_sagnac :: mat4_real where
  "qld6_M_bob_sagnac =
     mat4_rows
       qld6_inv_sqrt2 0 0 qld6_inv_sqrt2
       0 qld6_inv_sqrt2 qld6_inv_sqrt2 0
       qld6_inv_sqrt2 0 0 (- qld6_inv_sqrt2)
       0 qld6_inv_sqrt2 (- qld6_inv_sqrt2) 0"

definition qld6_rail_op_S1 :: mat4_real where "qld6_rail_op_S1 = mat4_diag 1 0 0 (- 1)"
definition qld6_rail_op_S2 :: mat4_real where "qld6_rail_op_S2 = mat4_diag 0 1 (- 1) 0"
definition qld6_rail_op_S3 :: mat4_real where "qld6_rail_op_S3 = mat4_diag 1 (- 1) (- 1) 1"
definition qld6_rail_op_S4 :: mat4_real where "qld6_rail_op_S4 = mat4_diag 1 1 1 1"

definition qld6_neg_pauli_yy_4 :: mat4_real where
  "qld6_neg_pauli_yy_4 =
     mat4_rows
       0 0 0 1
       0 0 (- 1) 0
       0 (- 1) 0 0
       1 0 0 0"

definition qld6_mbob_pullback_S1 :: mat4_real where
  "qld6_mbob_pullback_S1 =
     mat4_rows
       (1 / 2) 0 0 (1 / 2)
       0 (- (1 / 2)) (1 / 2) 0
       0 (1 / 2) (- (1 / 2)) 0
       (1 / 2) 0 0 (1 / 2)"

definition qld6_mbob_pullback_S2 :: mat4_real where
  "qld6_mbob_pullback_S2 =
     mat4_rows
       (- (1 / 2)) 0 0 (1 / 2)
       0 (1 / 2) (1 / 2) 0
       0 (1 / 2) (1 / 2) 0
       (1 / 2) 0 0 (- (1 / 2))"

definition qld6_mbob_pullback :: "mat4_real \<Rightarrow> mat4_real" where
  "qld6_mbob_pullback Op =
     mat4_mul (mat4_mul (qld6_mat4_transpose qld6_M_bob_sagnac) Op) qld6_M_bob_sagnac"

definition qld6_mbob_transform :: "mat4_real \<Rightarrow> mat4_real" where
  "qld6_mbob_transform Rho =
     mat4_mul (mat4_mul qld6_M_bob_sagnac Rho) (qld6_mat4_transpose qld6_M_bob_sagnac)"

definition qld6_mbob_ideal_drive :: "mat4_real \<Rightarrow> nat \<Rightarrow> real" where
  "qld6_mbob_ideal_drive Rho4 =
     mat4_vec_mul M_4rails_tomo (\<lambda>i. qld6_mbob_transform Rho4 i i)"

lemma qld6_mat4_diag_outside_zero:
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

lemma qld6_mat4_id_outside_zero:
  fixes r c :: nat
  assumes h_out: "\<not> (r < 4 \<and> c < 4)"
  shows "mat4_id r c = 0"
proof -
  have h_nc: "\<not> (r < 4 \<and> c < 4 \<and> r = c)" using h_out by blast
  show ?thesis unfolding mat4_id_def by (rule if_not_P[OF h_nc])
qed

lemma qld6_mbob_pullback_outside_zero:
  fixes Op :: mat4_real and r c :: nat
  assumes h_out: "\<not> (r < 4 \<and> c < 4)"
  shows "qld6_mbob_pullback Op r c = 0"
proof -
  have h_disj: "\<not> (r < 4) \<or> \<not> (c < 4)" using h_out by blast
  show ?thesis
  proof (rule disjE[OF h_disj])
    assume hr_out: "\<not> (r < 4)"
    have h_mt0: "\<And>m. qld6_mat4_transpose qld6_M_bob_sagnac r m = 0"
      unfolding qld6_mat4_transpose_def qld6_M_bob_sagnac_def
      by (rule mat4_rows_outside_zero[OF disjI2[OF hr_out]])
    show ?thesis
      unfolding qld6_mbob_pullback_def mat4_mul_def sum4_idx_def h_mt0 by simp
  next
    assume hc_out: "\<not> (c < 4)"
    have h_mr0: "\<And>k. qld6_M_bob_sagnac k c = 0"
      unfolding qld6_M_bob_sagnac_def
      by (rule mat4_rows_outside_zero[OF disjI2[OF hc_out]])
    show ?thesis
      unfolding qld6_mbob_pullback_def mat4_mul_def sum4_idx_def h_mr0 by simp
  qed
qed

lemma qld6_M_bob_rail_pullbacks:
  shows "qld6_mbob_pullback qld6_rail_op_S1 = qld6_mbob_pullback_S1"
    and "qld6_mbob_pullback qld6_rail_op_S2 = qld6_mbob_pullback_S2"
    and "qld6_mbob_pullback qld6_rail_op_S3 = qld6_neg_pauli_yy_4"
    and "qld6_mbob_pullback qld6_rail_op_S4 = mat4_id"
proof -
  show "qld6_mbob_pullback qld6_rail_op_S1 = qld6_mbob_pullback_S1"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "qld6_mbob_pullback qld6_rail_op_S1 r c = qld6_mbob_pullback_S1 r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: qld6_mbob_pullback_def qld6_mbob_pullback_S1_def qld6_rail_op_S1_def
                          mat4_mul_def qld6_mat4_transpose_def qld6_M_bob_sagnac_def
                          mat4_rows_def mat4_diag_def sum4_idx_def vec4_at_def
                          qld6_inv_sqrt2_mul_self)
    next
      case False
      have hd: "\<not> (r < 4) \<or> \<not> (c < 4)" using False by blast
      have hl: "qld6_mbob_pullback qld6_rail_op_S1 r c = 0"
        by (rule qld6_mbob_pullback_outside_zero[OF False])
      have hr0: "qld6_mbob_pullback_S1 r c = 0"
        unfolding qld6_mbob_pullback_S1_def by (rule mat4_rows_outside_zero[OF hd])
      show ?thesis unfolding hl hr0 ..
    qed
  qed

  show "qld6_mbob_pullback qld6_rail_op_S2 = qld6_mbob_pullback_S2"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "qld6_mbob_pullback qld6_rail_op_S2 r c = qld6_mbob_pullback_S2 r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: qld6_mbob_pullback_def qld6_mbob_pullback_S2_def qld6_rail_op_S2_def
                          mat4_mul_def qld6_mat4_transpose_def qld6_M_bob_sagnac_def
                          mat4_rows_def mat4_diag_def sum4_idx_def vec4_at_def
                          qld6_inv_sqrt2_mul_self)
    next
      case False
      have hd: "\<not> (r < 4) \<or> \<not> (c < 4)" using False by blast
      have hl: "qld6_mbob_pullback qld6_rail_op_S2 r c = 0"
        by (rule qld6_mbob_pullback_outside_zero[OF False])
      have hr0: "qld6_mbob_pullback_S2 r c = 0"
        unfolding qld6_mbob_pullback_S2_def by (rule mat4_rows_outside_zero[OF hd])
      show ?thesis unfolding hl hr0 ..
    qed
  qed

  show "qld6_mbob_pullback qld6_rail_op_S3 = qld6_neg_pauli_yy_4"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "qld6_mbob_pullback qld6_rail_op_S3 r c = qld6_neg_pauli_yy_4 r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: qld6_mbob_pullback_def qld6_rail_op_S3_def qld6_neg_pauli_yy_4_def
                          mat4_mul_def qld6_mat4_transpose_def qld6_M_bob_sagnac_def
                          mat4_rows_def mat4_diag_def sum4_idx_def vec4_at_def
                          qld6_inv_sqrt2_mul_self)
    next
      case False
      have hd: "\<not> (r < 4) \<or> \<not> (c < 4)" using False by blast
      have hl: "qld6_mbob_pullback qld6_rail_op_S3 r c = 0"
        by (rule qld6_mbob_pullback_outside_zero[OF False])
      have hr0: "qld6_neg_pauli_yy_4 r c = 0"
        unfolding qld6_neg_pauli_yy_4_def by (rule mat4_rows_outside_zero[OF hd])
      show ?thesis unfolding hl hr0 ..
    qed
  qed

  show "qld6_mbob_pullback qld6_rail_op_S4 = mat4_id"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "qld6_mbob_pullback qld6_rail_op_S4 r c = mat4_id r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: qld6_mbob_pullback_def qld6_rail_op_S4_def mat4_id_def
                          mat4_mul_def qld6_mat4_transpose_def qld6_M_bob_sagnac_def
                          mat4_rows_def mat4_diag_def sum4_idx_def vec4_at_def
                          qld6_inv_sqrt2_mul_self)
    next
      case False
      have hl: "qld6_mbob_pullback qld6_rail_op_S4 r c = 0"
        by (rule qld6_mbob_pullback_outside_zero[OF False])
      have hr0: "mat4_id r c = 0"
        by (rule qld6_mat4_id_outside_zero[OF False])
      show ?thesis unfolding hl hr0 ..
    qed
  qed
qed

lemma qld6_mat4_mul_assoc:
  fixes A B C :: mat4_real
  shows "mat4_mul (mat4_mul A B) C = mat4_mul A (mat4_mul B C)"
  by (rule ext, rule ext) (simp add: mat4_mul_def sum4_idx_def algebra_simps)

lemma qld6_mat4_trace_mul_comm:
  fixes A B :: mat4_real
  shows "mat4_trace (mat4_mul A B) = mat4_trace (mat4_mul B A)"
  by (simp add: mat4_trace_def mat4_mul_def sum4_idx_def algebra_simps)

lemma qld6_mat4_expect_mbob_eq_pullback:
  fixes Rho Op :: mat4_real
  shows "mat4_expect (qld6_mbob_transform Rho) Op = mat4_expect Rho (qld6_mbob_pullback Op)"
proof -
  have "mat4_expect (qld6_mbob_transform Rho) Op
        = mat4_trace (mat4_mul (mat4_mul qld6_M_bob_sagnac
            (mat4_mul Rho (qld6_mat4_transpose qld6_M_bob_sagnac))) Op)"
    unfolding mat4_expect_def qld6_mbob_transform_def qld6_mat4_mul_assoc ..
  also have "... = mat4_trace (mat4_mul qld6_M_bob_sagnac
                     (mat4_mul (mat4_mul Rho (qld6_mat4_transpose qld6_M_bob_sagnac)) Op))"
    unfolding qld6_mat4_mul_assoc ..
  also have "... = mat4_trace (mat4_mul
                     (mat4_mul (mat4_mul Rho (qld6_mat4_transpose qld6_M_bob_sagnac)) Op)
                     qld6_M_bob_sagnac)"
    by (rule qld6_mat4_trace_mul_comm)
  also have "... = mat4_expect Rho (qld6_mbob_pullback Op)"
    unfolding mat4_expect_def qld6_mbob_pullback_def qld6_mat4_mul_assoc ..
  finally show ?thesis .
qed

lemma qld6_mbob_ideal_drive_pullback_eval:
  fixes Rho :: mat4_real and r :: nat
  shows "qld6_mbob_ideal_drive Rho 0 = mat4_expect Rho qld6_mbob_pullback_S1"
    and "qld6_mbob_ideal_drive Rho 1 = mat4_expect Rho qld6_mbob_pullback_S2"
    and "qld6_mbob_ideal_drive Rho 2 = mat4_expect Rho qld6_neg_pauli_yy_4"
    and "qld6_mbob_ideal_drive Rho 3 = mat4_expect Rho mat4_id"
    and "\<not> (r < 4) \<Longrightarrow> qld6_mbob_ideal_drive Rho r = 0"
proof -
  have h0_b: "qld6_mbob_ideal_drive Rho 0 = mat4_expect (qld6_mbob_transform Rho) qld6_rail_op_S1"
    unfolding qld6_mbob_ideal_drive_def mat4_vec_mul_def M_4rails_tomo_def qld6_rail_op_S1_def
              mat4_expect_def mat4_trace_def mat4_mul_def mat4_diag_def
              mat4_rows_def sum4_idx_def vec4_at_def
    by (simp add: algebra_simps)
  show "qld6_mbob_ideal_drive Rho 0 = mat4_expect Rho qld6_mbob_pullback_S1"
    unfolding h0_b
    unfolding qld6_mat4_expect_mbob_eq_pullback
    unfolding qld6_M_bob_rail_pullbacks(1) ..

  have h1_b: "qld6_mbob_ideal_drive Rho 1 = mat4_expect (qld6_mbob_transform Rho) qld6_rail_op_S2"
    unfolding qld6_mbob_ideal_drive_def mat4_vec_mul_def M_4rails_tomo_def qld6_rail_op_S2_def
              mat4_expect_def mat4_trace_def mat4_mul_def mat4_diag_def
              mat4_rows_def sum4_idx_def vec4_at_def
    by (simp add: algebra_simps)
  show "qld6_mbob_ideal_drive Rho 1 = mat4_expect Rho qld6_mbob_pullback_S2"
    unfolding h1_b
    unfolding qld6_mat4_expect_mbob_eq_pullback
    unfolding qld6_M_bob_rail_pullbacks(2) ..

  have h2_b: "qld6_mbob_ideal_drive Rho 2 = mat4_expect (qld6_mbob_transform Rho) qld6_rail_op_S3"
    unfolding qld6_mbob_ideal_drive_def mat4_vec_mul_def M_4rails_tomo_def qld6_rail_op_S3_def
              mat4_expect_def mat4_trace_def mat4_mul_def mat4_diag_def
              mat4_rows_def sum4_idx_def vec4_at_def
    by (simp add: algebra_simps)
  show "qld6_mbob_ideal_drive Rho 2 = mat4_expect Rho qld6_neg_pauli_yy_4"
    unfolding h2_b
    unfolding qld6_mat4_expect_mbob_eq_pullback
    unfolding qld6_M_bob_rail_pullbacks(3) ..

  have h3_b: "qld6_mbob_ideal_drive Rho 3 = mat4_expect (qld6_mbob_transform Rho) qld6_rail_op_S4"
    unfolding qld6_mbob_ideal_drive_def mat4_vec_mul_def M_4rails_tomo_def qld6_rail_op_S4_def
              mat4_expect_def mat4_trace_def mat4_mul_def mat4_diag_def
              mat4_rows_def sum4_idx_def vec4_at_def
    by (simp add: algebra_simps)
  show "qld6_mbob_ideal_drive Rho 3 = mat4_expect Rho mat4_id"
    unfolding h3_b
    unfolding qld6_mat4_expect_mbob_eq_pullback
    unfolding qld6_M_bob_rail_pullbacks(4) ..

  assume hr_out: "\<not> (r < 4)"
  have h_m0: "\<And>k. M_4rails_tomo r k = 0"
    unfolding M_4rails_tomo_def by (rule mat4_rows_outside_zero[OF disjI1[OF hr_out]])
  show "qld6_mbob_ideal_drive Rho r = 0"
    unfolding qld6_mbob_ideal_drive_def mat4_vec_mul_def sum4_idx_def h_m0 by simp
qed

lemma qld6_mbob_ideal_drive_scale:
  fixes a :: real and A :: mat4_real and r :: nat
  shows "qld6_mbob_ideal_drive (qld6_mat4_scale a A) r = a * qld6_mbob_ideal_drive A r"
  unfolding qld6_mbob_ideal_drive_def qld6_mbob_transform_def mat4_vec_mul_def
            mat4_mul_def qld6_mat4_scale_def sum4_idx_def
  by (simp add: algebra_simps)

lemma qld6_six_states_ideal_drive:
  shows "qld6_mbob_ideal_drive rho_phi_plus_hel = vec4_at 1 0 1 1"
    and "qld6_mbob_ideal_drive rho_psi_plus_beth = vec4_at 0 1 (- 1) 1"
    and "qld6_mbob_ideal_drive rho_phi_minus_hel = vec4_at 0 (- 1) (- 1) 1"
    and "qld6_mbob_ideal_drive rho_psi_minus_beth = vec4_at (- 1) 0 1 1"
    and "qld6_mbob_ideal_drive rho_mix_hel = vec4_at (1 / 2) (- (1 / 2)) 0 1"
    and "qld6_mbob_ideal_drive rho_mix_beth = vec4_at (- (1 / 2)) (1 / 2) 0 1"
proof -
  have h_eval_vec:
    "\<And>Rho v0 v1 v2 v3.
       \<lbrakk>mat4_expect Rho qld6_mbob_pullback_S1 = v0;
        mat4_expect Rho qld6_mbob_pullback_S2 = v1;
        mat4_expect Rho qld6_neg_pauli_yy_4 = v2;
        mat4_expect Rho mat4_id = v3\<rbrakk>
       \<Longrightarrow> qld6_mbob_ideal_drive Rho = vec4_at v0 v1 v2 v3"
  proof -
    fix Rho :: mat4_real and v0 v1 v2 v3 :: real
    assume e0: "mat4_expect Rho qld6_mbob_pullback_S1 = v0"
       and e1: "mat4_expect Rho qld6_mbob_pullback_S2 = v1"
       and e2: "mat4_expect Rho qld6_neg_pauli_yy_4 = v2"
       and e3: "mat4_expect Rho mat4_id = v3"
    have p0: "qld6_mbob_ideal_drive Rho 0 = v0"
      unfolding qld6_mbob_ideal_drive_pullback_eval(1) by (rule e0)
    have p1: "qld6_mbob_ideal_drive Rho 1 = v1"
      unfolding qld6_mbob_ideal_drive_pullback_eval(2) by (rule e1)
    have p2: "qld6_mbob_ideal_drive Rho 2 = v2"
      unfolding qld6_mbob_ideal_drive_pullback_eval(3) by (rule e2)
    have p3: "qld6_mbob_ideal_drive Rho 3 = v3"
      unfolding qld6_mbob_ideal_drive_pullback_eval(4) by (rule e3)
    show "qld6_mbob_ideal_drive Rho = vec4_at v0 v1 v2 v3"
    proof (rule ext)
      fix r :: nat
      show "qld6_mbob_ideal_drive Rho r = vec4_at v0 v1 v2 v3 r"
      proof (cases "r < 4")
        case True
        have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
        show ?thesis
          using hr p0 p1 p2 p3
          by (elim disjE) (simp_all add: vec4_at_def)
      next
        case False
        have hl: "qld6_mbob_ideal_drive Rho r = 0"
          by (rule qld6_mbob_ideal_drive_pullback_eval(5)[OF False])
        have "r \<noteq> 0 \<and> r \<noteq> 1 \<and> r \<noteq> 2 \<and> r \<noteq> 3" using False by linarith
        then have hr0: "vec4_at v0 v1 v2 v3 r = 0" unfolding vec4_at_def by simp
        show ?thesis unfolding hl hr0 ..
      qed
    qed
  qed

  show "qld6_mbob_ideal_drive rho_phi_plus_hel = vec4_at 1 0 1 1"
    by (rule h_eval_vec)
       (simp_all add: rho_phi_plus_hel_def mat4_half_outer_def qld6_mbob_pullback_S1_def
                      qld6_mbob_pullback_S2_def qld6_neg_pauli_yy_4_def mat4_id_def mat4_rows_def
                      mat4_expect_def mat4_trace_def mat4_mul_def sum4_idx_def vec4_at_def)

  show "qld6_mbob_ideal_drive rho_psi_plus_beth = vec4_at 0 1 (- 1) 1"
    by (rule h_eval_vec)
       (simp_all add: rho_psi_plus_beth_def mat4_half_outer_def qld6_mbob_pullback_S1_def
                      qld6_mbob_pullback_S2_def qld6_neg_pauli_yy_4_def mat4_id_def mat4_rows_def
                      mat4_expect_def mat4_trace_def mat4_mul_def sum4_idx_def vec4_at_def)

  show "qld6_mbob_ideal_drive rho_phi_minus_hel = vec4_at 0 (- 1) (- 1) 1"
    by (rule h_eval_vec)
       (simp_all add: rho_phi_minus_hel_def mat4_half_outer_def qld6_mbob_pullback_S1_def
                      qld6_mbob_pullback_S2_def qld6_neg_pauli_yy_4_def mat4_id_def mat4_rows_def
                      mat4_expect_def mat4_trace_def mat4_mul_def sum4_idx_def vec4_at_def)

  show "qld6_mbob_ideal_drive rho_psi_minus_beth = vec4_at (- 1) 0 1 1"
    by (rule h_eval_vec)
       (simp_all add: rho_psi_minus_beth_def mat4_half_outer_def qld6_mbob_pullback_S1_def
                      qld6_mbob_pullback_S2_def qld6_neg_pauli_yy_4_def mat4_id_def mat4_rows_def
                      mat4_expect_def mat4_trace_def mat4_mul_def sum4_idx_def vec4_at_def)

  show "qld6_mbob_ideal_drive rho_mix_hel = vec4_at (1 / 2) (- (1 / 2)) 0 1"
    by (rule h_eval_vec)
       (simp_all add: rho_mix_hel_def mat4_diag_def qld6_mbob_pullback_S1_def
                      qld6_mbob_pullback_S2_def qld6_neg_pauli_yy_4_def mat4_id_def mat4_rows_def
                      mat4_expect_def mat4_trace_def mat4_mul_def sum4_idx_def vec4_at_def)

  show "qld6_mbob_ideal_drive rho_mix_beth = vec4_at (- (1 / 2)) (1 / 2) 0 1"
    by (rule h_eval_vec)
       (simp_all add: rho_mix_beth_def mat4_diag_def qld6_mbob_pullback_S1_def
                      qld6_mbob_pullback_S2_def qld6_neg_pauli_yy_4_def mat4_id_def mat4_rows_def
                      mat4_expect_def mat4_trace_def mat4_mul_def sum4_idx_def vec4_at_def)
qed

(* --- 3B. Vorzeichengetrennte OAM-Schalen-Ansteuerung & m_z = -1-Routing W_mz_align --- *)

definition qld6_shell_gain_factor :: "nat \<Rightarrow> real" where
  "qld6_shell_gain_factor m = (1 / 2) * qudit_jz_total (int m) 1"

definition qld6_shell_u_hel :: "real \<Rightarrow> nat \<Rightarrow> real" where
  "qld6_shell_u_hel u_hel_1 m = qld6_shell_gain_factor m * u_hel_1"

lemma qld6_shell_gain_factor_bounds_and_values:
  fixes m :: nat
  shows "qld6_shell_gain_factor 1 = 1
         \<and> qld6_shell_gain_factor 2 = 3 / 2
         \<and> qld6_shell_gain_factor 3 = 2
         \<and> qld6_shell_gain_factor 4 = 5 / 2
         \<and> qld6_shell_gain_factor 5 = 3"
    and "5 * qld6_shell_gain_factor m = qld6_shell_alpha_negf m"
    and "0 < qld6_shell_gain_factor m"
    and "1 \<le> m \<Longrightarrow> 1 \<le> qld6_shell_gain_factor m"
proof -
  show "qld6_shell_gain_factor 1 = 1
        \<and> qld6_shell_gain_factor 2 = 3 / 2
        \<and> qld6_shell_gain_factor 3 = 2
        \<and> qld6_shell_gain_factor 4 = 5 / 2
        \<and> qld6_shell_gain_factor 5 = 3"
    unfolding qld6_shell_gain_factor_def qudit_jz_total_def by simp

  have h_jzp: "qudit_jz_total (int m) 1 = real m + 1"
    unfolding qudit_jz_total_def by simp
  have h5_half: "(5 :: real) * (1 / 2) = 5 / 2"
    by simp
  have "5 * qld6_shell_gain_factor m = ((5 :: real) * (1 / 2)) * (real m + 1)"
    unfolding qld6_shell_gain_factor_def
    unfolding h_jzp by (simp only: mult.assoc)
  also have "... = qld6_shell_alpha_negf m"
    unfolding h5_half qld6_shell_alpha_negf_def ..
  finally show "5 * qld6_shell_gain_factor m = qld6_shell_alpha_negf m" .

  have hm_nn: "(0 :: real) \<le> real m"
    by simp
  have h_jzp_pos: "0 < real m + 1"
    using hm_nn by linarith
  have h_half_pos: "(0 :: real) < 1 / 2"
    by simp
  show "0 < qld6_shell_gain_factor m"
    unfolding qld6_shell_gain_factor_def
    unfolding h_jzp by (rule mult_pos_pos[OF h_half_pos h_jzp_pos])

  show "1 \<le> m \<Longrightarrow> 1 \<le> qld6_shell_gain_factor m"
  proof -
    assume hm1: "1 \<le> m"
    have hm_eq: "m = Suc (m - 1)"
      using hm1 by linarith
    have "real m = real (Suc (m - 1))"
      by (rule arg_cong[where f = real, OF hm_eq])
    also have "... = 1 + real (m - 1)"
      by (simp add: algebra_simps)
    finally have hr_m: "real m = 1 + real (m - 1)" .
    have hk_nn: "(0 :: real) \<le> real (m - 1)"
      by simp
    have h_ge2: "(2 :: real) \<le> real m + 1"
      using hr_m hk_nn by linarith
    have h_half_nn: "(0 :: real) \<le> 1 / 2"
      by simp
    have h_mul2: "(1 / 2) * 2 \<le> (1 / 2) * (real m + 1)"
      by (rule mult_left_mono[OF h_ge2 h_half_nn])
    have h_half2: "(1 / 2 :: real) * 2 = 1"
      by simp
    show "1 \<le> qld6_shell_gain_factor m"
      unfolding qld6_shell_gain_factor_def
      unfolding h_jzp
      using h_mul2 unfolding h_half2 .
  qed
qed

definition qld6_shell_strip_dualpol_uV ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> real"
where
  "qld6_shell_strip_dualpol_uV mz_r gamma_env u_hel_1 m val_r =
     (if val_r = 0
      then mz_r * gamma_env * 1 * (((1 / 2) * qudit_jz_total 1 (- 1)) * u_hel_1)
      else if 0 < val_r
      then mz_r * gamma_env * abs val_r * (((1 / 2) * qudit_jz_total (int m) 1) * u_hel_1)
      else mz_r * gamma_env * abs val_r * (((1 / 2) * qudit_jz_total (- int m) (- 1)) * u_hel_1))"

lemma qld6_shell_strip_dualpol_linear_exact:
  fixes mz_r gamma_env u_hel_1 val_r :: real and m :: nat
  shows "qld6_shell_strip_dualpol_uV mz_r gamma_env u_hel_1 m val_r
         = mz_r * ((gamma_env * qld6_shell_u_hel u_hel_1 m) * val_r)"
proof (cases "val_r = 0")
  case True
  have h_lhs:
    "qld6_shell_strip_dualpol_uV mz_r gamma_env u_hel_1 m val_r
     = mz_r * gamma_env * 1 * (((1 / 2) * qudit_jz_total 1 (- 1)) * u_hel_1)"
    unfolding qld6_shell_strip_dualpol_uV_def by (rule if_P[OF True])
  have h_jz0: "qudit_jz_total 1 (- 1) = 0"
    unfolding qudit_jz_total_def by simp
  have h_l0: "qld6_shell_strip_dualpol_uV mz_r gamma_env u_hel_1 m val_r = 0"
    unfolding h_lhs
    unfolding h_jz0 by simp
  have h_r0: "mz_r * ((gamma_env * qld6_shell_u_hel u_hel_1 m) * val_r) = 0"
    unfolding True by simp
  show ?thesis unfolding h_l0 h_r0 ..
next
  case False
  have h_nz: "val_r \<noteq> 0" by (rule False)
  have h_if1:
    "qld6_shell_strip_dualpol_uV mz_r gamma_env u_hel_1 m val_r =
     (if 0 < val_r
      then mz_r * gamma_env * abs val_r * (((1 / 2) * qudit_jz_total (int m) 1) * u_hel_1)
      else mz_r * gamma_env * abs val_r * (((1 / 2) * qudit_jz_total (- int m) (- 1)) * u_hel_1))"
    unfolding qld6_shell_strip_dualpol_uV_def by (rule if_not_P[OF h_nz])
  show ?thesis
  proof (cases "0 < val_r")
    case True
    have h_pos: "0 < val_r" by (rule True)
    have h_abs: "abs val_r = val_r" using h_pos by linarith
    have h_if2:
      "qld6_shell_strip_dualpol_uV mz_r gamma_env u_hel_1 m val_r
       = mz_r * gamma_env * abs val_r * (((1 / 2) * qudit_jz_total (int m) 1) * u_hel_1)"
      unfolding h_if1 by (rule if_P[OF h_pos])
    have "qld6_shell_strip_dualpol_uV mz_r gamma_env u_hel_1 m val_r
          = mz_r * gamma_env * val_r * qld6_shell_u_hel u_hel_1 m"
      unfolding h_if2
      unfolding h_abs
      unfolding qld6_shell_u_hel_def qld6_shell_gain_factor_def ..
    also have "... = mz_r * ((gamma_env * qld6_shell_u_hel u_hel_1 m) * val_r)"
      by (simp only: mult.assoc mult.commute mult.left_commute)
    finally show ?thesis .
  next
    case False
    have h_not_pos: "\<not> (0 < val_r)" by (rule False)
    have h_neg: "val_r < 0" using h_nz h_not_pos by linarith
    have h_abs: "abs val_r = - val_r" using h_neg by linarith
    have h_if2:
      "qld6_shell_strip_dualpol_uV mz_r gamma_env u_hel_1 m val_r
       = mz_r * gamma_env * abs val_r * (((1 / 2) * qudit_jz_total (- int m) (- 1)) * u_hel_1)"
      unfolding h_if1 by (rule if_not_P[OF h_not_pos])

    have h_jzp: "qudit_jz_total (int m) 1 = real m + 1"
      unfolding qudit_jz_total_def by simp
    have h_jzm1: "qudit_jz_total (- int m) (- 1) = - real m - 1"
      unfolding qudit_jz_total_def by simp
    have h_jzm2: "- real m - 1 = - (real m + 1)"
      by linarith
    have h_jzm: "qudit_jz_total (- int m) (- 1) = - qudit_jz_total (int m) 1"
      unfolding h_jzm1
      unfolding h_jzp by (rule h_jzm2)

    have "((1 / 2) * qudit_jz_total (- int m) (- 1)) * u_hel_1
          = ((1 / 2) * (- qudit_jz_total (int m) 1)) * u_hel_1"
      unfolding h_jzm ..
    also have "... = (- ((1 / 2) * qudit_jz_total (int m) 1)) * u_hel_1"
      unfolding mult_minus_right ..
    also have "... = - (((1 / 2) * qudit_jz_total (int m) 1) * u_hel_1)"
      by (rule mult_minus_left)
    also have "... = - qld6_shell_u_hel u_hel_1 m"
      unfolding qld6_shell_u_hel_def qld6_shell_gain_factor_def ..
    finally have h_gf_neg:
      "((1 / 2) * qudit_jz_total (- int m) (- 1)) * u_hel_1 = - qld6_shell_u_hel u_hel_1 m" .

    have "qld6_shell_strip_dualpol_uV mz_r gamma_env u_hel_1 m val_r
          = (mz_r * gamma_env) * ((- val_r) * (- qld6_shell_u_hel u_hel_1 m))"
      unfolding h_if2
      unfolding h_abs
      unfolding h_gf_neg by (simp only: mult.assoc)
    also have "... = (mz_r * gamma_env) * (val_r * qld6_shell_u_hel u_hel_1 m)"
      unfolding mult_minus_left mult_minus_right minus_minus ..
    also have "... = mz_r * ((gamma_env * qld6_shell_u_hel u_hel_1 m) * val_r)"
      by (simp only: mult.assoc mult.commute mult.left_commute)
    finally show ?thesis .
  qed
qed

definition qld6_strip_mz :: "nat \<Rightarrow> real" where
  "qld6_strip_mz r = vec4_at 1 (- 1) 1 1 r"

definition qld6_W_mz_align :: mat4_real where
  "qld6_W_mz_align = mat4_diag 1 (- 1) 1 1"

lemma qld6_W_mz_align_involution_and_strip1_polarity_guard:
  fixes d :: "nat \<Rightarrow> real"
  shows "mat4_mul qld6_W_mz_align qld6_W_mz_align = mat4_id"
    and "(\<And>r. \<not> (r < 4) \<Longrightarrow> d r = 0)
         \<Longrightarrow> mat4_vec_mul qld6_W_mz_align (\<lambda>k. qld6_strip_mz k * d k) = d"
    and "tap4_code_3bit (\<lambda>k. qld6_strip_mz k * vec4_at 0 1 (- 1) 1 k) = (1, 0, 1)"
    and "tap4_code_3bit (vec4_at 0 1 (- 1) 1) = (0, 1, 0)"
    and "tap4_code_3bit (\<lambda>k. qld6_strip_mz k * vec4_at 0 1 (- 1) 1 k)
         \<noteq> tap4_code_3bit (vec4_at 0 1 (- 1) 1)"
proof -
  show "mat4_mul qld6_W_mz_align qld6_W_mz_align = mat4_id"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "mat4_mul qld6_W_mz_align qld6_W_mz_align r c = mat4_id r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: qld6_W_mz_align_def mat4_mul_def mat4_diag_def
                          mat4_id_def sum4_idx_def vec4_at_def)
    next
      case False
      have hd: "\<not> (r < 4) \<or> \<not> (c < 4)" using False by blast
      have h_id0: "mat4_id r c = 0"
        by (rule qld6_mat4_id_outside_zero[OF False])
      have h_mul0: "mat4_mul qld6_W_mz_align qld6_W_mz_align r c = 0"
      proof (rule disjE[OF hd])
        assume hr_out: "\<not> (r < 4)"
        have h0: "\<And>k. qld6_W_mz_align r k = 0"
        proof -
          fix k :: nat
          have h_nk: "\<not> (r < 4 \<and> k < 4)" using hr_out by blast
          show "qld6_W_mz_align r k = 0"
            unfolding qld6_W_mz_align_def by (rule qld6_mat4_diag_outside_zero[OF h_nk])
        qed
        show ?thesis unfolding mat4_mul_def sum4_idx_def h0 by simp
      next
        assume hc_out: "\<not> (c < 4)"
        have h0: "\<And>k. qld6_W_mz_align k c = 0"
        proof -
          fix k :: nat
          have h_nk: "\<not> (k < 4 \<and> c < 4)" using hc_out by blast
          show "qld6_W_mz_align k c = 0"
            unfolding qld6_W_mz_align_def by (rule qld6_mat4_diag_outside_zero[OF h_nk])
        qed
        show ?thesis unfolding mat4_mul_def sum4_idx_def h0 by simp
      qed
      show ?thesis unfolding h_mul0 h_id0 ..
    qed
  qed

  show "(\<And>r. \<not> (r < 4) \<Longrightarrow> d r = 0)
        \<Longrightarrow> mat4_vec_mul qld6_W_mz_align (\<lambda>k. qld6_strip_mz k * d k) = d"
  proof -
    assume hd_out: "\<And>r. \<not> (r < 4) \<Longrightarrow> d r = 0"
    show "mat4_vec_mul qld6_W_mz_align (\<lambda>k. qld6_strip_mz k * d k) = d"
    proof (rule ext)
      fix r :: nat
      show "mat4_vec_mul qld6_W_mz_align (\<lambda>k. qld6_strip_mz k * d k) r = d r"
      proof (cases "r < 4")
        case True
        have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
        show ?thesis
          using hr
          by (elim disjE)
             (simp_all add: mat4_vec_mul_def qld6_W_mz_align_def qld6_strip_mz_def
                            mat4_diag_def sum4_idx_def vec4_at_def)
      next
        case False
        have h0: "\<And>k. qld6_W_mz_align r k = 0"
        proof -
          fix k :: nat
          have h_nk: "\<not> (r < 4 \<and> k < 4)" using False by blast
          show "qld6_W_mz_align r k = 0"
            unfolding qld6_W_mz_align_def by (rule qld6_mat4_diag_outside_zero[OF h_nk])
        qed
        have hl: "mat4_vec_mul qld6_W_mz_align (\<lambda>k. qld6_strip_mz k * d k) r = 0"
          unfolding mat4_vec_mul_def sum4_idx_def h0 by simp
        have hr0: "d r = 0" by (rule hd_out[OF False])
        show ?thesis unfolding hl hr0 ..
      qed
    qed
  qed

  have h_unaligned_vec:
    "(\<lambda>k. qld6_strip_mz k * vec4_at 0 1 (- 1) 1 k) = vec4_at 0 (- 1) (- 1) 1"
  proof (rule ext)
    fix k :: nat
    show "qld6_strip_mz k * vec4_at 0 1 (- 1) 1 k = vec4_at 0 (- 1) (- 1) 1 k"
    proof (cases "k < 4")
      case True
      have hk: "k = 0 \<or> k = 1 \<or> k = 2 \<or> k = 3" using True by linarith
      show ?thesis
        using hk by (elim disjE) (simp_all add: qld6_strip_mz_def vec4_at_def)
    next
      case False
      have "k \<noteq> 0 \<and> k \<noteq> 1 \<and> k \<noteq> 2 \<and> k \<noteq> 3" using False by linarith
      then show ?thesis unfolding qld6_strip_mz_def vec4_at_def by simp
    qed
  qed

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

  show h_bad: "tap4_code_3bit (\<lambda>k. qld6_strip_mz k * vec4_at 0 1 (- 1) 1 k) = (1, 0, 1)"
    unfolding h_unaligned_vec using h_codes by simp
  show h_good: "tap4_code_3bit (vec4_at 0 1 (- 1) 1) = (0, 1, 0)"
    using h_codes by simp
  show "tap4_code_3bit (\<lambda>k. qld6_strip_mz k * vec4_at 0 1 (- 1) 1 k)
        \<noteq> tap4_code_3bit (vec4_at 0 1 (- 1) 1)"
    unfolding h_bad
    unfolding h_good by simp
qed

(* --- 3C. Drift- & OAM-schaleninvariante 20-Kanal-Bell-Dekodierung (m in {1..5}) --- *)

definition qld6_demux_shell_raw_rails ::
  "real \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> mat4_real \<Rightarrow> mat4_real \<Rightarrow> nat \<Rightarrow> real"
where
  "qld6_demux_shell_raw_rails u_hel_1 gamma_env m phi_hel phi_anti w_m W_route Rho4 =
     (let rho_z = qld6_grin_prop_re phi_hel phi_anti (qld6_mat4_scale w_m Rho4);
          s_drv = qld6_mbob_ideal_drive rho_z;
          v_st  = (\<lambda>k. qld6_shell_strip_dualpol_uV (qld6_strip_mz k) gamma_env u_hel_1 m (s_drv k))
      in mat4_vec_mul W_route v_st)"

definition qld6_demux_shell_norm_rails ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> mat4_real \<Rightarrow> mat4_real \<Rightarrow> nat \<Rightarrow> real"
where
  "qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m phi_hel phi_anti w_m W_route Rho4 r =
     (let raw_v = qld6_demux_shell_raw_rails u_hel_1 gamma_env m phi_hel phi_anti w_m W_route Rho4;
          g_cal = millikan_g_cal_guarded guard_min u_hel_1 (abs (raw_v 3))
      in pass1_i_red_true g_cal 1 (raw_v r) 1 / u_hel_1)"

lemma qld6_demux_shell_mz_aligned_drift_and_oam_invariant:
  fixes guard_min u_hel_1 gamma_env w_m phi_hel phi_anti :: real
    and m :: nat
    and Rho4 :: mat4_real
  assumes hu1: "0 < u_hel_1"
    and hgam: "0 < gamma_env"
    and hwm: "0 < w_m"
    and hm1: "1 \<le> m"
    and hguard: "guard_min \<le> gamma_env * w_m * u_hel_1"
    and h_prop_inv: "qld6_grin_prop_re phi_hel phi_anti Rho4 = Rho4"
    and h_s4_one: "qld6_mbob_ideal_drive Rho4 3 = 1"
  shows "qld6_demux_shell_raw_rails u_hel_1 gamma_env m phi_hel phi_anti w_m qld6_W_mz_align Rho4
         = (\<lambda>r. (gamma_env * (w_m * qld6_shell_gain_factor m) * u_hel_1)
                * qld6_mbob_ideal_drive Rho4 r)"
    and "qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
           phi_hel phi_anti w_m qld6_W_mz_align Rho4
         = qld6_mbob_ideal_drive Rho4"
proof -
  let ?spec = "w_m * qld6_shell_gain_factor m"
  let ?G = "gamma_env * ?spec * u_hel_1"

  have h_gf_pos: "0 < qld6_shell_gain_factor m"
    by (rule qld6_shell_gain_factor_bounds_and_values(3))
  have h_gf_ge1: "1 \<le> qld6_shell_gain_factor m"
    by (rule qld6_shell_gain_factor_bounds_and_values(4)[OF hm1])
  have hspec_pos: "0 < ?spec"
    by (rule mult_pos_pos[OF hwm h_gf_pos])

  have hwm_nn: "0 \<le> w_m" using hwm by linarith
  have h_w_le_sp: "w_m * 1 \<le> w_m * qld6_shell_gain_factor m"
    by (rule mult_left_mono[OF h_gf_ge1 hwm_nn])
  have hw_le: "w_m \<le> ?spec" using h_w_le_sp by simp
  have hgam_nn: "0 \<le> gamma_env" using hgam by linarith
  have hgw_le: "gamma_env * w_m \<le> gamma_env * ?spec"
    by (rule mult_left_mono[OF hw_le hgam_nn])
  have hu1_nn: "0 \<le> u_hel_1" using hu1 by linarith
  have hG_ge: "gamma_env * w_m * u_hel_1 \<le> ?G"
    by (rule mult_right_mono[OF hgw_le hu1_nn])
  have hguard_spec: "guard_min \<le> ?G"
    by (rule order_trans[OF hguard hG_ge])

  have h_rz:
    "qld6_grin_prop_re phi_hel phi_anti (qld6_mat4_scale w_m Rho4)
     = qld6_mat4_scale w_m Rho4"
    unfolding qld6_grin_prop_re_scale
    unfolding h_prop_inv ..

  have h_vst_eq:
    "(\<lambda>k. qld6_shell_strip_dualpol_uV (qld6_strip_mz k) gamma_env u_hel_1 m
             (qld6_mbob_ideal_drive (qld6_mat4_scale w_m Rho4) k))
     = (\<lambda>k. qld6_strip_mz k * (?G * qld6_mbob_ideal_drive Rho4 k))"
  proof (rule ext)
    fix k :: nat
    have "qld6_shell_strip_dualpol_uV (qld6_strip_mz k) gamma_env u_hel_1 m
            (qld6_mbob_ideal_drive (qld6_mat4_scale w_m Rho4) k)
          = qld6_strip_mz k * ((gamma_env * qld6_shell_u_hel u_hel_1 m)
              * qld6_mbob_ideal_drive (qld6_mat4_scale w_m Rho4) k)"
      by (rule qld6_shell_strip_dualpol_linear_exact)
    also have "... = qld6_strip_mz k * ((gamma_env * qld6_shell_u_hel u_hel_1 m)
                       * (w_m * qld6_mbob_ideal_drive Rho4 k))"
      unfolding qld6_mbob_ideal_drive_scale ..
    also have "... = qld6_strip_mz k * (?G * qld6_mbob_ideal_drive Rho4 k)"
      unfolding qld6_shell_u_hel_def
      by (simp only: mult.assoc mult.commute mult.left_commute)
    finally show
      "qld6_shell_strip_dualpol_uV (qld6_strip_mz k) gamma_env u_hel_1 m
         (qld6_mbob_ideal_drive (qld6_mat4_scale w_m Rho4) k)
       = qld6_strip_mz k * (?G * qld6_mbob_ideal_drive Rho4 k)" .
  qed

  have hd_out: "\<And>r. \<not> (r < 4) \<Longrightarrow> ?G * qld6_mbob_ideal_drive Rho4 r = 0"
  proof -
    fix r :: nat assume hr_out: "\<not> (r < 4)"
    have h0: "qld6_mbob_ideal_drive Rho4 r = 0"
      by (rule qld6_mbob_ideal_drive_pullback_eval(5)[OF hr_out])
    show "?G * qld6_mbob_ideal_drive Rho4 r = 0"
      unfolding h0 by simp
  qed

  have h_aligned:
    "mat4_vec_mul qld6_W_mz_align
       (\<lambda>k. qld6_strip_mz k * (?G * qld6_mbob_ideal_drive Rho4 k))
     = (\<lambda>r. ?G * qld6_mbob_ideal_drive Rho4 r)"
    by (rule qld6_W_mz_align_involution_and_strip1_polarity_guard(2)[OF hd_out])

  show h_raw_all:
    "qld6_demux_shell_raw_rails u_hel_1 gamma_env m phi_hel phi_anti w_m qld6_W_mz_align Rho4
     = (\<lambda>r. ?G * qld6_mbob_ideal_drive Rho4 r)"
    unfolding qld6_demux_shell_raw_rails_def Let_def
    unfolding h_rz
    unfolding h_vst_eq
    by (rule h_aligned)

  let ?g = "millikan_g_cal_guarded guard_min u_hel_1 (abs (?G * 1))"
  have h_eval_any:
    "\<And>k. qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
            phi_hel phi_anti w_m qld6_W_mz_align Rho4 k
         = pass1_i_red_true ?g 1 (?G * qld6_mbob_ideal_drive Rho4 k) 1 / u_hel_1"
    unfolding qld6_demux_shell_norm_rails_def Let_def
    unfolding h_raw_all
    unfolding h_s4_one ..

  have n0: "pass1_i_red_true ?g 1 (?G * qld6_mbob_ideal_drive Rho4 0) 1 / u_hel_1
            = qld6_mbob_ideal_drive Rho4 0"
    by (rule four_rail_simultaneous_sum_and_diff_driftfree_normalization(2)[OF hu1 hgam hspec_pos hguard_spec])
  have n1: "pass1_i_red_true ?g 1 (?G * qld6_mbob_ideal_drive Rho4 1) 1 / u_hel_1
            = qld6_mbob_ideal_drive Rho4 1"
    by (rule four_rail_simultaneous_sum_and_diff_driftfree_normalization(3)[OF hu1 hgam hspec_pos hguard_spec])
  have n2: "pass1_i_red_true ?g 1 (?G * qld6_mbob_ideal_drive Rho4 2) 1 / u_hel_1
            = qld6_mbob_ideal_drive Rho4 2"
    by (rule four_rail_simultaneous_sum_and_diff_driftfree_normalization(4)[OF hu1 hgam hspec_pos hguard_spec])

  have hG_pos: "0 < ?G"
  proof -
    have hgs: "0 < gamma_env * ?spec" by (rule mult_pos_pos[OF hgam hspec_pos])
    show ?thesis by (rule mult_pos_pos[OF hgs hu1])
  qed
  have hG_abs: "abs (?G * 1) = ?G * 1" using hG_pos by linarith
  have n3_abs: "pass1_i_red_true ?g 1 (abs (?G * 1)) 1 / u_hel_1 = 1"
    by (rule four_rail_simultaneous_sum_and_diff_driftfree_normalization(5)[OF hu1 hgam hspec_pos hguard_spec])
  have h_p1_eq:
    "pass1_i_red_true ?g 1 (?G * 1) 1 / u_hel_1
     = pass1_i_red_true ?g 1 (abs (?G * 1)) 1 / u_hel_1"
    by (simp only: hG_abs)
  have n3_one: "pass1_i_red_true ?g 1 (?G * 1) 1 / u_hel_1 = 1"
    by (rule trans[OF h_p1_eq n3_abs])
  have n3: "pass1_i_red_true ?g 1 (?G * qld6_mbob_ideal_drive Rho4 3) 1 / u_hel_1
            = qld6_mbob_ideal_drive Rho4 3"
    unfolding h_s4_one by (rule n3_one)

  have v0:
    "qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
       phi_hel phi_anti w_m qld6_W_mz_align Rho4 0
     = qld6_mbob_ideal_drive Rho4 0"
    unfolding h_eval_any by (rule n0)
  have v1:
    "qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
       phi_hel phi_anti w_m qld6_W_mz_align Rho4 1
     = qld6_mbob_ideal_drive Rho4 1"
    unfolding h_eval_any by (rule n1)
  have v2:
    "qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
       phi_hel phi_anti w_m qld6_W_mz_align Rho4 2
     = qld6_mbob_ideal_drive Rho4 2"
    unfolding h_eval_any by (rule n2)
  have v3:
    "qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
       phi_hel phi_anti w_m qld6_W_mz_align Rho4 3
     = qld6_mbob_ideal_drive Rho4 3"
    unfolding h_eval_any by (rule n3)

  show "qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
          phi_hel phi_anti w_m qld6_W_mz_align Rho4
        = qld6_mbob_ideal_drive Rho4"
  proof (rule ext)
    fix r :: nat
    show "qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
            phi_hel phi_anti w_m qld6_W_mz_align Rho4 r
          = qld6_mbob_ideal_drive Rho4 r"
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
      have h_id0: "qld6_mbob_ideal_drive Rho4 r = 0"
        by (rule qld6_mbob_ideal_drive_pullback_eval(5)[OF False])
      show ?thesis
        unfolding h_eval_any
        unfolding h_id0
        unfolding pass1_i_red_true_def by simp
    qed
  qed
qed

theorem qld6_five_shell_20_bell_channels_mz_aligned_exact_codes:
  fixes guard_min u_hel_1 gamma_env w_m phi_hel phi_anti :: real
    and m :: nat
  assumes hu1: "0 < u_hel_1"
    and hgam: "0 < gamma_env"
    and hwm: "0 < w_m"
    and hm1: "1 \<le> m"
    and hguard: "guard_min \<le> gamma_env * w_m * u_hel_1"
  shows "tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
           phi_hel phi_anti w_m qld6_W_mz_align rho_phi_plus_hel) = (1, 1, 0)"
    and "tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
           phi_hel phi_anti w_m qld6_W_mz_align rho_psi_plus_beth) = (0, 1, 0)"
    and "tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
           phi_hel phi_anti w_m qld6_W_mz_align rho_phi_minus_hel) = (1, 0, 1)"
    and "tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
           phi_hel phi_anti w_m qld6_W_mz_align rho_psi_minus_beth) = (0, 0, 1)"
    and "tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
           phi_hel phi_anti w_m qld6_W_mz_align rho_mix_hel) = (1, 0, 0)"
    and "tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
           phi_hel phi_anti w_m qld6_W_mz_align rho_mix_beth) = (0, 0, 0)"
    and "distinct
           [tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
              phi_hel phi_anti w_m qld6_W_mz_align rho_phi_plus_hel),
            tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
              phi_hel phi_anti w_m qld6_W_mz_align rho_psi_plus_beth),
            tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
              phi_hel phi_anti w_m qld6_W_mz_align rho_phi_minus_hel),
            tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
              phi_hel phi_anti w_m qld6_W_mz_align rho_psi_minus_beth),
            tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
              phi_hel phi_anti w_m qld6_W_mz_align rho_mix_hel),
            tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
              phi_hel phi_anti w_m qld6_W_mz_align rho_mix_beth)]"
    and "tap4_purity_rank4 (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
           phi_hel phi_anti w_m qld6_W_mz_align rho_phi_plus_hel) = 1
         \<and> tap4_purity_rank4 (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
             phi_hel phi_anti w_m qld6_W_mz_align rho_mix_beth) = 1 / 2"
proof -
  have pr_hp: "qld6_grin_prop_re phi_hel phi_anti rho_phi_plus_hel = rho_phi_plus_hel"
    using qld6_grin_shell_propagator_preserves_all_bell_states_and_W_so(2) by simp
  have pr_pp: "qld6_grin_prop_re phi_hel phi_anti rho_psi_plus_beth = rho_psi_plus_beth"
    using qld6_grin_shell_propagator_preserves_all_bell_states_and_W_so(4) by simp
  have pr_hm: "qld6_grin_prop_re phi_hel phi_anti rho_phi_minus_hel = rho_phi_minus_hel"
    using qld6_grin_shell_propagator_preserves_all_bell_states_and_W_so(3) by simp
  have pr_pm: "qld6_grin_prop_re phi_hel phi_anti rho_psi_minus_beth = rho_psi_minus_beth"
    using qld6_grin_shell_propagator_preserves_all_bell_states_and_W_so(5) by simp
  have pr_mh: "qld6_grin_prop_re phi_hel phi_anti rho_mix_hel = rho_mix_hel"
    using qld6_grin_shell_propagator_preserves_all_bell_states_and_W_so(6) by simp
  have pr_mb: "qld6_grin_prop_re phi_hel phi_anti rho_mix_beth = rho_mix_beth"
    using qld6_grin_shell_propagator_preserves_all_bell_states_and_W_so(7) by simp

  have s4_hp: "qld6_mbob_ideal_drive rho_phi_plus_hel 3 = 1"
    unfolding qld6_six_states_ideal_drive(1) vec4_at_def by simp
  have s4_pp: "qld6_mbob_ideal_drive rho_psi_plus_beth 3 = 1"
    unfolding qld6_six_states_ideal_drive(2) vec4_at_def by simp
  have s4_hm: "qld6_mbob_ideal_drive rho_phi_minus_hel 3 = 1"
    unfolding qld6_six_states_ideal_drive(3) vec4_at_def by simp
  have s4_pm: "qld6_mbob_ideal_drive rho_psi_minus_beth 3 = 1"
    unfolding qld6_six_states_ideal_drive(4) vec4_at_def by simp
  have s4_mh: "qld6_mbob_ideal_drive rho_mix_hel 3 = 1"
    unfolding qld6_six_states_ideal_drive(5) vec4_at_def by simp
  have s4_mb: "qld6_mbob_ideal_drive rho_mix_beth 3 = 1"
    unfolding qld6_six_states_ideal_drive(6) vec4_at_def by simp

  have n_hp:
    "qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
       phi_hel phi_anti w_m qld6_W_mz_align rho_phi_plus_hel
     = vec4_at 1 0 1 1"
    unfolding qld6_demux_shell_mz_aligned_drift_and_oam_invariant(2)[OF hu1 hgam hwm hm1 hguard pr_hp s4_hp]
    by (rule qld6_six_states_ideal_drive(1))
  have n_pp:
    "qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
       phi_hel phi_anti w_m qld6_W_mz_align rho_psi_plus_beth
     = vec4_at 0 1 (- 1) 1"
    unfolding qld6_demux_shell_mz_aligned_drift_and_oam_invariant(2)[OF hu1 hgam hwm hm1 hguard pr_pp s4_pp]
    by (rule qld6_six_states_ideal_drive(2))
  have n_hm:
    "qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
       phi_hel phi_anti w_m qld6_W_mz_align rho_phi_minus_hel
     = vec4_at 0 (- 1) (- 1) 1"
    unfolding qld6_demux_shell_mz_aligned_drift_and_oam_invariant(2)[OF hu1 hgam hwm hm1 hguard pr_hm s4_hm]
    by (rule qld6_six_states_ideal_drive(3))
  have n_pm:
    "qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
       phi_hel phi_anti w_m qld6_W_mz_align rho_psi_minus_beth
     = vec4_at (- 1) 0 1 1"
    unfolding qld6_demux_shell_mz_aligned_drift_and_oam_invariant(2)[OF hu1 hgam hwm hm1 hguard pr_pm s4_pm]
    by (rule qld6_six_states_ideal_drive(4))
  have n_mh:
    "qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
       phi_hel phi_anti w_m qld6_W_mz_align rho_mix_hel
     = vec4_at (1 / 2) (- (1 / 2)) 0 1"
    unfolding qld6_demux_shell_mz_aligned_drift_and_oam_invariant(2)[OF hu1 hgam hwm hm1 hguard pr_mh s4_mh]
    by (rule qld6_six_states_ideal_drive(5))
  have n_mb:
    "qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
       phi_hel phi_anti w_m qld6_W_mz_align rho_mix_beth
     = vec4_at (- (1 / 2)) (1 / 2) 0 1"
    unfolding qld6_demux_shell_mz_aligned_drift_and_oam_invariant(2)[OF hu1 hgam hwm hm1 hguard pr_mb s4_mb]
    by (rule qld6_six_states_ideal_drive(6))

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
  have h_pur:
    "tap4_purity_subspace (vec4_at 1 0 1 1) = 1
     \<and> tap4_purity_rank4 (vec4_at 1 0 1 1) = 1
     \<and> tap4_purity_subspace (vec4_at (- (1 / 2)) (1 / 2) 0 1) = 1 / 2
     \<and> tap4_purity_rank4 (vec4_at (- (1 / 2)) (1 / 2) 0 1) = 1 / 2"
    by (rule single_clock_4rail_bell_codes_and_purity_exact(3)[OF h1_pos h0_le h0_le1])

  show "tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
          phi_hel phi_anti w_m qld6_W_mz_align rho_phi_plus_hel) = (1, 1, 0)"
    unfolding n_hp using h_codes by simp
  show "tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
          phi_hel phi_anti w_m qld6_W_mz_align rho_psi_plus_beth) = (0, 1, 0)"
    unfolding n_pp using h_codes by simp
  show "tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
          phi_hel phi_anti w_m qld6_W_mz_align rho_phi_minus_hel) = (1, 0, 1)"
    unfolding n_hm using h_codes by simp
  show "tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
          phi_hel phi_anti w_m qld6_W_mz_align rho_psi_minus_beth) = (0, 0, 1)"
    unfolding n_pm using h_codes by simp
  show "tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
          phi_hel phi_anti w_m qld6_W_mz_align rho_mix_hel) = (1, 0, 0)"
    unfolding n_mh using h_codes by simp
  show "tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
          phi_hel phi_anti w_m qld6_W_mz_align rho_mix_beth) = (0, 0, 0)"
    unfolding n_mb using h_codes by simp

  show "distinct
          [tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
             phi_hel phi_anti w_m qld6_W_mz_align rho_phi_plus_hel),
           tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
             phi_hel phi_anti w_m qld6_W_mz_align rho_psi_plus_beth),
           tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
             phi_hel phi_anti w_m qld6_W_mz_align rho_phi_minus_hel),
           tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
             phi_hel phi_anti w_m qld6_W_mz_align rho_psi_minus_beth),
           tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
             phi_hel phi_anti w_m qld6_W_mz_align rho_mix_hel),
           tap4_code_3bit (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
             phi_hel phi_anti w_m qld6_W_mz_align rho_mix_beth)]"
    unfolding n_hp n_pp n_hm n_pm n_mh n_mb
    by (rule single_clock_4rail_bell_codes_and_purity_exact(2)[OF h1_pos h0_le h0_le1])

  show "tap4_purity_rank4 (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
          phi_hel phi_anti w_m qld6_W_mz_align rho_phi_plus_hel) = 1
        \<and> tap4_purity_rank4 (qld6_demux_shell_norm_rails guard_min u_hel_1 gamma_env m
            phi_hel phi_anti w_m qld6_W_mz_align rho_mix_beth) = 1 / 2"
    unfolding n_hp n_mb using h_pur by simp
qed


(* =========================================================================
   VOLLSTAENDIGER SCHICHT-3-ENDPUNKT FUER SESSION Toolbar_Tests (BAUSTEIN 1-3)
   ========================================================================= *)

record qld6_qudit_demux_register =
  qld6_fock_dim      :: nat
  qld6_oam_dim       :: nat
  qld6_sam_dim       :: nat
  qld6_d_co_wafer_nm :: real
  qld6_d_ir_wafer_nm :: real
  qld6_u_hel_1_uV    :: real
  qld6_gamma_env     :: real
  qld6_guard_ratio   :: real
  qld6_w_shell_m5    :: real
  qld6_phi_hel_m5    :: real
  qld6_phi_anti_m5   :: real

definition reg_qld6_sputter_0p95nm_qudit :: qld6_qudit_demux_register where
  "reg_qld6_sputter_0p95nm_qudit = \<lparr>
     qld6_fock_dim      = 5,
     qld6_oam_dim       = 11,
     qld6_sam_dim       = 3,
     qld6_d_co_wafer_nm = 19 / 20,
     qld6_d_ir_wafer_nm = 4,
     qld6_u_hel_1_uV    = 15369 / 100,
     qld6_gamma_env     = 19 / 25,
     qld6_guard_ratio   = 3 / 20,
     qld6_w_shell_m5    = 9 / 10,
     qld6_phi_hel_m5    = 7 / 10,
     qld6_phi_anti_m5   = - (3 / 10) \<rparr>"

record vertex_qld6_qudit_demux_ausgabe =
  out_qld6_dim_qudit_10reg    :: nat
  out_qld6_dim_spec_10reg     :: nat
  out_qld6_dim_bath_660       :: nat
  out_qld6_grin33_bell_20     :: nat
  out_qld6_grin33_lin_10      :: nat
  out_qld6_grin33_gauss_3     :: nat
  out_qld6_ket_n2_out         :: nat
  out_qld6_ket_n3_out         :: nat
  out_qld6_ket_n4_out         :: nat
  out_qld6_ket_n5_in          :: nat
  out_qld6_ket_n5_out         :: nat
  out_qld6_alpha_negf_m1      :: real
  out_qld6_alpha_negf_m5      :: real
  out_qld6_jz_anti_m1         :: real
  out_qld6_jz_anti_m2         :: real
  out_qld6_jz_anti_m5         :: real
  out_qld6_caustic_m5_sq      :: real
  out_qld6_caustic_m6_sq      :: real
  out_qld6_rcore_sq           :: real
  out_qld6_demux_m5_phi_p     :: "nat \<times> nat \<times> nat"
  out_qld6_demux_m5_psi_p     :: "nat \<times> nat \<times> nat"
  out_qld6_demux_m5_phi_m     :: "nat \<times> nat \<times> nat"
  out_qld6_demux_m5_psi_m     :: "nat \<times> nat \<times> nat"
  out_qld6_demux_m5_mix_h     :: "nat \<times> nat \<times> nat"
  out_qld6_demux_m5_mix_b     :: "nat \<times> nat \<times> nat"
  out_qld6_unaligned_psi_p    :: "nat \<times> nat \<times> nat"

definition eval_vertex_qld6_qudit_demux ::
  "qld6_qudit_demux_register \<Rightarrow> vertex_qld6_qudit_demux_ausgabe"
where
  "eval_vertex_qld6_qudit_demux reg =
     (let df   = qld6_fock_dim reg;
          doam = qld6_oam_dim reg;
          dsam = qld6_sam_dim reg;
          w0   = gf_w_0_m reg_grin_silica_1550;
          rc   = gf_r_core_m reg_grin_silica_1550;
          u1   = qld6_u_hel_1_uV reg;
          gam  = qld6_gamma_env reg;
          gmin = qld6_guard_ratio reg * u1;
          wm5  = qld6_w_shell_m5 reg;
          ph5  = qld6_phi_hel_m5 reg;
          pa5  = qld6_phi_anti_m5 reg
      in \<lparr>
         out_qld6_dim_qudit_10reg = qld6_ten_reg_qudit_dim df doam dsam,
         out_qld6_dim_spec_10reg  = qld6_spec_qudit_dim df doam dsam,
         out_qld6_dim_bath_660    = qld6_bath_fock_oam_sam_dim df doam dsam,
         out_qld6_grin33_bell_20  = length (filter qld6_is_active_bell_shell33 qld6_idx_list_33),
         out_qld6_grin33_lin_10   = length (filter qld6_is_linear_oam33 qld6_idx_list_33),
         out_qld6_grin33_gauss_3  = length (filter qld6_is_gauss_core33 qld6_idx_list_33),
         out_qld6_ket_n2_out      = qld6_sd01_compose_idx 2 0,
         out_qld6_ket_n3_out      = qld6_sd02_compose_idx 2 1,
         out_qld6_ket_n4_out      = qld6_sd31_compose_idx 2 3,
         out_qld6_ket_n5_in       = qld6_sd41_compose_idx 0 5,
         out_qld6_ket_n5_out      = qld6_sd41_compose_idx 1 5,
         out_qld6_alpha_negf_m1   = qld6_shell_alpha_negf 1,
         out_qld6_alpha_negf_m5   = qld6_shell_alpha_negf 5,
         out_qld6_jz_anti_m1      = qld6_shell_jz_antiparallel 1,
         out_qld6_jz_anti_m2      = qld6_shell_jz_antiparallel 2,
         out_qld6_jz_anti_m5      = qld6_shell_jz_antiparallel 5,
         out_qld6_caustic_m5_sq   = grin_caustic_r_sq w0 0 (qld6_shell_bell_ell 5 3),
         out_qld6_caustic_m6_sq   = grin_caustic_r_sq w0 0 (int 6),
         out_qld6_rcore_sq        = rc ^ 2,
         out_qld6_demux_m5_phi_p  = tap4_code_3bit (qld6_demux_shell_norm_rails
                                      gmin u1 gam 5 ph5 pa5 wm5 qld6_W_mz_align rho_phi_plus_hel),
         out_qld6_demux_m5_psi_p  = tap4_code_3bit (qld6_demux_shell_norm_rails
                                      gmin u1 gam 5 ph5 pa5 wm5 qld6_W_mz_align rho_psi_plus_beth),
         out_qld6_demux_m5_phi_m  = tap4_code_3bit (qld6_demux_shell_norm_rails
                                      gmin u1 gam 5 ph5 pa5 wm5 qld6_W_mz_align rho_phi_minus_hel),
         out_qld6_demux_m5_psi_m  = tap4_code_3bit (qld6_demux_shell_norm_rails
                                      gmin u1 gam 5 ph5 pa5 wm5 qld6_W_mz_align rho_psi_minus_beth),
         out_qld6_demux_m5_mix_h  = tap4_code_3bit (qld6_demux_shell_norm_rails
                                      gmin u1 gam 5 ph5 pa5 wm5 qld6_W_mz_align rho_mix_hel),
         out_qld6_demux_m5_mix_b  = tap4_code_3bit (qld6_demux_shell_norm_rails
                                      gmin u1 gam 5 ph5 pa5 wm5 qld6_W_mz_align rho_mix_beth),
         out_qld6_unaligned_psi_p = tap4_code_3bit (\<lambda>k. qld6_strip_mz k * vec4_at 0 1 (- 1) 1 k) \<rparr>)"

definition TOOL_ID :: string where
  "TOOL_ID = ''vertex_qudit_ladder_five_shell_demux_0T''"

definition INPUT_VARS :: qld6_qudit_demux_register where
  "INPUT_VARS = reg_qld6_sputter_0p95nm_qudit"

definition OUTPUT_CERT :: vertex_qld6_qudit_demux_ausgabe where
  "OUTPUT_CERT = eval_vertex_qld6_qudit_demux INPUT_VARS"

lemma qld6_cert_selectors:
  shows "out_qld6_dim_qudit_10reg OUTPUT_CERT = qld6_ten_reg_qudit_dim 5 11 3"
    and "out_qld6_dim_spec_10reg OUTPUT_CERT = qld6_spec_qudit_dim 5 11 3"
    and "out_qld6_dim_bath_660 OUTPUT_CERT = qld6_bath_fock_oam_sam_dim 5 11 3"
    and "out_qld6_grin33_bell_20 OUTPUT_CERT =
         length (filter qld6_is_active_bell_shell33 qld6_idx_list_33)"
    and "out_qld6_grin33_lin_10 OUTPUT_CERT =
         length (filter qld6_is_linear_oam33 qld6_idx_list_33)"
    and "out_qld6_grin33_gauss_3 OUTPUT_CERT =
         length (filter qld6_is_gauss_core33 qld6_idx_list_33)"
    and "out_qld6_ket_n2_out OUTPUT_CERT = qld6_sd01_compose_idx 2 0"
    and "out_qld6_ket_n3_out OUTPUT_CERT = qld6_sd02_compose_idx 2 1"
    and "out_qld6_ket_n4_out OUTPUT_CERT = qld6_sd31_compose_idx 2 3"
    and "out_qld6_ket_n5_in OUTPUT_CERT = qld6_sd41_compose_idx 0 5"
    and "out_qld6_ket_n5_out OUTPUT_CERT = qld6_sd41_compose_idx 1 5"
    and "out_qld6_alpha_negf_m1 OUTPUT_CERT = qld6_shell_alpha_negf 1"
    and "out_qld6_alpha_negf_m5 OUTPUT_CERT = qld6_shell_alpha_negf 5"
    and "out_qld6_jz_anti_m1 OUTPUT_CERT = qld6_shell_jz_antiparallel 1"
    and "out_qld6_jz_anti_m2 OUTPUT_CERT = qld6_shell_jz_antiparallel 2"
    and "out_qld6_jz_anti_m5 OUTPUT_CERT = qld6_shell_jz_antiparallel 5"
    and "out_qld6_caustic_m5_sq OUTPUT_CERT =
         grin_caustic_r_sq (gf_w_0_m reg_grin_silica_1550) 0 (qld6_shell_bell_ell 5 3)"
    and "out_qld6_caustic_m6_sq OUTPUT_CERT =
         grin_caustic_r_sq (gf_w_0_m reg_grin_silica_1550) 0 (int 6)"
    and "out_qld6_rcore_sq OUTPUT_CERT = (gf_r_core_m reg_grin_silica_1550) ^ 2"
    and "out_qld6_demux_m5_phi_p OUTPUT_CERT =
         tap4_code_3bit (qld6_demux_shell_norm_rails ((3 / 20) * (15369 / 100)) (15369 / 100)
           (19 / 25) 5 (7 / 10) (- (3 / 10)) (9 / 10) qld6_W_mz_align rho_phi_plus_hel)"
    and "out_qld6_demux_m5_psi_p OUTPUT_CERT =
         tap4_code_3bit (qld6_demux_shell_norm_rails ((3 / 20) * (15369 / 100)) (15369 / 100)
           (19 / 25) 5 (7 / 10) (- (3 / 10)) (9 / 10) qld6_W_mz_align rho_psi_plus_beth)"
    and "out_qld6_demux_m5_phi_m OUTPUT_CERT =
         tap4_code_3bit (qld6_demux_shell_norm_rails ((3 / 20) * (15369 / 100)) (15369 / 100)
           (19 / 25) 5 (7 / 10) (- (3 / 10)) (9 / 10) qld6_W_mz_align rho_phi_minus_hel)"
    and "out_qld6_demux_m5_psi_m OUTPUT_CERT =
         tap4_code_3bit (qld6_demux_shell_norm_rails ((3 / 20) * (15369 / 100)) (15369 / 100)
           (19 / 25) 5 (7 / 10) (- (3 / 10)) (9 / 10) qld6_W_mz_align rho_psi_minus_beth)"
    and "out_qld6_demux_m5_mix_h OUTPUT_CERT =
         tap4_code_3bit (qld6_demux_shell_norm_rails ((3 / 20) * (15369 / 100)) (15369 / 100)
           (19 / 25) 5 (7 / 10) (- (3 / 10)) (9 / 10) qld6_W_mz_align rho_mix_hel)"
    and "out_qld6_demux_m5_mix_b OUTPUT_CERT =
         tap4_code_3bit (qld6_demux_shell_norm_rails ((3 / 20) * (15369 / 100)) (15369 / 100)
           (19 / 25) 5 (7 / 10) (- (3 / 10)) (9 / 10) qld6_W_mz_align rho_mix_beth)"
    and "out_qld6_unaligned_psi_p OUTPUT_CERT =
         tap4_code_3bit (\<lambda>k. qld6_strip_mz k * vec4_at 0 1 (- 1) 1 k)"
  unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_qld6_qudit_demux_def
            reg_qld6_sputter_0p95nm_qudit_def Let_def
  by simp_all

theorem execute_task:
  shows "TOOL_ID = ''vertex_qudit_ladder_five_shell_demux_0T''"
    and "qld6_d_co_wafer_nm INPUT_VARS = 19 / 20 \<and> qld6_d_ir_wafer_nm INPUT_VARS = 4"
    and "out_qld6_dim_qudit_10reg OUTPUT_CERT = 21120
         \<and> out_qld6_dim_spec_10reg OUTPUT_CERT = 5280
         \<and> out_qld6_dim_bath_660 OUTPUT_CERT = 660"
    and "out_qld6_grin33_bell_20 OUTPUT_CERT = 20
         \<and> out_qld6_grin33_lin_10 OUTPUT_CERT = 10
         \<and> out_qld6_grin33_gauss_3 OUTPUT_CERT = 3
         \<and> out_qld6_grin33_bell_20 OUTPUT_CERT
            + out_qld6_grin33_lin_10 OUTPUT_CERT
            + out_qld6_grin33_gauss_3 OUTPUT_CERT = 33"
    and "out_qld6_ket_n2_out OUTPUT_CERT = 2
         \<and> out_qld6_ket_n3_out OUTPUT_CERT = 6
         \<and> out_qld6_ket_n4_out OUTPUT_CERT = 11
         \<and> out_qld6_ket_n5_in OUTPUT_CERT = 18
         \<and> out_qld6_ket_n5_out OUTPUT_CERT = 26"
    and "out_qld6_alpha_negf_m1 OUTPUT_CERT = 5
         \<and> out_qld6_alpha_negf_m5 OUTPUT_CERT = 15
         \<and> out_qld6_jz_anti_m1 OUTPUT_CERT = 0
         \<and> out_qld6_jz_anti_m2 OUTPUT_CERT = 1
         \<and> out_qld6_jz_anti_m5 OUTPUT_CERT = 4"
    and "out_qld6_caustic_m5_sq OUTPUT_CERT < out_qld6_rcore_sq OUTPUT_CERT
         \<and> out_qld6_rcore_sq OUTPUT_CERT < out_qld6_caustic_m6_sq OUTPUT_CERT"
    and "mat4_mul qld6_W_mz_align qld6_W_mz_align = mat4_id"
    and "out_qld6_demux_m5_phi_p OUTPUT_CERT = (1, 1, 0)
         \<and> out_qld6_demux_m5_psi_p OUTPUT_CERT = (0, 1, 0)
         \<and> out_qld6_demux_m5_phi_m OUTPUT_CERT = (1, 0, 1)
         \<and> out_qld6_demux_m5_psi_m OUTPUT_CERT = (0, 0, 1)
         \<and> out_qld6_demux_m5_mix_h OUTPUT_CERT = (1, 0, 0)
         \<and> out_qld6_demux_m5_mix_b OUTPUT_CERT = (0, 0, 0)"
    and "distinct
           [out_qld6_demux_m5_phi_p OUTPUT_CERT,
            out_qld6_demux_m5_psi_p OUTPUT_CERT,
            out_qld6_demux_m5_phi_m OUTPUT_CERT,
            out_qld6_demux_m5_psi_m OUTPUT_CERT,
            out_qld6_demux_m5_mix_h OUTPUT_CERT,
            out_qld6_demux_m5_mix_b OUTPUT_CERT]"
    and "out_qld6_unaligned_psi_p OUTPUT_CERT = (1, 0, 1)
         \<and> out_qld6_unaligned_psi_p OUTPUT_CERT \<noteq> out_qld6_demux_m5_psi_p OUTPUT_CERT"
    and "\<And>RD32. qld6_cascade_n5_to_n2 RD32 = qld6_sd5_41.qld6_ptrace_AB RD32"
    and "\<And>RD32 M.
           qld6_sd5_41.qld6_matD_expect RD32 (qld6_sd5_41.qld6_lift_AB M)
           = mat4_expect (qld6_cascade_n5_to_n2 RD32) M
           \<and> qld6_sd4_31.qld6_matD_expect (qld6_step_ptrace_5_to_4 RD32)
               (qld6_sd4_31.qld6_lift_AB M)
             = mat4_expect (qld6_cascade_n5_to_n2 RD32) M
           \<and> qld6_sd3_02.qld6_matD_expect
               (qld6_step_ptrace_4_to_3 (qld6_step_ptrace_5_to_4 RD32))
               (qld6_sd3_02.qld6_lift_AB M)
             = mat4_expect (qld6_cascade_n5_to_n2 RD32) M"
    and "\<And>E Psi. qld6_cascade_n5_to_n2 (qld6_bath_gram32 E Psi) = qld6_direct_gram4 E Psi"
    and "\<And>q_chi s2th m. \<lbrakk>q_chi \<noteq> 0; s2th \<noteq> 0; 1 \<le> m\<rbrakk>
           \<Longrightarrow> (strip_chiral_drive q_chi s2th (int m) (- 1) = 0 \<longleftrightarrow> m = 1)"
    and "\<And>phi_h phi_a.
           mat4_expect (qld6_grin_prop_re phi_h phi_a rho_phi_plus_hel) bell_W_so = 1
           \<and> mat4_expect (qld6_grin_prop_re phi_h phi_a rho_psi_plus_beth) bell_W_so = 1
           \<and> mat4_expect (qld6_grin_prop_re phi_h phi_a rho_phi_minus_hel) bell_W_so = - 1
           \<and> mat4_expect (qld6_grin_prop_re phi_h phi_a rho_psi_minus_beth) bell_W_so = - 1"
    and "\<And>gmin u1 gam wm ph pa m.
           \<lbrakk>0 < u1; 0 < gam; 0 < wm; 1 \<le> m; gmin \<le> gam * wm * u1\<rbrakk> \<Longrightarrow>
           tap4_code_3bit (qld6_demux_shell_norm_rails gmin u1 gam m ph pa wm qld6_W_mz_align rho_phi_plus_hel) = (1, 1, 0)
           \<and> tap4_code_3bit (qld6_demux_shell_norm_rails gmin u1 gam m ph pa wm qld6_W_mz_align rho_psi_plus_beth) = (0, 1, 0)
           \<and> tap4_code_3bit (qld6_demux_shell_norm_rails gmin u1 gam m ph pa wm qld6_W_mz_align rho_phi_minus_hel) = (1, 0, 1)
           \<and> tap4_code_3bit (qld6_demux_shell_norm_rails gmin u1 gam m ph pa wm qld6_W_mz_align rho_psi_minus_beth) = (0, 0, 1)"
proof -
  show "TOOL_ID = ''vertex_qudit_ladder_five_shell_demux_0T''"
    unfolding TOOL_ID_def ..
  show "qld6_d_co_wafer_nm INPUT_VARS = 19 / 20 \<and> qld6_d_ir_wafer_nm INPUT_VARS = 4"
    unfolding INPUT_VARS_def reg_qld6_sputter_0p95nm_qudit_def by simp
  show "out_qld6_dim_qudit_10reg OUTPUT_CERT = 21120
        \<and> out_qld6_dim_spec_10reg OUTPUT_CERT = 5280
        \<and> out_qld6_dim_bath_660 OUTPUT_CERT = 660"
    unfolding qld6_cert_selectors(1,2,3)
    unfolding qld6_ten_reg_qudit_dim_def qld6_spec_qudit_dim_def qld6_bath_fock_oam_sam_dim_def
    by simp

  have h33:
    "length qld6_idx_list_33 = 33 \<and> distinct qld6_idx_list_33
     \<and> length (filter qld6_is_active_bell_shell33 qld6_idx_list_33) = 20
     \<and> length (filter qld6_is_linear_oam33 qld6_idx_list_33) = 10
     \<and> length (filter qld6_is_gauss_core33 qld6_idx_list_33) = 3"
    by (rule qld6_grin33_five_shell_partition_and_bijection(5))
  show "out_qld6_grin33_bell_20 OUTPUT_CERT = 20
        \<and> out_qld6_grin33_lin_10 OUTPUT_CERT = 10
        \<and> out_qld6_grin33_gauss_3 OUTPUT_CERT = 3
        \<and> out_qld6_grin33_bell_20 OUTPUT_CERT
           + out_qld6_grin33_lin_10 OUTPUT_CERT
           + out_qld6_grin33_gauss_3 OUTPUT_CERT = 33"
    unfolding qld6_cert_selectors(4,5,6) using h33 by simp

  show "out_qld6_ket_n2_out OUTPUT_CERT = 2
        \<and> out_qld6_ket_n3_out OUTPUT_CERT = 6
        \<and> out_qld6_ket_n4_out OUTPUT_CERT = 11
        \<and> out_qld6_ket_n5_in OUTPUT_CERT = 18
        \<and> out_qld6_ket_n5_out OUTPUT_CERT = 26"
    unfolding qld6_cert_selectors(7,8,9,10,11)
    unfolding qld6_sd01_compose_idx_def qld6_sd02_compose_idx_def
              qld6_sd31_compose_idx_def qld6_sd41_compose_idx_def
    by simp

  show "out_qld6_alpha_negf_m1 OUTPUT_CERT = 5
        \<and> out_qld6_alpha_negf_m5 OUTPUT_CERT = 15
        \<and> out_qld6_jz_anti_m1 OUTPUT_CERT = 0
        \<and> out_qld6_jz_anti_m2 OUTPUT_CERT = 1
        \<and> out_qld6_jz_anti_m5 OUTPUT_CERT = 4"
    unfolding qld6_cert_selectors(12,13,14,15,16)
    unfolding qld6_shell_alpha_negf_def qld6_shell_observables_eval_and_monotone(2)
    by simp

  have hm5_lo: "(1 :: nat) \<le> 5" and hm5_hi: "(5 :: nat) \<le> 5" and hq3_lt: "(3 :: nat) < 4"
    and hm6_lo: "(6 :: nat) \<le> 6"
    by simp_all
  have hc5:
    "grin_caustic_r_sq (gf_w_0_m reg_grin_silica_1550) 0 (qld6_shell_bell_ell 5 3)
     < (gf_r_core_m reg_grin_silica_1550) ^ 2"
    by (rule qld6_five_shells_grin_dispersion_free_and_beth_m1_iff(7)[OF hm5_lo hm5_hi hq3_lt])
  have hc6:
    "(gf_r_core_m reg_grin_silica_1550) ^ 2
     < grin_caustic_r_sq (gf_w_0_m reg_grin_silica_1550) 0 (int 6)"
    by (rule qld6_five_shells_grin_dispersion_free_and_beth_m1_iff(8)[OF hm6_lo])
  show "out_qld6_caustic_m5_sq OUTPUT_CERT < out_qld6_rcore_sq OUTPUT_CERT
        \<and> out_qld6_rcore_sq OUTPUT_CERT < out_qld6_caustic_m6_sq OUTPUT_CERT"
    unfolding qld6_cert_selectors(17,18,19)
    by (rule conjI[OF hc5 hc6])

  show "mat4_mul qld6_W_mz_align qld6_W_mz_align = mat4_id"
    by (rule qld6_W_mz_align_involution_and_strip1_polarity_guard(1))

  have hu1_pos: "(0 :: real) < 15369 / 100"
    and hgam_pos: "(0 :: real) < 19 / 25"
    and hwm5_pos: "(0 :: real) < 9 / 10"
    and hguard5_ok: "(3 / 20 :: real) * (15369 / 100) \<le> (19 / 25) * (9 / 10) * (15369 / 100)"
    by simp_all

  have c_hp5: "out_qld6_demux_m5_phi_p OUTPUT_CERT = (1, 1, 0)"
    unfolding qld6_cert_selectors(20)
    by (rule qld6_five_shell_20_bell_channels_mz_aligned_exact_codes(1)[OF hu1_pos hgam_pos hwm5_pos hm5_lo hguard5_ok])
  have c_pp5: "out_qld6_demux_m5_psi_p OUTPUT_CERT = (0, 1, 0)"
    unfolding qld6_cert_selectors(21)
    by (rule qld6_five_shell_20_bell_channels_mz_aligned_exact_codes(2)[OF hu1_pos hgam_pos hwm5_pos hm5_lo hguard5_ok])
  have c_hm5: "out_qld6_demux_m5_phi_m OUTPUT_CERT = (1, 0, 1)"
    unfolding qld6_cert_selectors(22)
    by (rule qld6_five_shell_20_bell_channels_mz_aligned_exact_codes(3)[OF hu1_pos hgam_pos hwm5_pos hm5_lo hguard5_ok])
  have c_pm5: "out_qld6_demux_m5_psi_m OUTPUT_CERT = (0, 0, 1)"
    unfolding qld6_cert_selectors(23)
    by (rule qld6_five_shell_20_bell_channels_mz_aligned_exact_codes(4)[OF hu1_pos hgam_pos hwm5_pos hm5_lo hguard5_ok])
  have c_mh5: "out_qld6_demux_m5_mix_h OUTPUT_CERT = (1, 0, 0)"
    unfolding qld6_cert_selectors(24)
    by (rule qld6_five_shell_20_bell_channels_mz_aligned_exact_codes(5)[OF hu1_pos hgam_pos hwm5_pos hm5_lo hguard5_ok])
  have c_mb5: "out_qld6_demux_m5_mix_b OUTPUT_CERT = (0, 0, 0)"
    unfolding qld6_cert_selectors(25)
    by (rule qld6_five_shell_20_bell_channels_mz_aligned_exact_codes(6)[OF hu1_pos hgam_pos hwm5_pos hm5_lo hguard5_ok])

  show "out_qld6_demux_m5_phi_p OUTPUT_CERT = (1, 1, 0)
        \<and> out_qld6_demux_m5_psi_p OUTPUT_CERT = (0, 1, 0)
        \<and> out_qld6_demux_m5_phi_m OUTPUT_CERT = (1, 0, 1)
        \<and> out_qld6_demux_m5_psi_m OUTPUT_CERT = (0, 0, 1)
        \<and> out_qld6_demux_m5_mix_h OUTPUT_CERT = (1, 0, 0)
        \<and> out_qld6_demux_m5_mix_b OUTPUT_CERT = (0, 0, 0)"
    using c_hp5 c_pp5 c_hm5 c_pm5 c_mh5 c_mb5 by simp

  show "distinct
          [out_qld6_demux_m5_phi_p OUTPUT_CERT,
           out_qld6_demux_m5_psi_p OUTPUT_CERT,
           out_qld6_demux_m5_phi_m OUTPUT_CERT,
           out_qld6_demux_m5_psi_m OUTPUT_CERT,
           out_qld6_demux_m5_mix_h OUTPUT_CERT,
           out_qld6_demux_m5_mix_b OUTPUT_CERT]"
    unfolding c_hp5 c_pp5 c_hm5 c_pm5 c_mh5 c_mb5 by simp

  have c_un5: "out_qld6_unaligned_psi_p OUTPUT_CERT = (1, 0, 1)"
    unfolding qld6_cert_selectors(26)
    by (rule qld6_W_mz_align_involution_and_strip1_polarity_guard(3))
  show "out_qld6_unaligned_psi_p OUTPUT_CERT = (1, 0, 1)
        \<and> out_qld6_unaligned_psi_p OUTPUT_CERT \<noteq> out_qld6_demux_m5_psi_p OUTPUT_CERT"
    unfolding c_un5
    unfolding c_pp5 by simp

  show "\<And>RD32. qld6_cascade_n5_to_n2 RD32 = qld6_sd5_41.qld6_ptrace_AB RD32"
    by (rule qld6_n5_to_n2_stepwise_cascade_and_expect_invariance(1))

  show "\<And>RD32 M.
          qld6_sd5_41.qld6_matD_expect RD32 (qld6_sd5_41.qld6_lift_AB M)
          = mat4_expect (qld6_cascade_n5_to_n2 RD32) M
          \<and> qld6_sd4_31.qld6_matD_expect (qld6_step_ptrace_5_to_4 RD32)
              (qld6_sd4_31.qld6_lift_AB M)
            = mat4_expect (qld6_cascade_n5_to_n2 RD32) M
          \<and> qld6_sd3_02.qld6_matD_expect
              (qld6_step_ptrace_4_to_3 (qld6_step_ptrace_5_to_4 RD32))
              (qld6_sd3_02.qld6_lift_AB M)
            = mat4_expect (qld6_cascade_n5_to_n2 RD32) M"
  proof -
    fix RD32 :: "nat \<Rightarrow> nat \<Rightarrow> real" and M :: mat4_real
    have e5: "qld6_sd5_41.qld6_matD_expect RD32 (qld6_sd5_41.qld6_lift_AB M)
              = mat4_expect (qld6_cascade_n5_to_n2 RD32) M"
      by (rule qld6_n5_to_n2_stepwise_cascade_and_expect_invariance(2))
    have e4: "qld6_sd4_31.qld6_matD_expect (qld6_step_ptrace_5_to_4 RD32)
                (qld6_sd4_31.qld6_lift_AB M)
              = mat4_expect (qld6_cascade_n5_to_n2 RD32) M"
      by (rule qld6_n5_to_n2_stepwise_cascade_and_expect_invariance(3))
    have e3: "qld6_sd3_02.qld6_matD_expect
                (qld6_step_ptrace_4_to_3 (qld6_step_ptrace_5_to_4 RD32))
                (qld6_sd3_02.qld6_lift_AB M)
              = mat4_expect (qld6_cascade_n5_to_n2 RD32) M"
      by (rule qld6_n5_to_n2_stepwise_cascade_and_expect_invariance(4))
    show "qld6_sd5_41.qld6_matD_expect RD32 (qld6_sd5_41.qld6_lift_AB M)
          = mat4_expect (qld6_cascade_n5_to_n2 RD32) M
          \<and> qld6_sd4_31.qld6_matD_expect (qld6_step_ptrace_5_to_4 RD32)
              (qld6_sd4_31.qld6_lift_AB M)
            = mat4_expect (qld6_cascade_n5_to_n2 RD32) M
          \<and> qld6_sd3_02.qld6_matD_expect
              (qld6_step_ptrace_4_to_3 (qld6_step_ptrace_5_to_4 RD32))
              (qld6_sd3_02.qld6_lift_AB M)
            = mat4_expect (qld6_cascade_n5_to_n2 RD32) M"
      using e5 e4 e3 by simp
  qed

  show "\<And>E Psi. qld6_cascade_n5_to_n2 (qld6_bath_gram32 E Psi) = qld6_direct_gram4 E Psi"
    by (rule qld6_qudit_21120_bath_and_ladder_cascade_exact(3))

  show "\<And>q_chi s2th m. \<lbrakk>q_chi \<noteq> 0; s2th \<noteq> 0; 1 \<le> m\<rbrakk>
          \<Longrightarrow> (strip_chiral_drive q_chi s2th (int m) (- 1) = 0 \<longleftrightarrow> m = 1)"
    by (rule qld6_five_shells_grin_dispersion_free_and_beth_m1_iff(12))

  show "\<And>phi_h phi_a.
          mat4_expect (qld6_grin_prop_re phi_h phi_a rho_phi_plus_hel) bell_W_so = 1
          \<and> mat4_expect (qld6_grin_prop_re phi_h phi_a rho_psi_plus_beth) bell_W_so = 1
          \<and> mat4_expect (qld6_grin_prop_re phi_h phi_a rho_phi_minus_hel) bell_W_so = - 1
          \<and> mat4_expect (qld6_grin_prop_re phi_h phi_a rho_psi_minus_beth) bell_W_so = - 1"
  proof -
    fix phi_h phi_a :: real
    have h_all:
      "mat4_expect (qld6_grin_prop_re phi_h phi_a rho_phi_plus_hel) bell_W_so = 1
       \<and> mat4_expect (qld6_grin_prop_re phi_h phi_a rho_psi_plus_beth) bell_W_so = 1
       \<and> mat4_expect (qld6_grin_prop_re phi_h phi_a rho_phi_minus_hel) bell_W_so = - 1
       \<and> mat4_expect (qld6_grin_prop_re phi_h phi_a rho_psi_minus_beth) bell_W_so = - 1
       \<and> mat4_expect (qld6_grin_prop_re phi_h phi_a rho_mix_hel) bell_W_so = 0
       \<and> mat4_expect (qld6_grin_prop_re phi_h phi_a rho_mix_beth) bell_W_so = 0"
      by (rule qld6_grin_shell_propagator_preserves_all_bell_states_and_W_so(8))
    show "mat4_expect (qld6_grin_prop_re phi_h phi_a rho_phi_plus_hel) bell_W_so = 1
          \<and> mat4_expect (qld6_grin_prop_re phi_h phi_a rho_psi_plus_beth) bell_W_so = 1
          \<and> mat4_expect (qld6_grin_prop_re phi_h phi_a rho_phi_minus_hel) bell_W_so = - 1
          \<and> mat4_expect (qld6_grin_prop_re phi_h phi_a rho_psi_minus_beth) bell_W_so = - 1"
      using h_all by simp
  qed

  show "\<And>gmin u1 gam wm ph pa m.
          \<lbrakk>0 < u1; 0 < gam; 0 < wm; 1 \<le> m; gmin \<le> gam * wm * u1\<rbrakk> \<Longrightarrow>
          tap4_code_3bit (qld6_demux_shell_norm_rails gmin u1 gam m ph pa wm qld6_W_mz_align rho_phi_plus_hel) = (1, 1, 0)
          \<and> tap4_code_3bit (qld6_demux_shell_norm_rails gmin u1 gam m ph pa wm qld6_W_mz_align rho_psi_plus_beth) = (0, 1, 0)
          \<and> tap4_code_3bit (qld6_demux_shell_norm_rails gmin u1 gam m ph pa wm qld6_W_mz_align rho_phi_minus_hel) = (1, 0, 1)
          \<and> tap4_code_3bit (qld6_demux_shell_norm_rails gmin u1 gam m ph pa wm qld6_W_mz_align rho_psi_minus_beth) = (0, 0, 1)"
  proof -
    fix gmin u1 gam wm ph pa :: real and m :: nat
    assume a1: "0 < u1" and a2: "0 < gam" and a3: "0 < wm"
       and a4: "1 \<le> m" and a5: "gmin \<le> gam * wm * u1"
    have b1: "tap4_code_3bit (qld6_demux_shell_norm_rails gmin u1 gam m ph pa wm qld6_W_mz_align rho_phi_plus_hel) = (1, 1, 0)"
      by (rule qld6_five_shell_20_bell_channels_mz_aligned_exact_codes(1)[OF a1 a2 a3 a4 a5])
    have b2: "tap4_code_3bit (qld6_demux_shell_norm_rails gmin u1 gam m ph pa wm qld6_W_mz_align rho_psi_plus_beth) = (0, 1, 0)"
      by (rule qld6_five_shell_20_bell_channels_mz_aligned_exact_codes(2)[OF a1 a2 a3 a4 a5])
    have b3: "tap4_code_3bit (qld6_demux_shell_norm_rails gmin u1 gam m ph pa wm qld6_W_mz_align rho_phi_minus_hel) = (1, 0, 1)"
      by (rule qld6_five_shell_20_bell_channels_mz_aligned_exact_codes(3)[OF a1 a2 a3 a4 a5])
    have b4: "tap4_code_3bit (qld6_demux_shell_norm_rails gmin u1 gam m ph pa wm qld6_W_mz_align rho_psi_minus_beth) = (0, 0, 1)"
      by (rule qld6_five_shell_20_bell_channels_mz_aligned_exact_codes(4)[OF a1 a2 a3 a4 a5])
    show "tap4_code_3bit (qld6_demux_shell_norm_rails gmin u1 gam m ph pa wm qld6_W_mz_align rho_phi_plus_hel) = (1, 1, 0)
          \<and> tap4_code_3bit (qld6_demux_shell_norm_rails gmin u1 gam m ph pa wm qld6_W_mz_align rho_psi_plus_beth) = (0, 1, 0)
          \<and> tap4_code_3bit (qld6_demux_shell_norm_rails gmin u1 gam m ph pa wm qld6_W_mz_align rho_phi_minus_hel) = (1, 0, 1)
          \<and> tap4_code_3bit (qld6_demux_shell_norm_rails gmin u1 gam m ph pa wm qld6_W_mz_align rho_psi_minus_beth) = (0, 0, 1)"
      using b1 b2 b3 b4 by simp
  qed
qed

end
