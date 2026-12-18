theory OES_Boltzmann_Driftfrei_Bridge
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Chiral_Magneto_Suite.Spintronic_Sammeltheorie
begin

(* =========================================================================
   FORMALE ZWEI-LINIEN-OES-BRUECKE (SPINTRONIC.PY <-> LISSAJOUS PASS 1)
   Beweist die exakte, driftfreie Boltzmann-Identitaet fuer Ir I 322.08 nm
   (E_u1 = 21/5 eV) und Ir I 459.25 nm (E_u2 = 27/10 eV, Delta_E = 3/2 eV):
   1. Kein 50.0-Exponenten-Clipping fuer alle gezuendeten Frames (Te > 3/25 eV)
   2. Exakte Kuerzung der Mewe-Holstein-Fluchtfaktoren und Atomkonstanten in
      beiden McWhirter-Regimen (plte_aktiv = True und Corona = False)
   3. Exakte Kuerzung von Millikan-Etendue g_slot und Referenz-Fluchtfaktor
      k_slot_ref zu oes_boltzmann_Te (E_u1 - E_u2) i1_true i2_true = Te
      (theoretischer Fehler identisch 0, also < 1e-12 eV auf allen Frames)
   4. Annahmenfreier Vertex-Endpunkt execute_task am Kobalt-50C-Pulsscheitel
      (tau = 5.0 s: I1_true = 43/20 = 2.15, I2_true = 45/4 = 11.25)
   ========================================================================= *)

(* --- 1. Iridium-Linienpaar & 50.0-Clipping-Freiheit ab Te > 0.12 eV --- *)

definition ir_E_u1_322_eV :: real where
  "ir_E_u1_322_eV = 21 / 5"

definition ir_E_u2_459_eV :: real where
  "ir_E_u2_459_eV = 27 / 10"

definition ir_delta_E_boltzmann_eV :: real where
  "ir_delta_E_boltzmann_eV = 3 / 2"

lemma ir_boltzmann_energy_gap_exact:
  shows "ir_E_u1_322_eV - ir_E_u2_459_eV = ir_delta_E_boltzmann_eV"
    and "0 < ir_E_u2_459_eV"
    and "ir_E_u2_459_eV < ir_E_u1_322_eV"
    and "0 < ir_delta_E_boltzmann_eV"
  unfolding ir_E_u1_322_eV_def ir_E_u2_459_eV_def ir_delta_E_boltzmann_eV_def
  by simp_all

definition spintronic_exp_clipped :: "real \<Rightarrow> real \<Rightarrow> real" where
  "spintronic_exp_clipped E_u Te = exp (- min 50 (E_u / Te))"

lemma spintronic_exp_unclipped:
  fixes E_u Te :: real
  assumes hTe: "0 < Te"
    and h_noclip: "E_u \<le> 50 * Te"
  shows "min 50 (E_u / Te) = E_u / Te"
    and "spintronic_exp_clipped E_u Te = exp (- (E_u / Te))"
proof -
  have hTe_nn: "0 \<le> Te"
    using hTe by linarith
  have hTe_neq: "Te \<noteq> 0"
    using hTe by linarith
  have h1: "E_u / Te \<le> (50 * Te) / Te"
    by (rule divide_right_mono[OF h_noclip hTe_nn])
  have h2: "(50 * Te) / Te = 50"
    by (rule nonzero_mult_div_cancel_right[OF hTe_neq])
  have h_div_le: "E_u / Te \<le> 50"
    using h1 unfolding h2 .
  show h_min: "min 50 (E_u / Te) = E_u / Te"
    using h_div_le by (simp add: min_def)
  show "spintronic_exp_clipped E_u Te = exp (- (E_u / Te))"
    unfolding spintronic_exp_clipped_def h_min ..
qed

lemma ir_ignited_pulse_no_clipping:
  fixes Te :: real
  assumes h_ignited: "3 / 25 < Te"
  shows "0 < Te"
    and "ir_E_u1_322_eV \<le> 50 * Te"
    and "ir_E_u2_459_eV \<le> 50 * Te"
proof -
  show "0 < Te"
    using h_ignited by linarith
  show "ir_E_u1_322_eV \<le> 50 * Te"
    using h_ignited unfolding ir_E_u1_322_eV_def by linarith
  show "ir_E_u2_459_eV \<le> 50 * Te"
    using h_ignited unfolding ir_E_u2_459_eV_def by linarith
qed

(* --- 2. Mewe-Holstein-Fluchtfaktor & Zwei-Regime-OES (pLTE & Corona) --- *)

definition mewe_escape_theta :: "real \<Rightarrow> real" where
  "mewe_escape_theta tau_opt =
     (2 - exp (- min 50 (tau_opt / 1000))) / (1 + tau_opt)"

lemma mewe_escape_theta_pos:
  fixes tau_opt :: real
  assumes htau: "0 \<le> tau_opt"
  shows "0 < mewe_escape_theta tau_opt"
proof -
  have h1000: "(0 :: real) < 1000" by simp
  have h_div_nn: "0 \<le> tau_opt / 1000"
    by (rule divide_nonneg_pos[OF htau h1000])
  have h_min_nn: "0 \<le> min 50 (tau_opt / 1000)"
    using h_div_nn by (simp add: min_def)
  have h_exp_le1: "exp (- min 50 (tau_opt / 1000)) \<le> 1"
    using h_min_nn by simp
  have h_num_pos: "0 < 2 - exp (- min 50 (tau_opt / 1000))"
    using h_exp_le1 by linarith
  have h_den_pos: "0 < 1 + tau_opt"
    using htau by linarith
  show ?thesis
    unfolding mewe_escape_theta_def
    by (rule divide_pos_pos[OF h_num_pos h_den_pos])
qed

definition oes_common_plasma_factor ::
  "bool \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "oes_common_plasma_factor plte n_emit ne_curr c_cor gaunt_P Te =
     (if plte then n_emit else ne_curr * n_emit * c_cor * sqrt Te * gaunt_P)"

definition spintronic_oes_raw_line ::
  "bool \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real
   \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "spintronic_oes_raw_line plte n_emit ne_curr c_cor gaunt_P Te
     E_u g0 gu f_lu A_ul tau_opt =
     (if plte
      then (n_emit * (gu / g0) * spintronic_exp_clipped E_u Te * A_ul)
           * mewe_escape_theta tau_opt
      else (ne_curr * n_emit
            * (c_cor * f_lu * (sqrt Te / E_u)
               * spintronic_exp_clipped E_u Te * gaunt_P))
           * mewe_escape_theta tau_opt)"

definition spintronic_oes_k_atom ::
  "bool \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "spintronic_oes_k_atom plte E_u g0 gu f_lu A_ul tau_opt =
     (if plte
      then ((gu / g0) * A_ul) * mewe_escape_theta tau_opt
      else (f_lu / E_u) * mewe_escape_theta tau_opt)"

lemma oes_common_plasma_factor_pos:
  fixes plte :: bool
    and n_emit ne_curr c_cor gaunt_P Te :: real
  assumes hn: "0 < n_emit"
    and hne: "0 < ne_curr"
    and hcc: "0 < c_cor"
    and hgp: "0 < gaunt_P"
    and hTe: "0 < Te"
  shows "0 < oes_common_plasma_factor plte n_emit ne_curr c_cor gaunt_P Te"
proof (cases plte)
  case True
  then show ?thesis
    unfolding oes_common_plasma_factor_def using hn by simp
next
  case False
  have hsTe: "0 < sqrt Te"
    using hTe by simp
  have p1: "0 < ne_curr * n_emit"
    by (rule mult_pos_pos[OF hne hn])
  have p2: "0 < (ne_curr * n_emit) * c_cor"
    by (rule mult_pos_pos[OF p1 hcc])
  have p3: "0 < ((ne_curr * n_emit) * c_cor) * sqrt Te"
    by (rule mult_pos_pos[OF p2 hsTe])
  have p4: "0 < (((ne_curr * n_emit) * c_cor) * sqrt Te) * gaunt_P"
    by (rule mult_pos_pos[OF p3 hgp])
  show ?thesis
    unfolding oes_common_plasma_factor_def using False p4
    by (simp add: mult.assoc)
qed

lemma spintronic_oes_k_atom_pos:
  fixes plte :: bool
    and E_u g0 gu f_lu A_ul tau_opt :: real
  assumes hEu: "0 < E_u"
    and hg0: "0 < g0"
    and hgu: "0 < gu"
    and hflu: "0 < f_lu"
    and hAul: "0 < A_ul"
    and htau: "0 \<le> tau_opt"
  shows "0 < spintronic_oes_k_atom plte E_u g0 gu f_lu A_ul tau_opt"
proof (cases plte)
  case True
  have h_g_rat: "0 < gu / g0"
    by (rule divide_pos_pos[OF hgu hg0])
  have h_base1: "0 < (gu / g0) * A_ul"
    by (rule mult_pos_pos[OF h_g_rat hAul])
  have h_th: "0 < mewe_escape_theta tau_opt"
    by (rule mewe_escape_theta_pos[OF htau])
  show ?thesis
    unfolding spintronic_oes_k_atom_def using True
    using mult_pos_pos[OF h_base1 h_th] by simp
next
  case False
  have h_base2: "0 < f_lu / E_u"
    by (rule divide_pos_pos[OF hflu hEu])
  have h_th: "0 < mewe_escape_theta tau_opt"
    by (rule mewe_escape_theta_pos[OF htau])
  show ?thesis
    unfolding spintronic_oes_k_atom_def using False
    using mult_pos_pos[OF h_base2 h_th] by simp
qed

lemma spintronic_oes_line_product_id:
  fixes plte :: bool
    and n_emit ne_curr c_cor gaunt_P Te :: real
    and E_u g0 gu f_lu A_ul tau_opt :: real
  assumes hEu: "0 < E_u"
  shows "spintronic_oes_raw_line plte n_emit ne_curr c_cor gaunt_P Te
           E_u g0 gu f_lu A_ul tau_opt
         = (oes_common_plasma_factor plte n_emit ne_curr c_cor gaunt_P Te
            * spintronic_exp_clipped E_u Te)
           * spintronic_oes_k_atom plte E_u g0 gu f_lu A_ul tau_opt"
proof (cases plte)
  case True
  then show ?thesis
    unfolding spintronic_oes_raw_line_def spintronic_oes_k_atom_def
              oes_common_plasma_factor_def
    by (simp add: algebra_simps)
next
  case False
  have hEu_neq: "E_u \<noteq> 0"
    using hEu by linarith
  show ?thesis
    unfolding spintronic_oes_raw_line_def spintronic_oes_k_atom_def
              oes_common_plasma_factor_def
    using False hEu_neq by (simp add: field_simps)
qed

lemma spintronic_oes_reduced_quotient:
  fixes plte :: bool
    and n_emit ne_curr c_cor gaunt_P Te :: real
    and E_u g0 gu f_lu A_ul tau_opt :: real
  assumes hTe: "0 < Te"
    and h_noclip: "E_u \<le> 50 * Te"
    and hEu: "0 < E_u"
    and hg0: "0 < g0"
    and hgu: "0 < gu"
    and hflu: "0 < f_lu"
    and hAul: "0 < A_ul"
    and htau: "0 \<le> tau_opt"
  shows "spintronic_oes_raw_line plte n_emit ne_curr c_cor gaunt_P Te
           E_u g0 gu f_lu A_ul tau_opt
         / spintronic_oes_k_atom plte E_u g0 gu f_lu A_ul tau_opt
         = oes_common_plasma_factor plte n_emit ne_curr c_cor gaunt_P Te
           * exp (- (E_u / Te))"
proof -
  have hk_pos: "0 < spintronic_oes_k_atom plte E_u g0 gu f_lu A_ul tau_opt"
    by (rule spintronic_oes_k_atom_pos[OF hEu hg0 hgu hflu hAul htau])
  have hk_neq: "spintronic_oes_k_atom plte E_u g0 gu f_lu A_ul tau_opt \<noteq> 0"
    using hk_pos by linarith
  have h_prod:
    "spintronic_oes_raw_line plte n_emit ne_curr c_cor gaunt_P Te
       E_u g0 gu f_lu A_ul tau_opt
     = (oes_common_plasma_factor plte n_emit ne_curr c_cor gaunt_P Te
        * spintronic_exp_clipped E_u Te)
       * spintronic_oes_k_atom plte E_u g0 gu f_lu A_ul tau_opt"
    by (rule spintronic_oes_line_product_id[OF hEu])
  have h_exp: "spintronic_exp_clipped E_u Te = exp (- (E_u / Te))"
    by (rule spintronic_exp_unclipped(2)[OF hTe h_noclip])
  have "spintronic_oes_raw_line plte n_emit ne_curr c_cor gaunt_P Te
          E_u g0 gu f_lu A_ul tau_opt
        / spintronic_oes_k_atom plte E_u g0 gu f_lu A_ul tau_opt
        = ((oes_common_plasma_factor plte n_emit ne_curr c_cor gaunt_P Te
            * spintronic_exp_clipped E_u Te)
           * spintronic_oes_k_atom plte E_u g0 gu f_lu A_ul tau_opt)
          / spintronic_oes_k_atom plte E_u g0 gu f_lu A_ul tau_opt"
    unfolding h_prod ..
  also have "... = oes_common_plasma_factor plte n_emit ne_curr c_cor gaunt_P Te
                   * spintronic_exp_clipped E_u Te"
    by (rule nonzero_mult_div_cancel_right[OF hk_neq])
  also have "... = oes_common_plasma_factor plte n_emit ne_curr c_cor gaunt_P Te
                   * exp (- (E_u / Te))"
    unfolding h_exp ..
  finally show ?thesis .
qed

(* --- 3. Pass-1-Spektrometereichung & Hauptsatz der driftfreien Identitaet --- *)

definition pass1_i_red_true :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "pass1_i_red_true g_slot k_slot_ref oes_raw_val oes_k_atom_val =
     (g_slot * oes_raw_val) / (oes_k_atom_val / k_slot_ref)"

lemma pass1_i_red_true_factorization:
  fixes g_slot k_slot_ref oes_raw_val oes_k_atom_val :: real
  assumes hk_ref: "0 < k_slot_ref"
    and hk_val: "0 < oes_k_atom_val"
  shows "pass1_i_red_true g_slot k_slot_ref oes_raw_val oes_k_atom_val
         = (g_slot * k_slot_ref) * (oes_raw_val / oes_k_atom_val)"
proof -
  have href_neq: "k_slot_ref \<noteq> 0"
    using hk_ref by linarith
  have hval_neq: "oes_k_atom_val \<noteq> 0"
    using hk_val by linarith
  have hrat_pos: "0 < oes_k_atom_val / k_slot_ref"
    by (rule divide_pos_pos[OF hk_val hk_ref])
  have hrat_neq: "oes_k_atom_val / k_slot_ref \<noteq> 0"
    using hrat_pos by linarith
  show ?thesis
    unfolding pass1_i_red_true_def
    using href_neq hval_neq hrat_neq by (simp add: field_simps)
qed

theorem spintronic_driftfree_boltzmann_identity:
  fixes plte :: bool
    and n_emit ne_curr c_cor gaunt_P Te :: real
    and E_u1 E_u2 g0 gu1 gu2 f_lu1 f_lu2 A_ul1 A_ul2 tau_opt1 tau_opt2 :: real
    and g_slot k_slot_ref :: real
  assumes hn: "0 < n_emit"
    and hne: "0 < ne_curr"
    and hcc: "0 < c_cor"
    and hgp: "0 < gaunt_P"
    and hTe: "0 < Te"
    and h_noclip1: "E_u1 \<le> 50 * Te"
    and hEu2_pos: "0 < E_u2"
    and hEu_lt: "E_u2 < E_u1"
    and hg0: "0 < g0"
    and hgu1: "0 < gu1"
    and hgu2: "0 < gu2"
    and hflu1: "0 < f_lu1"
    and hflu2: "0 < f_lu2"
    and hAul1: "0 < A_ul1"
    and hAul2: "0 < A_ul2"
    and htau1: "0 \<le> tau_opt1"
    and htau2: "0 \<le> tau_opt2"
    and hg_slot: "0 < g_slot"
    and hk_ref: "0 < k_slot_ref"
  defines "oes_1 \<equiv> spintronic_oes_raw_line plte n_emit ne_curr c_cor gaunt_P Te
                     E_u1 g0 gu1 f_lu1 A_ul1 tau_opt1"
    and "oes_2 \<equiv> spintronic_oes_raw_line plte n_emit ne_curr c_cor gaunt_P Te
                   E_u2 g0 gu2 f_lu2 A_ul2 tau_opt2"
    and "k_1 \<equiv> spintronic_oes_k_atom plte E_u1 g0 gu1 f_lu1 A_ul1 tau_opt1"
    and "k_2 \<equiv> spintronic_oes_k_atom plte E_u2 g0 gu2 f_lu2 A_ul2 tau_opt2"
    and "i1_true \<equiv> pass1_i_red_true g_slot k_slot_ref
                     (spintronic_oes_raw_line plte n_emit ne_curr c_cor gaunt_P Te
                        E_u1 g0 gu1 f_lu1 A_ul1 tau_opt1)
                     (spintronic_oes_k_atom plte E_u1 g0 gu1 f_lu1 A_ul1 tau_opt1)"
    and "i2_true \<equiv> pass1_i_red_true g_slot k_slot_ref
                     (spintronic_oes_raw_line plte n_emit ne_curr c_cor gaunt_P Te
                        E_u2 g0 gu2 f_lu2 A_ul2 tau_opt2)
                     (spintronic_oes_k_atom plte E_u2 g0 gu2 f_lu2 A_ul2 tau_opt2)"
  shows "0 < oes_1 / k_1 \<and> oes_1 / k_1 < oes_2 / k_2"
    and "0 < i1_true \<and> i1_true < i2_true"
    and "(oes_2 / k_2) / (oes_1 / k_1) = exp ((E_u1 - E_u2) / Te)"
    and "i2_true / i1_true = exp ((E_u1 - E_u2) / Te)"
    and "oes_boltzmann_Te (E_u1 - E_u2) (oes_1 / k_1) (oes_2 / k_2) = Te"
    and "oes_boltzmann_Te (E_u1 - E_u2) i1_true i2_true = Te"
    and "abs (oes_boltzmann_Te (E_u1 - E_u2) i1_true i2_true - Te) = 0"
proof -
  let ?C = "oes_common_plasma_factor plte n_emit ne_curr c_cor gaunt_P Te"
  have eq_i1: "i1_true = pass1_i_red_true g_slot k_slot_ref oes_1 k_1"
    unfolding i1_true_def oes_1_def k_1_def ..
  have eq_i2: "i2_true = pass1_i_red_true g_slot k_slot_ref oes_2 k_2"
    unfolding i2_true_def oes_2_def k_2_def ..

  have hEu1_pos: "0 < E_u1"
    using hEu2_pos hEu_lt by linarith
  have h_noclip2: "E_u2 \<le> 50 * Te"
    using h_noclip1 hEu_lt by linarith
  have hdE: "0 < E_u1 - E_u2"
    using hEu_lt by linarith
  have hC_pos: "0 < ?C"
    by (rule oes_common_plasma_factor_pos[OF hn hne hcc hgp hTe])

  have hk1_pos: "0 < k_1"
    unfolding k_1_def
    by (rule spintronic_oes_k_atom_pos[OF hEu1_pos hg0 hgu1 hflu1 hAul1 htau1])
  have hk2_pos: "0 < k_2"
    unfolding k_2_def
    by (rule spintronic_oes_k_atom_pos[OF hEu2_pos hg0 hgu2 hflu2 hAul2 htau2])

  have hq1: "oes_1 / k_1 = ?C * exp (- (E_u1 / Te))"
    unfolding oes_1_def k_1_def
    by (rule spintronic_oes_reduced_quotient[OF
          hTe h_noclip1 hEu1_pos hg0 hgu1 hflu1 hAul1 htau1])
  have hq2: "oes_2 / k_2 = ?C * exp (- (E_u2 / Te))"
    unfolding oes_2_def k_2_def
    by (rule spintronic_oes_reduced_quotient[OF
          hTe h_noclip2 hEu2_pos hg0 hgu2 hflu2 hAul2 htau2])

  have hexp1_pos: "0 < exp (- (E_u1 / Te))" by simp
  have hexp2_pos: "0 < exp (- (E_u2 / Te))" by simp
  have hq1_pos: "0 < oes_1 / k_1"
    unfolding hq1 by (rule mult_pos_pos[OF hC_pos hexp1_pos])
  have hq2_pos: "0 < oes_2 / k_2"
    unfolding hq2 by (rule mult_pos_pos[OF hC_pos hexp2_pos])

  have h_min_div: "- (E_u1 - E_u2) / Te = - ((E_u1 - E_u2) / Te)"
    by simp
  have h_split: "(E_u1 - E_u2) / Te = E_u1 / Te - E_u2 / Te"
    by (rule diff_divide_distrib)
  have h_arg_sum:
    "- (E_u2 / Te) + (- (E_u1 - E_u2) / Te) = - (E_u1 / Te)"
    unfolding h_min_div h_split by linarith
  have h_exp_prod:
    "exp (- (E_u2 / Te)) * exp (- (E_u1 - E_u2) / Te) = exp (- (E_u1 / Te))"
    unfolding exp_add[symmetric] h_arg_sum ..

  have h_q1_from_q2:
    "oes_1 / k_1 = (oes_2 / k_2) * exp (- (E_u1 - E_u2) / Te)"
  proof -
    have "(oes_2 / k_2) * exp (- (E_u1 - E_u2) / Te)
          = ?C * (exp (- (E_u2 / Te)) * exp (- (E_u1 - E_u2) / Te))"
      unfolding hq2 by (simp only: mult.assoc)
    also have "... = oes_1 / k_1"
      unfolding h_exp_prod hq1 ..
    finally show ?thesis by (rule sym)
  qed

  have hdE_div_pos: "0 < (E_u1 - E_u2) / Te"
    by (rule divide_pos_pos[OF hdE hTe])
  have hexp_dE_lt1: "exp (- (E_u1 - E_u2) / Te) < 1"
    unfolding h_min_div using hdE_div_pos by simp
  have hq1_lt_q2: "oes_1 / k_1 < oes_2 / k_2"
  proof -
    have "(oes_2 / k_2) * exp (- (E_u1 - E_u2) / Te) < (oes_2 / k_2) * 1"
      by (rule mult_strict_left_mono[OF hexp_dE_lt1 hq2_pos])
    then show ?thesis
      unfolding h_q1_from_q2[symmetric] by simp
  qed
  show "0 < oes_1 / k_1 \<and> oes_1 / k_1 < oes_2 / k_2"
    by (rule conjI[OF hq1_pos hq1_lt_q2])

  have hi1_fac: "i1_true = (g_slot * k_slot_ref) * (oes_1 / k_1)"
    unfolding eq_i1
    by (rule pass1_i_red_true_factorization[OF hk_ref hk1_pos])
  have hi2_fac: "i2_true = (g_slot * k_slot_ref) * (oes_2 / k_2)"
    unfolding eq_i2
    by (rule pass1_i_red_true_factorization[OF hk_ref hk2_pos])
  have hG_pos: "0 < g_slot * k_slot_ref"
    by (rule mult_pos_pos[OF hg_slot hk_ref])
  have hi1_pos: "0 < i1_true"
    unfolding hi1_fac by (rule mult_pos_pos[OF hG_pos hq1_pos])
  have hi2_pos: "0 < i2_true"
    unfolding hi2_fac by (rule mult_pos_pos[OF hG_pos hq2_pos])
  have hi1_lt_i2: "i1_true < i2_true"
    unfolding hi1_fac hi2_fac
    by (rule mult_strict_left_mono[OF hq1_lt_q2 hG_pos])
  show "0 < i1_true \<and> i1_true < i2_true"
    by (rule conjI[OF hi1_pos hi1_lt_i2])

  have h_inv_exp:
    "exp (- (E_u1 - E_u2) / Te) * exp ((E_u1 - E_u2) / Te) = 1"
  proof -
    have "exp (- (E_u1 - E_u2) / Te) * exp ((E_u1 - E_u2) / Te)
          = exp ((- (E_u1 - E_u2) / Te) + ((E_u1 - E_u2) / Te))"
      by (rule exp_add[symmetric])
    also have "... = 1"
      unfolding h_min_div by simp
    finally show ?thesis .
  qed
  have h_q2_from_q1:
    "oes_2 / k_2 = exp ((E_u1 - E_u2) / Te) * (oes_1 / k_1)"
  proof -
    have "exp ((E_u1 - E_u2) / Te) * (oes_1 / k_1)
          = (oes_2 / k_2) * (exp (- (E_u1 - E_u2) / Te) * exp ((E_u1 - E_u2) / Te))"
      unfolding h_q1_from_q2
      by (simp only: mult.assoc mult.commute mult.left_commute)
    also have "... = oes_2 / k_2"
      unfolding h_inv_exp by simp
    finally show ?thesis by (rule sym)
  qed
  have hq1_neq: "oes_1 / k_1 \<noteq> 0"
    using hq1_pos by linarith
  show "(oes_2 / k_2) / (oes_1 / k_1) = exp ((E_u1 - E_u2) / Te)"
    unfolding h_q2_from_q1
    by (rule nonzero_mult_div_cancel_right[OF hq1_neq])

  have hi1_neq: "i1_true \<noteq> 0"
    using hi1_pos by linarith
  have h_i2_from_i1:
    "i2_true = exp ((E_u1 - E_u2) / Te) * i1_true"
    unfolding hi1_fac hi2_fac h_q2_from_q1
    by (simp only: mult.assoc mult.commute mult.left_commute)
  show "i2_true / i1_true = exp ((E_u1 - E_u2) / Te)"
    unfolding h_i2_from_i1
    by (rule nonzero_mult_div_cancel_right[OF hi1_neq])

  show "oes_boltzmann_Te (E_u1 - E_u2) (oes_1 / k_1) (oes_2 / k_2) = Te"
    unfolding h_q1_from_q2
    by (rule oes_boltzmann_Te_exact_recovery[OF hdE hTe hq2_pos])

  have hi1_from_i2:
    "i1_true = i2_true * exp (- (E_u1 - E_u2) / Te)"
  proof -
    have "i2_true * exp (- (E_u1 - E_u2) / Te)
          = (g_slot * k_slot_ref) * ((oes_2 / k_2) * exp (- (E_u1 - E_u2) / Te))"
      unfolding hi2_fac by (simp only: mult.assoc)
    also have "... = i1_true"
      unfolding h_q1_from_q2[symmetric] hi1_fac ..
    finally show ?thesis by (rule sym)
  qed
  show h_te_i: "oes_boltzmann_Te (E_u1 - E_u2) i1_true i2_true = Te"
    unfolding hi1_from_i2
    by (rule oes_boltzmann_Te_exact_recovery[OF hdE hTe hi2_pos])
  show "abs (oes_boltzmann_Te (E_u1 - E_u2) i1_true i2_true - Te) = 0"
    unfolding h_te_i by simp
qed

(* --- 4. Millikan-Fowler-Scheitelkalibrierung & Vertex-Endpunkt Kobalt-50C --- *)

lemma millikan_calibrated_peak_recovery:
  fixes I1_target oes_1 oes_2 k_1 k_2 E_u1 E_u2 Te :: real
  assumes hI1_t: "0 < I1_target"
    and hq1_pos: "0 < oes_1 / k_1"
    and hk1: "0 < k_1"
    and hk2: "0 < k_2"
    and h_ratio: "(oes_2 / k_2) / (oes_1 / k_1) = exp ((E_u1 - E_u2) / Te)"
  defines "g_cal \<equiv> I1_target / oes_1"
  shows "0 < g_cal"
    and "pass1_i_red_true g_cal k_1 oes_1 k_1 = I1_target"
    and "pass1_i_red_true g_cal k_1 oes_2 k_2
         = I1_target * exp ((E_u1 - E_u2) / Te)"
proof -
  have hk1_neq: "k_1 \<noteq> 0"
    using hk1 by linarith
  have h_prod_pos: "0 < (oes_1 / k_1) * k_1"
    by (rule mult_pos_pos[OF hq1_pos hk1])
  have h_cancel_k1: "(oes_1 / k_1) * k_1 = oes_1"
    using hk1_neq by (simp add: field_simps)
  have h_oes1_pos: "0 < oes_1"
    using h_prod_pos unfolding h_cancel_k1 .
  have h_oes1_neq: "oes_1 \<noteq> 0"
    using h_oes1_pos by linarith

  show "0 < g_cal"
    unfolding g_cal_def by (rule divide_pos_pos[OF hI1_t h_oes1_pos])

  have "(I1_target / oes_1) * oes_1 = (I1_target * oes_1) / oes_1"
    by (rule times_divide_eq_left)
  also have "... = I1_target"
    by (rule nonzero_mult_div_cancel_right[OF h_oes1_neq])
  finally have h_g_oes1: "g_cal * oes_1 = I1_target"
    unfolding g_cal_def .
  have h_k1_self: "k_1 / k_1 = 1"
    by (rule divide_self[OF hk1_neq])
  show "pass1_i_red_true g_cal k_1 oes_1 k_1 = I1_target"
    unfolding pass1_i_red_true_def h_g_oes1 h_k1_self by simp

  have hq1_neq: "oes_1 / k_1 \<noteq> 0"
    using hq1_pos by linarith
  have h_fac2:
    "pass1_i_red_true g_cal k_1 oes_2 k_2 = (g_cal * k_1) * (oes_2 / k_2)"
    by (rule pass1_i_red_true_factorization[OF hk1 hk2])
  have h_gk1: "g_cal * k_1 = I1_target / (oes_1 / k_1)"
    unfolding g_cal_def using h_oes1_neq hk1_neq hq1_neq
    by (simp add: field_simps)
  have "(I1_target / (oes_1 / k_1)) * (oes_2 / k_2)
        = (I1_target * (oes_2 / k_2)) / (oes_1 / k_1)"
    by (rule times_divide_eq_left)
  also have "... = I1_target * ((oes_2 / k_2) / (oes_1 / k_1))"
    by (rule times_divide_eq_right[symmetric])
  also have "... = I1_target * exp ((E_u1 - E_u2) / Te)"
    unfolding h_ratio ..
  finally show "pass1_i_red_true g_cal k_1 oes_2 k_2
                = I1_target * exp ((E_u1 - E_u2) / Te)"
    unfolding h_fac2 h_gk1 .
qed

record oes_driftfrei_register =
  odr_n_emit     :: real
  odr_ne_curr    :: real
  odr_c_cor      :: real
  odr_gaunt_P    :: real
  odr_I1_5s      :: real
  odr_I2_5s      :: real
  odr_tau_opt322 :: real
  odr_tau_opt459 :: real

record vertex_oes_driftfrei_ausgabe =
  out_delta_E_eV    :: real
  out_Te_5s_eV      :: real
  out_I1_corona_5s  :: real
  out_I2_corona_5s  :: real
  out_Te_rec_corona :: real
  out_err_corona_eV :: real
  out_I1_plte_5s    :: real
  out_I2_plte_5s    :: real
  out_Te_rec_plte   :: real
  out_err_plte_eV   :: real

definition reg_oes_driftfrei_kobalt_50c :: oes_driftfrei_register where
  "reg_oes_driftfrei_kobalt_50c = \<lparr>
     odr_n_emit     = 1000000000000,
     odr_ne_curr    = 10000000000000000,
     odr_c_cor      = 32 / 100000000000000,
     odr_gaunt_P    = 3 / 20,
     odr_I1_5s      = 43 / 20,
     odr_I2_5s      = 45 / 4,
     odr_tau_opt322 = 7 / 2,
     odr_tau_opt459 = 9 / 5 \<rparr>"

definition eval_vertex_oes_driftfrei ::
  "oes_driftfrei_register \<Rightarrow> vertex_oes_driftfrei_ausgabe"
where
  "eval_vertex_oes_driftfrei reg =
     (let dE      = ir_E_u1_322_eV - ir_E_u2_459_eV;
          te5     = oes_boltzmann_Te dE (odr_I1_5s reg) (odr_I2_5s reg);
          nem     = odr_n_emit reg;
          nec     = odr_ne_curr reg;
          cc      = odr_c_cor reg;
          gp      = odr_gaunt_P reg;
          t1      = odr_tau_opt322 reg;
          t2      = odr_tau_opt459 reg;
          raw1_c  = spintronic_oes_raw_line False nem nec cc gp te5
                      ir_E_u1_322_eV 10 12 (97 / 1000) 52000000 t1;
          raw2_c  = spintronic_oes_raw_line False nem nec cc gp te5
                      ir_E_u2_459_eV 10 10 (65 / 1000) 21000000 t2;
          k1_c    = spintronic_oes_k_atom False ir_E_u1_322_eV 10 12 (97 / 1000) 52000000 t1;
          k2_c    = spintronic_oes_k_atom False ir_E_u2_459_eV 10 10 (65 / 1000) 21000000 t2;
          g_c     = (odr_I1_5s reg) / raw1_c;
          i1_c    = pass1_i_red_true g_c k1_c raw1_c k1_c;
          i2_c    = pass1_i_red_true g_c k1_c raw2_c k2_c;
          te_c    = oes_boltzmann_Te dE i1_c i2_c;
          raw1_p  = spintronic_oes_raw_line True nem nec cc gp te5
                      ir_E_u1_322_eV 10 12 (97 / 1000) 52000000 t1;
          raw2_p  = spintronic_oes_raw_line True nem nec cc gp te5
                      ir_E_u2_459_eV 10 10 (65 / 1000) 21000000 t2;
          k1_p    = spintronic_oes_k_atom True ir_E_u1_322_eV 10 12 (97 / 1000) 52000000 t1;
          k2_p    = spintronic_oes_k_atom True ir_E_u2_459_eV 10 10 (65 / 1000) 21000000 t2;
          g_p     = (odr_I1_5s reg) / raw1_p;
          i1_p    = pass1_i_red_true g_p k1_p raw1_p k1_p;
          i2_p    = pass1_i_red_true g_p k1_p raw2_p k2_p;
          te_p    = oes_boltzmann_Te dE i1_p i2_p
      in \<lparr>
         out_delta_E_eV    = dE,
         out_Te_5s_eV      = te5,
         out_I1_corona_5s  = i1_c,
         out_I2_corona_5s  = i2_c,
         out_Te_rec_corona = te_c,
         out_err_corona_eV = abs (te_c - te5),
         out_I1_plte_5s    = i1_p,
         out_I2_plte_5s    = i2_p,
         out_Te_rec_plte   = te_p,
         out_err_plte_eV   = abs (te_p - te5) \<rparr>)"

definition TOOL_ID :: string where
  "TOOL_ID = ''vertex_oes_boltzmann_driftfrei_kobalt_50c''"

definition INPUT_VARS :: oes_driftfrei_register where
  "INPUT_VARS = reg_oes_driftfrei_kobalt_50c"

definition OUTPUT_CERT :: vertex_oes_driftfrei_ausgabe where
  "OUTPUT_CERT = eval_vertex_oes_driftfrei INPUT_VARS"

lemma kobalt_50c_te5s_bounds_and_exp:
  defines "te5 \<equiv> oes_boltzmann_Te (3 / 2) (43 / 20) (45 / 4)"
  shows "3 / 25 < te5"
    and "(43 / 20) * exp ((3 / 2) / te5) = 45 / 4"
proof -
  have h_rat_eq: "(45 / 4 :: real) / (43 / 20) = 225 / 43"
    by simp
  have h_pos: "(0 :: real) < 225 / 43"
    by simp
  have h_gt1: "(1 :: real) < 225 / 43"
    by simp
  have h_ln_pos: "0 < ln (225 / 43 :: real)"
    using h_pos h_gt1 by simp
  have h_ln_nn: "0 \<le> ln (225 / 43 :: real)"
    using h_ln_pos by linarith
  have h_ln_neq: "ln (225 / 43 :: real) \<noteq> 0"
    using h_ln_pos by linarith
  have h_te5_eq: "te5 = (3 / 2) / ln (225 / 43 :: real)"
    unfolding te5_def oes_boltzmann_Te_def h_rat_eq ..

  have h_ln_ub: "ln (225 / 43 :: real) \<le> 225 / 43 - 1"
    by (rule ln_le_minus_one[OF h_pos])
  have h_c_nn: "(0 :: real) \<le> 129 / 364"
    by simp
  have h_mul_ub:
    "(129 / 364 :: real) * ln (225 / 43 :: real) \<le> (129 / 364) * (225 / 43 - 1)"
    by (rule mult_left_mono[OF h_ln_ub h_c_nn])
  have h_rhs_32: "(129 / 364 :: real) * (225 / 43 - 1) = 3 / 2"
    by simp
  have h_prod_le: "(129 / 364 :: real) * ln (225 / 43 :: real) \<le> 3 / 2"
    using h_mul_ub unfolding h_rhs_32 .
  have h_div_step:
    "((129 / 364 :: real) * ln (225 / 43 :: real)) / ln (225 / 43 :: real)
     \<le> (3 / 2) / ln (225 / 43 :: real)"
    by (rule divide_right_mono[OF h_prod_le h_ln_nn])
  have h_cancel_ln:
    "((129 / 364 :: real) * ln (225 / 43 :: real)) / ln (225 / 43 :: real) = 129 / 364"
    by (rule nonzero_mult_div_cancel_right[OF h_ln_neq])
  have h_te_lb: "(129 / 364 :: real) \<le> (3 / 2) / ln (225 / 43 :: real)"
    using h_div_step unfolding h_cancel_ln .
  have h_12_lt: "(3 / 25 :: real) < 129 / 364"
    by simp
  show "3 / 25 < te5"
    unfolding h_te5_eq by (rule less_le_trans[OF h_12_lt h_te_lb])

  have h_div_ln: "(3 / 2) / te5 = ln (225 / 43 :: real)"
    unfolding h_te5_eq using h_ln_neq by (simp add: field_simps)
  have h_exp_ln: "exp (ln (225 / 43 :: real)) = 225 / 43"
    using h_pos by simp
  show "(43 / 20) * exp ((3 / 2) / te5) = 45 / 4"
    unfolding h_div_ln h_exp_ln by simp
qed

theorem execute_task:
  shows "out_delta_E_eV OUTPUT_CERT = 3 / 2"
    and "3 / 25 < out_Te_5s_eV OUTPUT_CERT"
    and "out_I1_corona_5s OUTPUT_CERT = 43 / 20"
    and "out_I2_corona_5s OUTPUT_CERT = 45 / 4"
    and "out_I1_plte_5s OUTPUT_CERT = 43 / 20"
    and "out_I2_plte_5s OUTPUT_CERT = 45 / 4"
    and "out_Te_rec_corona OUTPUT_CERT = out_Te_5s_eV OUTPUT_CERT"
    and "out_Te_rec_plte OUTPUT_CERT = out_Te_5s_eV OUTPUT_CERT"
    and "out_err_corona_eV OUTPUT_CERT = 0 \<and> out_err_corona_eV OUTPUT_CERT < 1 / 1000000000000"
    and "out_err_plte_eV OUTPUT_CERT = 0 \<and> out_err_plte_eV OUTPUT_CERT < 1 / 1000000000000"
proof -
  let ?te5 = "oes_boltzmann_Te (3 / 2) (43 / 20) (45 / 4)"
  let ?nem = "1000000000000 :: real"
  let ?nec = "10000000000000000 :: real"
  let ?cc  = "32 / 100000000000000 :: real"
  let ?gp  = "3 / 20 :: real"
  let ?t1  = "7 / 2 :: real"
  let ?t2  = "9 / 5 :: real"

  have hdE_eq: "ir_E_u1_322_eV - ir_E_u2_459_eV = 3 / 2"
    using ir_boltzmann_energy_gap_exact(1)
    unfolding ir_delta_E_boltzmann_eV_def .

  show "out_delta_E_eV OUTPUT_CERT = 3 / 2"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_oes_driftfrei_def
              reg_oes_driftfrei_kobalt_50c_def Let_def
    by (simp only: hdE_eq oes_driftfrei_register.simps vertex_oes_driftfrei_ausgabe.simps)

  have h_ign: "3 / 25 < ?te5"
    by (rule kobalt_50c_te5s_bounds_and_exp(1))
  have h_exp5: "(43 / 20) * exp ((3 / 2) / ?te5) = 45 / 4"
    by (rule kobalt_50c_te5s_bounds_and_exp(2))

  have sel_te5: "out_Te_5s_eV OUTPUT_CERT = ?te5"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_oes_driftfrei_def
              reg_oes_driftfrei_kobalt_50c_def Let_def
    by (simp only: hdE_eq oes_driftfrei_register.simps vertex_oes_driftfrei_ausgabe.simps)
  show "3 / 25 < out_Te_5s_eV OUTPUT_CERT"
    unfolding sel_te5 by (rule h_ign)

  have hTe: "0 < ?te5"
    by (rule ir_ignited_pulse_no_clipping(1)[OF h_ign])
  have h_nc1: "ir_E_u1_322_eV \<le> 50 * ?te5"
    by (rule ir_ignited_pulse_no_clipping(2)[OF h_ign])
  have hEu2: "0 < ir_E_u2_459_eV"
    by (rule ir_boltzmann_energy_gap_exact(2))
  have hEu_lt: "ir_E_u2_459_eV < ir_E_u1_322_eV"
    by (rule ir_boltzmann_energy_gap_exact(3))
  have hEu1: "0 < ir_E_u1_322_eV"
    using hEu2 hEu_lt by linarith

  have hnem: "0 < ?nem" by simp
  have hnec: "0 < ?nec" by simp
  have hcc: "0 < ?cc" by simp
  have hgp: "0 < ?gp" by simp
  have hg0: "(0 :: real) < 10" by simp
  have hgu1: "(0 :: real) < 12" by simp
  have hgu2: "(0 :: real) < 10" by simp
  have hflu1: "(0 :: real) < 97 / 1000" by simp
  have hflu2: "(0 :: real) < 65 / 1000" by simp
  have hA1: "(0 :: real) < 52000000" by simp
  have hA2: "(0 :: real) < 21000000" by simp
  have ht1: "0 \<le> ?t1" by simp
  have ht2: "0 \<le> ?t2" by simp
  have hI1t: "(0 :: real) < 43 / 20" by simp

  (* --- Zweig A: Corona-Regime (plte = False) --- *)
  let ?raw1_c = "spintronic_oes_raw_line False ?nem ?nec ?cc ?gp ?te5
                   ir_E_u1_322_eV 10 12 (97 / 1000) 52000000 ?t1"
  let ?raw2_c = "spintronic_oes_raw_line False ?nem ?nec ?cc ?gp ?te5
                   ir_E_u2_459_eV 10 10 (65 / 1000) 21000000 ?t2"
  let ?k1_c   = "spintronic_oes_k_atom False ir_E_u1_322_eV 10 12 (97 / 1000) 52000000 ?t1"
  let ?k2_c   = "spintronic_oes_k_atom False ir_E_u2_459_eV 10 10 (65 / 1000) 21000000 ?t2"
  let ?g_c    = "(43 / 20) / ?raw1_c"

  have hk1_c: "0 < ?k1_c"
    by (rule spintronic_oes_k_atom_pos[OF hEu1 hg0 hgu1 hflu1 hA1 ht1])
  have hk2_c: "0 < ?k2_c"
    by (rule spintronic_oes_k_atom_pos[OF hEu2 hg0 hgu2 hflu2 hA2 ht2])
  have hq1_c_bounds: "0 < ?raw1_c / ?k1_c \<and> ?raw1_c / ?k1_c < ?raw2_c / ?k2_c"
    by (rule spintronic_driftfree_boltzmann_identity(1)[OF
          hnem hnec hcc hgp hTe h_nc1 hEu2 hEu_lt
          hg0 hgu1 hgu2 hflu1 hflu2 hA1 hA2 ht1 ht2 hI1t hk1_c])
  have hq1_c_pos: "0 < ?raw1_c / ?k1_c"
    by (rule conjunct1[OF hq1_c_bounds])
  have hrat_c: "(?raw2_c / ?k2_c) / (?raw1_c / ?k1_c)
                = exp ((ir_E_u1_322_eV - ir_E_u2_459_eV) / ?te5)"
    by (rule spintronic_driftfree_boltzmann_identity(3)[OF
          hnem hnec hcc hgp hTe h_nc1 hEu2 hEu_lt
          hg0 hgu1 hgu2 hflu1 hflu2 hA1 hA2 ht1 ht2 hI1t hk1_c])

  have hg_c_pos: "0 < ?g_c"
    by (rule millikan_calibrated_peak_recovery(1)[OF hI1t hq1_c_pos hk1_c hk2_c hrat_c])
  have hi1_c_eq: "pass1_i_red_true ?g_c ?k1_c ?raw1_c ?k1_c = 43 / 20"
    by (rule millikan_calibrated_peak_recovery(2)[OF hI1t hq1_c_pos hk1_c hk2_c hrat_c])
  have hi2_c_raw:
    "pass1_i_red_true ?g_c ?k1_c ?raw2_c ?k2_c
     = (43 / 20) * exp ((ir_E_u1_322_eV - ir_E_u2_459_eV) / ?te5)"
    by (rule millikan_calibrated_peak_recovery(3)[OF hI1t hq1_c_pos hk1_c hk2_c hrat_c])
  have hi2_c_eq: "pass1_i_red_true ?g_c ?k1_c ?raw2_c ?k2_c = 45 / 4"
    using hi2_c_raw unfolding hdE_eq h_exp5 .
  have hte_c_eq:
    "oes_boltzmann_Te (ir_E_u1_322_eV - ir_E_u2_459_eV)
       (pass1_i_red_true ?g_c ?k1_c ?raw1_c ?k1_c)
       (pass1_i_red_true ?g_c ?k1_c ?raw2_c ?k2_c) = ?te5"
    by (rule spintronic_driftfree_boltzmann_identity(6)[OF
          hnem hnec hcc hgp hTe h_nc1 hEu2 hEu_lt
          hg0 hgu1 hgu2 hflu1 hflu2 hA1 hA2 ht1 ht2 hg_c_pos hk1_c])

  (* --- Zweig B: pLTE-Regime (plte = True) --- *)
  let ?raw1_p = "spintronic_oes_raw_line True ?nem ?nec ?cc ?gp ?te5
                   ir_E_u1_322_eV 10 12 (97 / 1000) 52000000 ?t1"
  let ?raw2_p = "spintronic_oes_raw_line True ?nem ?nec ?cc ?gp ?te5
                   ir_E_u2_459_eV 10 10 (65 / 1000) 21000000 ?t2"
  let ?k1_p   = "spintronic_oes_k_atom True ir_E_u1_322_eV 10 12 (97 / 1000) 52000000 ?t1"
  let ?k2_p   = "spintronic_oes_k_atom True ir_E_u2_459_eV 10 10 (65 / 1000) 21000000 ?t2"
  let ?g_p    = "(43 / 20) / ?raw1_p"

  have hk1_p: "0 < ?k1_p"
    by (rule spintronic_oes_k_atom_pos[OF hEu1 hg0 hgu1 hflu1 hA1 ht1])
  have hk2_p: "0 < ?k2_p"
    by (rule spintronic_oes_k_atom_pos[OF hEu2 hg0 hgu2 hflu2 hA2 ht2])
  have hq1_p_bounds: "0 < ?raw1_p / ?k1_p \<and> ?raw1_p / ?k1_p < ?raw2_p / ?k2_p"
    by (rule spintronic_driftfree_boltzmann_identity(1)[OF
          hnem hnec hcc hgp hTe h_nc1 hEu2 hEu_lt
          hg0 hgu1 hgu2 hflu1 hflu2 hA1 hA2 ht1 ht2 hI1t hk1_p])
  have hq1_p_pos: "0 < ?raw1_p / ?k1_p"
    by (rule conjunct1[OF hq1_p_bounds])
  have hrat_p: "(?raw2_p / ?k2_p) / (?raw1_p / ?k1_p)
                = exp ((ir_E_u1_322_eV - ir_E_u2_459_eV) / ?te5)"
    by (rule spintronic_driftfree_boltzmann_identity(3)[OF
          hnem hnec hcc hgp hTe h_nc1 hEu2 hEu_lt
          hg0 hgu1 hgu2 hflu1 hflu2 hA1 hA2 ht1 ht2 hI1t hk1_p])

  have hg_p_pos: "0 < ?g_p"
    by (rule millikan_calibrated_peak_recovery(1)[OF hI1t hq1_p_pos hk1_p hk2_p hrat_p])
  have hi1_p_eq: "pass1_i_red_true ?g_p ?k1_p ?raw1_p ?k1_p = 43 / 20"
    by (rule millikan_calibrated_peak_recovery(2)[OF hI1t hq1_p_pos hk1_p hk2_p hrat_p])
  have hi2_p_raw:
    "pass1_i_red_true ?g_p ?k1_p ?raw2_p ?k2_p
     = (43 / 20) * exp ((ir_E_u1_322_eV - ir_E_u2_459_eV) / ?te5)"
    by (rule millikan_calibrated_peak_recovery(3)[OF hI1t hq1_p_pos hk1_p hk2_p hrat_p])
  have hi2_p_eq: "pass1_i_red_true ?g_p ?k1_p ?raw2_p ?k2_p = 45 / 4"
    using hi2_p_raw unfolding hdE_eq h_exp5 .
  have hte_p_eq:
    "oes_boltzmann_Te (ir_E_u1_322_eV - ir_E_u2_459_eV)
       (pass1_i_red_true ?g_p ?k1_p ?raw1_p ?k1_p)
       (pass1_i_red_true ?g_p ?k1_p ?raw2_p ?k2_p) = ?te5"
    by (rule spintronic_driftfree_boltzmann_identity(6)[OF
          hnem hnec hcc hgp hTe h_nc1 hEu2 hEu_lt
          hg0 hgu1 hgu2 hflu1 hflu2 hA1 hA2 ht1 ht2 hg_p_pos hk1_p])

  (* --- Selektor-Entfaltung auf OUTPUT_CERT --- *)
  have sel_i1c: "out_I1_corona_5s OUTPUT_CERT = pass1_i_red_true ?g_c ?k1_c ?raw1_c ?k1_c"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_oes_driftfrei_def
              reg_oes_driftfrei_kobalt_50c_def Let_def
    by (simp only: hdE_eq oes_driftfrei_register.simps vertex_oes_driftfrei_ausgabe.simps)
  have sel_i2c: "out_I2_corona_5s OUTPUT_CERT = pass1_i_red_true ?g_c ?k1_c ?raw2_c ?k2_c"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_oes_driftfrei_def
              reg_oes_driftfrei_kobalt_50c_def Let_def
    by (simp only: hdE_eq oes_driftfrei_register.simps vertex_oes_driftfrei_ausgabe.simps)
  have sel_i1p: "out_I1_plte_5s OUTPUT_CERT = pass1_i_red_true ?g_p ?k1_p ?raw1_p ?k1_p"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_oes_driftfrei_def
              reg_oes_driftfrei_kobalt_50c_def Let_def
    by (simp only: hdE_eq oes_driftfrei_register.simps vertex_oes_driftfrei_ausgabe.simps)
  have sel_i2p: "out_I2_plte_5s OUTPUT_CERT = pass1_i_red_true ?g_p ?k1_p ?raw2_p ?k2_p"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_oes_driftfrei_def
              reg_oes_driftfrei_kobalt_50c_def Let_def
    by (simp only: hdE_eq oes_driftfrei_register.simps vertex_oes_driftfrei_ausgabe.simps)

  show "out_I1_corona_5s OUTPUT_CERT = 43 / 20"
    unfolding sel_i1c by (rule hi1_c_eq)
  show "out_I2_corona_5s OUTPUT_CERT = 45 / 4"
    unfolding sel_i2c by (rule hi2_c_eq)
  show "out_I1_plte_5s OUTPUT_CERT = 43 / 20"
    unfolding sel_i1p by (rule hi1_p_eq)
  show "out_I2_plte_5s OUTPUT_CERT = 45 / 4"
    unfolding sel_i2p by (rule hi2_p_eq)

  have sel_tec:
    "out_Te_rec_corona OUTPUT_CERT
     = oes_boltzmann_Te (ir_E_u1_322_eV - ir_E_u2_459_eV)
         (pass1_i_red_true ?g_c ?k1_c ?raw1_c ?k1_c)
         (pass1_i_red_true ?g_c ?k1_c ?raw2_c ?k2_c)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_oes_driftfrei_def
              reg_oes_driftfrei_kobalt_50c_def Let_def
    by (simp only: hdE_eq oes_driftfrei_register.simps vertex_oes_driftfrei_ausgabe.simps)
  have sel_tep:
    "out_Te_rec_plte OUTPUT_CERT
     = oes_boltzmann_Te (ir_E_u1_322_eV - ir_E_u2_459_eV)
         (pass1_i_red_true ?g_p ?k1_p ?raw1_p ?k1_p)
         (pass1_i_red_true ?g_p ?k1_p ?raw2_p ?k2_p)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_oes_driftfrei_def
              reg_oes_driftfrei_kobalt_50c_def Let_def
    by (simp only: hdE_eq oes_driftfrei_register.simps vertex_oes_driftfrei_ausgabe.simps)

  show h_rec_c: "out_Te_rec_corona OUTPUT_CERT = out_Te_5s_eV OUTPUT_CERT"
    using sel_tec hte_c_eq sel_te5 by simp
  show h_rec_p: "out_Te_rec_plte OUTPUT_CERT = out_Te_5s_eV OUTPUT_CERT"
    using sel_tep hte_p_eq sel_te5 by simp

  have sel_errc:
    "out_err_corona_eV OUTPUT_CERT
     = abs (out_Te_rec_corona OUTPUT_CERT - out_Te_5s_eV OUTPUT_CERT)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_oes_driftfrei_def
              reg_oes_driftfrei_kobalt_50c_def Let_def
    by (simp only: oes_driftfrei_register.simps vertex_oes_driftfrei_ausgabe.simps)
  have sel_errp:
    "out_err_plte_eV OUTPUT_CERT
     = abs (out_Te_rec_plte OUTPUT_CERT - out_Te_5s_eV OUTPUT_CERT)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_oes_driftfrei_def
              reg_oes_driftfrei_kobalt_50c_def Let_def
    by (simp only: oes_driftfrei_register.simps vertex_oes_driftfrei_ausgabe.simps)

  show "out_err_corona_eV OUTPUT_CERT = 0 \<and> out_err_corona_eV OUTPUT_CERT < 1 / 1000000000000"
    unfolding sel_errc h_rec_c by simp
  show "out_err_plte_eV OUTPUT_CERT = 0 \<and> out_err_plte_eV OUTPUT_CERT < 1 / 1000000000000"
    unfolding sel_errp h_rec_p by simp
qed

end
