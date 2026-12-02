theory Werte_Uebergabe_OES_Kryo_80K
  imports Chiral_Magneto_Suite.Spintronic_Sammeltheorie
begin

(* =========================================================================
   SCHICHT 2 (SUBSLOT OES_KRYO_80K): RATIONALE ZWEI-LINIEN-OES-UEBERGABE
   Betriebspunkt: Supraleiter-Bilayer im Kryo-Modus (T_center = 80 K < Tc = 92 K)
   Linie 1: Ir I 322.08 nm (E_u1 = 4.20 eV) | Linie 2: Ir I 459.20 nm (E_u2 = 2.70 eV)
   Energiedifferenz delta_E = 3 / 2 eV, Pulsmaximum tau_puls = 5.0 s (Te ~ 0.917 eV)
   ========================================================================= *)

definition c0_oes_kryo_80k :: real where "c0_oes_kryo_80k = 153387 / 12800"
definition c1_oes_kryo_80k :: real where "c1_oes_kryo_80k = 16497 / 20000"
definition c2_oes_kryo_80k :: real where "c2_oes_kryo_80k = - (1671 / 40000)"
definition eps_oes_kryo_80k :: real where "eps_oes_kryo_80k = 1579 / 12800"

definition delta_E_ir_kryo :: real where "delta_E_ir_kryo = 3 / 2"
definition I1_lp_kryo_80k :: real where "I1_lp_kryo_80k = 87 / 50"
definition I2_lp_kryo_80k :: real where "I2_lp_kryo_80k = 893 / 100"
definition I1_min_kryo_80k :: real where "I1_min_kryo_80k = 8 / 5"
definition I2_max_kryo_80k :: real where "I2_max_kryo_80k = 91 / 10"

definition reg_oes_kryo_80k :: lp_kalib_register where
  "reg_oes_kryo_80k = \<lparr>
     reg_c0  = c0_oes_kryo_80k,
     reg_c1  = c1_oes_kryo_80k,
     reg_c2  = c2_oes_kryo_80k,
     reg_eps = eps_oes_kryo_80k \<rparr>"

(* 1. Exakte 4-Punkt-Farkas-Optimalitaet fuer das Driftband eps_oes_kryo_80k *)
lemma oes_kryo_80k_farkas_minimax_optimal:
  fixes c0 c1 c2 eps :: real
  assumes hf0: "0 \<le> lp_row_slack (- 1) 0 0 (- (593 / 50)) c0 c1 c2 eps"
    and hf1: "0 \<le> lp_row_slack 1 (3 / 2) (9 / 4) (53 / 4) c0 c1 c2 eps"
    and hf2: "0 \<le> lp_row_slack (- 1) (- 2) (- 4) (- (66713 / 5000)) c0 c1 c2 eps"
    and hf3: "0 \<le> lp_row_slack 1 (25 / 2) (625 / 4) (1589 / 100) c0 c1 c2 eps"
  shows "eps_oes_kryo_80k \<le> eps"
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
     + (1 / 352) * (1589 / 100) = eps_oes_kryo_80k"
    unfolding eps_oes_kryo_80k_def by simp
  show ?thesis
    using h_dual unfolding h_eq .
qed

(* 2. Drift-Fortpflanzungsschranken fuer das Kryo-Linienpaar (I1_lp = 87/50, I2_lp = 893/100) *)
lemma oes_kryo_80k_boltzmann_interval_guards:
  shows "0 < delta_E_ir_kryo"
    and "0 < I1_min_kryo_80k"
    and "I1_min_kryo_80k \<le> I1_lp_kryo_80k - eps_oes_kryo_80k"
    and "I1_min_kryo_80k \<le> I1_lp_kryo_80k"
    and "I1_lp_kryo_80k < I2_lp_kryo_80k"
    and "I2_lp_kryo_80k + eps_oes_kryo_80k \<le> I2_max_kryo_80k"
    and "I2_lp_kryo_80k \<le> I2_max_kryo_80k"
  unfolding delta_E_ir_kryo_def I1_lp_kryo_80k_def I2_lp_kryo_80k_def
            I1_min_kryo_80k_def I2_max_kryo_80k_def eps_oes_kryo_80k_def
  by simp_all

(* 3. Reine Complex_Main-Untergrenze fuer die heisse Plasma-Randschicht ueber 80 K (Te_min >= 8/25 eV) *)
lemma oes_kryo_80k_live_sheath_hot:
  "(80 :: real) < 11604 * ((3 / 2) / ln ((91 / 10) / (8 / 5)))"
proof -
  have h_pos: "(0 :: real) < 91 / 16" by simp
  have h_gt1: "(1 :: real) < 91 / 16" by simp
  have h_ln_pos: "0 < ln (91 / 16 :: real)"
    using h_pos h_gt1 by simp
  have h_ln_ub: "ln (91 / 16 :: real) \<le> 91 / 16 - 1"
    by (rule ln_le_minus_one[OF h_pos])
  have h_te_lb: "(8 / 25 :: real) \<le> (3 / 2) / ln (91 / 16 :: real)"
    using h_ln_pos h_ln_ub by (simp add: field_simps, (linarith+)?)
  have h_scale: "(11604 :: real) * (8 / 25) \<le> 11604 * ((3 / 2) / ln (91 / 16 :: real))"
    by (rule mult_left_mono[OF h_te_lb], simp)
  have h_80: "(80 :: real) < 11604 * (8 / 25)" by simp
  have h_main: "(80 :: real) < 11604 * ((3 / 2) / ln (91 / 16 :: real))"
    by (rule less_le_trans[OF h_80 h_scale])
  thus ?thesis by simp
qed

end