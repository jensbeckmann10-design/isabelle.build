theory Werte_Uebergabe_OES_Kobalt_50C
  imports Chiral_Magneto_Suite.Spintronic_Sammeltheorie
begin

(* =========================================================================
   SCHICHT 2 (SUBSLOT OES_KOBALT_50C): RATIONALE ZWEI-LINIEN-OES-UEBERGABE
   Linie 1: Ir I 322.08 nm (E_u1 = 4.20 eV) | Linie 2: Ir I 459.20 nm (E_u2 = 2.70 eV)
   Energiedifferenz delta_E = 3 / 2 eV, Pulsmaximum k = 14 (tau_puls = 5.0 s)
   ========================================================================= *)

definition c0_oes_kobalt_50c :: real where "c0_oes_kobalt_50c = 153387 / 12800"
definition c1_oes_kobalt_50c :: real where "c1_oes_kobalt_50c = 16497 / 20000"
definition c2_oes_kobalt_50c :: real where "c2_oes_kobalt_50c = - (1671 / 40000)"
definition eps_oes_kobalt_50c :: real where "eps_oes_kobalt_50c = 1579 / 12800"

definition delta_E_ir_pair :: real where "delta_E_ir_pair = 3 / 2"
definition I1_lp_kobalt_50c :: real where "I1_lp_kobalt_50c = 43 / 20"
definition I2_lp_kobalt_50c :: real where "I2_lp_kobalt_50c = 45 / 4"
definition I1_min_kobalt_50c :: real where "I1_min_kobalt_50c = 2"
definition I2_max_kobalt_50c :: real where "I2_max_kobalt_50c = 23 / 2"

definition reg_oes_kobalt_50c :: lp_kalib_register where
  "reg_oes_kobalt_50c = \<lparr>
     reg_c0  = c0_oes_kobalt_50c,
     reg_c1  = c1_oes_kobalt_50c,
     reg_c2  = c2_oes_kobalt_50c,
     reg_eps = eps_oes_kobalt_50c \<rparr>"

(* 1. Primal-Zulaessigkeit ueber alle 29 Zeitpunkte (Vorlauf, 10-s-Puls, Nachlauf) *)
lemma oes_kobalt_50c_primal_37rows:
  shows "(593 / 50) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c 0 \<le> eps_oes_kobalt_50c"
    and "- eps_oes_kobalt_50c \<le> (593 / 50) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c 0"
    and "(1233 / 100) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c (1 / 2) \<le> eps_oes_kobalt_50c"
    and "- eps_oes_kobalt_50c \<le> (1233 / 100) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c (1 / 2)"
    and "(321 / 25) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c 1 \<le> eps_oes_kobalt_50c"
    and "- eps_oes_kobalt_50c \<le> (321 / 25) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c 1"
    and "(53 / 4) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c (3 / 2) \<le> eps_oes_kobalt_50c"
    and "- eps_oes_kobalt_50c \<le> (53 / 4) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c (3 / 2)"
    and "0 \<le> (66713 / 5000) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c 2 + eps_oes_kobalt_50c"
    and "0 \<le> (140943 / 10000) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c (5 / 2) + eps_oes_kobalt_50c"
    and "0 \<le> (74687 / 5000) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c 3 + eps_oes_kobalt_50c"
    and "0 \<le> (7983 / 500) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c (7 / 2) + eps_oes_kobalt_50c"
    and "0 \<le> (166789 / 10000) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c 4 + eps_oes_kobalt_50c"
    and "0 \<le> (172479 / 10000) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c (9 / 2) + eps_oes_kobalt_50c"
    and "0 \<le> (172517 / 10000) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c 5 + eps_oes_kobalt_50c"
    and "0 \<le> (170213 / 10000) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c (11 / 2) + eps_oes_kobalt_50c"
    and "0 \<le> (164241 / 10000) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c 6 + eps_oes_kobalt_50c"
    and "0 \<le> (160469 / 10000) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c (13 / 2) + eps_oes_kobalt_50c"
    and "0 \<le> (15751 / 1000) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c 7 + eps_oes_kobalt_50c"
    and "0 \<le> (161439 / 10000) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c (15 / 2) + eps_oes_kobalt_50c"
    and "0 \<le> (168827 / 10000) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c 8 + eps_oes_kobalt_50c"
    and "0 \<le> (87671 / 5000) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c (17 / 2) + eps_oes_kobalt_50c"
    and "0 \<le> (183213 / 10000) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c 9 + eps_oes_kobalt_50c"
    and "0 \<le> (92457 / 5000) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c (19 / 2) + eps_oes_kobalt_50c"
    and "0 \<le> (182701 / 10000) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c 10 + eps_oes_kobalt_50c"
    and "0 \<le> (10964 / 625) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c (21 / 2) + eps_oes_kobalt_50c"
    and "0 \<le> (169077 / 10000) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c 11 + eps_oes_kobalt_50c"
    and "0 \<le> (32469 / 2000) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c (23 / 2) + eps_oes_kobalt_50c"
    and "0 \<le> (39767 / 2500) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c 12 + eps_oes_kobalt_50c"
    and "(1589 / 100) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c (25 / 2) \<le> eps_oes_kobalt_50c"
    and "- eps_oes_kobalt_50c \<le> (1589 / 100) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c (25 / 2)"
    and "(1571 / 100) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c 13 \<le> eps_oes_kobalt_50c"
    and "- eps_oes_kobalt_50c \<le> (1571 / 100) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c 13"
    and "(773 / 50) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c (27 / 2) \<le> eps_oes_kobalt_50c"
    and "- eps_oes_kobalt_50c \<le> (773 / 50) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c (27 / 2)"
    and "(761 / 50) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c 14 \<le> eps_oes_kobalt_50c"
    and "- eps_oes_kobalt_50c \<le> (761 / 50) - drift_poly c0_oes_kobalt_50c c1_oes_kobalt_50c c2_oes_kobalt_50c 14"
  unfolding drift_poly_def c0_oes_kobalt_50c_def c1_oes_kobalt_50c_def
            c2_oes_kobalt_50c_def eps_oes_kobalt_50c_def
  by (simp_all add: power2_eq_square)

(* 2. Drift-Fortpflanzungsschranken fuer das Linienpaar (I1_lp = 43/20, I2_lp = 45/4) *)
lemma oes_kobalt_50c_boltzmann_interval_guards:
  shows "0 < delta_E_ir_pair"
    and "0 < I1_min_kobalt_50c"
    and "I1_min_kobalt_50c \<le> I1_lp_kobalt_50c - eps_oes_kobalt_50c"
    and "I1_min_kobalt_50c \<le> I1_lp_kobalt_50c"
    and "I1_lp_kobalt_50c < I2_lp_kobalt_50c"
    and "I2_lp_kobalt_50c + eps_oes_kobalt_50c \<le> I2_max_kobalt_50c"
    and "I2_lp_kobalt_50c \<le> I2_max_kobalt_50c"
  unfolding delta_E_ir_pair_def I1_lp_kobalt_50c_def I2_lp_kobalt_50c_def
            I1_min_kobalt_50c_def I2_max_kobalt_50c_def eps_oes_kobalt_50c_def
  by simp_all

(* 3. Reine Complex_Main-Untergrenze fuer die heisse Plasma-Randschicht (Te_min > 6/19 eV) *)
lemma oes_kobalt_50c_live_sheath_hot:
  "(350 :: real) < 11604 * ((3 / 2) / ln ((23 / 2) / 2))"
proof -
  have h_pos: "(0 :: real) < 23 / 4" by simp
  have h_gt1: "(1 :: real) < 23 / 4" by simp
  have h_ln_pos: "0 < ln (23 / 4 :: real)"
    using h_pos h_gt1 by simp
  have h_ln_ub: "ln (23 / 4 :: real) \<le> 23 / 4 - 1"
    by (rule ln_le_minus_one[OF h_pos])
  have h_te_lb: "(6 / 19 :: real) \<le> (3 / 2) / ln (23 / 4 :: real)"
    using h_ln_pos h_ln_ub by (simp add: field_simps, (linarith+)?)
  have h_scale: "(11604 :: real) * (6 / 19) \<le> 11604 * ((3 / 2) / ln (23 / 4 :: real))"
    by (rule mult_left_mono[OF h_te_lb], simp)
  have h_350: "(350 :: real) < 11604 * (6 / 19)" by simp
  have h_main: "(350 :: real) < 11604 * ((3 / 2) / ln (23 / 4 :: real))"
    by (rule less_le_trans[OF h_350 h_scale])
  thus ?thesis by simp
qed

end