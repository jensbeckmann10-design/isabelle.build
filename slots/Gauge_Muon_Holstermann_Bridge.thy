theory Gauge_Muon_Holstermann_Bridge
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Holstermann_Four_Rail_Arithmetic_Bridge
begin

(* =========================================================================
   EICHTHEORIE-, MUON- & YANG-MILLS-BRUECKE (SCHRITT 6 -- BRIDGE VOR ML-SLOT):
   Datei: Gauge_Muon_Holstermann_Bridge.thy

   Formale Isabelle/HOL-Bruecke zu gauge_muon_holstermann_4rail_lab.py (v2):
     - Baustein 1 (AKTIV & VOLL BEWIESEN):
         8D-Spindioden-Eichnullraum v_null = (0,0,0,0,1,-1,-4,0)^T aus Jan
         Holstermanns Lemma 6.3, exakte 4.-Ordnung-Anharmonizitaetsformeln
         (8*c4*h^2 vs. 6*c4*h^2), orthogonaler Projektor P_perp = I_8 - 1/18 v v^T
         (Idempotenz, Selbstadjungiertheit, Pythagoras-Kontraktion) sowie exakte
         Eichinvarianz der ReLU-Schicht unter W1 -> W1 + v_null * alpha^T und P_perp.
     - Baustein 2 (HEADER VORBEREITET):
         Positive ReLU-Skalierungseichung (R_{>0}^H) & Keller Jordans 5-stufiges
         Muon-Polynom newton_schulz_5 (Nullpunkt-Fixpunkt, ungerade Paritaet &
         (34445/10000)^5 > 484 Kleinsignal-Rauschverstaerkung ohne P_perp).
     - Baustein 3 (HEADER VORBEREITET):
         Leo van Nierops Transformer-Eichgruppe SO(d_e - 1) x GL(d_h)^(2*n_h) x R_{>0}^(d_f),
         strikte LayerNorm-Kommutativitaet (g_0 * 1 = 1) & Parameter-Bilanz
         448 -> 97 flache Richtungen (= 76 explizit block-fixiert + 21 SO(7)-kovariant).
     - Baustein 4 (HEADER VORBEREITET):
         Nicht-abelsche Yang-Mills-Kruemmungswirkung ueber mehrere Attention-Koepfe
         (M_a = L_a * V_a, Feldstaerke F_{ab} = [M_a, M_b], S_YM >= 0, S_YM = 0 <->
         [M_a, M_b] = 0 sowie exakte GL(d_h)- & SO(d_e - 1)-Eichinvarianz).

   Reines 7-Bit-ASCII fuer Session Toolbar_Tests (ohne +-Kombinatoren, ohne sorry).
   ========================================================================= *)


(* =========================================================================
   BAUSTEIN 1: 8D-SPINDIODEN-EICHNULLRAUM (LEMMA 6.3), 4.-ORDNUNG-RESIDUUM
   & ORTHOGONALER PROJEKTOR P_perp AUF ReLU-GEWICHTSMATRIZEN
   ========================================================================= *)

definition gm6_sum8_idx :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "gm6_sum8_idx g = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7"

lemma gm6_sum_lessThan_8:
  fixes g :: "nat \<Rightarrow> real"
  shows "(\<Sum>j<8. g j) = gm6_sum8_idx g"
proof -
  have h8: "(8 :: nat) = Suc 7"
    and h7: "(7 :: nat) = Suc 6"
    and h6: "(6 :: nat) = Suc 5"
    and h5: "(5 :: nat) = Suc 4"
    and h4: "(4 :: nat) = Suc 3"
    and h3: "(3 :: nat) = Suc 2"
    and h2: "(2 :: nat) = Suc 1"
    and h1: "(1 :: nat) = Suc 0"
    by simp_all
  have "(\<Sum>j<8. g j) = (\<Sum>j<7. g j) + g 7"
    unfolding h8 by (rule sum.lessThan_Suc)
  also have "(\<Sum>j<7. g j) = (\<Sum>j<6. g j) + g 6"
    unfolding h7 by (rule sum.lessThan_Suc)
  also have "(\<Sum>j<6. g j) = (\<Sum>j<5. g j) + g 5"
    unfolding h6 by (rule sum.lessThan_Suc)
  also have "(\<Sum>j<5. g j) = (\<Sum>j<4. g j) + g 4"
    unfolding h5 by (rule sum.lessThan_Suc)
  also have "(\<Sum>j<4. g j) = (\<Sum>j<3. g j) + g 3"
    unfolding h4 by (rule sum.lessThan_Suc)
  also have "(\<Sum>j<3. g j) = (\<Sum>j<2. g j) + g 2"
    unfolding h3 by (rule sum.lessThan_Suc)
  also have "(\<Sum>j<2. g j) = (\<Sum>j<1. g j) + g 1"
    unfolding h2 by (rule sum.lessThan_Suc)
  also have "(\<Sum>j<1. g j) = g 0"
    unfolding h1 by simp
  finally show "(\<Sum>j<8. g j) = gm6_sum8_idx g"
    unfolding gm6_sum8_idx_def by (simp add: algebra_simps)
qed

lemma gm6_pow4_expand:
  fixes x :: real
  shows "x ^ 4 = (x * x) * (x * x)"
proof -
  have "x ^ (2 + 2) = (x ^ 2) * (x ^ 2)"
    by (rule power_add)
  then show "x ^ 4 = (x * x) * (x * x)"
    by (simp add: power2_eq_square)
qed

definition gm6_dot8 :: "(nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> real" where
  "gm6_dot8 u v = (\<Sum>j<8. u j * v j)"

definition gm6_norm8_sq :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "gm6_norm8_sq u = gm6_dot8 u u"

lemma gm6_dot8_eval:
  fixes u v :: "nat \<Rightarrow> real"
  shows "gm6_dot8 u v =
         u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3
         + u 4 * v 4 + u 5 * v 5 + u 6 * v 6 + u 7 * v 7"
proof -
  have "gm6_dot8 u v = gm6_sum8_idx (\<lambda>j. u j * v j)"
    unfolding gm6_dot8_def by (rule gm6_sum_lessThan_8)
  then show ?thesis
    unfolding gm6_sum8_idx_def by simp
qed

lemma gm6_norm8_sq_eval:
  fixes u :: "nat \<Rightarrow> real"
  shows "gm6_norm8_sq u =
         (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2
         + (u 4) ^ 2 + (u 5) ^ 2 + (u 6) ^ 2 + (u 7) ^ 2"
  unfolding gm6_norm8_sq_def gm6_dot8_eval
  by (simp add: power2_eq_square)

lemma gm6_dot8_linear_and_comm:
  fixes u v w :: "nat \<Rightarrow> real" and a :: real
  shows "gm6_dot8 u v = gm6_dot8 v u"
    and "gm6_dot8 u (\<lambda>j. v j + w j * a) = gm6_dot8 u v + a * gm6_dot8 w u"
    and "gm6_dot8 u (\<lambda>j. v j - a * w j) = gm6_dot8 u v - a * gm6_dot8 w u"
  unfolding gm6_dot8_eval
  by (simp_all add: algebra_simps)

definition gm6_v_null_lemma63 :: "nat \<Rightarrow> real" where
  "gm6_v_null_lemma63 j =
     (if j = 4 then 1
      else if j = 5 then - 1
      else if j = 6 then - 4
      else 0)"

lemma gm6_v_null_eval_and_norm18:
  fixes u :: "nat \<Rightarrow> real"
  shows "gm6_dot8 gm6_v_null_lemma63 u = u 4 - u 5 - 4 * u 6"
    and "gm6_dot8 u gm6_v_null_lemma63 = u 4 - u 5 - 4 * u 6"
    and "gm6_norm8_sq gm6_v_null_lemma63 = 18"
    and "0 < gm6_norm8_sq gm6_v_null_lemma63"
proof -
  show "gm6_dot8 gm6_v_null_lemma63 u = u 4 - u 5 - 4 * u 6"
    unfolding gm6_dot8_eval gm6_v_null_lemma63_def by (simp add: algebra_simps)
  show "gm6_dot8 u gm6_v_null_lemma63 = u 4 - u 5 - 4 * u 6"
    unfolding gm6_dot8_eval gm6_v_null_lemma63_def by (simp add: algebra_simps)
  show h18: "gm6_norm8_sq gm6_v_null_lemma63 = 18"
    unfolding gm6_norm8_sq_eval gm6_v_null_lemma63_def by simp
  show "0 < gm6_norm8_sq gm6_v_null_lemma63"
    unfolding h18 by simp
qed

(* --- Ideale Parabel vs. 4.-Ordnung-NEGF-Spindioden-Merkmalsabbildung --- *)

definition gm6_spindiode_sigma_h :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "gm6_spindiode_sigma_h c4 h u = u ^ 2 + c4 * (h ^ 2) * (u ^ 4)"

definition gm6_spindiode_mul4_h :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "gm6_spindiode_mul4_h c4 h x y =
     gm6_spindiode_sigma_h c4 h (four_quad_u_plus x y)
     - gm6_spindiode_sigma_h c4 h (four_quad_u_minus x y)"

lemma gm6_spindiode_mul4_h_zero:
  fixes h x y :: real
  shows "gm6_spindiode_mul4_h 0 h x y = x * y"
proof -
  have h1_pos: "(0 :: real) < 1" and h1_nz: "(1 :: real) \<noteq> 0"
    by simp_all
  have h_quad_id:
    "(four_quad_u_plus x y) ^ 2 - (four_quad_u_minus x y) ^ 2 = x * y"
    by (rule four_quadrant_4rail_multiplier_exact_and_trimmed(1)[OF h1_pos h1_nz h1_nz])
  show "gm6_spindiode_mul4_h 0 h x y = x * y"
    unfolding gm6_spindiode_mul4_h_def gm6_spindiode_sigma_h_def
    using h_quad_id by simp
qed

lemma gm6_four_quad_powers:
  fixes x y :: real
  shows "(four_quad_u_plus x y) ^ 2 = (1 / 4) * ((x + y) ^ 2)"
    and "(four_quad_u_minus x y) ^ 2 = (1 / 4) * ((x - y) ^ 2)"
    and "(four_quad_u_plus x y) ^ 4 = (1 / 16) * ((x + y) ^ 4)"
    and "(four_quad_u_minus x y) ^ 4 = (1 / 16) * ((x - y) ^ 4)"
proof -
  have h_q2: "((1 / 2 :: real) ^ 2) = 1 / 4"
    by (simp add: power2_eq_square)
  have h_q4: "((1 / 2 :: real) ^ 4) = 1 / 16"
    by (simp add: gm6_pow4_expand)
  show "(four_quad_u_plus x y) ^ 2 = (1 / 4) * ((x + y) ^ 2)"
    unfolding four_quad_u_plus_def power_mult_distrib h_q2 ..
  show "(four_quad_u_minus x y) ^ 2 = (1 / 4) * ((x - y) ^ 2)"
    unfolding four_quad_u_minus_def power_mult_distrib h_q2 ..
  show "(four_quad_u_plus x y) ^ 4 = (1 / 16) * ((x + y) ^ 4)"
    unfolding four_quad_u_plus_def power_mult_distrib h_q4 ..
  show "(four_quad_u_minus x y) ^ 4 = (1 / 16) * ((x - y) ^ 4)"
    unfolding four_quad_u_minus_def power_mult_distrib h_q4 ..
qed

definition gm6_spindiode_feat8_ideal :: "(nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real)" where
  "gm6_spindiode_feat8_ideal r j =
     (if j = 0 then r 0
      else if j = 1 then r 1
      else if j = 2 then r 2
      else if j = 3 then r 3
      else if j = 4 then (r 0 + r 1) ^ 2
      else if j = 5 then (r 0 - r 1) ^ 2
      else if j = 6 then r 0 * r 1
      else if j = 7 then (r 2) ^ 2
      else 0)"

definition gm6_feat8_anharm_exact_mul ::
  "real \<Rightarrow> real \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real)"
where
  "gm6_feat8_anharm_exact_mul c4 h r j =
     (if j = 0 then r 0
      else if j = 1 then r 1
      else if j = 2 then r 2
      else if j = 3 then r 3
      else if j = 4 then gm6_spindiode_sigma_h c4 h (r 0 + r 1)
      else if j = 5 then gm6_spindiode_sigma_h c4 h (r 0 - r 1)
      else if j = 6 then r 0 * r 1
      else if j = 7 then gm6_spindiode_sigma_h c4 h (r 2)
      else 0)"

definition gm6_feat8_anharm_diode_mul ::
  "real \<Rightarrow> real \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real)"
where
  "gm6_feat8_anharm_diode_mul c4 h r j =
     (if j = 0 then r 0
      else if j = 1 then r 1
      else if j = 2 then r 2
      else if j = 3 then r 3
      else if j = 4 then gm6_spindiode_sigma_h c4 h (r 0 + r 1)
      else if j = 5 then gm6_spindiode_sigma_h c4 h (r 0 - r 1)
      else if j = 6 then gm6_spindiode_mul4_h c4 h (r 0) (r 1)
      else if j = 7 then gm6_spindiode_sigma_h c4 h (r 2)
      else 0)"

lemma gm6_anharm_ring_identities_no_div:
  fixes a b c4 h q2 q4 :: real
  shows "((a + b) ^ 2) - ((a - b) ^ 2) - 4 * (a * b) = 0"
    and "(((a + b) ^ 2) + c4 * (h ^ 2) * ((a + b) ^ 4))
         - (((a - b) ^ 2) + c4 * (h ^ 2) * ((a - b) ^ 4))
         - 4 * (a * b) =
         8 * c4 * (h ^ 2) * a * b * ((a ^ 2) + (b ^ 2))"
    and "(((a + b) ^ 2) + c4 * (h ^ 2) * ((a + b) ^ 4))
         - (((a - b) ^ 2) + c4 * (h ^ 2) * ((a - b) ^ 4))
         - 4 * ((q2 * ((a + b) ^ 2) + c4 * (h ^ 2) * (q4 * ((a + b) ^ 4)))
                - (q2 * ((a - b) ^ 2) + c4 * (h ^ 2) * (q4 * ((a - b) ^ 4)))) =
         (1 - 4 * q2) * (4 * a * b)
         + ((8 * (1 - 4 * q4)) * c4 * (h ^ 2) * a * b * ((a ^ 2) + (b ^ 2)))"
  by (simp_all add: gm6_pow4_expand power2_eq_square algebra_simps)

theorem gm6_lemma63_nullspace_exact_and_anharmonic_4th_order:
  fixes c4 h :: real and r :: "nat \<Rightarrow> real"
  shows "gm6_feat8_anharm_exact_mul 0 h r = gm6_spindiode_feat8_ideal r"
    and "gm6_feat8_anharm_diode_mul 0 h r = gm6_spindiode_feat8_ideal r"
    and "gm6_dot8 gm6_v_null_lemma63 (gm6_spindiode_feat8_ideal r) = 0"
    and "gm6_dot8 gm6_v_null_lemma63 (gm6_feat8_anharm_exact_mul c4 h r) =
         8 * c4 * (h ^ 2) * (r 0) * (r 1) * (((r 0) ^ 2) + ((r 1) ^ 2))"
    and "gm6_dot8 gm6_v_null_lemma63 (gm6_feat8_anharm_diode_mul c4 h r) =
         6 * c4 * (h ^ 2) * (r 0) * (r 1) * (((r 0) ^ 2) + ((r 1) ^ 2))"
proof -
  show "gm6_feat8_anharm_exact_mul 0 h r = gm6_spindiode_feat8_ideal r"
    by (intro ext)
       (simp add: gm6_feat8_anharm_exact_mul_def gm6_spindiode_feat8_ideal_def
                  gm6_spindiode_sigma_h_def)

  show "gm6_feat8_anharm_diode_mul 0 h r = gm6_spindiode_feat8_ideal r"
    by (intro ext)
       (simp add: gm6_feat8_anharm_diode_mul_def gm6_spindiode_feat8_ideal_def
                  gm6_spindiode_sigma_h_def gm6_spindiode_mul4_h_zero)

  have h_lhs3:
    "gm6_dot8 gm6_v_null_lemma63 (gm6_spindiode_feat8_ideal r) =
     ((r 0 + r 1) ^ 2) - ((r 0 - r 1) ^ 2) - 4 * (r 0 * r 1)"
    unfolding gm6_v_null_eval_and_norm18(1) gm6_spindiode_feat8_ideal_def
    by simp
  show "gm6_dot8 gm6_v_null_lemma63 (gm6_spindiode_feat8_ideal r) = 0"
    unfolding h_lhs3
    by (rule gm6_anharm_ring_identities_no_div(1))

  have h_lhs4:
    "gm6_dot8 gm6_v_null_lemma63 (gm6_feat8_anharm_exact_mul c4 h r) =
     (((r 0 + r 1) ^ 2) + c4 * (h ^ 2) * ((r 0 + r 1) ^ 4))
     - (((r 0 - r 1) ^ 2) + c4 * (h ^ 2) * ((r 0 - r 1) ^ 4))
     - 4 * (r 0 * r 1)"
    unfolding gm6_v_null_eval_and_norm18(1) gm6_feat8_anharm_exact_mul_def
              gm6_spindiode_sigma_h_def
    by simp
  show "gm6_dot8 gm6_v_null_lemma63 (gm6_feat8_anharm_exact_mul c4 h r) =
        8 * c4 * (h ^ 2) * (r 0) * (r 1) * (((r 0) ^ 2) + ((r 1) ^ 2))"
    unfolding h_lhs4
    by (rule gm6_anharm_ring_identities_no_div(2))

  have h_lhs5:
    "gm6_dot8 gm6_v_null_lemma63 (gm6_feat8_anharm_diode_mul c4 h r) =
     (((r 0 + r 1) ^ 2) + c4 * (h ^ 2) * ((r 0 + r 1) ^ 4))
     - (((r 0 - r 1) ^ 2) + c4 * (h ^ 2) * ((r 0 - r 1) ^ 4))
     - 4 * (((1 / 4) * ((r 0 + r 1) ^ 2) + c4 * (h ^ 2) * ((1 / 16) * ((r 0 + r 1) ^ 4)))
            - ((1 / 4) * ((r 0 - r 1) ^ 2) + c4 * (h ^ 2) * ((1 / 16) * ((r 0 - r 1) ^ 4))))"
    unfolding gm6_v_null_eval_and_norm18(1) gm6_feat8_anharm_diode_mul_def
              gm6_spindiode_mul4_h_def gm6_spindiode_sigma_h_def gm6_four_quad_powers
    by simp
  have h_raw_d:
    "gm6_dot8 gm6_v_null_lemma63 (gm6_feat8_anharm_diode_mul c4 h r) =
     (1 - 4 * (1 / 4)) * (4 * (r 0) * (r 1))
     + ((8 * (1 - 4 * (1 / 16))) * c4 * (h ^ 2) * (r 0) * (r 1) * (((r 0) ^ 2) + ((r 1) ^ 2)))"
    unfolding h_lhs5
    by (rule gm6_anharm_ring_identities_no_div(3))
  show "gm6_dot8 gm6_v_null_lemma63 (gm6_feat8_anharm_diode_mul c4 h r) =
        6 * c4 * (h ^ 2) * (r 0) * (r 1) * (((r 0) ^ 2) + ((r 1) ^ 2))"
    unfolding h_raw_d by simp
qed

(* --- Orthogonaler Projektor P_perp = I_8 - (1/18) v_null v_null^T --- *)

definition gm6_proj_perp_vec8 :: "(nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real)" where
  "gm6_proj_perp_vec8 u =
     (\<lambda>j. u j - ((1 / 18) * gm6_dot8 gm6_v_null_lemma63 u) * gm6_v_null_lemma63 j)"

lemma gm6_proj_perp_vec8_apply:
  fixes w :: "nat \<Rightarrow> real" and j :: nat
  shows "gm6_proj_perp_vec8 w j =
         w j - ((1 / 18) * gm6_dot8 gm6_v_null_lemma63 w) * gm6_v_null_lemma63 j"
  unfolding gm6_proj_perp_vec8_def ..

definition gm6_proj_perp_W1 :: "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)" where
  "gm6_proj_perp_W1 W1 j h = gm6_proj_perp_vec8 (\<lambda>i. W1 i h) j"

definition gm6_shift_W1_null ::
  "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)"
where
  "gm6_shift_W1_null W1 alpha j h = W1 j h + gm6_v_null_lemma63 j * alpha h"

lemma gm6_proj_ring_identities_no_div:
  fixes q18 al :: real and u v :: "nat \<Rightarrow> real"
  defines "du \<equiv> gm6_dot8 gm6_v_null_lemma63 u"
    and "dv \<equiv> gm6_dot8 gm6_v_null_lemma63 v"
  shows "gm6_dot8 gm6_v_null_lemma63
           (\<lambda>j. u j - (q18 * du) * gm6_v_null_lemma63 j) =
         (1 - 18 * q18) * du"
    and "gm6_dot8 (\<lambda>j. u j - (q18 * du) * gm6_v_null_lemma63 j) v =
         gm6_dot8 u (\<lambda>j. v j - (q18 * dv) * gm6_v_null_lemma63 j)"
    and "gm6_norm8_sq (\<lambda>j. u j - (q18 * du) * gm6_v_null_lemma63 j)
         + (q18 * (2 - 18 * q18)) * (du ^ 2) =
         gm6_norm8_sq u"
    and "\<And>j. (u j + gm6_v_null_lemma63 j * al)
              - (q18 * (du + al * 18)) * gm6_v_null_lemma63 j =
              (u j - (q18 * du) * gm6_v_null_lemma63 j)
              + ((1 - 18 * q18) * al) * gm6_v_null_lemma63 j"
proof -
  show "gm6_dot8 gm6_v_null_lemma63
          (\<lambda>j. u j - (q18 * du) * gm6_v_null_lemma63 j) =
        (1 - 18 * q18) * du"
    unfolding du_def gm6_dot8_eval gm6_v_null_lemma63_def
    by (simp add: algebra_simps)
  show "gm6_dot8 (\<lambda>j. u j - (q18 * du) * gm6_v_null_lemma63 j) v =
        gm6_dot8 u (\<lambda>j. v j - (q18 * dv) * gm6_v_null_lemma63 j)"
    unfolding du_def dv_def gm6_dot8_eval gm6_v_null_lemma63_def
    by (simp add: algebra_simps)
  show "gm6_norm8_sq (\<lambda>j. u j - (q18 * du) * gm6_v_null_lemma63 j)
        + (q18 * (2 - 18 * q18)) * (du ^ 2) =
        gm6_norm8_sq u"
    unfolding du_def gm6_norm8_sq_eval gm6_dot8_eval gm6_v_null_lemma63_def
    by (simp add: power2_eq_square algebra_simps)
  show "\<And>j. (u j + gm6_v_null_lemma63 j * al)
             - (q18 * (du + al * 18)) * gm6_v_null_lemma63 j =
             (u j - (q18 * du) * gm6_v_null_lemma63 j)
             + ((1 - 18 * q18) * al) * gm6_v_null_lemma63 j"
    by (simp add: algebra_simps)
qed

theorem gm6_proj_perp_orthogonal_idempotent_and_pythagoras:
  fixes al :: real and u v :: "nat \<Rightarrow> real"
  shows "gm6_dot8 gm6_v_null_lemma63 (gm6_proj_perp_vec8 u) = 0"
    and "gm6_proj_perp_vec8 gm6_v_null_lemma63 = (\<lambda>j. 0)"
    and "gm6_proj_perp_vec8 (gm6_proj_perp_vec8 u) = gm6_proj_perp_vec8 u"
    and "gm6_dot8 (gm6_proj_perp_vec8 u) v = gm6_dot8 u (gm6_proj_perp_vec8 v)"
    and "gm6_proj_perp_vec8 (\<lambda>j. u j + gm6_v_null_lemma63 j * al) = gm6_proj_perp_vec8 u"
    and "gm6_norm8_sq (gm6_proj_perp_vec8 u)
         + (1 / 18) * ((gm6_dot8 gm6_v_null_lemma63 u) ^ 2) =
         gm6_norm8_sq u"
    and "gm6_norm8_sq (gm6_proj_perp_vec8 u) \<le> gm6_norm8_sq u"
proof -
  have h18_zero: "(1 :: real) - 18 * (1 / 18) = 0"
    by simp
  have h18_pyth: "(1 / 18 :: real) * (2 - 18 * (1 / 18)) = 1 / 18"
    by simp

  have h_orth_raw:
    "gm6_dot8 gm6_v_null_lemma63 (gm6_proj_perp_vec8 u) =
     (1 - 18 * (1 / 18)) * gm6_dot8 gm6_v_null_lemma63 u"
    unfolding gm6_proj_perp_vec8_def
    by (rule gm6_proj_ring_identities_no_div(1))
  show h_orth: "gm6_dot8 gm6_v_null_lemma63 (gm6_proj_perp_vec8 u) = 0"
    unfolding h_orth_raw h18_zero by simp

  show "gm6_proj_perp_vec8 gm6_v_null_lemma63 = (\<lambda>j. 0)"
  proof (intro ext)
    fix j :: nat
    have h_vn18: "gm6_dot8 gm6_v_null_lemma63 gm6_v_null_lemma63 = 18"
      using gm6_v_null_eval_and_norm18(3) unfolding gm6_norm8_sq_def .
    have "gm6_proj_perp_vec8 gm6_v_null_lemma63 j =
          gm6_v_null_lemma63 j
          - ((1 / 18) * gm6_dot8 gm6_v_null_lemma63 gm6_v_null_lemma63) * gm6_v_null_lemma63 j"
      by (rule gm6_proj_perp_vec8_apply)
    also have "... = 0"
      unfolding h_vn18 by simp
    finally show "gm6_proj_perp_vec8 gm6_v_null_lemma63 j = 0" .
  qed

  show "gm6_proj_perp_vec8 (gm6_proj_perp_vec8 u) = gm6_proj_perp_vec8 u"
  proof (intro ext)
    fix j :: nat
    let ?pu = "gm6_proj_perp_vec8 u"
    have "gm6_proj_perp_vec8 ?pu j =
          ?pu j - ((1 / 18) * gm6_dot8 gm6_v_null_lemma63 ?pu) * gm6_v_null_lemma63 j"
      by (rule gm6_proj_perp_vec8_apply)
    also have "... = ?pu j"
      unfolding h_orth by simp
    finally show "gm6_proj_perp_vec8 ?pu j = ?pu j" .
  qed

  show "gm6_dot8 (gm6_proj_perp_vec8 u) v = gm6_dot8 u (gm6_proj_perp_vec8 v)"
    unfolding gm6_proj_perp_vec8_def
    by (rule gm6_proj_ring_identities_no_div(2))

  show "gm6_proj_perp_vec8 (\<lambda>j. u j + gm6_v_null_lemma63 j * al) = gm6_proj_perp_vec8 u"
  proof (intro ext)
    fix j :: nat
    have h_vn18: "gm6_dot8 gm6_v_null_lemma63 gm6_v_null_lemma63 = 18"
      using gm6_v_null_eval_and_norm18(3) unfolding gm6_norm8_sq_def .
    have "gm6_dot8 gm6_v_null_lemma63 (\<lambda>i. u i + gm6_v_null_lemma63 i * al) =
          gm6_dot8 gm6_v_null_lemma63 u + al * gm6_dot8 gm6_v_null_lemma63 gm6_v_null_lemma63"
      by (rule gm6_dot8_linear_and_comm(2))
    also have "... = gm6_dot8 gm6_v_null_lemma63 u + al * 18"
      unfolding h_vn18 ..
    finally have h_dot_sh:
      "gm6_dot8 gm6_v_null_lemma63 (\<lambda>i. u i + gm6_v_null_lemma63 i * al) =
       gm6_dot8 gm6_v_null_lemma63 u + al * 18" .
    have h_step:
      "(u j + gm6_v_null_lemma63 j * al)
       - ((1 / 18) * (gm6_dot8 gm6_v_null_lemma63 u + al * 18)) * gm6_v_null_lemma63 j =
       (u j - ((1 / 18) * gm6_dot8 gm6_v_null_lemma63 u) * gm6_v_null_lemma63 j)
       + ((1 - 18 * (1 / 18)) * al) * gm6_v_null_lemma63 j"
      by (rule gm6_proj_ring_identities_no_div(4))
    have "gm6_proj_perp_vec8 (\<lambda>i. u i + gm6_v_null_lemma63 i * al) j =
          (u j + gm6_v_null_lemma63 j * al)
          - ((1 / 18) * gm6_dot8 gm6_v_null_lemma63 (\<lambda>i. u i + gm6_v_null_lemma63 i * al))
            * gm6_v_null_lemma63 j"
      by (rule gm6_proj_perp_vec8_apply)
    also have "... =
          (u j + gm6_v_null_lemma63 j * al)
          - ((1 / 18) * (gm6_dot8 gm6_v_null_lemma63 u + al * 18)) * gm6_v_null_lemma63 j"
      unfolding h_dot_sh ..
    also have "... =
          (u j - ((1 / 18) * gm6_dot8 gm6_v_null_lemma63 u) * gm6_v_null_lemma63 j)
          + ((1 - 18 * (1 / 18)) * al) * gm6_v_null_lemma63 j"
      by (rule h_step)
    also have "... = gm6_proj_perp_vec8 u j"
      unfolding h18_zero gm6_proj_perp_vec8_apply by simp
    finally show "gm6_proj_perp_vec8 (\<lambda>i. u i + gm6_v_null_lemma63 i * al) j = gm6_proj_perp_vec8 u j" .
  qed

  have h_pyth_raw:
    "gm6_norm8_sq (gm6_proj_perp_vec8 u)
     + ((1 / 18) * (2 - 18 * (1 / 18))) * ((gm6_dot8 gm6_v_null_lemma63 u) ^ 2) =
     gm6_norm8_sq u"
    unfolding gm6_proj_perp_vec8_def
    by (rule gm6_proj_ring_identities_no_div(3))
  show h_pyth:
    "gm6_norm8_sq (gm6_proj_perp_vec8 u)
     + (1 / 18) * ((gm6_dot8 gm6_v_null_lemma63 u) ^ 2) =
     gm6_norm8_sq u"
    using h_pyth_raw unfolding h18_pyth .

  have h_c_nn: "(0 :: real) \<le> 1 / 18"
    by simp
  have h_sq_nn: "0 \<le> (gm6_dot8 gm6_v_null_lemma63 u) ^ 2"
    by simp
  have h_rem_nn: "0 \<le> (1 / 18) * ((gm6_dot8 gm6_v_null_lemma63 u) ^ 2)"
    by (rule mult_nonneg_nonneg[OF h_c_nn h_sq_nn])
  show "gm6_norm8_sq (gm6_proj_perp_vec8 u) \<le> gm6_norm8_sq u"
    using h_pyth h_rem_nn by linarith
qed

(* --- Funktionale Eichinvarianz des 8D-ReLU-Zweigs unter Nullraum-Shift & P_perp --- *)

definition gm6_relu_branch_out ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real)
   \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> real"
where
  "gm6_relu_branch_out H W1 b1 W2 b2 phi c =
     b2 c + (\<Sum>h<H. holst_relu (b1 h + (\<Sum>j<8. phi j * W1 j h)) * W2 h c)"

theorem gm6_relu_branch_gauge_null_shift_and_proj_invariance:
  fixes H :: nat
    and W1 W2 :: "nat \<Rightarrow> nat \<Rightarrow> real"
    and alpha b1 b2 phi r :: "nat \<Rightarrow> real"
    and c :: nat
  shows "gm6_proj_perp_W1 (gm6_shift_W1_null W1 alpha) = gm6_proj_perp_W1 W1"
    and "gm6_dot8 gm6_v_null_lemma63 phi = 0 \<Longrightarrow>
           gm6_relu_branch_out H (gm6_shift_W1_null W1 alpha) b1 W2 b2 phi c =
           gm6_relu_branch_out H W1 b1 W2 b2 phi c"
    and "gm6_dot8 gm6_v_null_lemma63 phi = 0 \<Longrightarrow>
           gm6_relu_branch_out H (gm6_proj_perp_W1 W1) b1 W2 b2 phi c =
           gm6_relu_branch_out H W1 b1 W2 b2 phi c"
    and "gm6_relu_branch_out H (gm6_shift_W1_null W1 alpha) b1 W2 b2
           (gm6_spindiode_feat8_ideal r) c =
         gm6_relu_branch_out H W1 b1 W2 b2 (gm6_spindiode_feat8_ideal r) c"
    and "gm6_relu_branch_out H (gm6_proj_perp_W1 W1) b1 W2 b2
           (gm6_spindiode_feat8_ideal r) c =
         gm6_relu_branch_out H W1 b1 W2 b2 (gm6_spindiode_feat8_ideal r) c"
proof -
  show "gm6_proj_perp_W1 (gm6_shift_W1_null W1 alpha) = gm6_proj_perp_W1 W1"
  proof (intro ext)
    fix j h :: nat
    have h_col:
      "gm6_proj_perp_vec8 (\<lambda>i. W1 i h + gm6_v_null_lemma63 i * alpha h) =
       gm6_proj_perp_vec8 (\<lambda>i. W1 i h)"
      by (rule gm6_proj_perp_orthogonal_idempotent_and_pythagoras(5))
    show "gm6_proj_perp_W1 (gm6_shift_W1_null W1 alpha) j h = gm6_proj_perp_W1 W1 j h"
      unfolding gm6_proj_perp_W1_def gm6_shift_W1_null_def h_col ..
  qed

  have h_sh_gen:
    "\<And>p. gm6_dot8 gm6_v_null_lemma63 p = 0 \<Longrightarrow>
       gm6_relu_branch_out H (gm6_shift_W1_null W1 alpha) b1 W2 b2 p c =
       gm6_relu_branch_out H W1 b1 W2 b2 p c"
  proof -
    fix p :: "nat \<Rightarrow> real"
    assume hp0: "gm6_dot8 gm6_v_null_lemma63 p = 0"
    have h_dot_h:
      "\<And>h. (\<Sum>j<8. p j * gm6_shift_W1_null W1 alpha j h) = (\<Sum>j<8. p j * W1 j h)"
    proof -
      fix h :: nat
      have "(\<Sum>j<8. p j * gm6_shift_W1_null W1 alpha j h) =
            gm6_dot8 p (\<lambda>j. W1 j h + gm6_v_null_lemma63 j * alpha h)"
        unfolding gm6_dot8_def gm6_shift_W1_null_def by simp
      also have "... = gm6_dot8 p (\<lambda>j. W1 j h) + alpha h * gm6_dot8 gm6_v_null_lemma63 p"
        by (rule gm6_dot8_linear_and_comm(2))
      also have "... = gm6_dot8 p (\<lambda>j. W1 j h)"
        unfolding hp0 by simp
      also have "... = (\<Sum>j<8. p j * W1 j h)"
        unfolding gm6_dot8_def by simp
      finally show "(\<Sum>j<8. p j * gm6_shift_W1_null W1 alpha j h) = (\<Sum>j<8. p j * W1 j h)" .
    qed
    have h_sum_eq:
      "(\<Sum>h<H. holst_relu (b1 h + (\<Sum>j<8. p j * gm6_shift_W1_null W1 alpha j h)) * W2 h c) =
       (\<Sum>h<H. holst_relu (b1 h + (\<Sum>j<8. p j * W1 j h)) * W2 h c)"
    proof (rule sum.cong[OF refl])
      fix h :: nat assume "h \<in> {..<H}"
      have h_eq_h: "(\<Sum>j<8. p j * gm6_shift_W1_null W1 alpha j h) = (\<Sum>j<8. p j * W1 j h)"
        by (rule h_dot_h)
      show "holst_relu (b1 h + (\<Sum>j<8. p j * gm6_shift_W1_null W1 alpha j h)) * W2 h c =
            holst_relu (b1 h + (\<Sum>j<8. p j * W1 j h)) * W2 h c"
        unfolding h_eq_h ..
    qed
    show "gm6_relu_branch_out H (gm6_shift_W1_null W1 alpha) b1 W2 b2 p c =
          gm6_relu_branch_out H W1 b1 W2 b2 p c"
      unfolding gm6_relu_branch_out_def h_sum_eq ..
  qed

  have h_pr_gen:
    "\<And>p. gm6_dot8 gm6_v_null_lemma63 p = 0 \<Longrightarrow>
       gm6_relu_branch_out H (gm6_proj_perp_W1 W1) b1 W2 b2 p c =
       gm6_relu_branch_out H W1 b1 W2 b2 p c"
  proof -
    fix p :: "nat \<Rightarrow> real"
    assume hp0: "gm6_dot8 gm6_v_null_lemma63 p = 0"
    have hp_fix: "gm6_proj_perp_vec8 p = p"
      by (intro ext) (simp add: gm6_proj_perp_vec8_apply hp0)
    have h_dot_h:
      "\<And>h. (\<Sum>j<8. p j * gm6_proj_perp_W1 W1 j h) = (\<Sum>j<8. p j * W1 j h)"
    proof -
      fix h :: nat
      have "(\<Sum>j<8. p j * gm6_proj_perp_W1 W1 j h) =
            gm6_dot8 p (gm6_proj_perp_vec8 (\<lambda>i. W1 i h))"
        unfolding gm6_dot8_def gm6_proj_perp_W1_def by simp
      also have "... = gm6_dot8 (gm6_proj_perp_vec8 p) (\<lambda>i. W1 i h)"
        by (rule gm6_proj_perp_orthogonal_idempotent_and_pythagoras(4)[symmetric])
      also have "... = gm6_dot8 p (\<lambda>i. W1 i h)"
        unfolding hp_fix by simp
      also have "... = (\<Sum>j<8. p j * W1 j h)"
        unfolding gm6_dot8_def by simp
      finally show "(\<Sum>j<8. p j * gm6_proj_perp_W1 W1 j h) = (\<Sum>j<8. p j * W1 j h)" .
    qed
    have h_sum_eq:
      "(\<Sum>h<H. holst_relu (b1 h + (\<Sum>j<8. p j * gm6_proj_perp_W1 W1 j h)) * W2 h c) =
       (\<Sum>h<H. holst_relu (b1 h + (\<Sum>j<8. p j * W1 j h)) * W2 h c)"
    proof (rule sum.cong[OF refl])
      fix h :: nat assume "h \<in> {..<H}"
      have h_eq_h: "(\<Sum>j<8. p j * gm6_proj_perp_W1 W1 j h) = (\<Sum>j<8. p j * W1 j h)"
        by (rule h_dot_h)
      show "holst_relu (b1 h + (\<Sum>j<8. p j * gm6_proj_perp_W1 W1 j h)) * W2 h c =
            holst_relu (b1 h + (\<Sum>j<8. p j * W1 j h)) * W2 h c"
        unfolding h_eq_h ..
    qed
    show "gm6_relu_branch_out H (gm6_proj_perp_W1 W1) b1 W2 b2 p c =
          gm6_relu_branch_out H W1 b1 W2 b2 p c"
      unfolding gm6_relu_branch_out_def h_sum_eq ..
  qed

  show "gm6_dot8 gm6_v_null_lemma63 phi = 0 \<Longrightarrow>
          gm6_relu_branch_out H (gm6_shift_W1_null W1 alpha) b1 W2 b2 phi c =
          gm6_relu_branch_out H W1 b1 W2 b2 phi c"
    by (rule h_sh_gen)
  show "gm6_dot8 gm6_v_null_lemma63 phi = 0 \<Longrightarrow>
          gm6_relu_branch_out H (gm6_proj_perp_W1 W1) b1 W2 b2 phi c =
          gm6_relu_branch_out H W1 b1 W2 b2 phi c"
    by (rule h_pr_gen)

  have h_id0: "gm6_dot8 gm6_v_null_lemma63 (gm6_spindiode_feat8_ideal r) = 0"
    by (rule gm6_lemma63_nullspace_exact_and_anharmonic_4th_order(3))
  show "gm6_relu_branch_out H (gm6_shift_W1_null W1 alpha) b1 W2 b2
          (gm6_spindiode_feat8_ideal r) c =
        gm6_relu_branch_out H W1 b1 W2 b2 (gm6_spindiode_feat8_ideal r) c"
    by (rule h_sh_gen[OF h_id0])
  show "gm6_relu_branch_out H (gm6_proj_perp_W1 W1) b1 W2 b2
          (gm6_spindiode_feat8_ideal r) c =
        gm6_relu_branch_out H W1 b1 W2 b2 (gm6_spindiode_feat8_ideal r) c"
    by (rule h_pr_gen[OF h_id0])
qed


(* =========================================================================
   BAUSTEIN 2: POSITIVE ReLU-SKALIERUNGSEICHUNG (R_{>0}^H, KAPPA = 400 EICHTAL)
   & KELLER JORDANS 5-STUFIGES MUON-POLYNOM newton_schulz_5
   p(s) = (34445/10000)*s - (47750/10000)*s^3 + (20315/10000)*s^5
   Referenz: gauge_muon_holstermann_4rail_lab.py (v3, Panels B & C, [F11])
     - Neuronweise ReLU-Eichung: gm6_scale_W1, gm6_scale_b1, gm6_inv_scale_W2
       inkl. Kommutativitaet mit dem Vor-LN-Projektor gm6_proj_perp_W1
     - Muon-NS5-Polynom: gm6_ns5_a, gm6_ns5_b, gm6_ns5_c, gm6_ns5_poly, gm6_ns5_iter5
     - Hauptsaetze:
         1. gm6_relu_positive_scale_gauge_invariance
         2. gm6_muon_ns5_zero_fixpoint_odd_parity_and_484x_small_sv_gain
   ========================================================================= *)

definition gm6_scale_W1 ::
  "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)"
where
  "gm6_scale_W1 W1 sc j h = W1 j h * sc h"

definition gm6_scale_b1 ::
  "(nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real)"
where
  "gm6_scale_b1 b1 sc h = b1 h * sc h"

definition gm6_inv_scale_W2 ::
  "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)"
where
  "gm6_inv_scale_W2 W2 sc h c = W2 h c / sc h"

lemma gm6_dot8_scale_right:
  fixes u v :: "nat \<Rightarrow> real" and a :: real
  shows "gm6_dot8 u (\<lambda>i. v i * a) = gm6_dot8 u v * a"
  unfolding gm6_dot8_eval by (simp add: algebra_simps)

lemma gm6_holst_relu_pos_homog:
  fixes s z :: real
  assumes hs: "0 < s"
  shows "holst_relu (s * z) = s * holst_relu z"
proof (cases "0 < z")
  case True
  have hz_pos: "0 < z" by (rule True)
  have hsz_pos: "0 < s * z"
    by (rule mult_pos_pos[OF hs hz_pos])
  have hz_ge: "0 \<le> z" using hz_pos by linarith
  have hz_nle: "\<not> (z \<le> 0)" using hz_pos by linarith
  have hz_nlt: "\<not> (z < 0)" using hz_pos by linarith
  have hsz_ge: "0 \<le> s * z" using hsz_pos by linarith
  have hsz_nle: "\<not> (s * z \<le> 0)" using hsz_pos by linarith
  have hsz_nlt: "\<not> (s * z < 0)" using hsz_pos by linarith
  show ?thesis
    using hz_pos hz_ge hz_nle hz_nlt hsz_pos hsz_ge hsz_nle hsz_nlt
    by (simp add: holst_relu_def max_def abs_if algebra_simps)
next
  case False
  have h_npos: "\<not> (0 < z)" by (rule False)
  show ?thesis
  proof (cases "z = 0")
    case True
    show ?thesis
      unfolding True
      by (simp add: holst_relu_def max_def abs_if)
  next
    case False
    have hz_neg: "z < 0" using h_npos False by linarith
    have hsz_neg: "s * z < 0"
      by (rule mult_pos_neg[OF hs hz_neg])
    have hz_le: "z \<le> 0" using hz_neg by linarith
    have hz_nge: "\<not> (0 \<le> z)" using hz_neg by linarith
    have hz_ngt: "\<not> (0 < z)" using hz_neg by linarith
    have hsz_le: "s * z \<le> 0" using hsz_neg by linarith
    have hsz_nge: "\<not> (0 \<le> s * z)" using hsz_neg by linarith
    have hsz_ngt: "\<not> (0 < s * z)" using hsz_neg by linarith
    show ?thesis
      using hz_neg hz_le hz_nge hz_ngt hsz_neg hsz_le hsz_nge hsz_ngt
      by (simp add: holst_relu_def max_def abs_if)
  qed
qed

theorem gm6_relu_positive_scale_gauge_invariance:
  fixes H :: nat
    and W1 W2 :: "nat \<Rightarrow> nat \<Rightarrow> real"
    and alpha b1 b2 phi r sc :: "nat \<Rightarrow> real"
    and c :: nat
  shows "gm6_proj_perp_W1 (gm6_scale_W1 W1 sc) = gm6_scale_W1 (gm6_proj_perp_W1 W1) sc"
    and "(\<And>h. h < H \<Longrightarrow> 0 < sc h) \<Longrightarrow>
           gm6_relu_branch_out H (gm6_scale_W1 W1 sc) (gm6_scale_b1 b1 sc)
             (gm6_inv_scale_W2 W2 sc) b2 phi c =
           gm6_relu_branch_out H W1 b1 W2 b2 phi c"
    and "\<lbrakk>\<And>h. h < H \<Longrightarrow> 0 < sc h; gm6_dot8 gm6_v_null_lemma63 phi = 0\<rbrakk> \<Longrightarrow>
           gm6_relu_branch_out H (gm6_scale_W1 (gm6_shift_W1_null W1 alpha) sc)
             (gm6_scale_b1 b1 sc) (gm6_inv_scale_W2 W2 sc) b2 phi c =
           gm6_relu_branch_out H W1 b1 W2 b2 phi c"
    and "(\<And>h. h < H \<Longrightarrow> 0 < sc h) \<Longrightarrow>
           gm6_relu_branch_out H (gm6_scale_W1 (gm6_proj_perp_W1 W1) sc)
             (gm6_scale_b1 b1 sc) (gm6_inv_scale_W2 W2 sc) b2
             (gm6_spindiode_feat8_ideal r) c =
           gm6_relu_branch_out H W1 b1 W2 b2 (gm6_spindiode_feat8_ideal r) c"
    and "(20 :: real) / (1 / 20) = 400"
proof -
  show "gm6_proj_perp_W1 (gm6_scale_W1 W1 sc) = gm6_scale_W1 (gm6_proj_perp_W1 W1) sc"
  proof (intro ext)
    fix j h :: nat
    have "gm6_proj_perp_W1 (gm6_scale_W1 W1 sc) j h =
          W1 j h * sc h
          - ((1 / 18) * gm6_dot8 gm6_v_null_lemma63 (\<lambda>i. W1 i h * sc h)) * gm6_v_null_lemma63 j"
      unfolding gm6_proj_perp_W1_def gm6_scale_W1_def gm6_proj_perp_vec8_def ..
    also have "... =
          (W1 j h - ((1 / 18) * gm6_dot8 gm6_v_null_lemma63 (\<lambda>i. W1 i h)) * gm6_v_null_lemma63 j)
          * sc h"
      unfolding gm6_dot8_scale_right by (simp add: algebra_simps)
    also have "... = gm6_scale_W1 (gm6_proj_perp_W1 W1) sc j h"
      unfolding gm6_scale_W1_def gm6_proj_perp_W1_def gm6_proj_perp_vec8_def ..
    finally show "gm6_proj_perp_W1 (gm6_scale_W1 W1 sc) j h =
                  gm6_scale_W1 (gm6_proj_perp_W1 W1) sc j h" .
  qed

  have h_scale_gen:
    "\<And>W1a p. (\<And>h. h < H \<Longrightarrow> 0 < sc h) \<Longrightarrow>
       gm6_relu_branch_out H (gm6_scale_W1 W1a sc) (gm6_scale_b1 b1 sc)
         (gm6_inv_scale_W2 W2 sc) b2 p c =
       gm6_relu_branch_out H W1a b1 W2 b2 p c"
  proof -
    fix W1a :: "nat \<Rightarrow> nat \<Rightarrow> real" and p :: "nat \<Rightarrow> real"
    assume h_sc_pos: "\<And>h. h < H \<Longrightarrow> 0 < sc h"
    have h_sum_eq:
      "(\<Sum>h<H. holst_relu (gm6_scale_b1 b1 sc h + (\<Sum>j<8. p j * gm6_scale_W1 W1a sc j h))
               * gm6_inv_scale_W2 W2 sc h c) =
       (\<Sum>h<H. holst_relu (b1 h + (\<Sum>j<8. p j * W1a j h)) * W2 h c)"
    proof (rule sum.cong[OF refl])
      fix h :: nat
      assume "h \<in> {..<H}"
      then have hh: "h < H" by simp
      have hpos: "0 < sc h" by (rule h_sc_pos[OF hh])
      have hnz: "sc h \<noteq> 0" using hpos by linarith

      have "(\<Sum>j<8. p j * gm6_scale_W1 W1a sc j h) =
            gm6_sum8_idx (\<lambda>j. p j * (W1a j h * sc h))"
        unfolding gm6_scale_W1_def by (rule gm6_sum_lessThan_8)
      also have "... = sc h * gm6_sum8_idx (\<lambda>j. p j * W1a j h)"
        unfolding gm6_sum8_idx_def by (simp add: algebra_simps)
      also have "... = sc h * (\<Sum>j<8. p j * W1a j h)"
        unfolding gm6_sum_lessThan_8 ..
      finally have h_inner:
        "(\<Sum>j<8. p j * gm6_scale_W1 W1a sc j h) = sc h * (\<Sum>j<8. p j * W1a j h)" .

      have h_pre:
        "gm6_scale_b1 b1 sc h + (\<Sum>j<8. p j * gm6_scale_W1 W1a sc j h) =
         sc h * (b1 h + (\<Sum>j<8. p j * W1a j h))"
        unfolding gm6_scale_b1_def h_inner by (simp add: algebra_simps)

      let ?R = "holst_relu (b1 h + (\<Sum>j<8. p j * W1a j h))"
      have h_relu:
        "holst_relu (gm6_scale_b1 b1 sc h + (\<Sum>j<8. p j * gm6_scale_W1 W1a sc j h)) =
         sc h * ?R"
        unfolding h_pre by (rule gm6_holst_relu_pos_homog[OF hpos])

      have h_w2_cancel: "sc h * (W2 h c / sc h) = W2 h c"
        using hnz by simp

      have "holst_relu (gm6_scale_b1 b1 sc h + (\<Sum>j<8. p j * gm6_scale_W1 W1a sc j h))
            * gm6_inv_scale_W2 W2 sc h c =
            (sc h * ?R) * (W2 h c / sc h)"
        unfolding h_relu gm6_inv_scale_W2_def ..
      also have "... = ?R * (sc h * (W2 h c / sc h))"
        by (simp add: algebra_simps)
      also have "... = ?R * W2 h c"
        unfolding h_w2_cancel ..
      finally show
        "holst_relu (gm6_scale_b1 b1 sc h + (\<Sum>j<8. p j * gm6_scale_W1 W1a sc j h))
         * gm6_inv_scale_W2 W2 sc h c =
         ?R * W2 h c" .
    qed
    show "gm6_relu_branch_out H (gm6_scale_W1 W1a sc) (gm6_scale_b1 b1 sc)
            (gm6_inv_scale_W2 W2 sc) b2 p c =
          gm6_relu_branch_out H W1a b1 W2 b2 p c"
      unfolding gm6_relu_branch_out_def h_sum_eq ..
  qed

  show "(\<And>h. h < H \<Longrightarrow> 0 < sc h) \<Longrightarrow>
          gm6_relu_branch_out H (gm6_scale_W1 W1 sc) (gm6_scale_b1 b1 sc)
            (gm6_inv_scale_W2 W2 sc) b2 phi c =
          gm6_relu_branch_out H W1 b1 W2 b2 phi c"
    by (rule h_scale_gen)

  show "\<lbrakk>\<And>h. h < H \<Longrightarrow> 0 < sc h; gm6_dot8 gm6_v_null_lemma63 phi = 0\<rbrakk> \<Longrightarrow>
          gm6_relu_branch_out H (gm6_scale_W1 (gm6_shift_W1_null W1 alpha) sc)
            (gm6_scale_b1 b1 sc) (gm6_inv_scale_W2 W2 sc) b2 phi c =
          gm6_relu_branch_out H W1 b1 W2 b2 phi c"
  proof -
    assume h_pos: "\<And>h. h < H \<Longrightarrow> 0 < sc h"
       and h_phi0: "gm6_dot8 gm6_v_null_lemma63 phi = 0"
    have "gm6_relu_branch_out H (gm6_scale_W1 (gm6_shift_W1_null W1 alpha) sc)
            (gm6_scale_b1 b1 sc) (gm6_inv_scale_W2 W2 sc) b2 phi c =
          gm6_relu_branch_out H (gm6_shift_W1_null W1 alpha) b1 W2 b2 phi c"
      by (rule h_scale_gen[OF h_pos])
    also have "... = gm6_relu_branch_out H W1 b1 W2 b2 phi c"
      by (rule gm6_relu_branch_gauge_null_shift_and_proj_invariance(2)[OF h_phi0])
    finally show ?thesis .
  qed

  show "(\<And>h. h < H \<Longrightarrow> 0 < sc h) \<Longrightarrow>
          gm6_relu_branch_out H (gm6_scale_W1 (gm6_proj_perp_W1 W1) sc)
            (gm6_scale_b1 b1 sc) (gm6_inv_scale_W2 W2 sc) b2
            (gm6_spindiode_feat8_ideal r) c =
          gm6_relu_branch_out H W1 b1 W2 b2 (gm6_spindiode_feat8_ideal r) c"
  proof -
    assume h_pos: "\<And>h. h < H \<Longrightarrow> 0 < sc h"
    have "gm6_relu_branch_out H (gm6_scale_W1 (gm6_proj_perp_W1 W1) sc)
            (gm6_scale_b1 b1 sc) (gm6_inv_scale_W2 W2 sc) b2
            (gm6_spindiode_feat8_ideal r) c =
          gm6_relu_branch_out H (gm6_proj_perp_W1 W1) b1 W2 b2
            (gm6_spindiode_feat8_ideal r) c"
      by (rule h_scale_gen[OF h_pos])
    also have "... = gm6_relu_branch_out H W1 b1 W2 b2 (gm6_spindiode_feat8_ideal r) c"
      by (rule gm6_relu_branch_gauge_null_shift_and_proj_invariance(5))
    finally show ?thesis .
  qed

  show "(20 :: real) / (1 / 20) = 400"
    by simp
qed

(* --- Keller Jordans 5-stufiges Muon-Polynom newton_schulz_5 --- *)

definition gm6_ns5_a :: real where
  "gm6_ns5_a = 34445 / 10000"

definition gm6_ns5_b :: real where
  "gm6_ns5_b = - (47750 / 10000)"

definition gm6_ns5_c :: real where
  "gm6_ns5_c = 20315 / 10000"

definition gm6_ns5_poly :: "real \<Rightarrow> real" where
  "gm6_ns5_poly s = gm6_ns5_a * s + gm6_ns5_b * (s ^ 3) + gm6_ns5_c * (s ^ 5)"

definition gm6_ns5_iter5 :: "real \<Rightarrow> real" where
  "gm6_ns5_iter5 s =
     gm6_ns5_poly (gm6_ns5_poly (gm6_ns5_poly (gm6_ns5_poly (gm6_ns5_poly s))))"

lemma gm6_pow3_pow5_expand:
  fixes s :: real
  shows "s ^ 3 = s * (s * s)"
    and "s ^ 5 = s * ((s * s) * (s * s))"
proof -
  have h3: "(3 :: nat) = Suc (Suc (Suc 0))"
    and h5: "(5 :: nat) = Suc (Suc (Suc (Suc (Suc 0))))"
    by simp_all
  show "s ^ 3 = s * (s * s)"
    unfolding h3 by (simp add: algebra_simps)
  show "s ^ 5 = s * ((s * s) * (s * s))"
    unfolding h5 by (simp add: algebra_simps)
qed

lemma gm6_pos_pow2_pow3_pow5:
  fixes x :: real
  assumes hx: "0 < x"
  shows "0 < x ^ 2"
    and "0 < x ^ 3"
    and "0 < x ^ 5"
proof -
  have h2: "0 < x * x"
    by (rule mult_pos_pos[OF hx hx])
  show "0 < x ^ 2"
    unfolding power2_eq_square by (rule h2)
  have h3: "0 < x * (x * x)"
    by (rule mult_pos_pos[OF hx h2])
  show "0 < x ^ 3"
    unfolding gm6_pow3_pow5_expand(1) by (rule h3)
  have h4: "0 < (x * x) * (x * x)"
    by (rule mult_pos_pos[OF h2 h2])
  have h5: "0 < x * ((x * x) * (x * x))"
    by (rule mult_pos_pos[OF hx h4])
  show "0 < x ^ 5"
    unfolding gm6_pow3_pow5_expand(2) by (rule h5)
qed

lemma gm6_sq_le_hundredth:
  fixes x :: real
  assumes hx_pos: "0 < x"
    and hx_hi: "x \<le> 1 / 100"
  shows "x ^ 2 \<le> 1 / 10000"
proof -
  have hx_nn: "0 \<le> x" using hx_pos by linarith
  have hc_nn: "(0 :: real) \<le> 1 / 100" by simp
  have h1: "x * x \<le> (1 / 100) * x"
    by (rule mult_right_mono[OF hx_hi hx_nn])
  have h2: "(1 / 100) * x \<le> (1 / 100) * (1 / 100)"
    by (rule mult_left_mono[OF hx_hi hc_nn])
  have "x ^ 2 = x * x"
    by (rule power2_eq_square)
  also have "... \<le> (1 / 100) * (1 / 100)"
    by (rule order_trans[OF h1 h2])
  also have "... = 1 / 10000"
    by simp
  finally show "x ^ 2 \<le> 1 / 10000" .
qed

lemma gm6_ns5_poly_sandwich_on_hundredth:
  fixes x :: real
  assumes hx_pos: "0 < x"
    and hx_hi: "x \<le> 1 / 100"
  shows "(3444 / 1000) * x < gm6_ns5_poly x"
    and "gm6_ns5_poly x < 4 * x"
proof -
  have hx2: "x ^ 2 \<le> 1 / 10000"
    by (rule gm6_sq_le_hundredth[OF hx_pos hx_hi])
  have hx3_pos: "0 < x ^ 3"
    by (rule gm6_pos_pow2_pow3_pow5(2)[OF hx_pos])
  have hx5_pos: "0 < x ^ 5"
    by (rule gm6_pos_pow2_pow3_pow5(3)[OF hx_pos])

  have h_id_lo:
    "gm6_ns5_poly x - (3444 / 1000) * x =
     x * ((5 / 10000) - (47750 / 10000) * (x ^ 2)) + (20315 / 10000) * (x ^ 5)"
    unfolding gm6_ns5_poly_def gm6_ns5_a_def gm6_ns5_b_def gm6_ns5_c_def
              gm6_pow3_pow5_expand(1) power2_eq_square
    by (simp add: algebra_simps)
  have h_br_lo: "0 < (5 / 10000) - (47750 / 10000) * (x ^ 2)"
    using hx2 by linarith
  have h_t1: "0 < x * ((5 / 10000) - (47750 / 10000) * (x ^ 2))"
    by (rule mult_pos_pos[OF hx_pos h_br_lo])
  have hc_pos: "(0 :: real) < 20315 / 10000"
    by simp
  have h_t2: "0 < (20315 / 10000) * (x ^ 5)"
    by (rule mult_pos_pos[OF hc_pos hx5_pos])
  show "(3444 / 1000) * x < gm6_ns5_poly x"
    using h_id_lo h_t1 h_t2 by linarith

  have h_id_hi:
    "4 * x - gm6_ns5_poly x =
     (5555 / 10000) * x + (x ^ 3) * ((47750 / 10000) - (20315 / 10000) * (x ^ 2))"
    unfolding gm6_ns5_poly_def gm6_ns5_a_def gm6_ns5_b_def gm6_ns5_c_def
              gm6_pow3_pow5_expand power2_eq_square
    by (simp add: algebra_simps)
  have h_u1: "0 < (5555 / 10000) * x"
    using hx_pos by linarith
  have h_br_hi: "0 < (47750 / 10000) - (20315 / 10000) * (x ^ 2)"
    using hx2 by linarith
  have h_u2: "0 < (x ^ 3) * ((47750 / 10000) - (20315 / 10000) * (x ^ 2))"
    by (rule mult_pos_pos[OF hx3_pos h_br_hi])
  show "gm6_ns5_poly x < 4 * x"
    using h_id_hi h_u1 h_u2 by linarith
qed

theorem gm6_muon_ns5_zero_fixpoint_odd_parity_and_484x_small_sv_gain:
  fixes s :: real
  shows "gm6_ns5_poly 0 = 0"
    and "gm6_ns5_iter5 0 = 0"
    and "gm6_ns5_poly (- s) = - gm6_ns5_poly s"
    and "gm6_ns5_iter5 (- s) = - gm6_ns5_iter5 s"
    and "gm6_ns5_poly s - gm6_ns5_a * s = (s ^ 3) * (gm6_ns5_b + gm6_ns5_c * (s ^ 2))"
    and "gm6_ns5_poly 1 = 701 / 1000"
    and "484 < gm6_ns5_a ^ 5 \<and> gm6_ns5_a ^ 5 < 485"
    and "\<lbrakk>0 < s; s \<le> 1 / 100000\<rbrakk> \<Longrightarrow> 484 * s < gm6_ns5_iter5 s"
proof -
  show h_p0: "gm6_ns5_poly 0 = 0"
    unfolding gm6_ns5_poly_def by simp

  show "gm6_ns5_iter5 0 = 0"
    unfolding gm6_ns5_iter5_def h_p0 ..

  have h_odd1: "\<And>x. gm6_ns5_poly (- x) = - gm6_ns5_poly x"
    unfolding gm6_ns5_poly_def gm6_pow3_pow5_expand
    by (simp add: algebra_simps)

  show "gm6_ns5_poly (- s) = - gm6_ns5_poly s"
    by (rule h_odd1)

  show "gm6_ns5_iter5 (- s) = - gm6_ns5_iter5 s"
    unfolding gm6_ns5_iter5_def h_odd1 ..

  show "gm6_ns5_poly s - gm6_ns5_a * s = (s ^ 3) * (gm6_ns5_b + gm6_ns5_c * (s ^ 2))"
    unfolding gm6_ns5_poly_def gm6_pow3_pow5_expand power2_eq_square
    by (simp add: algebra_simps)

  show "gm6_ns5_poly 1 = 701 / 1000"
    unfolding gm6_ns5_poly_def gm6_ns5_a_def gm6_ns5_b_def gm6_ns5_c_def
    by simp

  have h_a5_mul:
    "gm6_ns5_a ^ 5 =
     gm6_ns5_a * ((gm6_ns5_a * gm6_ns5_a) * (gm6_ns5_a * gm6_ns5_a))"
    by (rule gm6_pow3_pow5_expand(2))
  show "484 < gm6_ns5_a ^ 5 \<and> gm6_ns5_a ^ 5 < 485"
    unfolding gm6_pow3_pow5_expand(2)
    unfolding gm6_ns5_a_def
    by simp

  show "\<lbrakk>0 < s; s \<le> 1 / 100000\<rbrakk> \<Longrightarrow> 484 * s < gm6_ns5_iter5 s"
  proof -
    assume hs_pos: "0 < s" and hs_hi: "s \<le> 1 / 100000"
    let ?q = "3444 / 1000 :: real"
    let ?x1 = "gm6_ns5_poly s"
    let ?x2 = "gm6_ns5_poly ?x1"
    let ?x3 = "gm6_ns5_poly ?x2"
    let ?x4 = "gm6_ns5_poly ?x3"
    let ?x5 = "gm6_ns5_poly ?x4"

    have hq_pos: "0 < ?q" by simp

    have hs_c: "s \<le> 1 / 100" using hs_hi by linarith
    have lo1: "?q * s < ?x1"
      by (rule gm6_ns5_poly_sandwich_on_hundredth(1)[OF hs_pos hs_c])
    have hi1: "?x1 < 4 * s"
      by (rule gm6_ns5_poly_sandwich_on_hundredth(2)[OF hs_pos hs_c])
    have hx1_pos: "0 < ?x1" using hs_pos lo1 by linarith
    have u1: "?x1 \<le> 4 / 100000" using hs_hi hi1 by linarith
    have hx1_c: "?x1 \<le> 1 / 100" using u1 by linarith

    have lo2: "?q * ?x1 < ?x2"
      by (rule gm6_ns5_poly_sandwich_on_hundredth(1)[OF hx1_pos hx1_c])
    have hi2: "?x2 < 4 * ?x1"
      by (rule gm6_ns5_poly_sandwich_on_hundredth(2)[OF hx1_pos hx1_c])
    have hx2_pos: "0 < ?x2" using hx1_pos lo2 by linarith
    have u2: "?x2 \<le> 16 / 100000" using u1 hi2 by linarith
    have hx2_c: "?x2 \<le> 1 / 100" using u2 by linarith

    have lo3: "?q * ?x2 < ?x3"
      by (rule gm6_ns5_poly_sandwich_on_hundredth(1)[OF hx2_pos hx2_c])
    have hi3: "?x3 < 4 * ?x2"
      by (rule gm6_ns5_poly_sandwich_on_hundredth(2)[OF hx2_pos hx2_c])
    have hx3_pos: "0 < ?x3" using hx2_pos lo3 by linarith
    have u3: "?x3 \<le> 64 / 100000" using u2 hi3 by linarith
    have hx3_c: "?x3 \<le> 1 / 100" using u3 by linarith

    have lo4: "?q * ?x3 < ?x4"
      by (rule gm6_ns5_poly_sandwich_on_hundredth(1)[OF hx3_pos hx3_c])
    have hi4: "?x4 < 4 * ?x3"
      by (rule gm6_ns5_poly_sandwich_on_hundredth(2)[OF hx3_pos hx3_c])
    have hx4_pos: "0 < ?x4" using hx3_pos lo4 by linarith
    have u4: "?x4 \<le> 256 / 100000" using u3 hi4 by linarith
    have hx4_c: "?x4 \<le> 1 / 100" using u4 by linarith

    have lo5: "?q * ?x4 < ?x5"
      by (rule gm6_ns5_poly_sandwich_on_hundredth(1)[OF hx4_pos hx4_c])

    have m1: "?q * (?q * s) < ?q * ?x1"
      by (rule mult_strict_left_mono[OF lo1 hq_pos])
    have c2: "?q * (?q * s) < ?x2"
      by (rule less_trans[OF m1 lo2])

    have m2: "?q * (?q * (?q * s)) < ?q * ?x2"
      by (rule mult_strict_left_mono[OF c2 hq_pos])
    have c3: "?q * (?q * (?q * s)) < ?x3"
      by (rule less_trans[OF m2 lo3])

    have m3: "?q * (?q * (?q * (?q * s))) < ?q * ?x3"
      by (rule mult_strict_left_mono[OF c3 hq_pos])
    have c4: "?q * (?q * (?q * (?q * s))) < ?x4"
      by (rule less_trans[OF m3 lo4])

    have m4: "?q * (?q * (?q * (?q * (?q * s)))) < ?q * ?x4"
      by (rule mult_strict_left_mono[OF c4 hq_pos])
    have c5: "?q * (?q * (?q * (?q * (?q * s)))) < ?x5"
      by (rule less_trans[OF m4 lo5])

    have h_q5_gt: "(484 :: real) < ?q * (?q * (?q * (?q * ?q)))"
      by simp
    have h_484_s: "484 * s < (?q * (?q * (?q * (?q * ?q)))) * s"
      by (rule mult_strict_right_mono[OF h_q5_gt hs_pos])
    have h_assoc5:
      "(?q * (?q * (?q * (?q * ?q)))) * s = ?q * (?q * (?q * (?q * (?q * s))))"
      by (simp only: mult.assoc)
    have h_484_rhs: "484 * s < ?q * (?q * (?q * (?q * (?q * s))))"
      using h_484_s unfolding h_assoc5 .

    show "484 * s < gm6_ns5_iter5 s"
      unfolding gm6_ns5_iter5_def
      by (rule less_trans[OF h_484_rhs c5])
  qed
qed


(* =========================================================================
   BAUSTEIN 3 (HEADER -- FOLGT NACH GITHUB-CI-CHECK VON BAUSTEIN 2):
   LEO VAN NIEROPS TRANSFORMER-EICHGRUPPE SO(d_e - 1) x GL(d_h)^(2*n_h) x R_{>0}^(d_f)
   Literatur: Leo van Nierop, "Transformer models are gauge invariant:
     A mathematical connection between AI and particle physics" (arXiv:2412.14543)
   Referenz: gauge_muon_holstermann_4rail_lab.py (v3, Panel A, [F6] & [F12])
     - Strikte LayerNorm-Zentrierung (g_0 * 1_8 = 1_8) & Nach-LN-Projektor
       P_LN = I_8 - (1/8) * 1_8 * 1_8^T auf 1_8^perp
     - Strikte Nicht-Kommutativitaet von Vor-LN-P_perp (Lemma 6.3) und Nach-LN-P_LN
       wegen <v_null, 1_8> = - 4 ~= 0 (P_LN o P_perp ~= P_perp o P_LN)
     - Parameter-Bilanz des 8D-Blocks (d_e=8, n_h=2, d_h=4, d_f=12):
       448 Gesamtparameter -> 97 flache Eichrichtungen (= 76 explizit block-fixiert
       aus GL(4)^4 x R_{>0}^12 + 21 kovariant aus SO(7)), 351 effektiv eichfrei
   Geplante Definitionen & Hauptsatz-Signaturen:
     - gm6_ones8_vec, gm6_proj_ln_zero_mean_vec8
     - gm6_vn_block_params d_e n_h d_h d_f
     - gm6_vn_explicit_fixed_dim n_h d_h d_f
     - gm6_vn_so_covariant_dim d_e
     - gm6_vn_total_flat_dim d_e n_h d_h d_f
     - theorem gm6_pre_ln_perp_and_post_ln_projectors_do_not_commute
     - theorem gm6_van_nierop_8d_448_to_97_split_76_fixed_21_covariant
   ========================================================================= *)


(* =========================================================================
   BAUSTEIN 4 (HEADER -- FOLGT IN AUSBAUSTUFE 3):
   NICHT-ABELSCHE DUAL-YANG-MILLS-KRUEMMUNGSWIRKUNG & GEOMETRISCHER BETH-FIXPUNKT
   Literatur:
     1. Leo van Nierop, "Transformer models are gauge invariant:
        A mathematical connection between AI and particle physics" (arXiv:2412.14543)
        -> Faser-Transport M_a = L_a * V_a & Feldstaerke F_{ab}^fiber = [M_a, M_b]
     2. Mohammadreza Nehzati, "Advanced Mathematical Extensions of Data Field
        Theory: Hyperbolic Geometry, Gauge Theory, and Higher Structures" (2026)
        -> Objekt-Routing-Feldstaerke C_{ab}^tok = [A^(a), A^(b)] auf den
           Attention-Matrizen & Multi-Seed-Stabilitaet (Antwort auf Tab. E1)
   Referenz: gauge_muon_holstermann_4rail_lab.py (v3, Panels A, E & F, [F7]-[F10])
     - Nichtnegativitaet S_YM >= 0 und Verschwinden genau bei Kommutativitaet
       ([M_a, M_b] = 0 bzw. [A^(a), A^(b)] = 0)
     - Exakte GL(d_h)-Kopf- und orthogonale SO(d_e - 1)-Eichinvarianz beider
       Dual-Yang-Mills-Terme (im Gegensatz zum eichbrechenden naiven L_2-Term)
     - Geometrischer Beth-Fixpunkt [F10] auf n_c = 6 physikalischen Objekten
       (5 GRIN-OAM-Schalen m=1..5 + Beth-Null-Anker am Index 5):
       Beth-Lesekopf A^(1) = 1_6 * e_5^T und zeilenstochastischer Nachbarschalen-
       Kopf A^(2) mit stationaerem Beth-Anker (e_5^T * A^(2) = e_5^T) erfuellen
       exakt [A^(1), A^(2)] = 0
   Geplante Definitionen & Hauptsatz-Signaturen:
     - gm6_mat_commutator, gm6_head_transport
     - gm6_ym_fiber_curvature, gm6_ym_token_curvature, gm6_ym_frob_sq
     - gm6_beth_anchor_reader6, gm6_peer_shell_stationary6
     - theorem gm6_dual_yang_mills_nonneg_and_zero_iff_heads_commute
     - theorem gm6_dual_yang_mills_gl_head_and_orthogonal_so_gauge_invariance
     - theorem gm6_beth_fixed_point_reader_peer_commutator_zero
   ========================================================================= *)


(* =========================================================================
   PARALLEL- & FOLGEDATEIEN IM ROOT-BAUM (SCHRITT 6):
     1. Qudit_Ladder_Five_Shell_Demux.thy (AKTIV & VOLL BEWIESEN:
        eigenstaendiger ML-freier Optik-/Qudit-Vertex zu Panel D mit
        TOOL_ID / INPUT_VARS / OUTPUT_CERT / theorem execute_task fuer
        21.120 -> N=5..2 Stufenkaskade & 5x(4x4)-GRIN-OAM-Schalen-Demux)
     2. Vertex_Slot_Superdence_Fock_Holstermann_ML.thy (finaler ML-Endpunkt am
        Ende des ROOT-Baums, importiert Gauge_Muon_Holstermann_Bridge)
   ========================================================================= *)


end
