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
   BAUSTEIN 2 (HEADER -- KAPPA=400 ReLU-SKALIERUNGSEICHUNG & MUON-NS5-POLYNOM):
   POSITIVE ReLU-SKALIERUNGSEICHUNG (R_{>0}^H) & KELLER JORDANS MUON-POLYNOM
   newton_schulz_5: p(s) = (34445/10000)*s - (47750/10000)*s^3 + (20315/10000)*s^5
   Geplante Definitionen & Hauptsatz-Signaturen:
     - gm6_scale_W1, gm6_scale_b1, gm6_inv_scale_W2
     - gm6_ns5_a = 34445 / 10000, gm6_ns5_b = - (47750 / 10000), gm6_ns5_c = 20315 / 10000
     - gm6_ns5_poly, gm6_ns5_iter5
     - theorem gm6_relu_positive_scale_gauge_invariance
     - theorem gm6_muon_ns5_zero_fixpoint_odd_parity_and_484x_small_sv_gain
   ========================================================================= *)


(* =========================================================================
   BAUSTEIN 3 (HEADER -- VAN-NIEROP-EICHGRUPPE, POST-LN-P_LN & NICHTKOMMUTATIVITAET):
   LEO VAN NIEROPS TRANSFORMER-EICHGRUPPE SO(d_e - 1) x GL(d_h)^(2*n_h) x R_{>0}^(d_f),
   POST-LN-PROJEKTOR P_LN AUF 1_8^perp (<v_null, 1_8> = -4 => P_LN o P_perp ~= P_perp o P_LN)
   & PARAMETER-BILANZ 448 -> 97 (= 76 EXPLIZIT BLOCK-FIXIERT + 21 SO(7)-KOVARIANT)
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
   BAUSTEIN 4 (HEADER -- DUAL-YANG-MILLS-KRUEMMUNG & GEOMETRISCHER BETH-FIXPUNKT):
   FASER-YANG-MILLS (M_a = L_a * V_a, F_{ab}^fiber = [M_a, M_b]) & NEHZATI-ROUTING-
   YANG-MILLS (C_{ab}^tok = [A^(a), A^(b)]) INKL. BETH-FIXPUNKT [A^(1), A^(2)] = 0 [F10]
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
     1. Qudit_Ladder_Five_Shell_Demux.thy (BEREITS AKTIV & VOLL BEWIESEN:
        ML-freier Optik-/Qudit-Vertex zu Panel D mit TOOL_ID / INPUT_VARS /
        OUTPUT_CERT / theorem execute_task fuer 21.120 -> N=5..2 & 5x(4x4)-Demux)
     2. Vertex_Slot_Superdence_Fock_Holstermann_ML.thy (finaler ML-Endpunkt am
        Ende des ROOT-Baums, importiert Gauge_Muon_Holstermann_Bridge)
   ========================================================================= *)


(* =========================================================================
   BAUSTEIN 3 (HEADER -- FOLGT IN AUSBAUSTUFE 2):
   LEO VAN NIEROPS TRANSFORMER-EICHGRUPPE SO(d_e - 1) x GL(d_h)^(2*n_h) x R_{>0}^(d_f),
   STRIKTE LAYERNORM-INVARIANZ (g_0 * 1 = 1) & 448 -> 97 (= 76 + 21) BILANZ
   Geplante Definitionen & Hauptsatz-Signaturen:
     - gm6_vn_block_params d_e n_h d_h d_f
     - gm6_vn_explicit_fixed_dim n_h d_h d_f
     - gm6_vn_so_covariant_dim d_e
     - gm6_vn_total_flat_dim d_e n_h d_h d_f
     - theorem gm6_van_nierop_8d_448_to_97_split_76_fixed_21_covariant
   ========================================================================= *)


(* =========================================================================
   AUSBLICK FOLGEDATEIEN IM ROOT-BAUM (NACH ABSCHLUSS DIESER BRIDGE):
     1. Qudit_Ladder_Five_Shell_Demux.thy (eigenstaendiger Optik-/Qudit-Vertex
        mit TOOL_ID / INPUT_VARS / OUTPUT_CERT / theorem execute_task fuer
        21.120 -> N=5..2 Stufenkaskade & 5x(4x4)-GRIN-OAM-Schalen-Demux)
     2. Vertex_Slot_Superdence_Fock_Holstermann_ML.thy (finaler ML-Endpunkt am
        Ende des ROOT-Baums, importiert Gauge_Muon_Holstermann_Bridge)
   ========================================================================= *)

end
