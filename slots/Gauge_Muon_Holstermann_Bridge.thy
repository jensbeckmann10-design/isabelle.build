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

     PARALLEL- & FOLGEDATEIEN IM ROOT-BAUM (SCHRITT 6):
     1. Qudit_Ladder_Five_Shell_Demux.thy (AKTIV & VOLL BEWIESEN:
        eigenstaendiger ML-freier Optik-/Qudit-Vertex zu Panel D mit
        TOOL_ID / INPUT_VARS / OUTPUT_CERT / theorem execute_task fuer
        21.120 -> N=5..2 Stufenkaskade & 5x(4x4)-GRIN-OAM-Schalen-Demux)
     2. Vertex_Slot_Superdence_Fock_Holstermann_ML.thy (finaler ML-Endpunkt am
        Ende des ROOT-Baums, importiert Gauge_Muon_Holstermann_Bridge)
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
   BAUSTEIN 3: LEO VAN NIEROPS TRANSFORMER-EICHGRUPPE
   SO(d_e - 1) x GL(d_h)^(2*n_h) x R_{>0}^(d_f), POST-LN-PROJEKTOR P_LN,
   STRIKTE NICHT-KOMMUTATIVITAET P_LN o P_perp ~= P_perp o P_LN &
   PARAMETER-BILANZ 448 -> 97 (= 76 EXPLIZIT FIXIERT + 21 SO(7)-KOVARIANT)
   Literatur: Leo van Nierop, "Transformer models are gauge invariant:
     A mathematical connection between AI and particle physics" (arXiv:2412.14543)
   Referenz: gauge_muon_holstermann_4rail_lab.py (v3, Panel A, [F6] & [F12])
   ========================================================================= *)

definition gm6_ones8_vec :: "nat \<Rightarrow> real" where
  "gm6_ones8_vec j = (if j < 8 then 1 else 0)"

definition gm6_proj_ln_zero_mean_vec8 :: "(nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real)" where
  "gm6_proj_ln_zero_mean_vec8 u =
     (\<lambda>j. u j - ((1 / 8) * gm6_dot8 gm6_ones8_vec u) * gm6_ones8_vec j)"

lemma gm6_proj_ln_vec8_apply:
  fixes w :: "nat \<Rightarrow> real" and j :: nat
  shows "gm6_proj_ln_zero_mean_vec8 w j =
         w j - ((1 / 8) * gm6_dot8 gm6_ones8_vec w) * gm6_ones8_vec j"
  unfolding gm6_proj_ln_zero_mean_vec8_def ..

definition gm6_proj_ln_right_mat ::
  "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)"
where
  "gm6_proj_ln_right_mat M r j = gm6_proj_ln_zero_mean_vec8 (\<lambda>k. M r k) j"

lemma gm6_ones8_eval_norm8_and_v_null_dot_minus4:
  fixes u :: "nat \<Rightarrow> real"
  shows "gm6_dot8 gm6_ones8_vec u = gm6_sum8_idx u"
    and "gm6_dot8 u gm6_ones8_vec = gm6_sum8_idx u"
    and "gm6_norm8_sq gm6_ones8_vec = 8"
    and "gm6_dot8 gm6_v_null_lemma63 gm6_ones8_vec = - 4"
    and "gm6_dot8 gm6_ones8_vec gm6_v_null_lemma63 = - 4"
proof -
  show "gm6_dot8 gm6_ones8_vec u = gm6_sum8_idx u"
    unfolding gm6_dot8_eval
    unfolding gm6_ones8_vec_def gm6_sum8_idx_def
    by simp
  show "gm6_dot8 u gm6_ones8_vec = gm6_sum8_idx u"
    unfolding gm6_dot8_eval
    unfolding gm6_ones8_vec_def gm6_sum8_idx_def
    by simp
  show "gm6_norm8_sq gm6_ones8_vec = 8"
    unfolding gm6_norm8_sq_eval
    unfolding gm6_ones8_vec_def
    by simp
  show "gm6_dot8 gm6_v_null_lemma63 gm6_ones8_vec = - 4"
    unfolding gm6_v_null_eval_and_norm18(1)
    unfolding gm6_ones8_vec_def
    by simp
  show "gm6_dot8 gm6_ones8_vec gm6_v_null_lemma63 = - 4"
    unfolding gm6_v_null_eval_and_norm18(2)
    unfolding gm6_ones8_vec_def
    by simp
qed

lemma gm6_norm8_sq_shift_ones8:
  fixes u :: "nat \<Rightarrow> real" and a :: real
  shows "gm6_norm8_sq (\<lambda>j. u j - a * gm6_ones8_vec j) =
         gm6_norm8_sq u - 2 * a * gm6_dot8 gm6_ones8_vec u + 8 * (a ^ 2)"
  unfolding gm6_norm8_sq_eval gm6_dot8_eval
  unfolding gm6_ones8_vec_def
  by (simp add: power2_eq_square algebra_simps)

lemma gm6_proj_ln_selfadj:
  fixes x y :: "nat \<Rightarrow> real"
  shows "gm6_dot8 (gm6_proj_ln_zero_mean_vec8 x) y =
         gm6_dot8 x (gm6_proj_ln_zero_mean_vec8 y)"
  unfolding gm6_proj_ln_zero_mean_vec8_def
  unfolding gm6_dot8_eval
  unfolding gm6_ones8_vec_def
  by (simp add: algebra_simps)

theorem gm6_proj_ln_orthogonal_idempotent_and_post_ln_invariance:
  fixes c :: real
    and u v e_bar :: "nat \<Rightarrow> real"
    and M :: "nat \<Rightarrow> nat \<Rightarrow> real"
    and r :: nat
  shows "gm6_dot8 gm6_ones8_vec (gm6_proj_ln_zero_mean_vec8 u) = 0"
    and "gm6_proj_ln_zero_mean_vec8 gm6_ones8_vec = (\<lambda>j. 0)"
    and "gm6_proj_ln_zero_mean_vec8 (gm6_proj_ln_zero_mean_vec8 u) =
         gm6_proj_ln_zero_mean_vec8 u"
    and "gm6_dot8 (gm6_proj_ln_zero_mean_vec8 u) v =
         gm6_dot8 u (gm6_proj_ln_zero_mean_vec8 v)"
    and "gm6_proj_ln_zero_mean_vec8 (\<lambda>j. u j + gm6_ones8_vec j * c) =
         gm6_proj_ln_zero_mean_vec8 u"
    and "gm6_norm8_sq (gm6_proj_ln_zero_mean_vec8 u)
         + (1 / 8) * ((gm6_dot8 gm6_ones8_vec u) ^ 2) =
         gm6_norm8_sq u"
    and "gm6_norm8_sq (gm6_proj_ln_zero_mean_vec8 u) \<le> gm6_norm8_sq u"
    and "gm6_dot8 gm6_ones8_vec e_bar = 0 \<Longrightarrow>
           (\<Sum>j<8. gm6_proj_ln_right_mat M r j * e_bar j) = (\<Sum>j<8. M r j * e_bar j)"
proof -
  let ?mu = "gm6_dot8 gm6_ones8_vec u"
  have h_n1: "gm6_dot8 gm6_ones8_vec gm6_ones8_vec = 8"
    using gm6_ones8_eval_norm8_and_v_null_dot_minus4(3)
    unfolding gm6_norm8_sq_def .

  have "gm6_dot8 gm6_ones8_vec (gm6_proj_ln_zero_mean_vec8 u) =
        ?mu - ((1 / 8) * ?mu) * gm6_dot8 gm6_ones8_vec gm6_ones8_vec"
    unfolding gm6_proj_ln_zero_mean_vec8_def
    by (rule gm6_dot8_linear_and_comm(3))
  also have "... = 0"
    unfolding h_n1 by simp
  finally show h_orth: "gm6_dot8 gm6_ones8_vec (gm6_proj_ln_zero_mean_vec8 u) = 0" .

  show "gm6_proj_ln_zero_mean_vec8 gm6_ones8_vec = (\<lambda>j. 0)"
  proof (intro ext)
    fix j :: nat
    have "gm6_proj_ln_zero_mean_vec8 gm6_ones8_vec j =
          gm6_ones8_vec j
          - ((1 / 8) * gm6_dot8 gm6_ones8_vec gm6_ones8_vec) * gm6_ones8_vec j"
      by (rule gm6_proj_ln_vec8_apply)
    also have "... = 0"
      unfolding h_n1 by simp
    finally show "gm6_proj_ln_zero_mean_vec8 gm6_ones8_vec j = 0" .
  qed

  show "gm6_proj_ln_zero_mean_vec8 (gm6_proj_ln_zero_mean_vec8 u) =
        gm6_proj_ln_zero_mean_vec8 u"
  proof (intro ext)
    fix j :: nat
    let ?pu = "gm6_proj_ln_zero_mean_vec8 u"
    have "gm6_proj_ln_zero_mean_vec8 ?pu j =
          ?pu j - ((1 / 8) * gm6_dot8 gm6_ones8_vec ?pu) * gm6_ones8_vec j"
      by (rule gm6_proj_ln_vec8_apply)
    also have "... = ?pu j"
      unfolding h_orth by simp
    finally show "gm6_proj_ln_zero_mean_vec8 ?pu j = ?pu j" .
  qed

  show "gm6_dot8 (gm6_proj_ln_zero_mean_vec8 u) v =
        gm6_dot8 u (gm6_proj_ln_zero_mean_vec8 v)"
    by (rule gm6_proj_ln_selfadj)

  show "gm6_proj_ln_zero_mean_vec8 (\<lambda>j. u j + gm6_ones8_vec j * c) =
        gm6_proj_ln_zero_mean_vec8 u"
  proof (intro ext)
    fix j :: nat
    have "gm6_dot8 gm6_ones8_vec (\<lambda>i. u i + gm6_ones8_vec i * c) =
          ?mu + c * gm6_dot8 gm6_ones8_vec gm6_ones8_vec"
      by (rule gm6_dot8_linear_and_comm(2))
    also have "... = ?mu + 8 * c"
      unfolding h_n1 by (simp add: algebra_simps)
    finally have h_sh:
      "gm6_dot8 gm6_ones8_vec (\<lambda>i. u i + gm6_ones8_vec i * c) = ?mu + 8 * c" .
    have "gm6_proj_ln_zero_mean_vec8 (\<lambda>i. u i + gm6_ones8_vec i * c) j =
          (u j + gm6_ones8_vec j * c)
          - ((1 / 8) * gm6_dot8 gm6_ones8_vec (\<lambda>i. u i + gm6_ones8_vec i * c))
            * gm6_ones8_vec j"
      by (rule gm6_proj_ln_vec8_apply)
    also have "... = (u j + gm6_ones8_vec j * c) - ((1 / 8) * (?mu + 8 * c)) * gm6_ones8_vec j"
      unfolding h_sh ..
    also have "... = gm6_proj_ln_zero_mean_vec8 u j"
      unfolding gm6_proj_ln_vec8_apply
      by (simp add: algebra_simps)
    finally show "gm6_proj_ln_zero_mean_vec8 (\<lambda>i. u i + gm6_ones8_vec i * c) j =
                  gm6_proj_ln_zero_mean_vec8 u j" .
  qed

  have "gm6_norm8_sq (gm6_proj_ln_zero_mean_vec8 u) =
        gm6_norm8_sq u - 2 * ((1 / 8) * ?mu) * ?mu + 8 * (((1 / 8) * ?mu) ^ 2)"
    unfolding gm6_proj_ln_zero_mean_vec8_def
    by (rule gm6_norm8_sq_shift_ones8)
  also have "... = gm6_norm8_sq u - (1 / 8) * (?mu ^ 2)"
    by (simp add: power2_eq_square algebra_simps)
  finally show h_pyth:
    "gm6_norm8_sq (gm6_proj_ln_zero_mean_vec8 u)
     + (1 / 8) * ((gm6_dot8 gm6_ones8_vec u) ^ 2) =
     gm6_norm8_sq u"
    by linarith

  have h_c_nn: "(0 :: real) \<le> 1 / 8" by simp
  have h_sq_nn: "0 \<le> ?mu ^ 2" by simp
  have h_rem_nn: "0 \<le> (1 / 8) * (?mu ^ 2)"
    by (rule mult_nonneg_nonneg[OF h_c_nn h_sq_nn])
  show "gm6_norm8_sq (gm6_proj_ln_zero_mean_vec8 u) \<le> gm6_norm8_sq u"
    using h_pyth h_rem_nn by linarith

  show "gm6_dot8 gm6_ones8_vec e_bar = 0 \<Longrightarrow>
          (\<Sum>j<8. gm6_proj_ln_right_mat M r j * e_bar j) = (\<Sum>j<8. M r j * e_bar j)"
  proof -
    assume he0: "gm6_dot8 gm6_ones8_vec e_bar = 0"
    have he_fix: "gm6_proj_ln_zero_mean_vec8 e_bar = e_bar"
      by (intro ext) (simp add: gm6_proj_ln_zero_mean_vec8_def he0)
    have "(\<Sum>j<8. gm6_proj_ln_right_mat M r j * e_bar j) =
          gm6_dot8 (gm6_proj_ln_zero_mean_vec8 (\<lambda>k. M r k)) e_bar"
      unfolding gm6_dot8_def gm6_proj_ln_right_mat_def ..
    also have "... = gm6_dot8 (\<lambda>k. M r k) (gm6_proj_ln_zero_mean_vec8 e_bar)"
      by (rule gm6_proj_ln_selfadj)
    also have "... = gm6_dot8 (\<lambda>k. M r k) e_bar"
      unfolding he_fix ..
    also have "... = (\<Sum>j<8. M r j * e_bar j)"
      unfolding gm6_dot8_def ..
    finally show ?thesis .
  qed
qed

(* --- Allgemeine Matrix-Algebra, SO(7)-LayerNorm-Aequivarianz & GL(d_h)-Eichung --- *)

definition gm6_mat_mul ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)"
where
  "gm6_mat_mul K A B r c = (\<Sum>k<K. A r k * B k c)"

definition gm6_mat_T :: "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)" where
  "gm6_mat_T A r c = A c r"

definition gm6_mat_id :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "gm6_mat_id N r c = (if r < N \<and> c < N \<and> r = c then 1 else 0)"

definition gm6_mat8_vec_mul ::
  "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real)"
where
  "gm6_mat8_vec_mul G u i = (if i < 8 then (\<Sum>j<8. G i j * u j) else 0)"

definition gm6_strict_layernorm_vec8 ::
  "real \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real)"
where
  "gm6_strict_layernorm_vec8 eps u =
     (let c = gm6_proj_ln_zero_mean_vec8 u;
          s = sqrt ((1 / 8) * gm6_norm8_sq c + eps)
      in (\<lambda>j. c j / s))"

definition gm6_is_left_inv ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> bool"
where
  "gm6_is_left_inv N Linv L \<longleftrightarrow>
     (\<forall>i<N. \<forall>j<N. gm6_mat_mul N Linv L i j = (if i = j then 1 else 0))"

definition gm6_is_orth8_fixing_ones :: "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> bool" where
  "gm6_is_orth8_fixing_ones G \<longleftrightarrow>
     gm6_is_left_inv 8 (gm6_mat_T G) G \<and>
     gm6_mat8_vec_mul G gm6_ones8_vec = gm6_ones8_vec"

lemma gm6_mat_T_idem:
  fixes A :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "gm6_mat_T (gm6_mat_T A) = A"
  by (intro ext) (simp add: gm6_mat_T_def)

lemma gm6_mat_T_mul:
  fixes K :: nat and A B :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "gm6_mat_T (gm6_mat_mul K A B) = gm6_mat_mul K (gm6_mat_T B) (gm6_mat_T A)"
  by (intro ext) (simp add: gm6_mat_T_def gm6_mat_mul_def mult.commute)

lemma gm6_mat_mul_assoc:
  fixes K M :: nat and A B C :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "gm6_mat_mul M (gm6_mat_mul K A B) C = gm6_mat_mul K A (gm6_mat_mul M B C)"
proof (intro ext)
  fix r c :: nat
  have h1: "(\<Sum>m<M. (\<Sum>k<K. A r k * B k m) * C m c) =
            (\<Sum>m<M. \<Sum>k<K. A r k * (B k m * C m c))"
  proof (rule sum.cong[OF refl])
    fix m :: nat assume "m \<in> {..<M}"
    have "(\<Sum>k<K. A r k * B k m) * C m c = (\<Sum>k<K. (A r k * B k m) * C m c)"
      by (rule sum_distrib_right)
    also have "... = (\<Sum>k<K. A r k * (B k m * C m c))"
      by (simp add: mult.assoc)
    finally show "(\<Sum>k<K. A r k * B k m) * C m c = (\<Sum>k<K. A r k * (B k m * C m c))" .
  qed
  have h2: "(\<Sum>m<M. \<Sum>k<K. A r k * (B k m * C m c)) =
            (\<Sum>k<K. \<Sum>m<M. A r k * (B k m * C m c))"
    by (rule sum.swap)
  have h3: "(\<Sum>k<K. \<Sum>m<M. A r k * (B k m * C m c)) =
            (\<Sum>k<K. A r k * (\<Sum>m<M. B k m * C m c))"
  proof (rule sum.cong[OF refl])
    fix k :: nat assume "k \<in> {..<K}"
    show "(\<Sum>m<M. A r k * (B k m * C m c)) = A r k * (\<Sum>m<M. B k m * C m c)"
      by (rule sum_distrib_left[symmetric])
  qed
  have "gm6_mat_mul M (gm6_mat_mul K A B) C r c =
        (\<Sum>m<M. (\<Sum>k<K. A r k * B k m) * C m c)"
    unfolding gm6_mat_mul_def ..
  also have "... = (\<Sum>m<M. \<Sum>k<K. A r k * (B k m * C m c))"
    by (rule h1)
  also have "... = (\<Sum>k<K. \<Sum>m<M. A r k * (B k m * C m c))"
    by (rule h2)
  also have "... = (\<Sum>k<K. A r k * (\<Sum>m<M. B k m * C m c))"
    by (rule h3)
  also have "... = gm6_mat_mul K A (gm6_mat_mul M B C) r c"
    unfolding gm6_mat_mul_def ..
  finally show "gm6_mat_mul M (gm6_mat_mul K A B) C r c =
                gm6_mat_mul K A (gm6_mat_mul M B C) r c" .
qed

lemma gm6_sum_lessThan_delta:
  fixes N r :: nat and val :: real
  assumes "r < N"
  shows "(\<Sum>k<N. if k = r then val else 0) = val"
  using assms
proof (induct N)
  case 0
  then show ?case by simp
next
  case (Suc N)
  have "(\<Sum>k<Suc N. if k = r then val else 0) =
        (\<Sum>k<N. if k = r then val else 0) + (if N = r then val else 0)"
    by (rule sum.lessThan_Suc)
  also have "... = val"
  proof (cases "r = N")
    case True
    have h_zero: "(\<Sum>k<N. if k = r then val else 0) = (\<Sum>k<N. 0)"
    proof (rule sum.cong[OF refl])
      fix k :: nat assume "k \<in> {..<N}"
      then have "k < N" by simp
      then show "(if k = r then val else 0) = 0"
        using True by simp
    qed
    show ?thesis
      unfolding h_zero using True by simp
  next
    case False
    have hr_lt: "r < N"
      using Suc.prems False by linarith
    have h_ih: "(\<Sum>k<N. if k = r then val else 0) = val"
      by (rule Suc.hyps[OF hr_lt])
    show ?thesis
      unfolding h_ih using False by simp
  qed
  finally show ?case .
qed

lemma gm6_mat_mul_id_left:
  fixes N :: nat and A :: "nat \<Rightarrow> nat \<Rightarrow> real" and r c :: nat
  assumes hr: "r < N"
  shows "gm6_mat_mul N (gm6_mat_id N) A r c = A r c"
proof -
  have h_cong:
    "(\<Sum>k<N. gm6_mat_id N r k * A k c) = (\<Sum>k<N. if k = r then A r c else 0)"
  proof (rule sum.cong[OF refl])
    fix k :: nat assume "k \<in> {..<N}"
    then have hk: "k < N" by simp
    show "gm6_mat_id N r k * A k c = (if k = r then A r c else 0)"
      by (cases "k = r") (simp_all add: gm6_mat_id_def hr hk)
  qed
  have "gm6_mat_mul N (gm6_mat_id N) A r c = (\<Sum>k<N. if k = r then A r c else 0)"
    unfolding gm6_mat_mul_def by (rule h_cong)
  also have "... = A r c"
    by (rule gm6_sum_lessThan_delta[OF hr])
  finally show ?thesis .
qed

lemma gm6_mat_mul_id_right:
  fixes N :: nat and A :: "nat \<Rightarrow> nat \<Rightarrow> real" and r c :: nat
  assumes hc: "c < N"
  shows "gm6_mat_mul N A (gm6_mat_id N) r c = A r c"
proof -
  have h_cong:
    "(\<Sum>k<N. A r k * gm6_mat_id N k c) = (\<Sum>k<N. if k = c then A r c else 0)"
  proof (rule sum.cong[OF refl])
    fix k :: nat assume "k \<in> {..<N}"
    then have hk: "k < N" by simp
    show "A r k * gm6_mat_id N k c = (if k = c then A r c else 0)"
      by (cases "k = c") (simp_all add: gm6_mat_id_def hc hk)
  qed
  have "gm6_mat_mul N A (gm6_mat_id N) r c = (\<Sum>k<N. if k = c then A r c else 0)"
    unfolding gm6_mat_mul_def by (rule h_cong)
  also have "... = A r c"
    by (rule gm6_sum_lessThan_delta[OF hc])
  finally show ?thesis .
qed

lemma gm6_mat_left_inv_cancel:
  fixes N :: nat and Linv L A :: "nat \<Rightarrow> nat \<Rightarrow> real" and r c :: nat
  assumes h_inv: "gm6_is_left_inv N Linv L"
    and hr: "r < N"
  shows "gm6_mat_mul N (gm6_mat_mul N Linv L) A r c = A r c"
proof -
  have h_lhs_def:
    "gm6_mat_mul N (gm6_mat_mul N Linv L) A r c =
     (\<Sum>k<N. gm6_mat_mul N Linv L r k * A k c)"
    unfolding gm6_mat_mul_def ..
  have h_cong:
    "(\<Sum>k<N. gm6_mat_mul N Linv L r k * A k c) = (\<Sum>k<N. gm6_mat_id N r k * A k c)"
  proof (rule sum.cong[OF refl])
    fix k :: nat assume "k \<in> {..<N}"
    then have hk: "k < N" by simp
    have h_rk: "gm6_mat_mul N Linv L r k = (if r = k then 1 else 0)"
      using h_inv hr hk unfolding gm6_is_left_inv_def by blast
    show "gm6_mat_mul N Linv L r k * A k c = gm6_mat_id N r k * A k c"
      unfolding h_rk gm6_mat_id_def using hr hk by simp
  qed
  have h_rhs_def:
    "(\<Sum>k<N. gm6_mat_id N r k * A k c) = gm6_mat_mul N (gm6_mat_id N) A r c"
    unfolding gm6_mat_mul_def ..
  have "gm6_mat_mul N (gm6_mat_mul N Linv L) A r c =
        (\<Sum>k<N. gm6_mat_mul N Linv L r k * A k c)"
    by (rule h_lhs_def)
  also have "... = (\<Sum>k<N. gm6_mat_id N r k * A k c)"
    by (rule h_cong)
  also have "... = gm6_mat_mul N (gm6_mat_id N) A r c"
    by (rule h_rhs_def)
  also have "... = A r c"
    by (rule gm6_mat_mul_id_left[OF hr])
  finally show ?thesis .
qed

lemma gm6_mat_inv_mul_cancel:
  fixes N :: nat and Linv L A :: "nat \<Rightarrow> nat \<Rightarrow> real" and r c :: nat
  assumes h_inv: "gm6_is_left_inv N Linv L"
    and hr: "r < N"
  shows "gm6_mat_mul N Linv (gm6_mat_mul N L A) r c = A r c"
proof -
  have "gm6_mat_mul N Linv (gm6_mat_mul N L A) r c =
        gm6_mat_mul N (gm6_mat_mul N Linv L) A r c"
    by (rule gm6_mat_mul_assoc[symmetric, THEN fun_cong, THEN fun_cong])
  also have "... = A r c"
    by (rule gm6_mat_left_inv_cancel[OF h_inv hr])
  finally show ?thesis .
qed

lemma gm6_mat_sandwich_inv_cancel_assoc:
  fixes N :: nat and B Linv L A :: "nat \<Rightarrow> nat \<Rightarrow> real"
  assumes h_inv: "gm6_is_left_inv N Linv L"
  shows "gm6_mat_mul N B (gm6_mat_mul N Linv (gm6_mat_mul N L A)) = gm6_mat_mul N B A"
proof (intro ext)
  fix r c :: nat
  have "(\<Sum>k<N. B r k * gm6_mat_mul N Linv (gm6_mat_mul N L A) k c) =
        (\<Sum>k<N. B r k * A k c)"
  proof (rule sum.cong[OF refl])
    fix k :: nat assume "k \<in> {..<N}"
    then have hk: "k < N" by simp
    have h_k: "gm6_mat_mul N Linv (gm6_mat_mul N L A) k c = A k c"
      by (rule gm6_mat_inv_mul_cancel[OF h_inv hk])
    show "B r k * gm6_mat_mul N Linv (gm6_mat_mul N L A) k c = B r k * A k c"
      unfolding h_k ..
  qed
  then show "gm6_mat_mul N B (gm6_mat_mul N Linv (gm6_mat_mul N L A)) r c =
             gm6_mat_mul N B A r c"
    unfolding gm6_mat_mul_def .
qed

lemma gm6_gl_bilinear_cancel:
  fixes N :: nat and Hinv H X Y :: "nat \<Rightarrow> nat \<Rightarrow> real"
  assumes hH: "gm6_is_left_inv N Hinv H"
  shows "gm6_mat_mul N (gm6_mat_T (gm6_mat_mul N (gm6_mat_T Hinv) X))
           (gm6_mat_mul N H Y) =
         gm6_mat_mul N (gm6_mat_T X) Y"
proof -
  have "gm6_mat_mul N (gm6_mat_T (gm6_mat_mul N (gm6_mat_T Hinv) X))
          (gm6_mat_mul N H Y) =
        gm6_mat_mul N (gm6_mat_mul N (gm6_mat_T X) Hinv) (gm6_mat_mul N H Y)"
    unfolding gm6_mat_T_mul
    unfolding gm6_mat_T_idem ..
  also have "... = gm6_mat_mul N (gm6_mat_T X) (gm6_mat_mul N Hinv (gm6_mat_mul N H Y))"
    by (rule gm6_mat_mul_assoc)
  also have "... = gm6_mat_mul N (gm6_mat_T X) Y"
    by (rule gm6_mat_sandwich_inv_cancel_assoc[OF hH])
  finally show ?thesis .
qed

lemma gm6_mat8_vec_mul_linear_ops:
  fixes G :: "nat \<Rightarrow> nat \<Rightarrow> real" and u v :: "nat \<Rightarrow> real" and a s :: real
  shows "gm6_mat8_vec_mul G (\<lambda>j. u j - a * v j) =
         (\<lambda>i. gm6_mat8_vec_mul G u i - a * gm6_mat8_vec_mul G v i)"
    and "gm6_mat8_vec_mul G (\<lambda>j. u j / s) = (\<lambda>i. gm6_mat8_vec_mul G u i / s)"
proof -
  show "gm6_mat8_vec_mul G (\<lambda>j. u j - a * v j) =
        (\<lambda>i. gm6_mat8_vec_mul G u i - a * gm6_mat8_vec_mul G v i)"
  proof (intro ext)
    fix i :: nat
    show "gm6_mat8_vec_mul G (\<lambda>j. u j - a * v j) i =
          gm6_mat8_vec_mul G u i - a * gm6_mat8_vec_mul G v i"
    proof (cases "i < 8")
      case True
      have "(\<Sum>j<8. G i j * (u j - a * v j)) =
            gm6_sum8_idx (\<lambda>j. G i j * (u j - a * v j))"
        by (rule gm6_sum_lessThan_8)
      also have "... = gm6_sum8_idx (\<lambda>j. G i j * u j) - a * gm6_sum8_idx (\<lambda>j. G i j * v j)"
        unfolding gm6_sum8_idx_def by (simp add: algebra_simps)
      also have "... = (\<Sum>j<8. G i j * u j) - a * (\<Sum>j<8. G i j * v j)"
        unfolding gm6_sum_lessThan_8 ..
      finally show ?thesis
        unfolding gm6_mat8_vec_mul_def using True by simp
    next
      case False
      show ?thesis
        unfolding gm6_mat8_vec_mul_def using False by simp
    qed
  qed

  show "gm6_mat8_vec_mul G (\<lambda>j. u j / s) = (\<lambda>i. gm6_mat8_vec_mul G u i / s)"
  proof (intro ext)
    fix i :: nat
    show "gm6_mat8_vec_mul G (\<lambda>j. u j / s) i = gm6_mat8_vec_mul G u i / s"
    proof (cases "i < 8")
      case True
      have "(\<Sum>j<8. G i j * (u j / s)) = gm6_sum8_idx (\<lambda>j. G i j * (u j / s))"
        by (rule gm6_sum_lessThan_8)
      also have "... = gm6_sum8_idx (\<lambda>j. G i j * u j) / s"
        unfolding gm6_sum8_idx_def by (simp add: add_divide_distrib)
      also have "... = (\<Sum>j<8. G i j * u j) / s"
        unfolding gm6_sum_lessThan_8 ..
      finally show ?thesis
        unfolding gm6_mat8_vec_mul_def using True by simp
    next
      case False
      show ?thesis
        unfolding gm6_mat8_vec_mul_def using False by simp
    qed
  qed
qed

lemma gm6_orth8_preserves_dot8_norm8_and_mean:
  fixes G :: "nat \<Rightarrow> nat \<Rightarrow> real" and u v :: "nat \<Rightarrow> real"
  assumes hG: "gm6_is_orth8_fixing_ones G"
  shows "gm6_dot8 (gm6_mat8_vec_mul G u) (gm6_mat8_vec_mul G v) = gm6_dot8 u v"
    and "gm6_norm8_sq (gm6_mat8_vec_mul G u) = gm6_norm8_sq u"
    and "gm6_dot8 gm6_ones8_vec (gm6_mat8_vec_mul G u) = gm6_dot8 gm6_ones8_vec u"
proof -
  have h_orth: "gm6_is_left_inv 8 (gm6_mat_T G) G"
    using hG unfolding gm6_is_orth8_fixing_ones_def by simp
  have h_fix1: "gm6_mat8_vec_mul G gm6_ones8_vec = gm6_ones8_vec"
    using hG unfolding gm6_is_orth8_fixing_ones_def by simp

  have h_iso_gen:
    "\<And>x y. gm6_dot8 (gm6_mat8_vec_mul G x) (gm6_mat8_vec_mul G y) = gm6_dot8 x y"
  proof -
    fix x y :: "nat \<Rightarrow> real"
    let ?U = "(\<lambda>r (c :: nat). x r)"
    let ?V = "(\<lambda>r (c :: nat). y r)"
    have h_dot_mat:
      "gm6_dot8 (gm6_mat8_vec_mul G x) (gm6_mat8_vec_mul G y) =
       gm6_mat_mul 8 (gm6_mat_T (gm6_mat_mul 8 G ?U)) (gm6_mat_mul 8 G ?V) 0 0"
    proof -
      have "(\<Sum>k<8. gm6_mat8_vec_mul G x k * gm6_mat8_vec_mul G y k) =
            (\<Sum>k<8. gm6_mat_mul 8 G ?U k 0 * gm6_mat_mul 8 G ?V k 0)"
      proof (rule sum.cong[OF refl])
        fix k :: nat assume "k \<in> {..<8}"
        then have hk: "k < 8" by simp
        show "gm6_mat8_vec_mul G x k * gm6_mat8_vec_mul G y k =
              gm6_mat_mul 8 G ?U k 0 * gm6_mat_mul 8 G ?V k 0"
          unfolding gm6_mat8_vec_mul_def gm6_mat_mul_def using hk by simp
      qed
      then show ?thesis
        unfolding gm6_dot8_def gm6_mat_mul_def gm6_mat_T_def .
    qed

    have h_mat_cancel:
      "gm6_mat_mul 8 (gm6_mat_T ?U)
         (gm6_mat_mul 8 (gm6_mat_T G) (gm6_mat_mul 8 G ?V)) =
       gm6_mat_mul 8 (gm6_mat_T ?U) ?V"
      by (rule gm6_mat_sandwich_inv_cancel_assoc[OF h_orth])

    have "gm6_dot8 (gm6_mat8_vec_mul G x) (gm6_mat8_vec_mul G y) =
          gm6_mat_mul 8 (gm6_mat_T (gm6_mat_mul 8 G ?U)) (gm6_mat_mul 8 G ?V) 0 0"
      by (rule h_dot_mat)
    also have "... =
          gm6_mat_mul 8 (gm6_mat_mul 8 (gm6_mat_T ?U) (gm6_mat_T G)) (gm6_mat_mul 8 G ?V) 0 0"
      unfolding gm6_mat_T_mul ..
    also have "... =
          gm6_mat_mul 8 (gm6_mat_T ?U)
            (gm6_mat_mul 8 (gm6_mat_T G) (gm6_mat_mul 8 G ?V)) 0 0"
      by (rule gm6_mat_mul_assoc[THEN fun_cong, THEN fun_cong])
    also have "... = gm6_mat_mul 8 (gm6_mat_T ?U) ?V 0 0"
      by (rule h_mat_cancel[THEN fun_cong, THEN fun_cong])
    also have "... = gm6_dot8 x y"
      unfolding gm6_mat_mul_def gm6_mat_T_def gm6_dot8_def ..
    finally show "gm6_dot8 (gm6_mat8_vec_mul G x) (gm6_mat8_vec_mul G y) = gm6_dot8 x y" .
  qed

  show "gm6_dot8 (gm6_mat8_vec_mul G u) (gm6_mat8_vec_mul G v) = gm6_dot8 u v"
    by (rule h_iso_gen)

  show "gm6_norm8_sq (gm6_mat8_vec_mul G u) = gm6_norm8_sq u"
    unfolding gm6_norm8_sq_def by (rule h_iso_gen)

  have "gm6_dot8 gm6_ones8_vec (gm6_mat8_vec_mul G u) =
        gm6_dot8 (gm6_mat8_vec_mul G gm6_ones8_vec) (gm6_mat8_vec_mul G u)"
    by (simp only: h_fix1)
  also have "... = gm6_dot8 gm6_ones8_vec u"
    by (rule h_iso_gen)
  finally show "gm6_dot8 gm6_ones8_vec (gm6_mat8_vec_mul G u) = gm6_dot8 gm6_ones8_vec u" .
qed
theorem gm6_van_nierop_layernorm_so7_and_gl_head_gauge_invariance:
  fixes d_h :: nat
    and eps :: real
    and u :: "nat \<Rightarrow> real"
    and G H1 H1_inv H3 H3_inv Qa Ka Va La Ea :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "gm6_is_orth8_fixing_ones (gm6_mat_id 8)"
    and "gm6_dot8 gm6_ones8_vec (gm6_strict_layernorm_vec8 eps u) = 0"
    and "gm6_is_orth8_fixing_ones G \<Longrightarrow>
           gm6_proj_ln_zero_mean_vec8 (gm6_mat8_vec_mul G u) =
           gm6_mat8_vec_mul G (gm6_proj_ln_zero_mean_vec8 u)"
    and "gm6_is_orth8_fixing_ones G \<Longrightarrow>
           gm6_strict_layernorm_vec8 eps (gm6_mat8_vec_mul G u) =
           gm6_mat8_vec_mul G (gm6_strict_layernorm_vec8 eps u)"
    and "\<lbrakk>gm6_is_left_inv 8 (gm6_mat_T G) G; gm6_is_left_inv d_h H1_inv H1\<rbrakk> \<Longrightarrow>
           gm6_mat_mul d_h
             (gm6_mat_T (gm6_mat_mul 8
               (gm6_mat_mul d_h (gm6_mat_T H1_inv) (gm6_mat_mul 8 Qa (gm6_mat_T G)))
               (gm6_mat_mul 8 G Ea)))
             (gm6_mat_mul 8
               (gm6_mat_mul d_h H1 (gm6_mat_mul 8 Ka (gm6_mat_T G)))
               (gm6_mat_mul 8 G Ea)) =
           gm6_mat_mul d_h (gm6_mat_T (gm6_mat_mul 8 Qa Ea)) (gm6_mat_mul 8 Ka Ea)"
    and "gm6_is_left_inv d_h H3_inv H3 \<Longrightarrow>
           gm6_mat_mul d_h
             (gm6_mat_mul d_h (gm6_mat_mul 8 G La) H3_inv)
             (gm6_mat_mul 8 (gm6_mat_mul d_h H3 Va) (gm6_mat_T G)) =
           gm6_mat_mul 8 (gm6_mat_mul 8 G (gm6_mat_mul d_h La Va)) (gm6_mat_T G)"
proof -
  have h_id_sym: "gm6_mat_T (gm6_mat_id 8) = gm6_mat_id 8"
    by (intro ext) (simp add: gm6_mat_T_def gm6_mat_id_def)
  have h_id_orth: "gm6_is_left_inv 8 (gm6_mat_T (gm6_mat_id 8)) (gm6_mat_id 8)"
  proof (unfold gm6_is_left_inv_def, intro allI impI)
    fix i j :: nat assume hi: "i < 8" and hj: "j < 8"
    have "gm6_mat_mul 8 (gm6_mat_T (gm6_mat_id 8)) (gm6_mat_id 8) i j = gm6_mat_id 8 i j"
      unfolding h_id_sym by (rule gm6_mat_mul_id_left[OF hi])
    also have "... = (if i = j then 1 else 0)"
      unfolding gm6_mat_id_def using hi hj by simp
    finally show "gm6_mat_mul 8 (gm6_mat_T (gm6_mat_id 8)) (gm6_mat_id 8) i j =
                  (if i = j then 1 else 0)" .
  qed
  have h_id_ones: "gm6_mat8_vec_mul (gm6_mat_id 8) gm6_ones8_vec = gm6_ones8_vec"
  proof (intro ext)
    fix i :: nat
    show "gm6_mat8_vec_mul (gm6_mat_id 8) gm6_ones8_vec i = gm6_ones8_vec i"
    proof (cases "i < 8")
      case True
      have "(\<Sum>j<8. gm6_mat_id 8 i j * gm6_ones8_vec j) =
            gm6_mat_mul 8 (gm6_mat_id 8) (\<lambda>r c. gm6_ones8_vec r) i 0"
        unfolding gm6_mat_mul_def ..
      also have "... = gm6_ones8_vec i"
        by (rule gm6_mat_mul_id_left[OF True])
      finally show ?thesis
        unfolding gm6_mat8_vec_mul_def using True by simp
    next
      case False
      show ?thesis
        unfolding gm6_mat8_vec_mul_def gm6_ones8_vec_def using False by simp
    qed
  qed
  show "gm6_is_orth8_fixing_ones (gm6_mat_id 8)"
    unfolding gm6_is_orth8_fixing_ones_def
    by (rule conjI[OF h_id_orth h_id_ones])

  show "gm6_dot8 gm6_ones8_vec (gm6_strict_layernorm_vec8 eps u) = 0"
  proof -
    let ?c = "gm6_proj_ln_zero_mean_vec8 u"
    let ?s = "sqrt ((1 / 8) * gm6_norm8_sq ?c + eps)"
    have hc0: "gm6_dot8 gm6_ones8_vec ?c = 0"
      by (rule gm6_proj_ln_orthogonal_idempotent_and_post_ln_invariance(1))
    have "gm6_dot8 gm6_ones8_vec (gm6_strict_layernorm_vec8 eps u) =
          gm6_dot8 gm6_ones8_vec ?c / ?s"
      unfolding gm6_strict_layernorm_vec8_def
      unfolding Let_def
      unfolding gm6_dot8_eval
      unfolding gm6_ones8_vec_def
      by (simp add: add_divide_distrib)
    also have "... = 0"
      unfolding hc0 by simp
    finally show ?thesis .
  qed

  have h_pln_comm:
    "gm6_is_orth8_fixing_ones G \<Longrightarrow>
       gm6_proj_ln_zero_mean_vec8 (gm6_mat8_vec_mul G u) =
       gm6_mat8_vec_mul G (gm6_proj_ln_zero_mean_vec8 u)"
  proof -
    assume hG: "gm6_is_orth8_fixing_ones G"
    have h_fix1: "gm6_mat8_vec_mul G gm6_ones8_vec = gm6_ones8_vec"
      using hG unfolding gm6_is_orth8_fixing_ones_def by simp
    have h_mean: "gm6_dot8 gm6_ones8_vec (gm6_mat8_vec_mul G u) = gm6_dot8 gm6_ones8_vec u"
      by (rule gm6_orth8_preserves_dot8_norm8_and_mean(3)[OF hG])
    have "gm6_proj_ln_zero_mean_vec8 (gm6_mat8_vec_mul G u) =
          (\<lambda>j. gm6_mat8_vec_mul G u j
                - ((1 / 8) * gm6_dot8 gm6_ones8_vec u) * gm6_mat8_vec_mul G gm6_ones8_vec j)"
      unfolding gm6_proj_ln_zero_mean_vec8_def
      unfolding h_mean
      unfolding h_fix1 ..
    also have "... = gm6_mat8_vec_mul G (gm6_proj_ln_zero_mean_vec8 u)"
      unfolding gm6_proj_ln_zero_mean_vec8_def
      unfolding gm6_mat8_vec_mul_linear_ops(1) ..
    finally show "gm6_proj_ln_zero_mean_vec8 (gm6_mat8_vec_mul G u) =
                  gm6_mat8_vec_mul G (gm6_proj_ln_zero_mean_vec8 u)" .
  qed
  show "gm6_is_orth8_fixing_ones G \<Longrightarrow>
          gm6_proj_ln_zero_mean_vec8 (gm6_mat8_vec_mul G u) =
          gm6_mat8_vec_mul G (gm6_proj_ln_zero_mean_vec8 u)"
    by (rule h_pln_comm)

  show "gm6_is_orth8_fixing_ones G \<Longrightarrow>
          gm6_strict_layernorm_vec8 eps (gm6_mat8_vec_mul G u) =
          gm6_mat8_vec_mul G (gm6_strict_layernorm_vec8 eps u)"
  proof -
    assume hG: "gm6_is_orth8_fixing_ones G"
    let ?c = "gm6_proj_ln_zero_mean_vec8 u"
    have hc_eq: "gm6_proj_ln_zero_mean_vec8 (gm6_mat8_vec_mul G u) = gm6_mat8_vec_mul G ?c"
      by (rule h_pln_comm[OF hG])
    have hn_eq: "gm6_norm8_sq (gm6_mat8_vec_mul G ?c) = gm6_norm8_sq ?c"
      by (rule gm6_orth8_preserves_dot8_norm8_and_mean(2)[OF hG])
    show "gm6_strict_layernorm_vec8 eps (gm6_mat8_vec_mul G u) =
          gm6_mat8_vec_mul G (gm6_strict_layernorm_vec8 eps u)"
      unfolding gm6_strict_layernorm_vec8_def
      unfolding Let_def
      unfolding hc_eq
      unfolding hn_eq
      unfolding gm6_mat8_vec_mul_linear_ops(2) ..
  qed

  show "\<lbrakk>gm6_is_left_inv 8 (gm6_mat_T G) G; gm6_is_left_inv d_h H1_inv H1\<rbrakk> \<Longrightarrow>
          gm6_mat_mul d_h
            (gm6_mat_T (gm6_mat_mul 8
              (gm6_mat_mul d_h (gm6_mat_T H1_inv) (gm6_mat_mul 8 Qa (gm6_mat_T G)))
              (gm6_mat_mul 8 G Ea)))
            (gm6_mat_mul 8
              (gm6_mat_mul d_h H1 (gm6_mat_mul 8 Ka (gm6_mat_T G)))
              (gm6_mat_mul 8 G Ea)) =
          gm6_mat_mul d_h (gm6_mat_T (gm6_mat_mul 8 Qa Ea)) (gm6_mat_mul 8 Ka Ea)"
  proof -
    assume hG_orth: "gm6_is_left_inv 8 (gm6_mat_T G) G"
       and hH1_inv: "gm6_is_left_inv d_h H1_inv H1"

    have "gm6_mat_mul 8 (gm6_mat_mul 8 Qa (gm6_mat_T G)) (gm6_mat_mul 8 G Ea) =
          gm6_mat_mul 8 Qa (gm6_mat_mul 8 (gm6_mat_T G) (gm6_mat_mul 8 G Ea))"
      by (rule gm6_mat_mul_assoc)
    also have "... = gm6_mat_mul 8 Qa Ea"
      by (rule gm6_mat_sandwich_inv_cancel_assoc[OF hG_orth])
    finally have h_qe_inner:
      "gm6_mat_mul 8 (gm6_mat_mul 8 Qa (gm6_mat_T G)) (gm6_mat_mul 8 G Ea) =
       gm6_mat_mul 8 Qa Ea" .

    have "gm6_mat_mul 8
            (gm6_mat_mul d_h (gm6_mat_T H1_inv) (gm6_mat_mul 8 Qa (gm6_mat_T G)))
            (gm6_mat_mul 8 G Ea) =
          gm6_mat_mul d_h (gm6_mat_T H1_inv)
            (gm6_mat_mul 8 (gm6_mat_mul 8 Qa (gm6_mat_T G)) (gm6_mat_mul 8 G Ea))"
      by (rule gm6_mat_mul_assoc)
    also have "... = gm6_mat_mul d_h (gm6_mat_T H1_inv) (gm6_mat_mul 8 Qa Ea)"
      unfolding h_qe_inner ..
    finally have h_qe:
      "gm6_mat_mul 8
         (gm6_mat_mul d_h (gm6_mat_T H1_inv) (gm6_mat_mul 8 Qa (gm6_mat_T G)))
         (gm6_mat_mul 8 G Ea) =
       gm6_mat_mul d_h (gm6_mat_T H1_inv) (gm6_mat_mul 8 Qa Ea)" .

    have "gm6_mat_mul 8 (gm6_mat_mul 8 Ka (gm6_mat_T G)) (gm6_mat_mul 8 G Ea) =
          gm6_mat_mul 8 Ka (gm6_mat_mul 8 (gm6_mat_T G) (gm6_mat_mul 8 G Ea))"
      by (rule gm6_mat_mul_assoc)
    also have "... = gm6_mat_mul 8 Ka Ea"
      by (rule gm6_mat_sandwich_inv_cancel_assoc[OF hG_orth])
    finally have h_ke_inner:
      "gm6_mat_mul 8 (gm6_mat_mul 8 Ka (gm6_mat_T G)) (gm6_mat_mul 8 G Ea) =
       gm6_mat_mul 8 Ka Ea" .

    have "gm6_mat_mul 8
            (gm6_mat_mul d_h H1 (gm6_mat_mul 8 Ka (gm6_mat_T G)))
            (gm6_mat_mul 8 G Ea) =
          gm6_mat_mul d_h H1
            (gm6_mat_mul 8 (gm6_mat_mul 8 Ka (gm6_mat_T G)) (gm6_mat_mul 8 G Ea))"
      by (rule gm6_mat_mul_assoc)
    also have "... = gm6_mat_mul d_h H1 (gm6_mat_mul 8 Ka Ea)"
      unfolding h_ke_inner ..
    finally have h_ke:
      "gm6_mat_mul 8
         (gm6_mat_mul d_h H1 (gm6_mat_mul 8 Ka (gm6_mat_T G)))
         (gm6_mat_mul 8 G Ea) =
       gm6_mat_mul d_h H1 (gm6_mat_mul 8 Ka Ea)" .

    show ?thesis
      unfolding h_qe h_ke
      by (rule gm6_gl_bilinear_cancel[OF hH1_inv])
  qed

  show "gm6_is_left_inv d_h H3_inv H3 \<Longrightarrow>
          gm6_mat_mul d_h
            (gm6_mat_mul d_h (gm6_mat_mul 8 G La) H3_inv)
            (gm6_mat_mul 8 (gm6_mat_mul d_h H3 Va) (gm6_mat_T G)) =
          gm6_mat_mul 8 (gm6_mat_mul 8 G (gm6_mat_mul d_h La Va)) (gm6_mat_T G)"
  proof -
    assume hH3_inv: "gm6_is_left_inv d_h H3_inv H3"
    let ?B = "gm6_mat_mul 8 G La"
    let ?A = "gm6_mat_mul 8 Va (gm6_mat_T G)"

    have h_hv:
      "gm6_mat_mul 8 (gm6_mat_mul d_h H3 Va) (gm6_mat_T G) = gm6_mat_mul d_h H3 ?A"
      by (rule gm6_mat_mul_assoc)
    have h_la_a:
      "gm6_mat_mul 8 (gm6_mat_mul d_h La Va) (gm6_mat_T G) = gm6_mat_mul d_h La ?A"
      by (rule gm6_mat_mul_assoc)

    have "gm6_mat_mul d_h (gm6_mat_mul d_h ?B H3_inv)
            (gm6_mat_mul 8 (gm6_mat_mul d_h H3 Va) (gm6_mat_T G)) =
          gm6_mat_mul d_h (gm6_mat_mul d_h ?B H3_inv) (gm6_mat_mul d_h H3 ?A)"
      unfolding h_hv ..
    also have "... = gm6_mat_mul d_h ?B (gm6_mat_mul d_h H3_inv (gm6_mat_mul d_h H3 ?A))"
      by (rule gm6_mat_mul_assoc)
    also have "... = gm6_mat_mul d_h ?B ?A"
      by (rule gm6_mat_sandwich_inv_cancel_assoc[OF hH3_inv])
    also have "... = gm6_mat_mul 8 G (gm6_mat_mul d_h La ?A)"
      by (rule gm6_mat_mul_assoc)
    also have "... = gm6_mat_mul 8 G (gm6_mat_mul 8 (gm6_mat_mul d_h La Va) (gm6_mat_T G))"
      unfolding h_la_a[symmetric] ..
    also have "... = gm6_mat_mul 8 (gm6_mat_mul 8 G (gm6_mat_mul d_h La Va)) (gm6_mat_T G)"
      by (rule gm6_mat_mul_assoc[symmetric])
    finally show ?thesis .
  qed
qed

(* --- Strikte Nicht-Kommutativitaet von Vor-LN-P_perp und Nach-LN-P_LN ([F12]) --- *)

definition gm6_proj_perp_mat8 :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "gm6_proj_perp_mat8 i j =
     (if i < 8 \<and> j < 8
      then (if i = j then 1 else 0)
           - (1 / 18) * gm6_v_null_lemma63 i * gm6_v_null_lemma63 j
      else 0)"

definition gm6_proj_ln_mat8 :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "gm6_proj_ln_mat8 i j =
     (if i < 8 \<and> j < 8
      then (if i = j then 1 else 0) - (1 / 8)
      else 0)"

definition gm6_proj_comm_mat8 :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "gm6_proj_comm_mat8 i j =
     gm6_mat_mul 8 gm6_proj_ln_mat8 gm6_proj_perp_mat8 i j
     - gm6_mat_mul 8 gm6_proj_perp_mat8 gm6_proj_ln_mat8 i j"

definition gm6_frob8_sq :: "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> real" where
  "gm6_frob8_sq A = (\<Sum>i<8. \<Sum>j<8. (A i j) ^ 2)"

lemma gm6_sum8_nested_eval:
  fixes F :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "(\<Sum>a<8. \<Sum>b<8. F a b) = gm6_sum8_idx (\<lambda>a. gm6_sum8_idx (\<lambda>b. F a b))"
proof -
  have "(\<Sum>a<8. \<Sum>b<8. F a b) = (\<Sum>a<8. gm6_sum8_idx (\<lambda>b. F a b))"
    by (rule sum.cong[OF refl]) (rule gm6_sum_lessThan_8)
  also have "... = gm6_sum8_idx (\<lambda>a. gm6_sum8_idx (\<lambda>b. F a b))"
    by (rule gm6_sum_lessThan_8)
  finally show ?thesis .
qed

lemma gm6_sqrt_sq_nonneg:
  fixes x :: real
  assumes hx: "0 \<le> x"
  shows "sqrt (x ^ 2) = x"
  using hx by simp

lemma gm6_proj_ln_perp_mat8_mul_eval:
  fixes i j :: nat
  assumes hi: "i < 8" and hj: "j < 8"
  shows "gm6_mat_mul 8 gm6_proj_ln_mat8 gm6_proj_perp_mat8 i j =
         (if i = j then 1 else 0) - (1 / 8)
         - (1 / 18) * gm6_v_null_lemma63 i * gm6_v_null_lemma63 j
         - (1 / 36) * gm6_v_null_lemma63 j"
proof -
  have h_cong:
    "(\<Sum>k<8. gm6_proj_ln_mat8 i k * gm6_proj_perp_mat8 k j) =
     (\<Sum>k<8. gm6_mat_id 8 i k * gm6_proj_perp_mat8 k j
             - (1 / 8) * gm6_mat_id 8 j k
             + ((1 / 144) * gm6_v_null_lemma63 j) * gm6_v_null_lemma63 k)"
  proof (rule sum.cong[OF refl])
    fix k :: nat assume "k \<in> {..<8}"
    then have hk: "k < 8" by simp
    show "gm6_proj_ln_mat8 i k * gm6_proj_perp_mat8 k j =
          gm6_mat_id 8 i k * gm6_proj_perp_mat8 k j
          - (1 / 8) * gm6_mat_id 8 j k
          + ((1 / 144) * gm6_v_null_lemma63 j) * gm6_v_null_lemma63 k"
      unfolding gm6_proj_ln_mat8_def gm6_proj_perp_mat8_def gm6_mat_id_def
      using hi hj hk by (simp add: algebra_simps)
  qed

  have h_t1:
    "(\<Sum>k<8. gm6_mat_id 8 i k * gm6_proj_perp_mat8 k j) = gm6_proj_perp_mat8 i j"
    using gm6_mat_mul_id_left[OF hi, of gm6_proj_perp_mat8 j]
    unfolding gm6_mat_mul_def .

  have "(\<Sum>k<8. gm6_mat_id 8 j k) = gm6_mat_mul 8 (gm6_mat_id 8) (\<lambda>r c. 1) j 0"
    unfolding gm6_mat_mul_def by simp
  also have "... = 1"
    by (rule gm6_mat_mul_id_left[OF hj])
  finally have h_t2: "(\<Sum>k<8. gm6_mat_id 8 j k) = 1" .

  have "(\<Sum>k<8. gm6_v_null_lemma63 k) = gm6_sum8_idx gm6_v_null_lemma63"
    by (rule gm6_sum_lessThan_8)
  also have "... = - 4"
    unfolding gm6_sum8_idx_def gm6_v_null_lemma63_def by simp
  finally have h_t3: "(\<Sum>k<8. gm6_v_null_lemma63 k) = - 4" .

  have h_lin:
    "(\<Sum>k<8. gm6_mat_id 8 i k * gm6_proj_perp_mat8 k j
            - (1 / 8) * gm6_mat_id 8 j k
            + ((1 / 144) * gm6_v_null_lemma63 j) * gm6_v_null_lemma63 k) =
     (\<Sum>k<8. gm6_mat_id 8 i k * gm6_proj_perp_mat8 k j)
     - (1 / 8) * (\<Sum>k<8. gm6_mat_id 8 j k)
     + ((1 / 144) * gm6_v_null_lemma63 j) * (\<Sum>k<8. gm6_v_null_lemma63 k)"
    by (simp add: sum.distrib sum_subtractf sum_distrib_left)

  have "gm6_mat_mul 8 gm6_proj_ln_mat8 gm6_proj_perp_mat8 i j =
        (\<Sum>k<8. gm6_mat_id 8 i k * gm6_proj_perp_mat8 k j
               - (1 / 8) * gm6_mat_id 8 j k
               + ((1 / 144) * gm6_v_null_lemma63 j) * gm6_v_null_lemma63 k)"
    unfolding gm6_mat_mul_def by (rule h_cong)
  also have "... = (\<Sum>k<8. gm6_mat_id 8 i k * gm6_proj_perp_mat8 k j)
                   - (1 / 8) * (\<Sum>k<8. gm6_mat_id 8 j k)
                   + ((1 / 144) * gm6_v_null_lemma63 j) * (\<Sum>k<8. gm6_v_null_lemma63 k)"
    by (rule h_lin)
  also have "... = gm6_proj_perp_mat8 i j - (1 / 8) - (1 / 36) * gm6_v_null_lemma63 j"
    unfolding h_t1 h_t2 h_t3 by simp
  also have "... = (if i = j then 1 else 0) - (1 / 8)
                   - (1 / 18) * gm6_v_null_lemma63 i * gm6_v_null_lemma63 j
                   - (1 / 36) * gm6_v_null_lemma63 j"
    unfolding gm6_proj_perp_mat8_def using hi hj by (simp add: algebra_simps)
  finally show ?thesis .
qed

theorem gm6_pre_ln_perp_and_post_ln_projectors_do_not_commute:
  fixes u :: "nat \<Rightarrow> real" and i j :: nat
  shows "gm6_proj_ln_zero_mean_vec8 (gm6_proj_perp_vec8 u) j
         - gm6_proj_perp_vec8 (gm6_proj_ln_zero_mean_vec8 u) j =
         (1 / 36) * ((gm6_dot8 gm6_ones8_vec u) * gm6_v_null_lemma63 j
                     - (gm6_dot8 gm6_v_null_lemma63 u) * gm6_ones8_vec j)"
    and "(gm6_proj_ln_zero_mean_vec8 \<circ> gm6_proj_perp_vec8) \<noteq>
         (gm6_proj_perp_vec8 \<circ> gm6_proj_ln_zero_mean_vec8)"
    and "\<lbrakk>i < 8; j < 8\<rbrakk> \<Longrightarrow>
           gm6_proj_comm_mat8 i j =
           (1 / 36) * (gm6_v_null_lemma63 i - gm6_v_null_lemma63 j)"
    and "gm6_frob8_sq gm6_proj_comm_mat8 = 16 / 81"
    and "sqrt (gm6_frob8_sq gm6_proj_comm_mat8) = 4 / 9"
    and "3 / 10 < sqrt (gm6_frob8_sq gm6_proj_comm_mat8)"
proof -
  have h_ov: "gm6_dot8 gm6_v_null_lemma63 gm6_ones8_vec = - 4"
    and h_vo: "gm6_dot8 gm6_ones8_vec gm6_v_null_lemma63 = - 4"
    using gm6_ones8_eval_norm8_and_v_null_dot_minus4(4,5) by simp_all

  have h_vec_comm:
    "\<And>w k. gm6_proj_ln_zero_mean_vec8 (gm6_proj_perp_vec8 w) k
            - gm6_proj_perp_vec8 (gm6_proj_ln_zero_mean_vec8 w) k =
            (1 / 36) * ((gm6_dot8 gm6_ones8_vec w) * gm6_v_null_lemma63 k
                        - (gm6_dot8 gm6_v_null_lemma63 w) * gm6_ones8_vec k)"
  proof -
    fix w :: "nat \<Rightarrow> real" and k :: nat
    have hm1:
      "gm6_dot8 gm6_ones8_vec (gm6_proj_perp_vec8 w) =
       gm6_dot8 gm6_ones8_vec w + (2 / 9) * gm6_dot8 gm6_v_null_lemma63 w"
    proof -
      have "gm6_dot8 gm6_ones8_vec (gm6_proj_perp_vec8 w) =
            gm6_dot8 gm6_ones8_vec w
            - ((1 / 18) * gm6_dot8 gm6_v_null_lemma63 w)
              * gm6_dot8 gm6_v_null_lemma63 gm6_ones8_vec"
        unfolding gm6_proj_perp_vec8_def
        by (rule gm6_dot8_linear_and_comm(3))
      then show ?thesis unfolding h_ov by simp
    qed
    have hd1:
      "gm6_dot8 gm6_v_null_lemma63 (gm6_proj_ln_zero_mean_vec8 w) =
       gm6_dot8 gm6_v_null_lemma63 w + (1 / 2) * gm6_dot8 gm6_ones8_vec w"
    proof -
      have "gm6_dot8 gm6_v_null_lemma63 (gm6_proj_ln_zero_mean_vec8 w) =
            gm6_dot8 gm6_v_null_lemma63 w
            - ((1 / 8) * gm6_dot8 gm6_ones8_vec w)
              * gm6_dot8 gm6_ones8_vec gm6_v_null_lemma63"
        unfolding gm6_proj_ln_zero_mean_vec8_def
        by (rule gm6_dot8_linear_and_comm(3))
      then show ?thesis unfolding h_vo by simp
    qed
    have "gm6_proj_ln_zero_mean_vec8 (gm6_proj_perp_vec8 w) k =
          gm6_proj_perp_vec8 w k
          - ((1 / 8) * gm6_dot8 gm6_ones8_vec (gm6_proj_perp_vec8 w)) * gm6_ones8_vec k"
      by (rule gm6_proj_ln_vec8_apply)
    also have "... =
          gm6_proj_perp_vec8 w k
          - ((1 / 8) * (gm6_dot8 gm6_ones8_vec w + (2 / 9) * gm6_dot8 gm6_v_null_lemma63 w))
            * gm6_ones8_vec k"
      unfolding hm1 ..
    finally have h_lhs:
      "gm6_proj_ln_zero_mean_vec8 (gm6_proj_perp_vec8 w) k =
       gm6_proj_perp_vec8 w k
       - ((1 / 8) * (gm6_dot8 gm6_ones8_vec w + (2 / 9) * gm6_dot8 gm6_v_null_lemma63 w))
         * gm6_ones8_vec k" .

    have "gm6_proj_perp_vec8 (gm6_proj_ln_zero_mean_vec8 w) k =
          gm6_proj_ln_zero_mean_vec8 w k
          - ((1 / 18) * gm6_dot8 gm6_v_null_lemma63 (gm6_proj_ln_zero_mean_vec8 w))
            * gm6_v_null_lemma63 k"
      by (rule gm6_proj_perp_vec8_apply)
    also have "... =
          gm6_proj_ln_zero_mean_vec8 w k
          - ((1 / 18) * (gm6_dot8 gm6_v_null_lemma63 w + (1 / 2) * gm6_dot8 gm6_ones8_vec w))
            * gm6_v_null_lemma63 k"
      unfolding hd1 ..
    finally have h_rhs:
      "gm6_proj_perp_vec8 (gm6_proj_ln_zero_mean_vec8 w) k =
       gm6_proj_ln_zero_mean_vec8 w k
       - ((1 / 18) * (gm6_dot8 gm6_v_null_lemma63 w + (1 / 2) * gm6_dot8 gm6_ones8_vec w))
         * gm6_v_null_lemma63 k" .

    show "gm6_proj_ln_zero_mean_vec8 (gm6_proj_perp_vec8 w) k
          - gm6_proj_perp_vec8 (gm6_proj_ln_zero_mean_vec8 w) k =
          (1 / 36) * ((gm6_dot8 gm6_ones8_vec w) * gm6_v_null_lemma63 k
                      - (gm6_dot8 gm6_v_null_lemma63 w) * gm6_ones8_vec k)"
      unfolding h_lhs h_rhs
      unfolding gm6_proj_perp_vec8_apply gm6_proj_ln_vec8_apply
      by (simp add: algebra_simps)
  qed

  show "gm6_proj_ln_zero_mean_vec8 (gm6_proj_perp_vec8 u) j
        - gm6_proj_perp_vec8 (gm6_proj_ln_zero_mean_vec8 u) j =
        (1 / 36) * ((gm6_dot8 gm6_ones8_vec u) * gm6_v_null_lemma63 j
                    - (gm6_dot8 gm6_v_null_lemma63 u) * gm6_ones8_vec j)"
    by (rule h_vec_comm)

  show "(gm6_proj_ln_zero_mean_vec8 \<circ> gm6_proj_perp_vec8) \<noteq>
        (gm6_proj_perp_vec8 \<circ> gm6_proj_ln_zero_mean_vec8)"
  proof
    assume h_eq:
      "(gm6_proj_ln_zero_mean_vec8 \<circ> gm6_proj_perp_vec8) =
       (gm6_proj_perp_vec8 \<circ> gm6_proj_ln_zero_mean_vec8)"
    have h_ap:
      "gm6_proj_ln_zero_mean_vec8 (gm6_proj_perp_vec8 gm6_ones8_vec) 6 =
       gm6_proj_perp_vec8 (gm6_proj_ln_zero_mean_vec8 gm6_ones8_vec) 6"
      using fun_cong[OF fun_cong[OF h_eq, of gm6_ones8_vec], of 6]
      by (simp add: comp_def)
    have h_n1: "gm6_dot8 gm6_ones8_vec gm6_ones8_vec = 8"
      using gm6_ones8_eval_norm8_and_v_null_dot_minus4(3)
      unfolding gm6_norm8_sq_def .
    have h_diff_6:
      "gm6_proj_ln_zero_mean_vec8 (gm6_proj_perp_vec8 gm6_ones8_vec) 6
       - gm6_proj_perp_vec8 (gm6_proj_ln_zero_mean_vec8 gm6_ones8_vec) 6 = - (7 / 9)"
      unfolding h_vec_comm[of gm6_ones8_vec 6]
      unfolding h_n1 h_ov
      unfolding gm6_v_null_lemma63_def gm6_ones8_vec_def
      by simp
    show False
      using h_ap h_diff_6 by linarith
  qed

  have h_perp_sym: "gm6_mat_T gm6_proj_perp_mat8 = gm6_proj_perp_mat8"
    by (intro ext) (simp add: gm6_mat_T_def gm6_proj_perp_mat8_def mult.commute)
  have h_ln_sym: "gm6_mat_T gm6_proj_ln_mat8 = gm6_proj_ln_mat8"
    by (intro ext) (simp add: gm6_mat_T_def gm6_proj_ln_mat8_def)

  have h_entry_gen:
    "\<And>a b. \<lbrakk>a < 8; b < 8\<rbrakk> \<Longrightarrow>
       gm6_proj_comm_mat8 a b =
       (1 / 36) * (gm6_v_null_lemma63 a - gm6_v_null_lemma63 b)"
  proof -
    fix a b :: nat assume ha: "a < 8" and hb: "b < 8"
    have "gm6_mat_mul 8 gm6_proj_perp_mat8 gm6_proj_ln_mat8 a b =
          gm6_mat_T (gm6_mat_mul 8 gm6_proj_ln_mat8 gm6_proj_perp_mat8) a b"
      unfolding gm6_mat_T_mul
      unfolding h_perp_sym h_ln_sym ..
    also have "... = gm6_mat_mul 8 gm6_proj_ln_mat8 gm6_proj_perp_mat8 b a"
      unfolding gm6_mat_T_def ..
    finally have h_rev:
      "gm6_mat_mul 8 gm6_proj_perp_mat8 gm6_proj_ln_mat8 a b =
       gm6_mat_mul 8 gm6_proj_ln_mat8 gm6_proj_perp_mat8 b a" .
    show "gm6_proj_comm_mat8 a b =
          (1 / 36) * (gm6_v_null_lemma63 a - gm6_v_null_lemma63 b)"
      unfolding gm6_proj_comm_mat8_def
      unfolding h_rev
      unfolding gm6_proj_ln_perp_mat8_mul_eval[OF ha hb]
      unfolding gm6_proj_ln_perp_mat8_mul_eval[OF hb ha]
      by (simp add: algebra_simps)
  qed

  show "\<lbrakk>i < 8; j < 8\<rbrakk> \<Longrightarrow>
          gm6_proj_comm_mat8 i j =
          (1 / 36) * (gm6_v_null_lemma63 i - gm6_v_null_lemma63 j)"
    by (rule h_entry_gen)

  have h_frob_cong:
    "(\<Sum>a<8. \<Sum>b<8. (gm6_proj_comm_mat8 a b) ^ 2) =
     (\<Sum>a<8. \<Sum>b<8. ((1 / 36) * (gm6_v_null_lemma63 a - gm6_v_null_lemma63 b)) ^ 2)"
  proof (rule sum.cong[OF refl])
    fix a :: nat assume "a \<in> {..<8}"
    then have ha: "a < 8" by simp
    show "(\<Sum>b<8. (gm6_proj_comm_mat8 a b) ^ 2) =
          (\<Sum>b<8. ((1 / 36) * (gm6_v_null_lemma63 a - gm6_v_null_lemma63 b)) ^ 2)"
    proof (rule sum.cong[OF refl])
      fix b :: nat assume "b \<in> {..<8}"
      then have hb: "b < 8" by simp
      show "(gm6_proj_comm_mat8 a b) ^ 2 =
            ((1 / 36) * (gm6_v_null_lemma63 a - gm6_v_null_lemma63 b)) ^ 2"
        unfolding h_entry_gen[OF ha hb] ..
    qed
  qed

  have "gm6_frob8_sq gm6_proj_comm_mat8 =
        (\<Sum>a<8. \<Sum>b<8. ((1 / 36) * (gm6_v_null_lemma63 a - gm6_v_null_lemma63 b)) ^ 2)"
    unfolding gm6_frob8_sq_def by (rule h_frob_cong)
  also have "... =
        gm6_sum8_idx (\<lambda>a. gm6_sum8_idx (\<lambda>b.
          ((1 / 36) * (gm6_v_null_lemma63 a - gm6_v_null_lemma63 b)) ^ 2))"
    by (rule gm6_sum8_nested_eval)
  also have "... = 16 / 81"
    unfolding gm6_sum8_idx_def gm6_v_null_lemma63_def power2_eq_square
    by simp
  finally show h_frob16: "gm6_frob8_sq gm6_proj_comm_mat8 = 16 / 81" .

  have h_49_nn: "(0 :: real) \<le> 4 / 9"
    by simp
  have h_16_81: "(16 / 81 :: real) = (4 / 9) ^ 2"
    by (simp add: power2_eq_square)
  have "sqrt (gm6_frob8_sq gm6_proj_comm_mat8) = sqrt ((4 / 9 :: real) ^ 2)"
    unfolding h_frob16
    unfolding h_16_81 ..
  also have "... = 4 / 9"
    by (rule gm6_sqrt_sq_nonneg[OF h_49_nn])
  finally show h_sqrt49: "sqrt (gm6_frob8_sq gm6_proj_comm_mat8) = 4 / 9" .

  show "3 / 10 < sqrt (gm6_frob8_sq gm6_proj_comm_mat8)"
    unfolding h_sqrt49 by simp
qed

(* --- Leo van Nierops Parameter-Bilanz: 448 -> 97 (= 76 + 21) & 608 -> 131 --- *)

definition gm6_vn_block_params :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "gm6_vn_block_params d_e n_h d_h d_f =
     3 * n_h * (d_h * d_e) + (d_e * n_h * d_h) + 2 * (d_f * d_e)"

definition gm6_vn_explicit_fixed_dim :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "gm6_vn_explicit_fixed_dim n_h d_h d_f = 2 * n_h * (d_h ^ 2) + d_f"

definition gm6_vn_so_covariant_dim :: "nat \<Rightarrow> nat" where
  "gm6_vn_so_covariant_dim d_e = ((d_e - 1) * (d_e - 2)) div 2"

definition gm6_vn_eq17_redundancy :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "gm6_vn_eq17_redundancy d_e n_h d_h =
     2 * n_h * (d_h ^ 2) + gm6_vn_so_covariant_dim d_e"

definition gm6_vn_total_flat_dim :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "gm6_vn_total_flat_dim d_e n_h d_h d_f =
     gm6_vn_explicit_fixed_dim n_h d_h d_f + gm6_vn_so_covariant_dim d_e"

definition gm6_vn_effective_free_dim :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "gm6_vn_effective_free_dim d_e n_h d_h d_f =
     gm6_vn_block_params d_e n_h d_h d_f - gm6_vn_total_flat_dim d_e n_h d_h d_f"

theorem gm6_van_nierop_8d_448_to_97_split_76_fixed_21_covariant:
  fixes d_e n_h d_h d_f :: nat
  shows "gm6_vn_block_params d_e n_h d_h d_f = 4 * n_h * (d_h * d_e) + 2 * (d_f * d_e)"
    and "gm6_vn_eq17_redundancy d_e n_h d_h + d_f =
         gm6_vn_total_flat_dim d_e n_h d_h d_f"
    and "gm6_vn_block_params 8 2 4 12 = 448"
    and "gm6_vn_explicit_fixed_dim 2 4 12 = 76"
    and "gm6_vn_so_covariant_dim 8 = 21"
    and "gm6_vn_eq17_redundancy 8 2 4 = 85"
    and "gm6_vn_total_flat_dim 8 2 4 12 = 97"
    and "gm6_vn_effective_free_dim 8 2 4 12 = 351"
    and "gm6_vn_explicit_fixed_dim 2 4 12 + gm6_vn_so_covariant_dim 8 =
         gm6_vn_total_flat_dim 8 2 4 12
         \<and> gm6_vn_effective_free_dim 8 2 4 12 + gm6_vn_total_flat_dim 8 2 4 12 =
           gm6_vn_block_params 8 2 4 12"
    and "gm6_vn_block_params 8 3 4 14 = 608
         \<and> gm6_vn_explicit_fixed_dim 3 4 14 = 110
         \<and> gm6_vn_total_flat_dim 8 3 4 14 = 131
         \<and> gm6_vn_effective_free_dim 8 3 4 14 = 477"
proof -
  have h3_nat: "(3 :: nat) = Suc (Suc (Suc 0))"
    and h4_nat: "(4 :: nat) = Suc (Suc (Suc (Suc 0)))"
    by simp_all
  show "gm6_vn_block_params d_e n_h d_h d_f = 4 * n_h * (d_h * d_e) + 2 * (d_f * d_e)"
    unfolding gm6_vn_block_params_def
    unfolding h3_nat h4_nat
    by (simp add: algebra_simps)
  show "gm6_vn_eq17_redundancy d_e n_h d_h + d_f =
        gm6_vn_total_flat_dim d_e n_h d_h d_f"
    unfolding gm6_vn_eq17_redundancy_def gm6_vn_total_flat_dim_def
              gm6_vn_explicit_fixed_dim_def
    by simp
  show "gm6_vn_block_params 8 2 4 12 = 448"
    unfolding gm6_vn_block_params_def by simp
  show "gm6_vn_explicit_fixed_dim 2 4 12 = 76"
    unfolding gm6_vn_explicit_fixed_dim_def by simp
  show "gm6_vn_so_covariant_dim 8 = 21"
    unfolding gm6_vn_so_covariant_dim_def by simp
  show "gm6_vn_eq17_redundancy 8 2 4 = 85"
    unfolding gm6_vn_eq17_redundancy_def gm6_vn_so_covariant_dim_def by simp
  show "gm6_vn_total_flat_dim 8 2 4 12 = 97"
    unfolding gm6_vn_total_flat_dim_def gm6_vn_explicit_fixed_dim_def
              gm6_vn_so_covariant_dim_def by simp
  show "gm6_vn_effective_free_dim 8 2 4 12 = 351"
    unfolding gm6_vn_effective_free_dim_def gm6_vn_block_params_def
              gm6_vn_total_flat_dim_def gm6_vn_explicit_fixed_dim_def
              gm6_vn_so_covariant_dim_def by simp
  show "gm6_vn_explicit_fixed_dim 2 4 12 + gm6_vn_so_covariant_dim 8 =
        gm6_vn_total_flat_dim 8 2 4 12
        \<and> gm6_vn_effective_free_dim 8 2 4 12 + gm6_vn_total_flat_dim 8 2 4 12 =
          gm6_vn_block_params 8 2 4 12"
    unfolding gm6_vn_effective_free_dim_def gm6_vn_block_params_def
              gm6_vn_total_flat_dim_def gm6_vn_explicit_fixed_dim_def
              gm6_vn_so_covariant_dim_def by simp
  show "gm6_vn_block_params 8 3 4 14 = 608
        \<and> gm6_vn_explicit_fixed_dim 3 4 14 = 110
        \<and> gm6_vn_total_flat_dim 8 3 4 14 = 131
        \<and> gm6_vn_effective_free_dim 8 3 4 14 = 477"
    unfolding gm6_vn_effective_free_dim_def gm6_vn_block_params_def
              gm6_vn_total_flat_dim_def gm6_vn_explicit_fixed_dim_def
              gm6_vn_so_covariant_dim_def by simp
qed


(* =========================================================================
   BAUSTEIN 4: NICHT-ABELSCHE DUAL-YANG-MILLS-KRUEMMUNGSWIRKUNG
   (FASER [M_a, M_b] & NEHZATI-OBJEKT-ROUTING [A^(a), A^(b)]) SOWIE
   GEOMETRISCHER BETH-FIXPUNKT [A^(1), A^(2)] = 0 AM 6. OBJEKT ([F7]-[F10])
   Literatur:
     1. Leo van Nierop, "Transformer models are gauge invariant:
        A mathematical connection between AI and particle physics" (arXiv:2412.14543)
     2. Mohammadreza Nehzati, "Advanced Mathematical Extensions of Data Field
        Theory: Hyperbolic Geometry, Gauge Theory, and Higher Structures" (2026)
   Referenz: gauge_muon_holstermann_4rail_lab.py (v3, Panels A, E & F, [F7]-[F10])
   ========================================================================= *)

definition gm6_mat_commutator ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)"
where
  "gm6_mat_commutator N A B i j =
     (if i < N \<and> j < N
      then gm6_mat_mul N A B i j - gm6_mat_mul N B A i j
      else 0)"

definition gm6_head_transport ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)"
where
  "gm6_head_transport d_h L_a V_a = gm6_mat_mul d_h L_a V_a"

definition gm6_ym_curvature ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)"
where
  "gm6_ym_curvature d_e M_a M_b = gm6_mat_commutator d_e M_a M_b"

definition gm6_ym_fiber_curvature ::
  "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)
   \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)"
where
  "gm6_ym_fiber_curvature d_e d_h L_a V_a L_b V_b =
     gm6_mat_commutator d_e
       (gm6_head_transport d_h L_a V_a)
       (gm6_head_transport d_h L_b V_b)"

definition gm6_ym_token_curvature ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)"
where
  "gm6_ym_token_curvature n_c A_a A_b = gm6_mat_commutator n_c A_a A_b"

definition gm6_ym_frob_sq ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> real"
where
  "gm6_ym_frob_sq N F = (\<Sum>i<N. \<Sum>j<N. (F i j) ^ 2)"

definition gm6_ym_fiber_pair_action ::
  "nat \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)
   \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> real"
where
  "gm6_ym_fiber_pair_action d_e d_h eps L_a V_a L_b V_b =
     (let M_a = gm6_head_transport d_h L_a V_a;
          M_b = gm6_head_transport d_h L_b V_b;
          F_ab = gm6_mat_commutator d_e M_a M_b
      in gm6_ym_frob_sq d_e F_ab
         / (gm6_ym_frob_sq d_e M_a * gm6_ym_frob_sq d_e M_b + eps))"

lemma gm6_sum_lessThan_nonneg:
  fixes N :: nat and f :: "nat \<Rightarrow> real"
  assumes "\<forall>i<N. 0 \<le> f i"
  shows "0 \<le> (\<Sum>i<N. f i)"
  using assms
proof (induct N)
  case 0
  show ?case by simp
next
  case (Suc N)
  have h_sub: "\<forall>i<N. 0 \<le> f i"
  proof (intro allI impI)
    fix i :: nat assume "i < N"
    then have "i < Suc N" by linarith
    then show "0 \<le> f i" using Suc.prems by simp
  qed
  have h_ih: "0 \<le> (\<Sum>i<N. f i)"
    by (rule Suc.hyps[OF h_sub])
  have h_last: "0 \<le> f N"
    using Suc.prems by simp
  have h_step: "(\<Sum>i<Suc N. f i) = (\<Sum>i<N. f i) + f N"
    by (rule sum.lessThan_Suc)
  show ?case
    unfolding h_step using h_ih h_last by linarith
qed

lemma gm6_sum_lessThan_nonneg_eq_zero_iff:
  fixes N :: nat and f :: "nat \<Rightarrow> real"
  assumes "\<forall>i<N. 0 \<le> f i"
  shows "((\<Sum>i<N. f i) = 0) \<longleftrightarrow> (\<forall>i<N. f i = 0)"
  using assms
proof (induct N)
  case 0
  show ?case by simp
next
  case (Suc N)
  have h_sub: "\<forall>i<N. 0 \<le> f i"
  proof (intro allI impI)
    fix i :: nat assume "i < N"
    then have "i < Suc N" by linarith
    then show "0 \<le> f i" using Suc.prems by simp
  qed
  have h_sum_nn: "0 \<le> (\<Sum>i<N. f i)"
    by (rule gm6_sum_lessThan_nonneg[OF h_sub])
  have h_ih: "((\<Sum>i<N. f i) = 0) \<longleftrightarrow> (\<forall>i<N. f i = 0)"
    by (rule Suc.hyps[OF h_sub])
  have h_last_nn: "0 \<le> f N"
    using Suc.prems by simp
  have h_step: "(\<Sum>i<Suc N. f i) = (\<Sum>i<N. f i) + f N"
    by (rule sum.lessThan_Suc)
  show ?case
  proof
    assume h_eq0: "(\<Sum>i<Suc N. f i) = 0"
    have h_s0: "(\<Sum>i<N. f i) = 0"
      using h_eq0 h_step h_sum_nn h_last_nn by linarith
    have h_fN0: "f N = 0"
      using h_eq0 h_step h_sum_nn h_last_nn by linarith
    have h_all_lt: "\<forall>i<N. f i = 0"
      using h_ih h_s0 by simp
    show "\<forall>i<Suc N. f i = 0"
    proof (intro allI impI)
      fix i :: nat assume hi: "i < Suc N"
      show "f i = 0"
      proof (cases "i = N")
        case True
        then show ?thesis using h_fN0 by simp
      next
        case False
        have "i < N" using hi False by linarith
        then show ?thesis using h_all_lt by simp
      qed
    qed
  next
    assume h_all: "\<forall>i<Suc N. f i = 0"
    have h_all_lt: "\<forall>i<N. f i = 0"
    proof (intro allI impI)
      fix i :: nat assume "i < N"
      then have "i < Suc N" by linarith
      then show "f i = 0" using h_all by simp
    qed
    have h_s0: "(\<Sum>i<N. f i) = 0"
      using h_ih h_all_lt by simp
    have h_fN0: "f N = 0"
      using h_all by simp
    show "(\<Sum>i<Suc N. f i) = 0"
      unfolding h_step h_s0 h_fN0 by simp
  qed
qed

lemma gm6_ym_frob_sq_nonneg_and_zero_iff:
  fixes N :: nat and F :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "0 \<le> gm6_ym_frob_sq N F"
    and "(gm6_ym_frob_sq N F = 0) \<longleftrightarrow> (\<forall>i<N. \<forall>j<N. F i j = 0)"
proof -
  have h_sq_nn: "\<And>i. \<forall>j<N. 0 \<le> (F i j) ^ 2"
    by simp
  have h_row_nn_all: "\<forall>i<N. 0 \<le> (\<Sum>j<N. (F i j) ^ 2)"
  proof (intro allI impI)
    fix i :: nat assume "i < N"
    show "0 \<le> (\<Sum>j<N. (F i j) ^ 2)"
      by (rule gm6_sum_lessThan_nonneg[OF h_sq_nn])
  qed
  show "0 \<le> gm6_ym_frob_sq N F"
    unfolding gm6_ym_frob_sq_def
    by (rule gm6_sum_lessThan_nonneg[OF h_row_nn_all])

  have h_outer_iff:
    "((\<Sum>i<N. \<Sum>j<N. (F i j) ^ 2) = 0) \<longleftrightarrow> (\<forall>i<N. (\<Sum>j<N. (F i j) ^ 2) = 0)"
    by (rule gm6_sum_lessThan_nonneg_eq_zero_iff[OF h_row_nn_all])
  have h_inner_iff:
    "\<And>i. ((\<Sum>j<N. (F i j) ^ 2) = 0) \<longleftrightarrow> (\<forall>j<N. F i j = 0)"
  proof -
    fix i :: nat
    have "((\<Sum>j<N. (F i j) ^ 2) = 0) \<longleftrightarrow> (\<forall>j<N. (F i j) ^ 2 = 0)"
      by (rule gm6_sum_lessThan_nonneg_eq_zero_iff[OF h_sq_nn])
    also have "... \<longleftrightarrow> (\<forall>j<N. F i j = 0)"
      by (simp add: power2_eq_square)
    finally show "((\<Sum>j<N. (F i j) ^ 2) = 0) \<longleftrightarrow> (\<forall>j<N. F i j = 0)" .
  qed
  show "(gm6_ym_frob_sq N F = 0) \<longleftrightarrow> (\<forall>i<N. \<forall>j<N. F i j = 0)"
    unfolding gm6_ym_frob_sq_def
    unfolding h_outer_iff
    unfolding h_inner_iff ..
qed

lemma gm6_mat_commutator_skew_and_zero_iff:
  fixes N :: nat and A B :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "gm6_mat_commutator N A A = (\<lambda>i j. 0)"
    and "gm6_mat_commutator N B A = (\<lambda>i j. - gm6_mat_commutator N A B i j)"
    and "(gm6_mat_commutator N A B = (\<lambda>i j. 0)) \<longleftrightarrow>
         (\<forall>i<N. \<forall>j<N. gm6_mat_mul N A B i j = gm6_mat_mul N B A i j)"
proof -
  show "gm6_mat_commutator N A A = (\<lambda>i j. 0)"
    by (intro ext) (simp add: gm6_mat_commutator_def)
  show "gm6_mat_commutator N B A = (\<lambda>i j. - gm6_mat_commutator N A B i j)"
    by (intro ext) (simp add: gm6_mat_commutator_def)
  show "(gm6_mat_commutator N A B = (\<lambda>i j. 0)) \<longleftrightarrow>
        (\<forall>i<N. \<forall>j<N. gm6_mat_mul N A B i j = gm6_mat_mul N B A i j)"
  proof
    assume h0: "gm6_mat_commutator N A B = (\<lambda>i j. 0)"
    show "\<forall>i<N. \<forall>j<N. gm6_mat_mul N A B i j = gm6_mat_mul N B A i j"
    proof (intro allI impI)
      fix i j :: nat assume hi: "i < N" and hj: "j < N"
      have "gm6_mat_commutator N A B i j = 0"
        using fun_cong[OF fun_cong[OF h0, of i], of j] by simp
      then show "gm6_mat_mul N A B i j = gm6_mat_mul N B A i j"
        unfolding gm6_mat_commutator_def using hi hj by simp
    qed
  next
    assume h_comm: "\<forall>i<N. \<forall>j<N. gm6_mat_mul N A B i j = gm6_mat_mul N B A i j"
    show "gm6_mat_commutator N A B = (\<lambda>i j. 0)"
      by (intro ext) (simp add: gm6_mat_commutator_def h_comm)
  qed
qed

theorem gm6_dual_yang_mills_nonneg_and_zero_iff_heads_commute:
  fixes d_e d_h n_c :: nat
    and eps :: real
    and M_a M_b L_a V_a L_b V_b A_a A_b :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "0 \<le> gm6_ym_frob_sq d_e (gm6_ym_curvature d_e M_a M_b)"
    and "(gm6_ym_frob_sq d_e (gm6_ym_curvature d_e M_a M_b) = 0) \<longleftrightarrow>
         (gm6_ym_curvature d_e M_a M_b = (\<lambda>i j. 0))"
    and "(gm6_ym_frob_sq d_e (gm6_ym_curvature d_e M_a M_b) = 0) \<longleftrightarrow>
         (\<forall>i<d_e. \<forall>j<d_e. gm6_mat_mul d_e M_a M_b i j = gm6_mat_mul d_e M_b M_a i j)"
    and "0 \<le> gm6_ym_frob_sq n_c (gm6_ym_token_curvature n_c A_a A_b)"
    and "(gm6_ym_frob_sq n_c (gm6_ym_token_curvature n_c A_a A_b) = 0) \<longleftrightarrow>
         (gm6_ym_token_curvature n_c A_a A_b = (\<lambda>i j. 0))"
    and "(gm6_ym_frob_sq n_c (gm6_ym_token_curvature n_c A_a A_b) = 0) \<longleftrightarrow>
         (\<forall>i<n_c. \<forall>j<n_c. gm6_mat_mul n_c A_a A_b i j = gm6_mat_mul n_c A_b A_a i j)"
    and "0 < eps \<Longrightarrow> 0 \<le> gm6_ym_fiber_pair_action d_e d_h eps L_a V_a L_b V_b"
    and "0 < eps \<Longrightarrow>
           (gm6_ym_fiber_pair_action d_e d_h eps L_a V_a L_b V_b = 0) \<longleftrightarrow>
           (gm6_ym_fiber_curvature d_e d_h L_a V_a L_b V_b = (\<lambda>i j. 0))"
proof -
  have h_comm_entry_iff:
    "\<And>N X Y. (\<forall>i<N. \<forall>j<N. gm6_mat_commutator N X Y i j = 0) \<longleftrightarrow>
              (\<forall>i<N. \<forall>j<N. gm6_mat_mul N X Y i j = gm6_mat_mul N Y X i j)"
  proof -
    fix N :: nat and X Y :: "nat \<Rightarrow> nat \<Rightarrow> real"
    show "(\<forall>i<N. \<forall>j<N. gm6_mat_commutator N X Y i j = 0) \<longleftrightarrow>
          (\<forall>i<N. \<forall>j<N. gm6_mat_mul N X Y i j = gm6_mat_mul N Y X i j)"
    proof (intro iffI allI impI)
      fix i j :: nat
      assume h_all: "\<forall>a<N. \<forall>b<N. gm6_mat_commutator N X Y a b = 0"
         and hi: "i < N" and hj: "j < N"
      have "gm6_mat_commutator N X Y i j = 0"
        using h_all hi hj by simp
      then show "gm6_mat_mul N X Y i j = gm6_mat_mul N Y X i j"
        unfolding gm6_mat_commutator_def using hi hj by simp
    next
      fix i j :: nat
      assume h_all: "\<forall>a<N. \<forall>b<N. gm6_mat_mul N X Y a b = gm6_mat_mul N Y X a b"
         and hi: "i < N" and hj: "j < N"
      have "gm6_mat_mul N X Y i j = gm6_mat_mul N Y X i j"
        using h_all hi hj by simp
      then show "gm6_mat_commutator N X Y i j = 0"
        unfolding gm6_mat_commutator_def using hi hj by simp
    qed
  qed

  have h_comm_frob_zero:
    "\<And>N X Y. (gm6_ym_frob_sq N (gm6_mat_commutator N X Y) = 0) \<longleftrightarrow>
              (gm6_mat_commutator N X Y = (\<lambda>i j. 0))"
  proof -
    fix N :: nat and X Y :: "nat \<Rightarrow> nat \<Rightarrow> real"
    have "(gm6_ym_frob_sq N (gm6_mat_commutator N X Y) = 0) \<longleftrightarrow>
          (\<forall>i<N. \<forall>j<N. gm6_mat_commutator N X Y i j = 0)"
      by (rule gm6_ym_frob_sq_nonneg_and_zero_iff(2))
    also have "... \<longleftrightarrow> (\<forall>i<N. \<forall>j<N. gm6_mat_mul N X Y i j = gm6_mat_mul N Y X i j)"
      by (rule h_comm_entry_iff)
    also have "... \<longleftrightarrow> (gm6_mat_commutator N X Y = (\<lambda>i j. 0))"
      by (rule gm6_mat_commutator_skew_and_zero_iff(3)[symmetric])
    finally show "(gm6_ym_frob_sq N (gm6_mat_commutator N X Y) = 0) \<longleftrightarrow>
                  (gm6_mat_commutator N X Y = (\<lambda>i j. 0))" .
  qed

  show "0 \<le> gm6_ym_frob_sq d_e (gm6_ym_curvature d_e M_a M_b)"
    by (rule gm6_ym_frob_sq_nonneg_and_zero_iff(1))

  show h_fib_z:
    "(gm6_ym_frob_sq d_e (gm6_ym_curvature d_e M_a M_b) = 0) \<longleftrightarrow>
     (gm6_ym_curvature d_e M_a M_b = (\<lambda>i j. 0))"
    unfolding gm6_ym_curvature_def by (rule h_comm_frob_zero)

  show "(gm6_ym_frob_sq d_e (gm6_ym_curvature d_e M_a M_b) = 0) \<longleftrightarrow>
        (\<forall>i<d_e. \<forall>j<d_e. gm6_mat_mul d_e M_a M_b i j = gm6_mat_mul d_e M_b M_a i j)"
    unfolding h_fib_z gm6_ym_curvature_def
    by (rule gm6_mat_commutator_skew_and_zero_iff(3))

  show "0 \<le> gm6_ym_frob_sq n_c (gm6_ym_token_curvature n_c A_a A_b)"
    by (rule gm6_ym_frob_sq_nonneg_and_zero_iff(1))

  show h_tok_z:
    "(gm6_ym_frob_sq n_c (gm6_ym_token_curvature n_c A_a A_b) = 0) \<longleftrightarrow>
     (gm6_ym_token_curvature n_c A_a A_b = (\<lambda>i j. 0))"
    unfolding gm6_ym_token_curvature_def by (rule h_comm_frob_zero)

  show "(gm6_ym_frob_sq n_c (gm6_ym_token_curvature n_c A_a A_b) = 0) \<longleftrightarrow>
        (\<forall>i<n_c. \<forall>j<n_c. gm6_mat_mul n_c A_a A_b i j = gm6_mat_mul n_c A_b A_a i j)"
    unfolding h_tok_z gm6_ym_token_curvature_def
    by (rule gm6_mat_commutator_skew_and_zero_iff(3))

  show "0 < eps \<Longrightarrow> 0 \<le> gm6_ym_fiber_pair_action d_e d_h eps L_a V_a L_b V_b"
  proof -
    assume heps: "0 < eps"
    let ?Ma = "gm6_head_transport d_h L_a V_a"
    let ?Mb = "gm6_head_transport d_h L_b V_b"
    let ?Fab = "gm6_mat_commutator d_e ?Ma ?Mb"
    have h_num: "0 \<le> gm6_ym_frob_sq d_e ?Fab"
      by (rule gm6_ym_frob_sq_nonneg_and_zero_iff(1))
    have h_na: "0 \<le> gm6_ym_frob_sq d_e ?Ma"
      by (rule gm6_ym_frob_sq_nonneg_and_zero_iff(1))
    have h_nb: "0 \<le> gm6_ym_frob_sq d_e ?Mb"
      by (rule gm6_ym_frob_sq_nonneg_and_zero_iff(1))
    have h_prod_nn: "0 \<le> gm6_ym_frob_sq d_e ?Ma * gm6_ym_frob_sq d_e ?Mb"
      by (rule mult_nonneg_nonneg[OF h_na h_nb])
    have h_den: "0 < gm6_ym_frob_sq d_e ?Ma * gm6_ym_frob_sq d_e ?Mb + eps"
      using h_prod_nn heps by linarith
    show "0 \<le> gm6_ym_fiber_pair_action d_e d_h eps L_a V_a L_b V_b"
      unfolding gm6_ym_fiber_pair_action_def Let_def
      by (rule divide_nonneg_pos[OF h_num h_den])
  qed

  show "0 < eps \<Longrightarrow>
          (gm6_ym_fiber_pair_action d_e d_h eps L_a V_a L_b V_b = 0) \<longleftrightarrow>
          (gm6_ym_fiber_curvature d_e d_h L_a V_a L_b V_b = (\<lambda>i j. 0))"
  proof -
    assume heps: "0 < eps"
    let ?Ma = "gm6_head_transport d_h L_a V_a"
    let ?Mb = "gm6_head_transport d_h L_b V_b"
    let ?Fab = "gm6_mat_commutator d_e ?Ma ?Mb"
    have h_na: "0 \<le> gm6_ym_frob_sq d_e ?Ma"
      by (rule gm6_ym_frob_sq_nonneg_and_zero_iff(1))
    have h_nb: "0 \<le> gm6_ym_frob_sq d_e ?Mb"
      by (rule gm6_ym_frob_sq_nonneg_and_zero_iff(1))
    have h_prod_nn: "0 \<le> gm6_ym_frob_sq d_e ?Ma * gm6_ym_frob_sq d_e ?Mb"
      by (rule mult_nonneg_nonneg[OF h_na h_nb])
    have h_den_nz: "gm6_ym_frob_sq d_e ?Ma * gm6_ym_frob_sq d_e ?Mb + eps \<noteq> 0"
      using h_prod_nn heps by linarith
    have "(gm6_ym_fiber_pair_action d_e d_h eps L_a V_a L_b V_b = 0) \<longleftrightarrow>
          (gm6_ym_frob_sq d_e ?Fab = 0)"
      unfolding gm6_ym_fiber_pair_action_def Let_def
      using h_den_nz by simp
    also have "... \<longleftrightarrow> (?Fab = (\<lambda>i j. 0))"
      by (rule h_comm_frob_zero)
    also have "... \<longleftrightarrow> (gm6_ym_fiber_curvature d_e d_h L_a V_a L_b V_b = (\<lambda>i j. 0))"
      unfolding gm6_ym_fiber_curvature_def ..
    finally show ?thesis .
  qed
qed

lemmas gm6_yang_mills_nonneg_and_zero_iff_heads_commute =
  gm6_dual_yang_mills_nonneg_and_zero_iff_heads_commute

(* --- Orthogonale & GL(d_h)-Eichinvarianz von Faser-YM & Nehzati-Routing-YM --- *)

definition gm6_att_from_qk ::
  "nat \<Rightarrow> ((nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real))
   \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)
   \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)"
where
  "gm6_att_from_qk d_h row_op Qa Ka Ea =
     row_op (gm6_mat_mul d_h (gm6_mat_T (gm6_mat_mul 8 Qa Ea)) (gm6_mat_mul 8 Ka Ea))"

definition gm6_naive_l2_lv ::
  "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> real"
where
  "gm6_naive_l2_lv d_e d_h L_a V_a =
     (\<Sum>i<d_e. \<Sum>k<d_h. (L_a i k) ^ 2) + (\<Sum>k<d_h. \<Sum>j<d_e. (V_a k j) ^ 2)"

lemma gm6_ym_frob_sq_cong:
  fixes N :: nat and A B :: "nat \<Rightarrow> nat \<Rightarrow> real"
  assumes h_eq: "\<forall>i<N. \<forall>j<N. A i j = B i j"
  shows "gm6_ym_frob_sq N A = gm6_ym_frob_sq N B"
proof -
  have "(\<Sum>i<N. \<Sum>j<N. (A i j) ^ 2) = (\<Sum>i<N. \<Sum>j<N. (B i j) ^ 2)"
  proof (rule sum.cong[OF refl])
    fix i :: nat assume "i \<in> {..<N}"
    then have hi: "i < N" by simp
    show "(\<Sum>j<N. (A i j) ^ 2) = (\<Sum>j<N. (B i j) ^ 2)"
    proof (rule sum.cong[OF refl])
      fix j :: nat assume "j \<in> {..<N}"
      then have hj: "j < N" by simp
      have hij: "A i j = B i j"
        using h_eq hi hj by simp
      show "(A i j) ^ 2 = (B i j) ^ 2"
        unfolding hij ..
    qed
  qed
  then show ?thesis
    unfolding gm6_ym_frob_sq_def .
qed

lemma gm6_ym_frob_sq_transpose:
  fixes N :: nat and A :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "gm6_ym_frob_sq N (gm6_mat_T A) = gm6_ym_frob_sq N A"
proof -
  have "gm6_ym_frob_sq N (gm6_mat_T A) = (\<Sum>i<N. \<Sum>j<N. (A j i) ^ 2)"
    unfolding gm6_ym_frob_sq_def gm6_mat_T_def ..
  also have "... = (\<Sum>j<N. \<Sum>i<N. (A j i) ^ 2)"
    by (rule sum.swap)
  also have "... = gm6_ym_frob_sq N A"
    unfolding gm6_ym_frob_sq_def ..
  finally show ?thesis .
qed

lemma gm6_ym_frob_sq_orth_left:
  fixes N :: nat and G X :: "nat \<Rightarrow> nat \<Rightarrow> real"
  assumes hG: "gm6_is_left_inv N (gm6_mat_T G) G"
  shows "gm6_ym_frob_sq N (gm6_mat_mul N G X) = gm6_ym_frob_sq N X"
proof -
  have h_col_sq:
    "\<And>Y j. (\<Sum>i<N. (Y i j) ^ 2) = gm6_mat_mul N (gm6_mat_T Y) Y j j"
  proof -
    fix Y :: "nat \<Rightarrow> nat \<Rightarrow> real" and j :: nat
    show "(\<Sum>i<N. (Y i j) ^ 2) = gm6_mat_mul N (gm6_mat_T Y) Y j j"
      unfolding gm6_mat_mul_def gm6_mat_T_def power2_eq_square ..
  qed
  have h_mat_cancel:
    "gm6_mat_mul N (gm6_mat_T X) (gm6_mat_mul N (gm6_mat_T G) (gm6_mat_mul N G X)) =
     gm6_mat_mul N (gm6_mat_T X) X"
    by (rule gm6_mat_sandwich_inv_cancel_assoc[OF hG])
  have h_each_col:
    "\<And>j. (\<Sum>i<N. (gm6_mat_mul N G X i j) ^ 2) = (\<Sum>i<N. (X i j) ^ 2)"
  proof -
    fix j :: nat
    have "(\<Sum>i<N. (gm6_mat_mul N G X i j) ^ 2) =
          gm6_mat_mul N (gm6_mat_T (gm6_mat_mul N G X)) (gm6_mat_mul N G X) j j"
      by (rule h_col_sq)
    also have "... =
          gm6_mat_mul N (gm6_mat_mul N (gm6_mat_T X) (gm6_mat_T G)) (gm6_mat_mul N G X) j j"
      unfolding gm6_mat_T_mul ..
    also have "... =
          gm6_mat_mul N (gm6_mat_T X)
            (gm6_mat_mul N (gm6_mat_T G) (gm6_mat_mul N G X)) j j"
      by (rule gm6_mat_mul_assoc[THEN fun_cong, THEN fun_cong])
    also have "... = gm6_mat_mul N (gm6_mat_T X) X j j"
      by (rule h_mat_cancel[THEN fun_cong, THEN fun_cong])
    also have "... = (\<Sum>i<N. (X i j) ^ 2)"
      unfolding h_col_sq[symmetric] ..
    finally show "(\<Sum>i<N. (gm6_mat_mul N G X i j) ^ 2) = (\<Sum>i<N. (X i j) ^ 2)" .
  qed
  have "gm6_ym_frob_sq N (gm6_mat_mul N G X) =
        (\<Sum>i<N. \<Sum>j<N. (gm6_mat_mul N G X i j) ^ 2)"
    unfolding gm6_ym_frob_sq_def ..
  also have "... = (\<Sum>j<N. \<Sum>i<N. (gm6_mat_mul N G X i j) ^ 2)"
    by (rule sum.swap)
  also have "... = (\<Sum>j<N. \<Sum>i<N. (X i j) ^ 2)"
  proof (rule sum.cong[OF refl])
    fix j :: nat assume "j \<in> {..<N}"
    show "(\<Sum>i<N. (gm6_mat_mul N G X i j) ^ 2) = (\<Sum>i<N. (X i j) ^ 2)"
      by (rule h_each_col)
  qed
  also have "... = (\<Sum>i<N. \<Sum>j<N. (X i j) ^ 2)"
    by (rule sum.swap)
  also have "... = gm6_ym_frob_sq N X"
    unfolding gm6_ym_frob_sq_def ..
  finally show ?thesis .
qed

lemma gm6_ym_frob_sq_orth_conj:
  fixes N :: nat and G X :: "nat \<Rightarrow> nat \<Rightarrow> real"
  assumes hG: "gm6_is_left_inv N (gm6_mat_T G) G"
  shows "gm6_ym_frob_sq N (gm6_mat_mul N (gm6_mat_mul N G X) (gm6_mat_T G)) =
         gm6_ym_frob_sq N X"
proof -
  let ?GX = "gm6_mat_mul N G X"
  have h_tr:
    "gm6_mat_T (gm6_mat_mul N ?GX (gm6_mat_T G)) =
     gm6_mat_mul N G (gm6_mat_T ?GX)"
    unfolding gm6_mat_T_mul
    unfolding gm6_mat_T_idem ..
  have "gm6_ym_frob_sq N (gm6_mat_mul N ?GX (gm6_mat_T G)) =
        gm6_ym_frob_sq N (gm6_mat_T (gm6_mat_mul N ?GX (gm6_mat_T G)))"
    by (rule gm6_ym_frob_sq_transpose[symmetric])
  also have "... = gm6_ym_frob_sq N (gm6_mat_mul N G (gm6_mat_T ?GX))"
    unfolding h_tr ..
  also have "... = gm6_ym_frob_sq N (gm6_mat_T ?GX)"
    by (rule gm6_ym_frob_sq_orth_left[OF hG])
  also have "... = gm6_ym_frob_sq N ?GX"
    by (rule gm6_ym_frob_sq_transpose)
  also have "... = gm6_ym_frob_sq N X"
    by (rule gm6_ym_frob_sq_orth_left[OF hG])
  finally show ?thesis .
qed

lemma gm6_head_transport_gl_orth_covariant:
  fixes d_e d_h :: nat and G H3_inv H3 L_a V_a :: "nat \<Rightarrow> nat \<Rightarrow> real"
  assumes hH3: "gm6_is_left_inv d_h H3_inv H3"
  shows "gm6_head_transport d_h
           (gm6_mat_mul d_h (gm6_mat_mul d_e G L_a) H3_inv)
           (gm6_mat_mul d_e (gm6_mat_mul d_h H3 V_a) (gm6_mat_T G)) =
         gm6_mat_mul d_e (gm6_mat_mul d_e G (gm6_head_transport d_h L_a V_a)) (gm6_mat_T G)"
proof -
  let ?B = "gm6_mat_mul d_e G L_a"
  let ?A = "gm6_mat_mul d_e V_a (gm6_mat_T G)"
  have h_hv:
    "gm6_mat_mul d_e (gm6_mat_mul d_h H3 V_a) (gm6_mat_T G) = gm6_mat_mul d_h H3 ?A"
    by (rule gm6_mat_mul_assoc)
  have h_la_a:
    "gm6_mat_mul d_e (gm6_mat_mul d_h L_a V_a) (gm6_mat_T G) = gm6_mat_mul d_h L_a ?A"
    by (rule gm6_mat_mul_assoc)

  have "gm6_head_transport d_h
          (gm6_mat_mul d_h ?B H3_inv)
          (gm6_mat_mul d_e (gm6_mat_mul d_h H3 V_a) (gm6_mat_T G)) =
        gm6_mat_mul d_h (gm6_mat_mul d_h ?B H3_inv) (gm6_mat_mul d_h H3 ?A)"
    unfolding gm6_head_transport_def h_hv ..
  also have "... = gm6_mat_mul d_h ?B (gm6_mat_mul d_h H3_inv (gm6_mat_mul d_h H3 ?A))"
    by (rule gm6_mat_mul_assoc)
  also have "... = gm6_mat_mul d_h ?B ?A"
    by (rule gm6_mat_sandwich_inv_cancel_assoc[OF hH3])
  also have "... = gm6_mat_mul d_e G (gm6_mat_mul d_h L_a ?A)"
    by (rule gm6_mat_mul_assoc)
  also have "... = gm6_mat_mul d_e G (gm6_mat_mul d_e (gm6_mat_mul d_h L_a V_a) (gm6_mat_T G))"
    unfolding h_la_a[symmetric] ..
  also have "... = gm6_mat_mul d_e (gm6_mat_mul d_e G (gm6_head_transport d_h L_a V_a)) (gm6_mat_T G)"
    unfolding gm6_head_transport_def
    by (rule gm6_mat_mul_assoc[symmetric])
  finally show ?thesis .
qed

lemma gm6_orth_conj_mul:
  fixes N :: nat and G X Y :: "nat \<Rightarrow> nat \<Rightarrow> real"
  assumes hG: "gm6_is_left_inv N (gm6_mat_T G) G"
  shows "gm6_mat_mul N
           (gm6_mat_mul N (gm6_mat_mul N G X) (gm6_mat_T G))
           (gm6_mat_mul N (gm6_mat_mul N G Y) (gm6_mat_T G)) =
         gm6_mat_mul N (gm6_mat_mul N G (gm6_mat_mul N X Y)) (gm6_mat_T G)"
proof -
  let ?GX = "gm6_mat_mul N G X"
  let ?YGT = "gm6_mat_mul N Y (gm6_mat_T G)"
  have h_y:
    "gm6_mat_mul N (gm6_mat_mul N G Y) (gm6_mat_T G) = gm6_mat_mul N G ?YGT"
    by (rule gm6_mat_mul_assoc)
  have h_xy:
    "gm6_mat_mul N (gm6_mat_mul N X Y) (gm6_mat_T G) = gm6_mat_mul N X ?YGT"
    by (rule gm6_mat_mul_assoc)

  have "gm6_mat_mul N
          (gm6_mat_mul N ?GX (gm6_mat_T G))
          (gm6_mat_mul N (gm6_mat_mul N G Y) (gm6_mat_T G)) =
        gm6_mat_mul N (gm6_mat_mul N ?GX (gm6_mat_T G)) (gm6_mat_mul N G ?YGT)"
    unfolding h_y ..
  also have "... = gm6_mat_mul N ?GX (gm6_mat_mul N (gm6_mat_T G) (gm6_mat_mul N G ?YGT))"
    by (rule gm6_mat_mul_assoc)
  also have "... = gm6_mat_mul N ?GX ?YGT"
    by (rule gm6_mat_sandwich_inv_cancel_assoc[OF hG])
  also have "... = gm6_mat_mul N G (gm6_mat_mul N X ?YGT)"
    by (rule gm6_mat_mul_assoc)
  also have "... = gm6_mat_mul N G (gm6_mat_mul N (gm6_mat_mul N X Y) (gm6_mat_T G))"
    unfolding h_xy[symmetric] ..
  also have "... = gm6_mat_mul N (gm6_mat_mul N G (gm6_mat_mul N X Y)) (gm6_mat_T G)"
    by (rule gm6_mat_mul_assoc[symmetric])
  finally show ?thesis .
qed

lemma gm6_orth_conj_commutator_eval:
  fixes N :: nat and G X Y :: "nat \<Rightarrow> nat \<Rightarrow> real" and i j :: nat
  assumes hG: "gm6_is_left_inv N (gm6_mat_T G) G"
    and hi: "i < N" and hj: "j < N"
  shows "gm6_mat_commutator N
           (gm6_mat_mul N (gm6_mat_mul N G X) (gm6_mat_T G))
           (gm6_mat_mul N (gm6_mat_mul N G Y) (gm6_mat_T G)) i j =
         gm6_mat_mul N (gm6_mat_mul N G (gm6_mat_commutator N X Y)) (gm6_mat_T G) i j"
proof -
  let ?Xg = "gm6_mat_mul N (gm6_mat_mul N G X) (gm6_mat_T G)"
  let ?Yg = "gm6_mat_mul N (gm6_mat_mul N G Y) (gm6_mat_T G)"
  let ?XY = "gm6_mat_mul N X Y"
  let ?YX = "gm6_mat_mul N Y X"

  have h_inner_m:
    "\<And>m. m < N \<Longrightarrow>
       gm6_mat_mul N G (gm6_mat_commutator N X Y) i m =
       gm6_mat_mul N G ?XY i m - gm6_mat_mul N G ?YX i m"
  proof -
    fix m :: nat assume hm: "m < N"
    have "(\<Sum>k<N. G i k * gm6_mat_commutator N X Y k m) =
          (\<Sum>k<N. G i k * ?XY k m - G i k * ?YX k m)"
    proof (rule sum.cong[OF refl])
      fix k :: nat assume "k \<in> {..<N}"
      then have hk: "k < N" by simp
      show "G i k * gm6_mat_commutator N X Y k m =
            G i k * ?XY k m - G i k * ?YX k m"
        unfolding gm6_mat_commutator_def using hk hm
        by (simp add: algebra_simps)
    qed
    also have "... = (\<Sum>k<N. G i k * ?XY k m) - (\<Sum>k<N. G i k * ?YX k m)"
      by (rule sum_subtractf)
    finally show "gm6_mat_mul N G (gm6_mat_commutator N X Y) i m =
                  gm6_mat_mul N G ?XY i m - gm6_mat_mul N G ?YX i m"
      unfolding gm6_mat_mul_def .
  qed

  have h_xy_def:
    "(\<Sum>m<N. gm6_mat_mul N G ?XY i m * gm6_mat_T G m j) =
     gm6_mat_mul N (gm6_mat_mul N G ?XY) (gm6_mat_T G) i j"
    unfolding gm6_mat_mul_def ..
  have h_yx_def:
    "(\<Sum>m<N. gm6_mat_mul N G ?YX i m * gm6_mat_T G m j) =
     gm6_mat_mul N (gm6_mat_mul N G ?YX) (gm6_mat_T G) i j"
    unfolding gm6_mat_mul_def ..

  have "gm6_mat_mul N (gm6_mat_mul N G (gm6_mat_commutator N X Y)) (gm6_mat_T G) i j =
        (\<Sum>m<N. gm6_mat_mul N G (gm6_mat_commutator N X Y) i m * gm6_mat_T G m j)"
    unfolding gm6_mat_mul_def ..
  also have "... =
        (\<Sum>m<N. gm6_mat_mul N G ?XY i m * gm6_mat_T G m j
                - gm6_mat_mul N G ?YX i m * gm6_mat_T G m j)"
  proof (rule sum.cong[OF refl])
    fix m :: nat assume "m \<in> {..<N}"
    then have hm: "m < N" by simp
    show "gm6_mat_mul N G (gm6_mat_commutator N X Y) i m * gm6_mat_T G m j =
          gm6_mat_mul N G ?XY i m * gm6_mat_T G m j
          - gm6_mat_mul N G ?YX i m * gm6_mat_T G m j"
      unfolding h_inner_m[OF hm] by (simp add: algebra_simps)
  qed
  also have "... =
        (\<Sum>m<N. gm6_mat_mul N G ?XY i m * gm6_mat_T G m j)
        - (\<Sum>m<N. gm6_mat_mul N G ?YX i m * gm6_mat_T G m j)"
    by (rule sum_subtractf)
  also have "... =
        gm6_mat_mul N (gm6_mat_mul N G ?XY) (gm6_mat_T G) i j
        - gm6_mat_mul N (gm6_mat_mul N G ?YX) (gm6_mat_T G) i j"
    unfolding h_xy_def h_yx_def ..
  finally have h_rhs_split:
    "gm6_mat_mul N (gm6_mat_mul N G (gm6_mat_commutator N X Y)) (gm6_mat_T G) i j =
     gm6_mat_mul N (gm6_mat_mul N G ?XY) (gm6_mat_T G) i j
     - gm6_mat_mul N (gm6_mat_mul N G ?YX) (gm6_mat_T G) i j" .

  have h_xy_g:
    "gm6_mat_mul N ?Xg ?Yg = gm6_mat_mul N (gm6_mat_mul N G ?XY) (gm6_mat_T G)"
    by (rule gm6_orth_conj_mul[OF hG])
  have h_yx_g:
    "gm6_mat_mul N ?Yg ?Xg = gm6_mat_mul N (gm6_mat_mul N G ?YX) (gm6_mat_T G)"
    by (rule gm6_orth_conj_mul[OF hG])

  have "gm6_mat_commutator N ?Xg ?Yg i j =
        gm6_mat_mul N ?Xg ?Yg i j - gm6_mat_mul N ?Yg ?Xg i j"
    unfolding gm6_mat_commutator_def using hi hj by simp
  also have "... =
        gm6_mat_mul N (gm6_mat_mul N G ?XY) (gm6_mat_T G) i j
        - gm6_mat_mul N (gm6_mat_mul N G ?YX) (gm6_mat_T G) i j"
    unfolding h_xy_g h_yx_g ..
  also have "... =
        gm6_mat_mul N (gm6_mat_mul N G (gm6_mat_commutator N X Y)) (gm6_mat_T G) i j"
    unfolding h_rhs_split ..
  finally show ?thesis .
qed

lemma gm6_orth_conj_commutator_frob_sq:
  fixes N :: nat and G X Y :: "nat \<Rightarrow> nat \<Rightarrow> real"
  assumes hG: "gm6_is_left_inv N (gm6_mat_T G) G"
  shows "gm6_ym_frob_sq N
           (gm6_mat_commutator N
             (gm6_mat_mul N (gm6_mat_mul N G X) (gm6_mat_T G))
             (gm6_mat_mul N (gm6_mat_mul N G Y) (gm6_mat_T G))) =
         gm6_ym_frob_sq N (gm6_mat_commutator N X Y)"
proof -
  let ?Xg = "gm6_mat_mul N (gm6_mat_mul N G X) (gm6_mat_T G)"
  let ?Yg = "gm6_mat_mul N (gm6_mat_mul N G Y) (gm6_mat_T G)"
  have h_all_eq:
    "\<forall>i<N. \<forall>j<N.
       gm6_mat_commutator N ?Xg ?Yg i j =
       gm6_mat_mul N (gm6_mat_mul N G (gm6_mat_commutator N X Y)) (gm6_mat_T G) i j"
  proof (intro allI impI)
    fix i j :: nat assume hi: "i < N" and hj: "j < N"
    show "gm6_mat_commutator N ?Xg ?Yg i j =
          gm6_mat_mul N (gm6_mat_mul N G (gm6_mat_commutator N X Y)) (gm6_mat_T G) i j"
      by (rule gm6_orth_conj_commutator_eval[OF hG hi hj])
  qed
  have "gm6_ym_frob_sq N (gm6_mat_commutator N ?Xg ?Yg) =
        gm6_ym_frob_sq N
          (gm6_mat_mul N (gm6_mat_mul N G (gm6_mat_commutator N X Y)) (gm6_mat_T G))"
    by (rule gm6_ym_frob_sq_cong[OF h_all_eq])
  also have "... = gm6_ym_frob_sq N (gm6_mat_commutator N X Y)"
    by (rule gm6_ym_frob_sq_orth_conj[OF hG])
  finally show ?thesis .
qed

theorem gm6_dual_yang_mills_gl_head_and_orthogonal_so_gauge_invariance:
  fixes d_e d_h n_c :: nat
    and eps :: real
    and row_op :: "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real)"
    and G G8 H3a_inv H3a H3b_inv H3b H1a_inv H1a H1b_inv H1b
        M_a M_b L_a V_a L_b V_b Qa Ka Qb Kb Ea :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "gm6_is_left_inv d_e (gm6_mat_T G) G \<Longrightarrow>
           gm6_ym_frob_sq d_e
             (gm6_ym_curvature d_e
               (gm6_mat_mul d_e (gm6_mat_mul d_e G M_a) (gm6_mat_T G))
               (gm6_mat_mul d_e (gm6_mat_mul d_e G M_b) (gm6_mat_T G))) =
           gm6_ym_frob_sq d_e (gm6_ym_curvature d_e M_a M_b)"
    and "\<lbrakk>gm6_is_left_inv d_e (gm6_mat_T G) G;
          gm6_is_left_inv d_h H3a_inv H3a;
          gm6_is_left_inv d_h H3b_inv H3b\<rbrakk> \<Longrightarrow>
           gm6_ym_frob_sq d_e
             (gm6_ym_fiber_curvature d_e d_h
               (gm6_mat_mul d_h (gm6_mat_mul d_e G L_a) H3a_inv)
               (gm6_mat_mul d_e (gm6_mat_mul d_h H3a V_a) (gm6_mat_T G))
               (gm6_mat_mul d_h (gm6_mat_mul d_e G L_b) H3b_inv)
               (gm6_mat_mul d_e (gm6_mat_mul d_h H3b V_b) (gm6_mat_T G))) =
           gm6_ym_frob_sq d_e (gm6_ym_fiber_curvature d_e d_h L_a V_a L_b V_b)"
    and "\<lbrakk>gm6_is_left_inv d_e (gm6_mat_T G) G;
          gm6_is_left_inv d_h H3a_inv H3a;
          gm6_is_left_inv d_h H3b_inv H3b\<rbrakk> \<Longrightarrow>
           gm6_ym_fiber_pair_action d_e d_h eps
             (gm6_mat_mul d_h (gm6_mat_mul d_e G L_a) H3a_inv)
             (gm6_mat_mul d_e (gm6_mat_mul d_h H3a V_a) (gm6_mat_T G))
             (gm6_mat_mul d_h (gm6_mat_mul d_e G L_b) H3b_inv)
             (gm6_mat_mul d_e (gm6_mat_mul d_h H3b V_b) (gm6_mat_T G)) =
           gm6_ym_fiber_pair_action d_e d_h eps L_a V_a L_b V_b"
    and "\<lbrakk>gm6_is_left_inv 8 (gm6_mat_T G8) G8;
          gm6_is_left_inv d_h H1a_inv H1a;
          gm6_is_left_inv d_h H1b_inv H1b\<rbrakk> \<Longrightarrow>
           gm6_ym_token_curvature n_c
             (gm6_att_from_qk d_h row_op
               (gm6_mat_mul d_h (gm6_mat_T H1a_inv) (gm6_mat_mul 8 Qa (gm6_mat_T G8)))
               (gm6_mat_mul d_h H1a (gm6_mat_mul 8 Ka (gm6_mat_T G8)))
               (gm6_mat_mul 8 G8 Ea))
             (gm6_att_from_qk d_h row_op
               (gm6_mat_mul d_h (gm6_mat_T H1b_inv) (gm6_mat_mul 8 Qb (gm6_mat_T G8)))
               (gm6_mat_mul d_h H1b (gm6_mat_mul 8 Kb (gm6_mat_T G8)))
               (gm6_mat_mul 8 G8 Ea)) =
           gm6_ym_token_curvature n_c
             (gm6_att_from_qk d_h row_op Qa Ka Ea)
             (gm6_att_from_qk d_h row_op Qb Kb Ea)"
    and "\<lbrakk>gm6_is_left_inv 8 (gm6_mat_T G8) G8;
          gm6_is_left_inv d_h H1a_inv H1a;
          gm6_is_left_inv d_h H1b_inv H1b\<rbrakk> \<Longrightarrow>
           gm6_ym_frob_sq n_c
             (gm6_ym_token_curvature n_c
               (gm6_att_from_qk d_h row_op
                 (gm6_mat_mul d_h (gm6_mat_T H1a_inv) (gm6_mat_mul 8 Qa (gm6_mat_T G8)))
                 (gm6_mat_mul d_h H1a (gm6_mat_mul 8 Ka (gm6_mat_T G8)))
                 (gm6_mat_mul 8 G8 Ea))
               (gm6_att_from_qk d_h row_op
                 (gm6_mat_mul d_h (gm6_mat_T H1b_inv) (gm6_mat_mul 8 Qb (gm6_mat_T G8)))
                 (gm6_mat_mul d_h H1b (gm6_mat_mul 8 Kb (gm6_mat_T G8)))
                 (gm6_mat_mul 8 G8 Ea))) =
           gm6_ym_frob_sq n_c
             (gm6_ym_token_curvature n_c
               (gm6_att_from_qk d_h row_op Qa Ka Ea)
               (gm6_att_from_qk d_h row_op Qb Kb Ea))"
    and "gm6_head_transport 1
           (\<lambda>i k. (1 / 2) * gm6_mat_id 1 i k)
           (\<lambda>k j. 2 * gm6_mat_id 1 k j) 0 0 =
         gm6_head_transport 1 (gm6_mat_id 1) (gm6_mat_id 1) 0 0
         \<and> gm6_naive_l2_lv 1 1
             (\<lambda>i k. (1 / 2) * gm6_mat_id 1 i k)
             (\<lambda>k j. 2 * gm6_mat_id 1 k j)
           - gm6_naive_l2_lv 1 1 (gm6_mat_id 1) (gm6_mat_id 1) = 9 / 4"
proof -
  show "gm6_is_left_inv d_e (gm6_mat_T G) G \<Longrightarrow>
          gm6_ym_frob_sq d_e
            (gm6_ym_curvature d_e
              (gm6_mat_mul d_e (gm6_mat_mul d_e G M_a) (gm6_mat_T G))
              (gm6_mat_mul d_e (gm6_mat_mul d_e G M_b) (gm6_mat_T G))) =
          gm6_ym_frob_sq d_e (gm6_ym_curvature d_e M_a M_b)"
    unfolding gm6_ym_curvature_def
    by (rule gm6_orth_conj_commutator_frob_sq)

  show "\<lbrakk>gm6_is_left_inv d_e (gm6_mat_T G) G;
         gm6_is_left_inv d_h H3a_inv H3a;
         gm6_is_left_inv d_h H3b_inv H3b\<rbrakk> \<Longrightarrow>
          gm6_ym_frob_sq d_e
            (gm6_ym_fiber_curvature d_e d_h
              (gm6_mat_mul d_h (gm6_mat_mul d_e G L_a) H3a_inv)
              (gm6_mat_mul d_e (gm6_mat_mul d_h H3a V_a) (gm6_mat_T G))
              (gm6_mat_mul d_h (gm6_mat_mul d_e G L_b) H3b_inv)
              (gm6_mat_mul d_e (gm6_mat_mul d_h H3b V_b) (gm6_mat_T G))) =
          gm6_ym_frob_sq d_e (gm6_ym_fiber_curvature d_e d_h L_a V_a L_b V_b)"
  proof -
    assume hG: "gm6_is_left_inv d_e (gm6_mat_T G) G"
       and h3a: "gm6_is_left_inv d_h H3a_inv H3a"
       and h3b: "gm6_is_left_inv d_h H3b_inv H3b"
    have hMa:
      "gm6_head_transport d_h
         (gm6_mat_mul d_h (gm6_mat_mul d_e G L_a) H3a_inv)
         (gm6_mat_mul d_e (gm6_mat_mul d_h H3a V_a) (gm6_mat_T G)) =
       gm6_mat_mul d_e (gm6_mat_mul d_e G (gm6_head_transport d_h L_a V_a)) (gm6_mat_T G)"
      by (rule gm6_head_transport_gl_orth_covariant[OF h3a])
    have hMb:
      "gm6_head_transport d_h
         (gm6_mat_mul d_h (gm6_mat_mul d_e G L_b) H3b_inv)
         (gm6_mat_mul d_e (gm6_mat_mul d_h H3b V_b) (gm6_mat_T G)) =
       gm6_mat_mul d_e (gm6_mat_mul d_e G (gm6_head_transport d_h L_b V_b)) (gm6_mat_T G)"
      by (rule gm6_head_transport_gl_orth_covariant[OF h3b])
    show ?thesis
      unfolding gm6_ym_fiber_curvature_def
      unfolding hMa hMb
      by (rule gm6_orth_conj_commutator_frob_sq[OF hG])
  qed

  show "\<lbrakk>gm6_is_left_inv d_e (gm6_mat_T G) G;
         gm6_is_left_inv d_h H3a_inv H3a;
         gm6_is_left_inv d_h H3b_inv H3b\<rbrakk> \<Longrightarrow>
          gm6_ym_fiber_pair_action d_e d_h eps
            (gm6_mat_mul d_h (gm6_mat_mul d_e G L_a) H3a_inv)
            (gm6_mat_mul d_e (gm6_mat_mul d_h H3a V_a) (gm6_mat_T G))
            (gm6_mat_mul d_h (gm6_mat_mul d_e G L_b) H3b_inv)
            (gm6_mat_mul d_e (gm6_mat_mul d_h H3b V_b) (gm6_mat_T G)) =
          gm6_ym_fiber_pair_action d_e d_h eps L_a V_a L_b V_b"
  proof -
    assume hG: "gm6_is_left_inv d_e (gm6_mat_T G) G"
       and h3a: "gm6_is_left_inv d_h H3a_inv H3a"
       and h3b: "gm6_is_left_inv d_h H3b_inv H3b"
    let ?Ma = "gm6_head_transport d_h L_a V_a"
    let ?Mb = "gm6_head_transport d_h L_b V_b"
    have hMa:
      "gm6_head_transport d_h
         (gm6_mat_mul d_h (gm6_mat_mul d_e G L_a) H3a_inv)
         (gm6_mat_mul d_e (gm6_mat_mul d_h H3a V_a) (gm6_mat_T G)) =
       gm6_mat_mul d_e (gm6_mat_mul d_e G ?Ma) (gm6_mat_T G)"
      by (rule gm6_head_transport_gl_orth_covariant[OF h3a])
    have hMb:
      "gm6_head_transport d_h
         (gm6_mat_mul d_h (gm6_mat_mul d_e G L_b) H3b_inv)
         (gm6_mat_mul d_e (gm6_mat_mul d_h H3b V_b) (gm6_mat_T G)) =
       gm6_mat_mul d_e (gm6_mat_mul d_e G ?Mb) (gm6_mat_T G)"
      by (rule gm6_head_transport_gl_orth_covariant[OF h3b])
    have hF:
      "gm6_ym_frob_sq d_e
         (gm6_mat_commutator d_e
           (gm6_mat_mul d_e (gm6_mat_mul d_e G ?Ma) (gm6_mat_T G))
           (gm6_mat_mul d_e (gm6_mat_mul d_e G ?Mb) (gm6_mat_T G))) =
       gm6_ym_frob_sq d_e (gm6_mat_commutator d_e ?Ma ?Mb)"
      by (rule gm6_orth_conj_commutator_frob_sq[OF hG])
    have hNa:
      "gm6_ym_frob_sq d_e (gm6_mat_mul d_e (gm6_mat_mul d_e G ?Ma) (gm6_mat_T G)) =
       gm6_ym_frob_sq d_e ?Ma"
      by (rule gm6_ym_frob_sq_orth_conj[OF hG])
    have hNb:
      "gm6_ym_frob_sq d_e (gm6_mat_mul d_e (gm6_mat_mul d_e G ?Mb) (gm6_mat_T G)) =
       gm6_ym_frob_sq d_e ?Mb"
      by (rule gm6_ym_frob_sq_orth_conj[OF hG])
    show ?thesis
      unfolding gm6_ym_fiber_pair_action_def Let_def
      unfolding hMa hMb
      unfolding hF hNa hNb ..
  qed

  have h_tok_curv_inv:
    "\<lbrakk>gm6_is_left_inv 8 (gm6_mat_T G8) G8;
      gm6_is_left_inv d_h H1a_inv H1a;
      gm6_is_left_inv d_h H1b_inv H1b\<rbrakk> \<Longrightarrow>
       gm6_ym_token_curvature n_c
         (gm6_att_from_qk d_h row_op
           (gm6_mat_mul d_h (gm6_mat_T H1a_inv) (gm6_mat_mul 8 Qa (gm6_mat_T G8)))
           (gm6_mat_mul d_h H1a (gm6_mat_mul 8 Ka (gm6_mat_T G8)))
           (gm6_mat_mul 8 G8 Ea))
         (gm6_att_from_qk d_h row_op
           (gm6_mat_mul d_h (gm6_mat_T H1b_inv) (gm6_mat_mul 8 Qb (gm6_mat_T G8)))
           (gm6_mat_mul d_h H1b (gm6_mat_mul 8 Kb (gm6_mat_T G8)))
           (gm6_mat_mul 8 G8 Ea)) =
       gm6_ym_token_curvature n_c
         (gm6_att_from_qk d_h row_op Qa Ka Ea)
         (gm6_att_from_qk d_h row_op Qb Kb Ea)"
  proof -
    assume hG8: "gm6_is_left_inv 8 (gm6_mat_T G8) G8"
       and h1a: "gm6_is_left_inv d_h H1a_inv H1a"
       and h1b: "gm6_is_left_inv d_h H1b_inv H1b"
    have hSa:
      "gm6_mat_mul d_h
         (gm6_mat_T (gm6_mat_mul 8
           (gm6_mat_mul d_h (gm6_mat_T H1a_inv) (gm6_mat_mul 8 Qa (gm6_mat_T G8)))
           (gm6_mat_mul 8 G8 Ea)))
         (gm6_mat_mul 8
           (gm6_mat_mul d_h H1a (gm6_mat_mul 8 Ka (gm6_mat_T G8)))
           (gm6_mat_mul 8 G8 Ea)) =
       gm6_mat_mul d_h (gm6_mat_T (gm6_mat_mul 8 Qa Ea)) (gm6_mat_mul 8 Ka Ea)"
      by (rule gm6_van_nierop_layernorm_so7_and_gl_head_gauge_invariance(5)[OF hG8 h1a])
    have hSb:
      "gm6_mat_mul d_h
         (gm6_mat_T (gm6_mat_mul 8
           (gm6_mat_mul d_h (gm6_mat_T H1b_inv) (gm6_mat_mul 8 Qb (gm6_mat_T G8)))
           (gm6_mat_mul 8 G8 Ea)))
         (gm6_mat_mul 8
           (gm6_mat_mul d_h H1b (gm6_mat_mul 8 Kb (gm6_mat_T G8)))
           (gm6_mat_mul 8 G8 Ea)) =
       gm6_mat_mul d_h (gm6_mat_T (gm6_mat_mul 8 Qb Ea)) (gm6_mat_mul 8 Kb Ea)"
      by (rule gm6_van_nierop_layernorm_so7_and_gl_head_gauge_invariance(5)[OF hG8 h1b])
    show ?thesis
      unfolding gm6_att_from_qk_def
      unfolding hSa hSb ..
  qed

  show "\<lbrakk>gm6_is_left_inv 8 (gm6_mat_T G8) G8;
         gm6_is_left_inv d_h H1a_inv H1a;
         gm6_is_left_inv d_h H1b_inv H1b\<rbrakk> \<Longrightarrow>
          gm6_ym_token_curvature n_c
            (gm6_att_from_qk d_h row_op
              (gm6_mat_mul d_h (gm6_mat_T H1a_inv) (gm6_mat_mul 8 Qa (gm6_mat_T G8)))
              (gm6_mat_mul d_h H1a (gm6_mat_mul 8 Ka (gm6_mat_T G8)))
              (gm6_mat_mul 8 G8 Ea))
            (gm6_att_from_qk d_h row_op
              (gm6_mat_mul d_h (gm6_mat_T H1b_inv) (gm6_mat_mul 8 Qb (gm6_mat_T G8)))
              (gm6_mat_mul d_h H1b (gm6_mat_mul 8 Kb (gm6_mat_T G8)))
              (gm6_mat_mul 8 G8 Ea)) =
          gm6_ym_token_curvature n_c
            (gm6_att_from_qk d_h row_op Qa Ka Ea)
            (gm6_att_from_qk d_h row_op Qb Kb Ea)"
    by (rule h_tok_curv_inv)

  show "\<lbrakk>gm6_is_left_inv 8 (gm6_mat_T G8) G8;
         gm6_is_left_inv d_h H1a_inv H1a;
         gm6_is_left_inv d_h H1b_inv H1b\<rbrakk> \<Longrightarrow>
          gm6_ym_frob_sq n_c
            (gm6_ym_token_curvature n_c
              (gm6_att_from_qk d_h row_op
                (gm6_mat_mul d_h (gm6_mat_T H1a_inv) (gm6_mat_mul 8 Qa (gm6_mat_T G8)))
                (gm6_mat_mul d_h H1a (gm6_mat_mul 8 Ka (gm6_mat_T G8)))
                (gm6_mat_mul 8 G8 Ea))
              (gm6_att_from_qk d_h row_op
                (gm6_mat_mul d_h (gm6_mat_T H1b_inv) (gm6_mat_mul 8 Qb (gm6_mat_T G8)))
                (gm6_mat_mul d_h H1b (gm6_mat_mul 8 Kb (gm6_mat_T G8)))
                (gm6_mat_mul 8 G8 Ea))) =
          gm6_ym_frob_sq n_c
            (gm6_ym_token_curvature n_c
              (gm6_att_from_qk d_h row_op Qa Ka Ea)
              (gm6_att_from_qk d_h row_op Qb Kb Ea))"
  proof -
    assume hG8: "gm6_is_left_inv 8 (gm6_mat_T G8) G8"
       and h1a: "gm6_is_left_inv d_h H1a_inv H1a"
       and h1b: "gm6_is_left_inv d_h H1b_inv H1b"
    have h_eq:
      "gm6_ym_token_curvature n_c
         (gm6_att_from_qk d_h row_op
           (gm6_mat_mul d_h (gm6_mat_T H1a_inv) (gm6_mat_mul 8 Qa (gm6_mat_T G8)))
           (gm6_mat_mul d_h H1a (gm6_mat_mul 8 Ka (gm6_mat_T G8)))
           (gm6_mat_mul 8 G8 Ea))
         (gm6_att_from_qk d_h row_op
           (gm6_mat_mul d_h (gm6_mat_T H1b_inv) (gm6_mat_mul 8 Qb (gm6_mat_T G8)))
           (gm6_mat_mul d_h H1b (gm6_mat_mul 8 Kb (gm6_mat_T G8)))
           (gm6_mat_mul 8 G8 Ea)) =
       gm6_ym_token_curvature n_c
         (gm6_att_from_qk d_h row_op Qa Ka Ea)
         (gm6_att_from_qk d_h row_op Qb Kb Ea)"
      by (rule h_tok_curv_inv[OF hG8 h1a h1b])
    show ?thesis
      unfolding h_eq ..
  qed

  have h1_suc: "(1 :: nat) = Suc 0"
    by simp
  show "gm6_head_transport 1
          (\<lambda>i k. (1 / 2) * gm6_mat_id 1 i k)
          (\<lambda>k j. 2 * gm6_mat_id 1 k j) 0 0 =
        gm6_head_transport 1 (gm6_mat_id 1) (gm6_mat_id 1) 0 0
        \<and> gm6_naive_l2_lv 1 1
            (\<lambda>i k. (1 / 2) * gm6_mat_id 1 i k)
            (\<lambda>k j. 2 * gm6_mat_id 1 k j)
          - gm6_naive_l2_lv 1 1 (gm6_mat_id 1) (gm6_mat_id 1) = 9 / 4"
    unfolding gm6_head_transport_def gm6_mat_mul_def gm6_naive_l2_lv_def
    unfolding h1_suc
    unfolding gm6_mat_id_def power2_eq_square
    by simp
qed

lemmas gm6_yang_mills_gl_head_and_orthogonal_so_gauge_invariance =
  gm6_dual_yang_mills_gl_head_and_orthogonal_so_gauge_invariance

(* --- Geometrischer Beth-Fixpunkt [F10]: [A^(1), A^(2)] = 0 auf n_c = 6 Objekten --- *)

definition gm6_sum6_idx :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "gm6_sum6_idx g = g 0 + g 1 + g 2 + g 3 + g 4 + g 5"

lemma gm6_sum_lessThan_6:
  fixes g :: "nat \<Rightarrow> real"
  shows "(\<Sum>j<6. g j) = gm6_sum6_idx g"
proof -
  have h6: "(6 :: nat) = Suc 5"
    and h5: "(5 :: nat) = Suc 4"
    and h4: "(4 :: nat) = Suc 3"
    and h3: "(3 :: nat) = Suc 2"
    and h2: "(2 :: nat) = Suc 1"
    and h1: "(1 :: nat) = Suc 0"
    by simp_all
  have "(\<Sum>j<6. g j) = (\<Sum>j<5. g j) + g 5"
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
  finally show "(\<Sum>j<6. g j) = gm6_sum6_idx g"
    unfolding gm6_sum6_idx_def by (simp add: algebra_simps)
qed

lemma gm6_sum6_nested_eval:
  fixes F :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "(\<Sum>a<6. \<Sum>b<6. F a b) = gm6_sum6_idx (\<lambda>a. gm6_sum6_idx (\<lambda>b. F a b))"
proof -
  have "(\<Sum>a<6. \<Sum>b<6. F a b) = (\<Sum>a<6. gm6_sum6_idx (\<lambda>b. F a b))"
    by (rule sum.cong[OF refl]) (rule gm6_sum_lessThan_6)
  also have "... = gm6_sum6_idx (\<lambda>a. gm6_sum6_idx (\<lambda>b. F a b))"
    by (rule gm6_sum_lessThan_6)
  finally show ?thesis .
qed

definition gm6_beth_anchor_reader6 :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "gm6_beth_anchor_reader6 i j = (if i < 6 \<and> j = 5 then 1 else 0)"

definition gm6_is_row_stochastic_beth_stationary6 :: "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> bool" where
  "gm6_is_row_stochastic_beth_stationary6 A2 \<longleftrightarrow>
     (\<forall>i<6. (\<Sum>k<6. A2 i k) = 1) \<and>
     (\<forall>j<6. A2 5 j = (if j = 5 then 1 else 0))"

definition gm6_peer_raw_w5 :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "gm6_peer_raw_w5 i j =
     (if i = j then 7 / 25
      else if i = Suc j \<or> j = Suc i then 6 / 25
      else 2 / 25)"

definition gm6_peer_row_norm5 :: "nat \<Rightarrow> real" where
  "gm6_peer_row_norm5 i =
     (if i = 0 \<or> i = 4 then 19 / 25 else 23 / 25)"

definition gm6_peer_shell_stationary6 :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "gm6_peer_shell_stationary6 i j =
     (if i < 5 \<and> j < 5 then gm6_peer_raw_w5 i j / gm6_peer_row_norm5 i
      else if i = 5 \<and> j = 5 then 1
      else 0)"

definition gm6_peer_shell_broken6 :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "gm6_peer_shell_broken6 i j =
     (if i < 5 \<and> j < 5 then gm6_peer_raw_w5 i j / gm6_peer_row_norm5 i
      else if i = 5 \<and> j < 6 then 1 / 6
      else 0)"

lemma gm6_beth_reader6_mul_left_and_right:
  fixes B :: "nat \<Rightarrow> nat \<Rightarrow> real" and i j :: nat
  shows "i < 6 \<Longrightarrow> gm6_mat_mul 6 gm6_beth_anchor_reader6 B i j = B 5 j"
    and "gm6_mat_mul 6 B gm6_beth_anchor_reader6 i j =
         (if j = 5 then (\<Sum>k<6. B i k) else 0)"
proof -
  show "i < 6 \<Longrightarrow> gm6_mat_mul 6 gm6_beth_anchor_reader6 B i j = B 5 j"
  proof -
    assume hi: "i < 6"
    have h5_lt6: "(5 :: nat) < 6" by simp
    have h_cong:
      "(\<Sum>k<6. gm6_beth_anchor_reader6 i k * B k j) =
       (\<Sum>k<6. if k = 5 then B 5 j else 0)"
    proof (rule sum.cong[OF refl])
      fix k :: nat assume "k \<in> {..<6}"
      show "gm6_beth_anchor_reader6 i k * B k j = (if k = 5 then B 5 j else 0)"
        by (cases "k = 5") (simp_all add: gm6_beth_anchor_reader6_def hi)
    qed
    have "gm6_mat_mul 6 gm6_beth_anchor_reader6 B i j =
          (\<Sum>k<6. if k = 5 then B 5 j else 0)"
      unfolding gm6_mat_mul_def by (rule h_cong)
    also have "... = B 5 j"
      by (rule gm6_sum_lessThan_delta[OF h5_lt6])
    finally show "gm6_mat_mul 6 gm6_beth_anchor_reader6 B i j = B 5 j" .
  qed

  show "gm6_mat_mul 6 B gm6_beth_anchor_reader6 i j =
        (if j = 5 then (\<Sum>k<6. B i k) else 0)"
  proof (cases "j = 5")
    case True
    have h_cong:
      "(\<Sum>k<6. B i k * gm6_beth_anchor_reader6 k j) = (\<Sum>k<6. B i k)"
    proof (rule sum.cong[OF refl])
      fix k :: nat assume "k \<in> {..<6}"
      then have hk: "k < 6" by simp
      show "B i k * gm6_beth_anchor_reader6 k j = B i k"
        unfolding gm6_beth_anchor_reader6_def using hk True by simp
    qed
    show ?thesis
      unfolding gm6_mat_mul_def h_cong using True by simp
  next
    case False
    have h_cong:
      "(\<Sum>k<6. B i k * gm6_beth_anchor_reader6 k j) = (\<Sum>k<6. 0)"
    proof (rule sum.cong[OF refl])
      fix k :: nat assume "k \<in> {..<6}"
      show "B i k * gm6_beth_anchor_reader6 k j = 0"
        unfolding gm6_beth_anchor_reader6_def using False by simp
    qed
    show ?thesis
      unfolding gm6_mat_mul_def h_cong using False by simp
  qed
qed

theorem gm6_beth_fixed_point_reader_peer_commutator_zero:
  fixes A2 :: "nat \<Rightarrow> nat \<Rightarrow> real"
  shows "gm6_is_row_stochastic_beth_stationary6 A2 \<Longrightarrow>
           gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 A2 = (\<lambda>i j. 0)"
    and "gm6_is_row_stochastic_beth_stationary6 A2 \<Longrightarrow>
           gm6_ym_frob_sq 6 (gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 A2) = 0"
    and "gm6_is_row_stochastic_beth_stationary6 gm6_peer_shell_stationary6"
    and "gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 gm6_peer_shell_stationary6 =
         (\<lambda>i j. 0)"
    and "gm6_ym_frob_sq 6
           (gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 gm6_peer_shell_stationary6) = 0"
    and "(\<forall>i<6. (\<Sum>k<6. gm6_peer_shell_broken6 i k) = 1) \<and>
         gm6_ym_frob_sq 6
           (gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 gm6_peer_shell_broken6) = 5"
    and "2 < sqrt (gm6_ym_frob_sq 6
           (gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 gm6_peer_shell_broken6))"
proof -
  have h_gen_comm:
    "\<And>B. gm6_is_row_stochastic_beth_stationary6 B \<Longrightarrow>
       gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 B = (\<lambda>i j. 0)"
  proof -
    fix B :: "nat \<Rightarrow> nat \<Rightarrow> real"
    assume hB: "gm6_is_row_stochastic_beth_stationary6 B"
    have h_row: "\<forall>i<6. (\<Sum>k<6. B i k) = 1"
      and h_stat: "\<forall>j<6. B 5 j = (if j = 5 then 1 else 0)"
      using hB unfolding gm6_is_row_stochastic_beth_stationary6_def by simp_all
    show "gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 B = (\<lambda>i j. 0)"
    proof (intro ext)
      fix i j :: nat
      show "gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 B i j = 0"
      proof (cases "i < 6 \<and> j < 6")
        case True
        have hi: "i < 6" and hj: "j < 6" using True by simp_all
        have h_ri: "(\<Sum>k<6. B i k) = 1" using h_row hi by simp
        have h_s5: "B 5 j = (if j = 5 then 1 else 0)" using h_stat hj by simp
        have h_l: "gm6_mat_mul 6 gm6_beth_anchor_reader6 B i j = (if j = 5 then 1 else 0)"
          unfolding gm6_beth_reader6_mul_left_and_right(1)[OF hi]
          by (rule h_s5)
        have h_r: "gm6_mat_mul 6 B gm6_beth_anchor_reader6 i j = (if j = 5 then 1 else 0)"
          unfolding gm6_beth_reader6_mul_left_and_right(2)
          unfolding h_ri ..
        show ?thesis
          unfolding gm6_ym_token_curvature_def gm6_mat_commutator_def
          using True h_l h_r by simp
      next
        case False
        show ?thesis
          unfolding gm6_ym_token_curvature_def gm6_mat_commutator_def
          using False by simp
      qed
    qed
  qed

  have h_gen_frob:
    "\<And>B. gm6_is_row_stochastic_beth_stationary6 B \<Longrightarrow>
       gm6_ym_frob_sq 6 (gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 B) = 0"
  proof -
    fix B :: "nat \<Rightarrow> nat \<Rightarrow> real"
    assume hB: "gm6_is_row_stochastic_beth_stationary6 B"
    have h0: "gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 B = (\<lambda>i j. 0)"
      by (rule h_gen_comm[OF hB])
    show "gm6_ym_frob_sq 6 (gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 B) = 0"
      unfolding h0 gm6_ym_frob_sq_def by simp
  qed

  show "gm6_is_row_stochastic_beth_stationary6 A2 \<Longrightarrow>
          gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 A2 = (\<lambda>i j. 0)"
    by (rule h_gen_comm)

  show "gm6_is_row_stochastic_beth_stationary6 A2 \<Longrightarrow>
          gm6_ym_frob_sq 6 (gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 A2) = 0"
    by (rule h_gen_frob)

  have h_peer_rows: "\<forall>i<6. (\<Sum>k<6. gm6_peer_shell_stationary6 i k) = 1"
  proof (intro allI impI)
    fix i :: nat assume hi: "i < 6"
    have hc: "i = 0 \<or> i = 1 \<or> i = 2 \<or> i = 3 \<or> i = 4 \<or> i = 5"
      using hi by linarith
    show "(\<Sum>k<6. gm6_peer_shell_stationary6 i k) = 1"
      unfolding gm6_sum_lessThan_6 gm6_sum6_idx_def
      using hc
      by (elim disjE)
         (simp_all add: gm6_peer_shell_stationary6_def gm6_peer_raw_w5_def
                        gm6_peer_row_norm5_def)
  qed
  have h_peer_stat5:
    "\<forall>j<6. gm6_peer_shell_stationary6 5 j = (if j = 5 then 1 else 0)"
    by (intro allI impI) (simp add: gm6_peer_shell_stationary6_def)

  show h_peer_ok: "gm6_is_row_stochastic_beth_stationary6 gm6_peer_shell_stationary6"
    unfolding gm6_is_row_stochastic_beth_stationary6_def
    by (rule conjI[OF h_peer_rows h_peer_stat5])

  show "gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 gm6_peer_shell_stationary6 =
        (\<lambda>i j. 0)"
    by (rule h_gen_comm[OF h_peer_ok])

  show "gm6_ym_frob_sq 6
          (gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 gm6_peer_shell_stationary6) = 0"
    by (rule h_gen_frob[OF h_peer_ok])

  have h_brk_rows: "\<forall>i<6. (\<Sum>k<6. gm6_peer_shell_broken6 i k) = 1"
  proof (intro allI impI)
    fix i :: nat assume hi: "i < 6"
    have hc: "i = 0 \<or> i = 1 \<or> i = 2 \<or> i = 3 \<or> i = 4 \<or> i = 5"
      using hi by linarith
    show "(\<Sum>k<6. gm6_peer_shell_broken6 i k) = 1"
      unfolding gm6_sum_lessThan_6 gm6_sum6_idx_def
      using hc
      by (elim disjE)
         (simp_all add: gm6_peer_shell_broken6_def gm6_peer_raw_w5_def
                        gm6_peer_row_norm5_def)
  qed

  have h_brk_entries:
    "\<forall>i<6. \<forall>j<6.
       gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 gm6_peer_shell_broken6 i j =
       (1 / 6) - (if j = 5 then 1 else 0)"
  proof (intro allI impI)
    fix i j :: nat assume hi: "i < 6" and hj: "j < 6"
    have h_ri: "(\<Sum>k<6. gm6_peer_shell_broken6 i k) = 1"
      using h_brk_rows hi by simp
    have h_l:
      "gm6_mat_mul 6 gm6_beth_anchor_reader6 gm6_peer_shell_broken6 i j = 1 / 6"
      unfolding gm6_beth_reader6_mul_left_and_right(1)[OF hi]
      unfolding gm6_peer_shell_broken6_def using hj by simp
    have h_r:
      "gm6_mat_mul 6 gm6_peer_shell_broken6 gm6_beth_anchor_reader6 i j =
       (if j = 5 then 1 else 0)"
      unfolding gm6_beth_reader6_mul_left_and_right(2)
      unfolding h_ri ..
    show "gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 gm6_peer_shell_broken6 i j =
          (1 / 6) - (if j = 5 then 1 else 0)"
      unfolding gm6_ym_token_curvature_def gm6_mat_commutator_def
      using hi hj h_l h_r by simp
  qed

  have "gm6_ym_frob_sq 6
          (gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 gm6_peer_shell_broken6) =
        gm6_ym_frob_sq 6 (\<lambda>i j. (1 / 6) - (if j = 5 then 1 else 0))"
    by (rule gm6_ym_frob_sq_cong[OF h_brk_entries])
  also have "... =
        gm6_sum6_idx (\<lambda>i. gm6_sum6_idx (\<lambda>j. ((1 / 6) - (if j = 5 then 1 else 0)) ^ 2))"
    unfolding gm6_ym_frob_sq_def by (rule gm6_sum6_nested_eval)
  also have "... = 5"
    unfolding gm6_sum6_idx_def power2_eq_square by simp
  finally have h_brk_frob5:
    "gm6_ym_frob_sq 6
       (gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 gm6_peer_shell_broken6) = 5" .

  show "(\<forall>i<6. (\<Sum>k<6. gm6_peer_shell_broken6 i k) = 1) \<and>
        gm6_ym_frob_sq 6
          (gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 gm6_peer_shell_broken6) = 5"
    by (rule conjI[OF h_brk_rows h_brk_frob5])

  have h5_nn: "(0 :: real) \<le> 5" by simp
  have h_sq5: "sqrt (5 :: real) * sqrt (5 :: real) = 5"
    using h5_nn by simp
  have h_gt2: "2 < sqrt (5 :: real)"
  proof (rule ccontr)
    assume "\<not> (2 < sqrt (5 :: real))"
    then have h_le: "sqrt (5 :: real) \<le> 2" by linarith
    have h_s_nn: "0 \<le> sqrt (5 :: real)" using h5_nn by simp
    have h1: "sqrt (5 :: real) * sqrt (5 :: real) \<le> 2 * sqrt (5 :: real)"
      by (rule mult_right_mono[OF h_le h_s_nn])
    have "5 \<le> 4" using h1 h_le h_sq5 by linarith
    then show False by simp
  qed
  show "2 < sqrt (gm6_ym_frob_sq 6
          (gm6_ym_token_curvature 6 gm6_beth_anchor_reader6 gm6_peer_shell_broken6))"
    unfolding h_brk_frob5 by (rule h_gt2)
qed

end
