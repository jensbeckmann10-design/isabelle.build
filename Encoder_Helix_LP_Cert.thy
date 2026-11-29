theory Encoder_Helix_LP_Cert
  imports Complex_Main
begin

(* =========================================================================
   1. PRIMAL- UND 6-PUNKT-DUAL-ZERTIFIKAT DER HEYDEMANN-QUADRATUR-ELLIPSE
   Minimax-LP auf 21 realen Stuetzstellen (tau = 3.50 .. 6.50 s, dt = 0.15 s)
   des Kobalt-Iridium-Pulses fuer das 5-Parameter-Heydemann-Modell:
     r_k = u_k^2 - (c0 + v_k^2 * c1 + (u_k * v_k) * c2 + u_k * c3 + v_k * c4)

   Aktive Farkas-Alternante ueber alle 4 Quadranten (ober/unter alternierend):
     j=0 | k= 2 | tau=19/5   | ober  | ref=-3/5 | y0 = 113760201 / 704116730
     j=1 | k= 5 | tau=17/4   | unter | ref=+3/5 | y1 = 152755425 / 1126586768
     j=2 | k=10 | tau=5      | ober  | ref=+3/5 | y2 = 15825119 / 140823346
     j=3 | k=14 | tau=28/5   | unter | ref=-3/5 | y3 = 61910531 / 352058365
     j=4 | k=17 | tau=121/20 | ober  | ref=-3/5 | y4 = 159172569 / 704116730
     j=5 | k=20 | tau=13/2   | unter | ref=-3/5 | y5 = 1062121299 / 5632933840
   ========================================================================= *)

definition c0_enc :: real where "c0_enc = (642660376641 / 1408233460000)"
definition c1_enc :: real where "c1_enc = (- 128016969 / 70411673)"
definition c2_enc :: real where "c2_enc = (- 305958 / 70411673)"
definition c3_enc :: real where "c3_enc = (- 81082198 / 1760291825)"
definition c4_enc :: real where "c4_enc = (7211988 / 1760291825)"
definition eps_enc :: real where "eps_enc = (21175422081 / 1408233460000)"

definition heydemann_res ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "heydemann_res u v c0 c1 c2 c3 c4 =
     u ^ 2 - (c0 + (v ^ 2) * c1 + (u * v) * c2 + u * c3 + v * c4)"

definition enc_row_slack ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real
   \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "enc_row_slack a0 a1 a2 a3 a4 rhs c0 c1 c2 c3 c4 eps =
     a0 * c0 + a1 * c1 + a2 * c2 + a3 * c3 + a4 * c4 + eps - rhs"

lemma encoder_lp_primal_feasible:
  shows "heydemann_res (61 / 100) (4 / 25) c0_enc c1_enc c2_enc c3_enc c4_enc \<le> eps_enc"
    and "- eps_enc \<le> heydemann_res (61 / 100) (4 / 25) c0_enc c1_enc c2_enc c3_enc c4_enc"
    and "heydemann_res (27 / 50) (7 / 25) c0_enc c1_enc c2_enc c3_enc c4_enc \<le> eps_enc"
    and "- eps_enc \<le> heydemann_res (27 / 50) (7 / 25) c0_enc c1_enc c2_enc c3_enc c4_enc"
    and "heydemann_res (21 / 50) (39 / 100) c0_enc c1_enc c2_enc c3_enc c4_enc \<le> eps_enc"
    and "- eps_enc \<le> heydemann_res (21 / 50) (39 / 100) c0_enc c1_enc c2_enc c3_enc c4_enc"
    and "heydemann_res (13 / 50) (23 / 50) c0_enc c1_enc c2_enc c3_enc c4_enc \<le> eps_enc"
    and "- eps_enc \<le> heydemann_res (13 / 50) (23 / 50) c0_enc c1_enc c2_enc c3_enc c4_enc"
    and "heydemann_res (2 / 25) (1 / 2) c0_enc c1_enc c2_enc c3_enc c4_enc \<le> eps_enc"
    and "- eps_enc \<le> heydemann_res (2 / 25) (1 / 2) c0_enc c1_enc c2_enc c3_enc c4_enc"
    and "heydemann_res (- 11 / 100) (49 / 100) c0_enc c1_enc c2_enc c3_enc c4_enc \<le> eps_enc"
    and "- eps_enc \<le> heydemann_res (- 11 / 100) (49 / 100) c0_enc c1_enc c2_enc c3_enc c4_enc"
    and "heydemann_res (- 3 / 10) (9 / 20) c0_enc c1_enc c2_enc c3_enc c4_enc \<le> eps_enc"
    and "- eps_enc \<le> heydemann_res (- 3 / 10) (9 / 20) c0_enc c1_enc c2_enc c3_enc c4_enc"
    and "heydemann_res (- 47 / 100) (37 / 100) c0_enc c1_enc c2_enc c3_enc c4_enc \<le> eps_enc"
    and "- eps_enc \<le> heydemann_res (- 47 / 100) (37 / 100) c0_enc c1_enc c2_enc c3_enc c4_enc"
    and "heydemann_res (- 3 / 5) (27 / 100) c0_enc c1_enc c2_enc c3_enc c4_enc \<le> eps_enc"
    and "- eps_enc \<le> heydemann_res (- 3 / 5) (27 / 100) c0_enc c1_enc c2_enc c3_enc c4_enc"
    and "heydemann_res (- 17 / 25) (7 / 50) c0_enc c1_enc c2_enc c3_enc c4_enc \<le> eps_enc"
    and "- eps_enc \<le> heydemann_res (- 17 / 25) (7 / 50) c0_enc c1_enc c2_enc c3_enc c4_enc"
    and "heydemann_res (- 71 / 100) 0 c0_enc c1_enc c2_enc c3_enc c4_enc \<le> eps_enc"
    and "- eps_enc \<le> heydemann_res (- 71 / 100) 0 c0_enc c1_enc c2_enc c3_enc c4_enc"
    and "heydemann_res (- 17 / 25) (- 7 / 50) c0_enc c1_enc c2_enc c3_enc c4_enc \<le> eps_enc"
    and "- eps_enc \<le> heydemann_res (- 17 / 25) (- 7 / 50) c0_enc c1_enc c2_enc c3_enc c4_enc"
    and "heydemann_res (- 59 / 100) (- 27 / 100) c0_enc c1_enc c2_enc c3_enc c4_enc \<le> eps_enc"
    and "- eps_enc \<le> heydemann_res (- 59 / 100) (- 27 / 100) c0_enc c1_enc c2_enc c3_enc c4_enc"
    and "heydemann_res (- 23 / 50) (- 19 / 50) c0_enc c1_enc c2_enc c3_enc c4_enc \<le> eps_enc"
    and "- eps_enc \<le> heydemann_res (- 23 / 50) (- 19 / 50) c0_enc c1_enc c2_enc c3_enc c4_enc"
    and "heydemann_res (- 29 / 100) (- 9 / 20) c0_enc c1_enc c2_enc c3_enc c4_enc \<le> eps_enc"
    and "- eps_enc \<le> heydemann_res (- 29 / 100) (- 9 / 20) c0_enc c1_enc c2_enc c3_enc c4_enc"
    and "heydemann_res (- 1 / 10) (- 49 / 100) c0_enc c1_enc c2_enc c3_enc c4_enc \<le> eps_enc"
    and "- eps_enc \<le> heydemann_res (- 1 / 10) (- 49 / 100) c0_enc c1_enc c2_enc c3_enc c4_enc"
    and "heydemann_res (9 / 100) (- 1 / 2) c0_enc c1_enc c2_enc c3_enc c4_enc \<le> eps_enc"
    and "- eps_enc \<le> heydemann_res (9 / 100) (- 1 / 2) c0_enc c1_enc c2_enc c3_enc c4_enc"
    and "heydemann_res (27 / 100) (- 23 / 50) c0_enc c1_enc c2_enc c3_enc c4_enc \<le> eps_enc"
    and "- eps_enc \<le> heydemann_res (27 / 100) (- 23 / 50) c0_enc c1_enc c2_enc c3_enc c4_enc"
    and "heydemann_res (21 / 50) (- 19 / 50) c0_enc c1_enc c2_enc c3_enc c4_enc \<le> eps_enc"
    and "- eps_enc \<le> heydemann_res (21 / 50) (- 19 / 50) c0_enc c1_enc c2_enc c3_enc c4_enc"
    and "heydemann_res (27 / 50) (- 7 / 25) c0_enc c1_enc c2_enc c3_enc c4_enc \<le> eps_enc"
    and "- eps_enc \<le> heydemann_res (27 / 50) (- 7 / 25) c0_enc c1_enc c2_enc c3_enc c4_enc"
    and "heydemann_res (61 / 100) (- 3 / 20) c0_enc c1_enc c2_enc c3_enc c4_enc \<le> eps_enc"
    and "- eps_enc \<le> heydemann_res (61 / 100) (- 3 / 20) c0_enc c1_enc c2_enc c3_enc c4_enc"
  unfolding c0_enc_def c1_enc_def c2_enc_def c3_enc_def c4_enc_def eps_enc_def
            heydemann_res_def
  by (simp_all add: power2_eq_square)

lemma heydemann_upper_slack_iff:
  fixes u v c0 c1 c2 c3 c4 eps :: real
  shows "(0 \<le> enc_row_slack 1 (v ^ 2) (u * v) u v (u ^ 2) c0 c1 c2 c3 c4 eps)
         \<longleftrightarrow> (heydemann_res u v c0 c1 c2 c3 c4 \<le> eps)"
proof -
  have s0: "1 * c0 = c0" by simp
  have eq_lhs:
    "enc_row_slack 1 (v ^ 2) (u * v) u v (u ^ 2) c0 c1 c2 c3 c4 eps
     = eps - heydemann_res u v c0 c1 c2 c3 c4"
    unfolding enc_row_slack_def heydemann_res_def s0 by linarith
  show ?thesis
    unfolding eq_lhs by linarith
qed

lemma heydemann_lower_slack_iff:
  fixes u v c0 c1 c2 c3 c4 eps :: real
  shows "(0 \<le> enc_row_slack (- 1) (- (v ^ 2)) (- (u * v)) (- u) (- v) (- (u ^ 2)) c0 c1 c2 c3 c4 eps)
         \<longleftrightarrow> (- eps \<le> heydemann_res u v c0 c1 c2 c3 c4)"
proof -
  have s0: "(- 1) * c0 = - c0" by simp
  have s1: "(- (v ^ 2)) * c1 = - ((v ^ 2) * c1)" by simp
  have s2: "(- (u * v)) * c2 = - ((u * v) * c2)" by simp
  have s3: "(- u) * c3 = - (u * c3)" by simp
  have s4: "(- v) * c4 = - (v * c4)" by simp
  have eq_lhs:
    "enc_row_slack (- 1) (- (v ^ 2)) (- (u * v)) (- u) (- v) (- (u ^ 2)) c0 c1 c2 c3 c4 eps
     = heydemann_res u v c0 c1 c2 c3 c4 + eps"
    unfolding enc_row_slack_def heydemann_res_def s0 s1 s2 s3 s4 by linarith
  show ?thesis
    unfolding eq_lhs by linarith
qed

lemma weight_enc_row_slack:
  fixes y a0 a1 a2 a3 a4 rhs c0 c1 c2 c3 c4 eps :: real
  shows "y * enc_row_slack a0 a1 a2 a3 a4 rhs c0 c1 c2 c3 c4 eps
         = (y * a0) * c0 + (y * a1) * c1 + (y * a2) * c2
           + (y * a3) * c3 + (y * a4) * c4 + y * eps - y * rhs"
  unfolding enc_row_slack_def
  by (simp add: distrib_left right_diff_distrib mult.assoc)

lemma farkas_6pt_algebraic_identity:
  fixes y0 y1 y2 y3 y4 y5 :: real
    and a0_0 a1_0 a2_0 a3_0 a4_0 rhs0 :: real
    and a0_1 a1_1 a2_1 a3_1 a4_1 rhs1 :: real
    and a0_2 a1_2 a2_2 a3_2 a4_2 rhs2 :: real
    and a0_3 a1_3 a2_3 a3_3 a4_3 rhs3 :: real
    and a0_4 a1_4 a2_4 a3_4 a4_4 rhs4 :: real
    and a0_5 a1_5 a2_5 a3_5 a4_5 rhs5 :: real
    and c0 c1 c2 c3 c4 eps :: real
  assumes hm0: "y0 * a0_0 + y1 * a0_1 + y2 * a0_2 + y3 * a0_3 + y4 * a0_4 + y5 * a0_5 = 0"
    and hm1: "y0 * a1_0 + y1 * a1_1 + y2 * a1_2 + y3 * a1_3 + y4 * a1_4 + y5 * a1_5 = 0"
    and hm2: "y0 * a2_0 + y1 * a2_1 + y2 * a2_2 + y3 * a2_3 + y4 * a2_4 + y5 * a2_5 = 0"
    and hm3: "y0 * a3_0 + y1 * a3_1 + y2 * a3_2 + y3 * a3_3 + y4 * a3_4 + y5 * a3_5 = 0"
    and hm4: "y0 * a4_0 + y1 * a4_1 + y2 * a4_2 + y3 * a4_3 + y4 * a4_4 + y5 * a4_5 = 0"
    and hnorm: "y0 + y1 + y2 + y3 + y4 + y5 = 1"
  shows "y0 * enc_row_slack a0_0 a1_0 a2_0 a3_0 a4_0 rhs0 c0 c1 c2 c3 c4 eps
       + y1 * enc_row_slack a0_1 a1_1 a2_1 a3_1 a4_1 rhs1 c0 c1 c2 c3 c4 eps
       + y2 * enc_row_slack a0_2 a1_2 a2_2 a3_2 a4_2 rhs2 c0 c1 c2 c3 c4 eps
       + y3 * enc_row_slack a0_3 a1_3 a2_3 a3_3 a4_3 rhs3 c0 c1 c2 c3 c4 eps
       + y4 * enc_row_slack a0_4 a1_4 a2_4 a3_4 a4_4 rhs4 c0 c1 c2 c3 c4 eps
       + y5 * enc_row_slack a0_5 a1_5 a2_5 a3_5 a4_5 rhs5 c0 c1 c2 c3 c4 eps
       = eps - (y0 * rhs0 + y1 * rhs1 + y2 * rhs2 + y3 * rhs3 + y4 * rhs4 + y5 * rhs5)"
proof -
  have hc0:
    "(y0 * a0_0) * c0 + (y1 * a0_1) * c0 + (y2 * a0_2) * c0
     + (y3 * a0_3) * c0 + (y4 * a0_4) * c0 + (y5 * a0_5) * c0 = 0"
  proof -
    have "(y0 * a0_0) * c0 + (y1 * a0_1) * c0 + (y2 * a0_2) * c0
          + (y3 * a0_3) * c0 + (y4 * a0_4) * c0 + (y5 * a0_5) * c0
          = (y0 * a0_0 + y1 * a0_1 + y2 * a0_2 + y3 * a0_3 + y4 * a0_4 + y5 * a0_5) * c0"
      by (simp add: distrib_right)
    also have "... = 0 * c0" unfolding hm0 ..
    also have "... = 0" by simp
    finally show ?thesis .
  qed
  have hc1:
    "(y0 * a1_0) * c1 + (y1 * a1_1) * c1 + (y2 * a1_2) * c1
     + (y3 * a1_3) * c1 + (y4 * a1_4) * c1 + (y5 * a1_5) * c1 = 0"
  proof -
    have "(y0 * a1_0) * c1 + (y1 * a1_1) * c1 + (y2 * a1_2) * c1
          + (y3 * a1_3) * c1 + (y4 * a1_4) * c1 + (y5 * a1_5) * c1
          = (y0 * a1_0 + y1 * a1_1 + y2 * a1_2 + y3 * a1_3 + y4 * a1_4 + y5 * a1_5) * c1"
      by (simp add: distrib_right)
    also have "... = 0 * c1" unfolding hm1 ..
    also have "... = 0" by simp
    finally show ?thesis .
  qed
  have hc2:
    "(y0 * a2_0) * c2 + (y1 * a2_1) * c2 + (y2 * a2_2) * c2
     + (y3 * a2_3) * c2 + (y4 * a2_4) * c2 + (y5 * a2_5) * c2 = 0"
  proof -
    have "(y0 * a2_0) * c2 + (y1 * a2_1) * c2 + (y2 * a2_2) * c2
          + (y3 * a2_3) * c2 + (y4 * a2_4) * c2 + (y5 * a2_5) * c2
          = (y0 * a2_0 + y1 * a2_1 + y2 * a2_2 + y3 * a2_3 + y4 * a2_4 + y5 * a2_5) * c2"
      by (simp add: distrib_right)
    also have "... = 0 * c2" unfolding hm2 ..
    also have "... = 0" by simp
    finally show ?thesis .
  qed
  have hc3:
    "(y0 * a3_0) * c3 + (y1 * a3_1) * c3 + (y2 * a3_2) * c3
     + (y3 * a3_3) * c3 + (y4 * a3_4) * c3 + (y5 * a3_5) * c3 = 0"
  proof -
    have "(y0 * a3_0) * c3 + (y1 * a3_1) * c3 + (y2 * a3_2) * c3
          + (y3 * a3_3) * c3 + (y4 * a3_4) * c3 + (y5 * a3_5) * c3
          = (y0 * a3_0 + y1 * a3_1 + y2 * a3_2 + y3 * a3_3 + y4 * a3_4 + y5 * a3_5) * c3"
      by (simp add: distrib_right)
    also have "... = 0 * c3" unfolding hm3 ..
    also have "... = 0" by simp
    finally show ?thesis .
  qed
  have hc4:
    "(y0 * a4_0) * c4 + (y1 * a4_1) * c4 + (y2 * a4_2) * c4
     + (y3 * a4_3) * c4 + (y4 * a4_4) * c4 + (y5 * a4_5) * c4 = 0"
  proof -
    have "(y0 * a4_0) * c4 + (y1 * a4_1) * c4 + (y2 * a4_2) * c4
          + (y3 * a4_3) * c4 + (y4 * a4_4) * c4 + (y5 * a4_5) * c4
          = (y0 * a4_0 + y1 * a4_1 + y2 * a4_2 + y3 * a4_3 + y4 * a4_4 + y5 * a4_5) * c4"
      by (simp add: distrib_right)
    also have "... = 0 * c4" unfolding hm4 ..
    also have "... = 0" by simp
    finally show ?thesis .
  qed
  have heps: "y0 * eps + y1 * eps + y2 * eps + y3 * eps + y4 * eps + y5 * eps = eps"
  proof -
    have "y0 * eps + y1 * eps + y2 * eps + y3 * eps + y4 * eps + y5 * eps
          = (y0 + y1 + y2 + y3 + y4 + y5) * eps"
      by (simp add: distrib_right)
    also have "... = 1 * eps" unfolding hnorm ..
    also have "... = eps" by simp
    finally show ?thesis .
  qed
  show ?thesis
    unfolding weight_enc_row_slack
    using hc0 hc1 hc2 hc3 hc4 heps by linarith
qed

lemma farkas_6pt_weak_duality:
  fixes y0 y1 y2 y3 y4 y5 :: real
    and a0_0 a1_0 a2_0 a3_0 a4_0 rhs0 :: real
    and a0_1 a1_1 a2_1 a3_1 a4_1 rhs1 :: real
    and a0_2 a1_2 a2_2 a3_2 a4_2 rhs2 :: real
    and a0_3 a1_3 a2_3 a3_3 a4_3 rhs3 :: real
    and a0_4 a1_4 a2_4 a3_4 a4_4 rhs4 :: real
    and a0_5 a1_5 a2_5 a3_5 a4_5 rhs5 :: real
    and c0 c1 c2 c3 c4 eps :: real
  assumes hy: "0 \<le> y0" "0 \<le> y1" "0 \<le> y2" "0 \<le> y3" "0 \<le> y4" "0 \<le> y5"
    and hm0: "y0 * a0_0 + y1 * a0_1 + y2 * a0_2 + y3 * a0_3 + y4 * a0_4 + y5 * a0_5 = 0"
    and hm1: "y0 * a1_0 + y1 * a1_1 + y2 * a1_2 + y3 * a1_3 + y4 * a1_4 + y5 * a1_5 = 0"
    and hm2: "y0 * a2_0 + y1 * a2_1 + y2 * a2_2 + y3 * a2_3 + y4 * a2_4 + y5 * a2_5 = 0"
    and hm3: "y0 * a3_0 + y1 * a3_1 + y2 * a3_2 + y3 * a3_3 + y4 * a3_4 + y5 * a3_5 = 0"
    and hm4: "y0 * a4_0 + y1 * a4_1 + y2 * a4_2 + y3 * a4_3 + y4 * a4_4 + y5 * a4_5 = 0"
    and hnorm: "y0 + y1 + y2 + y3 + y4 + y5 = 1"
    and hfeas:
      "0 \<le> enc_row_slack a0_0 a1_0 a2_0 a3_0 a4_0 rhs0 c0 c1 c2 c3 c4 eps"
      "0 \<le> enc_row_slack a0_1 a1_1 a2_1 a3_1 a4_1 rhs1 c0 c1 c2 c3 c4 eps"
      "0 \<le> enc_row_slack a0_2 a1_2 a2_2 a3_2 a4_2 rhs2 c0 c1 c2 c3 c4 eps"
      "0 \<le> enc_row_slack a0_3 a1_3 a2_3 a3_3 a4_3 rhs3 c0 c1 c2 c3 c4 eps"
      "0 \<le> enc_row_slack a0_4 a1_4 a2_4 a3_4 a4_4 rhs4 c0 c1 c2 c3 c4 eps"
      "0 \<le> enc_row_slack a0_5 a1_5 a2_5 a3_5 a4_5 rhs5 c0 c1 c2 c3 c4 eps"
  shows "y0 * rhs0 + y1 * rhs1 + y2 * rhs2 + y3 * rhs3 + y4 * rhs4 + y5 * rhs5 \<le> eps"
proof -
  have p0: "0 \<le> y0 * enc_row_slack a0_0 a1_0 a2_0 a3_0 a4_0 rhs0 c0 c1 c2 c3 c4 eps"
    by (rule mult_nonneg_nonneg[OF hy(1) hfeas(1)])
  have p1: "0 \<le> y1 * enc_row_slack a0_1 a1_1 a2_1 a3_1 a4_1 rhs1 c0 c1 c2 c3 c4 eps"
    by (rule mult_nonneg_nonneg[OF hy(2) hfeas(2)])
  have p2: "0 \<le> y2 * enc_row_slack a0_2 a1_2 a2_2 a3_2 a4_2 rhs2 c0 c1 c2 c3 c4 eps"
    by (rule mult_nonneg_nonneg[OF hy(3) hfeas(3)])
  have p3: "0 \<le> y3 * enc_row_slack a0_3 a1_3 a2_3 a3_3 a4_3 rhs3 c0 c1 c2 c3 c4 eps"
    by (rule mult_nonneg_nonneg[OF hy(4) hfeas(4)])
  have p4: "0 \<le> y4 * enc_row_slack a0_4 a1_4 a2_4 a3_4 a4_4 rhs4 c0 c1 c2 c3 c4 eps"
    by (rule mult_nonneg_nonneg[OF hy(5) hfeas(5)])
  have p5: "0 \<le> y5 * enc_row_slack a0_5 a1_5 a2_5 a3_5 a4_5 rhs5 c0 c1 c2 c3 c4 eps"
    by (rule mult_nonneg_nonneg[OF hy(6) hfeas(6)])
  have fid:
    "y0 * enc_row_slack a0_0 a1_0 a2_0 a3_0 a4_0 rhs0 c0 c1 c2 c3 c4 eps
     + y1 * enc_row_slack a0_1 a1_1 a2_1 a3_1 a4_1 rhs1 c0 c1 c2 c3 c4 eps
     + y2 * enc_row_slack a0_2 a1_2 a2_2 a3_2 a4_2 rhs2 c0 c1 c2 c3 c4 eps
     + y3 * enc_row_slack a0_3 a1_3 a2_3 a3_3 a4_3 rhs3 c0 c1 c2 c3 c4 eps
     + y4 * enc_row_slack a0_4 a1_4 a2_4 a3_4 a4_4 rhs4 c0 c1 c2 c3 c4 eps
     + y5 * enc_row_slack a0_5 a1_5 a2_5 a3_5 a4_5 rhs5 c0 c1 c2 c3 c4 eps
     = eps - (y0 * rhs0 + y1 * rhs1 + y2 * rhs2 + y3 * rhs3 + y4 * rhs4 + y5 * rhs5)"
    by (rule farkas_6pt_algebraic_identity[OF hm0 hm1 hm2 hm3 hm4 hnorm])
  show ?thesis
    using p0 p1 p2 p3 p4 p5 fid by linarith
qed

lemma encoder_lp_dual_lower_bound:
  fixes c0 c1 c2 c3 c4 eps :: real
  assumes h_k2_ober:   "heydemann_res (21 / 50) (39 / 100) c0 c1 c2 c3 c4 \<le> eps"
    and h_k5_unter:  "- eps \<le> heydemann_res (- 11 / 100) (49 / 100) c0 c1 c2 c3 c4"
    and h_k10_ober:  "heydemann_res (- 71 / 100) 0 c0 c1 c2 c3 c4 \<le> eps"
    and h_k14_unter: "- eps \<le> heydemann_res (- 29 / 100) (- 9 / 20) c0 c1 c2 c3 c4"
    and h_k17_ober:  "heydemann_res (27 / 100) (- 23 / 50) c0 c1 c2 c3 c4 \<le> eps"
    and h_k20_unter: "- eps \<le> heydemann_res (61 / 100) (- 3 / 20) c0 c1 c2 c3 c4"
  shows "eps \<ge> eps_enc"
proof -
  let ?y0 = "113760201 / 704116730 :: real"
  let ?y1 = "152755425 / 1126586768 :: real"
  let ?y2 = "15825119 / 140823346 :: real"
  let ?y3 = "61910531 / 352058365 :: real"
  let ?y4 = "159172569 / 704116730 :: real"
  let ?y5 = "1062121299 / 5632933840 :: real"

  have f0: "0 \<le> enc_row_slack 1 ((39 / 100) ^ 2) ((21 / 50) * (39 / 100))
                (21 / 50) (39 / 100) ((21 / 50) ^ 2) c0 c1 c2 c3 c4 eps"
    using h_k2_ober unfolding heydemann_upper_slack_iff[symmetric] .
  have f1: "0 \<le> enc_row_slack (- 1) (- ((49 / 100) ^ 2)) (- ((- 11 / 100) * (49 / 100)))
                (- (- 11 / 100)) (- (49 / 100)) (- ((- 11 / 100) ^ 2)) c0 c1 c2 c3 c4 eps"
    using h_k5_unter unfolding heydemann_lower_slack_iff[symmetric] .
  have f2: "0 \<le> enc_row_slack 1 ((0 :: real) ^ 2) ((- 71 / 100) * 0)
                (- 71 / 100) 0 ((- 71 / 100) ^ 2) c0 c1 c2 c3 c4 eps"
    using h_k10_ober unfolding heydemann_upper_slack_iff[symmetric] .
  have f3: "0 \<le> enc_row_slack (- 1) (- ((- 9 / 20) ^ 2)) (- ((- 29 / 100) * (- 9 / 20)))
                (- (- 29 / 100)) (- (- 9 / 20)) (- ((- 29 / 100) ^ 2)) c0 c1 c2 c3 c4 eps"
    using h_k14_unter unfolding heydemann_lower_slack_iff[symmetric] .
  have f4: "0 \<le> enc_row_slack 1 ((- 23 / 50) ^ 2) ((27 / 100) * (- 23 / 50))
                (27 / 100) (- 23 / 50) ((27 / 100) ^ 2) c0 c1 c2 c3 c4 eps"
    using h_k17_ober unfolding heydemann_upper_slack_iff[symmetric] .
  have f5: "0 \<le> enc_row_slack (- 1) (- ((- 3 / 20) ^ 2)) (- ((61 / 100) * (- 3 / 20)))
                (- (61 / 100)) (- (- 3 / 20)) (- ((61 / 100) ^ 2)) c0 c1 c2 c3 c4 eps"
    using h_k20_unter unfolding heydemann_lower_slack_iff[symmetric] .

  have hy0: "0 \<le> ?y0" by simp
  have hy1: "0 \<le> ?y1" by simp
  have hy2: "0 \<le> ?y2" by simp
  have hy3: "0 \<le> ?y3" by simp
  have hy4: "0 \<le> ?y4" by simp
  have hy5: "0 \<le> ?y5" by simp

  have hm0: "?y0 * 1 + ?y1 * (- 1) + ?y2 * 1 + ?y3 * (- 1) + ?y4 * 1 + ?y5 * (- 1) = 0"
    by simp
  have hm1:
    "?y0 * ((39 / 100) ^ 2) + ?y1 * (- ((49 / 100) ^ 2)) + ?y2 * ((0 :: real) ^ 2)
     + ?y3 * (- ((- 9 / 20) ^ 2)) + ?y4 * ((- 23 / 50) ^ 2) + ?y5 * (- ((- 3 / 20) ^ 2)) = 0"
    by (simp add: power2_eq_square)
  have hm2:
    "?y0 * ((21 / 50) * (39 / 100)) + ?y1 * (- ((- 11 / 100) * (49 / 100)))
     + ?y2 * ((- 71 / 100) * 0) + ?y3 * (- ((- 29 / 100) * (- 9 / 20)))
     + ?y4 * ((27 / 100) * (- 23 / 50)) + ?y5 * (- ((61 / 100) * (- 3 / 20))) = 0"
    by simp
  have hm3:
    "?y0 * (21 / 50) + ?y1 * (- (- 11 / 100)) + ?y2 * (- 71 / 100)
     + ?y3 * (- (- 29 / 100)) + ?y4 * (27 / 100) + ?y5 * (- (61 / 100)) = 0"
    by simp
  have hm4:
    "?y0 * (39 / 100) + ?y1 * (- (49 / 100)) + ?y2 * 0
     + ?y3 * (- (- 9 / 20)) + ?y4 * (- 23 / 50) + ?y5 * (- (- 3 / 20)) = 0"
    by simp
  have hnorm: "?y0 + ?y1 + ?y2 + ?y3 + ?y4 + ?y5 = 1"
    by simp

  have dual_bound:
    "?y0 * ((21 / 50) ^ 2) + ?y1 * (- ((- 11 / 100) ^ 2)) + ?y2 * ((- 71 / 100) ^ 2)
     + ?y3 * (- ((- 29 / 100) ^ 2)) + ?y4 * ((27 / 100) ^ 2) + ?y5 * (- ((61 / 100) ^ 2)) \<le> eps"
    by (rule farkas_6pt_weak_duality[OF hy0 hy1 hy2 hy3 hy4 hy5
                                        hm0 hm1 hm2 hm3 hm4 hnorm
                                        f0 f1 f2 f3 f4 f5])
  have rhs_eq:
    "?y0 * ((21 / 50) ^ 2) + ?y1 * (- ((- 11 / 100) ^ 2)) + ?y2 * ((- 71 / 100) ^ 2)
     + ?y3 * (- ((- 29 / 100) ^ 2)) + ?y4 * ((27 / 100) ^ 2) + ?y5 * (- ((61 / 100) ^ 2)) = eps_enc"
    unfolding eps_enc_def by (simp add: power2_eq_square)

  show "eps \<ge> eps_enc"
    using dual_bound unfolding rhs_eq by linarith
qed

(* =========================================================================
   2. DIAGNOSE A: EXAKTE TRIGONOMETRISCHE HEYDEMANN-ELLIPSE OHNE ARCTAN
   Beweist fuer u(phi) = u0 + a * cos(phi - delta/2) und
   v(phi) = v0 + b * sin(phi + delta/2) aus Spintronic.py (lissajous_I / Q),
   dass das algebraische 5-Parameter-Residuum fuer alle Phasen phi exakt 0 ist.
   ========================================================================= *)

definition heyd_I :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "heyd_I u0 a phi delta = u0 + a * cos (phi - delta / 2)"

definition heyd_Q :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "heyd_Q v0 b phi delta = v0 + b * sin (phi + delta / 2)"

lemma real_rearr_4:
  fixes x y z w :: real
  assumes "x + y - z = w"
  shows "x = w - y + z"
  using assms by linarith

lemma heydemann_trig_unit_invariant:
  fixes phi h :: real
  shows "(cos (phi - h)) ^ 2 + (sin (phi + h)) ^ 2
         - 2 * cos (phi - h) * sin (phi + h) * sin (2 * h)
         = (cos (2 * h)) ^ 2"
proof -
  let ?ca = "cos (phi - h)"
  let ?sa = "sin (phi - h)"
  let ?c2 = "cos (2 * h)"
  let ?s2 = "sin (2 * h)"

  have h_two: "2 * h = h + h" by simp
  have h_ang: "phi + h = (phi - h) + 2 * h"
    unfolding h_two by linarith
  have h_sin_plus: "sin (phi + h) = ?sa * ?c2 + ?ca * ?s2"
    unfolding h_ang sin_add ..

  have two_ca: "2 * ?ca = ?ca + ?ca" by simp
  have two_eq:
    "2 * ?ca * (?sa * ?c2 + ?ca * ?s2) * ?s2
     = ((?ca + ?ca) * (?sa * ?c2 + ?ca * ?s2)) * ?s2"
    unfolding two_ca ..

  have pos_poly:
    "?ca ^ 2 + (?sa * ?c2 + ?ca * ?s2) ^ 2 + (?ca ^ 2) * (?s2 ^ 2)
     = ?ca ^ 2 + (?sa ^ 2) * (?c2 ^ 2)
       + ((?ca + ?ca) * (?sa * ?c2 + ?ca * ?s2)) * ?s2"
    by (simp add: power2_eq_square algebra_simps)

  have unit_a: "?ca ^ 2 + ?sa ^ 2 = 1" by simp
  have unit_2h: "?c2 ^ 2 + ?s2 ^ 2 = 1" by simp

  have ca_split: "?ca ^ 2 = (?ca ^ 2) * (?c2 ^ 2) + (?ca ^ 2) * (?s2 ^ 2)"
  proof -
    have "(?ca ^ 2) * (?c2 ^ 2) + (?ca ^ 2) * (?s2 ^ 2) = (?ca ^ 2) * (?c2 ^ 2 + ?s2 ^ 2)"
      by (simp only: distrib_left)
    also have "... = ?ca ^ 2"
      unfolding unit_2h by simp
    finally show ?thesis by simp
  qed

  have factor_c2: "(?ca ^ 2) * (?c2 ^ 2) + (?sa ^ 2) * (?c2 ^ 2) = ?c2 ^ 2"
  proof -
    have "(?ca ^ 2) * (?c2 ^ 2) + (?sa ^ 2) * (?c2 ^ 2) = (?ca ^ 2 + ?sa ^ 2) * (?c2 ^ 2)"
      by (simp only: distrib_right)
    also have "... = ?c2 ^ 2"
      unfolding unit_a by simp
    finally show ?thesis .
  qed

  have main_step:
    "?ca ^ 2 + (?sa * ?c2 + ?ca * ?s2) ^ 2
     - ((?ca + ?ca) * (?sa * ?c2 + ?ca * ?s2)) * ?s2 = ?c2 ^ 2"
    using pos_poly ca_split factor_c2 by linarith

  show ?thesis
    unfolding h_sin_plus two_eq by (rule main_step)
qed

lemma heydemann_centered_ellipse_zero:
  fixes a b phi h :: real
  assumes hb: "b \<noteq> 0"
  defines "du \<equiv> a * cos (phi - h)"
    and "dv \<equiv> b * sin (phi + h)"
  shows "du ^ 2 = (a ^ 2) * ((cos (2 * h)) ^ 2)
                + (dv ^ 2) * (- ((a / b) ^ 2))
                + (du * dv) * (2 * (a / b) * sin (2 * h))"
proof -
  let ?cu = "cos (phi - h)"
  let ?sv = "sin (phi + h)"
  let ?c2 = "cos (2 * h)"
  let ?s2 = "sin (2 * h)"

  have ab_dv: "(a / b) * dv = a * ?sv"
    unfolding dv_def using hb by (simp add: field_simps)
  have du_sq: "du ^ 2 = (a ^ 2) * (?cu ^ 2)"
    unfolding du_def by (simp add: power_mult_distrib)

  have pos_c1: "(dv ^ 2) * ((a / b) ^ 2) = (a ^ 2) * (?sv ^ 2)"
  proof -
    have "(dv ^ 2) * ((a / b) ^ 2) = ((a / b) * dv) ^ 2"
      by (simp only: mult.commute power_mult_distrib[symmetric])
    also have "... = (a * ?sv) ^ 2"
      unfolding ab_dv ..
    also have "... = (a ^ 2) * (?sv ^ 2)"
      by (simp only: power_mult_distrib)
    finally show ?thesis .
  qed
  have c1_term: "(dv ^ 2) * (- ((a / b) ^ 2)) = - ((a ^ 2) * (?sv ^ 2))"
    using pos_c1 by simp

  have c2_term: "(du * dv) * (2 * (a / b) * ?s2) = (a ^ 2) * (2 * ?cu * ?sv * ?s2)"
  proof -
    have "(du * dv) * (2 * (a / b) * ?s2) = (2 * ?s2) * (du * ((a / b) * dv))"
      by (simp only: mult.assoc mult.commute mult.left_commute)
    also have "... = (2 * ?s2) * ((a * ?cu) * (a * ?sv))"
      unfolding ab_dv du_def ..
    also have "... = (a * a) * (2 * ?cu * ?sv * ?s2)"
      by (simp only: mult.assoc mult.commute mult.left_commute)
    also have "... = (a ^ 2) * (2 * ?cu * ?sv * ?s2)"
      unfolding power2_eq_square[symmetric] ..
    finally show ?thesis .
  qed

  have cu_rearr: "?cu ^ 2 = ?c2 ^ 2 - ?sv ^ 2 + 2 * ?cu * ?sv * ?s2"
    by (rule real_rearr_4[OF heydemann_trig_unit_invariant])

  show ?thesis
    unfolding du_sq c1_term c2_term cu_rearr
    by (simp only: distrib_left right_diff_distrib add_uminus_conv_diff[symmetric])
qed

lemma heydemann_shift_invariance:
  fixes u0 v0 du dv K c1 c2 :: real
  assumes h_center: "du ^ 2 = K + (dv ^ 2) * c1 + (du * dv) * c2"
  shows "heydemann_res (u0 + du) (v0 + dv)
           (K - u0 ^ 2 + c1 * (v0 ^ 2) + c2 * (u0 * v0))
           c1 c2 (2 * u0 - c2 * v0) (- (2 * c1 * v0) - c2 * u0) = 0"
proof -
  have pos_id:
    "(u0 + du) ^ 2 + u0 ^ 2 + (dv ^ 2) * c1 + (du * dv) * c2
     + (u0 + du) * (c2 * v0) + (v0 + dv) * ((c1 + c1) * v0 + c2 * u0)
     = du ^ 2 + c1 * (v0 ^ 2) + c2 * (u0 * v0)
       + ((v0 + dv) ^ 2) * c1 + ((u0 + du) * (v0 + dv)) * c2
       + (u0 + du) * (u0 + u0)"
    by (simp add: power2_eq_square algebra_simps)

  have two_u0: "2 * u0 = u0 + u0" by simp
  have c3_split:
    "(u0 + du) * (2 * u0 - c2 * v0) = (u0 + du) * (u0 + u0) - (u0 + du) * (c2 * v0)"
    unfolding two_u0 by (rule right_diff_distrib)

  have two_c1: "2 * c1 = c1 + c1" by simp
  have neg_sum: "- ((c1 + c1) * v0) - c2 * u0 = - ((c1 + c1) * v0 + c2 * u0)"
    by linarith
  have c4_split:
    "(v0 + dv) * (- (2 * c1 * v0) - c2 * u0)
     = - ((v0 + dv) * ((c1 + c1) * v0 + c2 * u0))"
    unfolding two_c1 neg_sum by (rule mult_minus_right)

  show ?thesis
    unfolding heydemann_res_def c3_split c4_split
    using pos_id h_center by linarith
qed

theorem heydemann_exact_shifted_ellipse:
  fixes u0 v0 a b phi delta :: real
  assumes hb: "b \<noteq> 0"
  defines "c1 \<equiv> - ((a / b) ^ 2)"
    and "c2 \<equiv> 2 * (a / b) * sin delta"
    and "c3 \<equiv> 2 * u0 - (2 * (a / b) * sin delta) * v0"
    and "c4 \<equiv> - (2 * (- ((a / b) ^ 2)) * v0) - (2 * (a / b) * sin delta) * u0"
    and "c0 \<equiv> (a ^ 2) * ((cos delta) ^ 2) - u0 ^ 2
               + (- ((a / b) ^ 2)) * (v0 ^ 2)
               + (2 * (a / b) * sin delta) * (u0 * v0)"
  shows "heydemann_res (heyd_I u0 a phi delta) (heyd_Q v0 b phi delta) c0 c1 c2 c3 c4 = 0"
proof -
  have two_h: "2 * (delta / 2) = delta" by simp
  have eq_c3: "c3 = 2 * u0 - c2 * v0"
    unfolding c3_def c2_def ..
  have eq_c4: "c4 = - (2 * c1 * v0) - c2 * u0"
    unfolding c4_def c1_def c2_def ..
  have eq_c0: "c0 = (a ^ 2) * ((cos delta) ^ 2) - u0 ^ 2 + c1 * (v0 ^ 2) + c2 * (u0 * v0)"
    unfolding c0_def c1_def c2_def ..
  have center_raw:
    "(a * cos (phi - delta / 2)) ^ 2
     = (a ^ 2) * ((cos delta) ^ 2)
       + ((b * sin (phi + delta / 2)) ^ 2) * (- ((a / b) ^ 2))
       + ((a * cos (phi - delta / 2)) * (b * sin (phi + delta / 2))) * (2 * (a / b) * sin delta)"
    using heydemann_centered_ellipse_zero[where a = a and b = b and phi = phi and h = "delta / 2", OF hb]
    unfolding two_h .
  have center_eq:
    "(a * cos (phi - delta / 2)) ^ 2
     = (a ^ 2) * ((cos delta) ^ 2)
       + ((b * sin (phi + delta / 2)) ^ 2) * c1
       + ((a * cos (phi - delta / 2)) * (b * sin (phi + delta / 2))) * c2"
    unfolding c1_def c2_def by (rule center_raw)
  show ?thesis
    unfolding heyd_I_def heyd_Q_def eq_c0 eq_c3 eq_c4
    by (rule heydemann_shift_invariance[OF center_eq])
qed

(* =========================================================================
   3. DIAGNOSE B: DUNKELFENSTER-REFERENZKREIS, ELLIPSEN-AUFWEITUNG,
   REFERENZPULS-HALBEBENE UND 20-um-ENCODER-WEGSKALA (x / 20 um = phi / 2*pi)
   ========================================================================= *)

lemma dunkelfenster_referenzkreis_exakt:
  fixes phi :: real
  defines "u_dark \<equiv> (1 / 2) * cos phi"
    and "v_dark \<equiv> (1 / 2) * sin phi"
  shows "u_dark ^ 2 + v_dark ^ 2 = 1 / 4"
    and "heydemann_res u_dark v_dark (1 / 4) (- 1) 0 0 0 = 0"
proof -
  have h_half_sq: "((1 / 2) :: real) ^ 2 = 1 / 4"
    by (simp add: power2_eq_square)
  have hu: "u_dark ^ 2 = (1 / 4) * ((cos phi) ^ 2)"
    unfolding u_dark_def power_mult_distrib h_half_sq by simp
  have hv: "v_dark ^ 2 = (1 / 4) * ((sin phi) ^ 2)"
    unfolding v_dark_def power_mult_distrib h_half_sq by simp
  have hsum: "u_dark ^ 2 + v_dark ^ 2 = (1 / 4) * ((cos phi) ^ 2 + (sin phi) ^ 2)"
    unfolding hu hv distrib_left by simp
  have hunit: "(cos phi) ^ 2 + (sin phi) ^ 2 = 1"
    by simp
  show hcircle: "u_dark ^ 2 + v_dark ^ 2 = 1 / 4"
    unfolding hsum hunit by simp
  have hres_gen: "\<And>u v c0 :: real. heydemann_res u v c0 (- 1) 0 0 0 = (u ^ 2 + v ^ 2) - c0"
    unfolding heydemann_res_def by (simp, (linarith+)?)
  show "heydemann_res u_dark v_dark (1 / 4) (- 1) 0 0 0 = 0"
    unfolding hres_gen hcircle by simp
qed

lemma kobalt_iridium_ellipsen_aufweitung:
  shows "4 * (- c1_enc) - c2_enc ^ 2 > 7"
    and "- c1_enc > 9 / 5"
    and "c0_enc > 9 / 20"
    and "c2_enc < 0"
    and "c3_enc < - 1 / 25"
    and "eps_enc < 1 / 60"
  unfolding c0_enc_def c1_enc_def c2_enc_def c3_enc_def eps_enc_def
  by (simp_all add: power2_eq_square)

lemma referenzpuls_linkshalbebene_eindeutig:
  fixes u0 a phi delta :: real
  assumes ha: "0 < a"
    and hphi_gt: "pi / 2 < phi - delta / 2"
    and hphi_lt: "phi - delta / 2 < (3 / 2) * pi"
  shows "cos (phi - delta / 2) < 0"
    and "heyd_I u0 a phi delta < u0"
proof -
  let ?x = "phi - delta / 2"
  have h_sub_gt: "0 < ?x - pi / 2"
    using hphi_gt by (simp add: field_simps, (linarith+)?)
  have h_32: "(3 / 2) * pi = pi + pi / 2"
    by (simp add: field_simps)
  have h_sub_lt: "?x - pi / 2 < pi"
    using hphi_lt unfolding h_32 by (simp add: field_simps, (linarith+)?)
  have h_sin_pos: "0 < sin (?x - pi / 2)"
    by (rule sin_gt_zero[OF h_sub_gt h_sub_lt])
  have h_sin_eq: "sin (?x - pi / 2) = - cos ?x"
    unfolding sin_diff by simp
  show hcos_neg: "cos ?x < 0"
    using h_sin_pos unfolding h_sin_eq by linarith
  have hprod_neg: "a * cos ?x < 0"
    by (rule mult_pos_neg[OF ha hcos_neg])
  show "heyd_I u0 a phi delta < u0"
    unfolding heyd_I_def using hprod_neg by linarith
qed

definition encoder_pos_um :: "real \<Rightarrow> real" where
  "encoder_pos_um phi = (10 / pi) * phi"

lemma encoder_helix_weg_fehlerschranke:
  fixes phi phi_ref delta_phi :: real
  assumes h_err: "abs (phi - phi_ref) \<le> delta_phi"
  shows "encoder_pos_um (2 * pi) = 20"
    and "encoder_pos_um ((11 / 10) * pi) - encoder_pos_um ((1 / 2) * pi) = 6"
    and "abs (encoder_pos_um phi - encoder_pos_um phi_ref) \<le> (10 / pi) * delta_phi"
proof -
  have hpi_pos: "0 < pi" by (rule pi_gt_zero)
  have hpi_neq: "pi \<noteq> 0" using hpi_pos by linarith
  have pos_pi_scale: "\<And>k :: real. encoder_pos_um (k * pi) = 10 * k"
  proof -
    fix k :: real
    have "encoder_pos_um (k * pi) = ((10 * k) * pi) / pi"
      unfolding encoder_pos_um_def
      by (simp only: times_divide_eq_left mult.assoc)
    also have "... = 10 * k"
      by (rule nonzero_mult_div_cancel_right[OF hpi_neq])
    finally show "encoder_pos_um (k * pi) = 10 * k" .
  qed

  show "encoder_pos_um (2 * pi) = 20"
    unfolding pos_pi_scale by simp
  show "encoder_pos_um ((11 / 10) * pi) - encoder_pos_um ((1 / 2) * pi) = 6"
    unfolding pos_pi_scale by simp

  have h10_pos: "(0 :: real) < 10" by simp
  have hscale_pos: "0 < 10 / pi"
    by (rule divide_pos_pos[OF h10_pos hpi_pos])
  have hscale_nn: "0 \<le> 10 / pi"
    using hscale_pos by linarith
  have diff_eq:
    "encoder_pos_um phi - encoder_pos_um phi_ref = (10 / pi) * (phi - phi_ref)"
    unfolding encoder_pos_um_def by (simp only: right_diff_distrib)
  have abs_eq:
    "abs (encoder_pos_um phi - encoder_pos_um phi_ref) = (10 / pi) * abs (phi - phi_ref)"
    unfolding diff_eq abs_mult using hscale_nn by simp
  show "abs (encoder_pos_um phi - encoder_pos_um phi_ref) \<le> (10 / pi) * delta_phi"
    unfolding abs_eq by (rule mult_left_mono[OF h_err hscale_nn])
qed

end
