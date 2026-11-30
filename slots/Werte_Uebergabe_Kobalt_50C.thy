theory Werte_Uebergabe_Kobalt_50C
  imports Chiral_Magneto_Suite.Heydemann_Inversion_Bridge
begin

(* =========================================================================
   SCHICHT 2: RATIONALE WERTE-UEBERGABE FUER SLOT KOBALT_50C (10 nm / 500 nm)
   Reines ASCII / Isabelle-Symbole, geprueft durch Tensor_Rahmen_Check.py
   ========================================================================= *)

definition c0_kobalt_50c :: real where
  "c0_kobalt_50c = 642660376641 / 1408233460000"

definition c1_kobalt_50c :: real where
  "c1_kobalt_50c = - (128016969 / 70411673)"

definition c2_kobalt_50c :: real where
  "c2_kobalt_50c = - (305958 / 70411673)"

definition c3_kobalt_50c :: real where
  "c3_kobalt_50c = - (81082198 / 1760291825)"

definition c4_kobalt_50c :: real where
  "c4_kobalt_50c = 7211988 / 1760291825"

definition eps_kobalt_50c :: real where
  "eps_kobalt_50c = 21175422081 / 1408233460000"

definition reg_kobalt_50c :: enc_kalib_register where
  "reg_kobalt_50c = \<lparr>
     reg_enc_c0  = c0_kobalt_50c,
     reg_enc_c1  = c1_kobalt_50c,
     reg_enc_c2  = c2_kobalt_50c,
     reg_enc_c3  = c3_kobalt_50c,
     reg_enc_c4  = c4_kobalt_50c,
     reg_enc_eps = eps_kobalt_50c \<rparr>"

definition heyd_pt_ok :: "enc_kalib_register \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool" where
  "heyd_pt_ok reg u v =
     (abs (u ^ 2 - (reg_enc_c0 reg + (reg_enc_c1 reg) * (v ^ 2)
                    + (reg_enc_c2 reg) * u * v
                    + (reg_enc_c3 reg) * u + (reg_enc_c4 reg) * v))
      \<le> reg_enc_eps reg)"

(* 1. Primal-Zulaessigkeit auf allen 21 Stuetzstellen (42 Einzelungleichungen) *)
lemma kobalt_50c_primal_21pts:
  shows "heyd_pt_ok reg_kobalt_50c (61 / 100) (16 / 100)"
    and "heyd_pt_ok reg_kobalt_50c (54 / 100) (28 / 100)"
    and "heyd_pt_ok reg_kobalt_50c (42 / 100) (39 / 100)"
    and "heyd_pt_ok reg_kobalt_50c (26 / 100) (46 / 100)"
    and "heyd_pt_ok reg_kobalt_50c (8 / 100) (50 / 100)"
    and "heyd_pt_ok reg_kobalt_50c (- (11 / 100)) (49 / 100)"
    and "heyd_pt_ok reg_kobalt_50c (- (30 / 100)) (45 / 100)"
    and "heyd_pt_ok reg_kobalt_50c (- (47 / 100)) (37 / 100)"
    and "heyd_pt_ok reg_kobalt_50c (- (60 / 100)) (27 / 100)"
    and "heyd_pt_ok reg_kobalt_50c (- (68 / 100)) (14 / 100)"
    and "heyd_pt_ok reg_kobalt_50c (- (71 / 100)) 0"
    and "heyd_pt_ok reg_kobalt_50c (- (68 / 100)) (- (14 / 100))"
    and "heyd_pt_ok reg_kobalt_50c (- (59 / 100)) (- (27 / 100))"
    and "heyd_pt_ok reg_kobalt_50c (- (46 / 100)) (- (38 / 100))"
    and "heyd_pt_ok reg_kobalt_50c (- (29 / 100)) (- (45 / 100))"
    and "heyd_pt_ok reg_kobalt_50c (- (10 / 100)) (- (49 / 100))"
    and "heyd_pt_ok reg_kobalt_50c (9 / 100) (- (50 / 100))"
    and "heyd_pt_ok reg_kobalt_50c (27 / 100) (- (46 / 100))"
    and "heyd_pt_ok reg_kobalt_50c (42 / 100) (- (38 / 100))"
    and "heyd_pt_ok reg_kobalt_50c (54 / 100) (- (28 / 100))"
    and "heyd_pt_ok reg_kobalt_50c (61 / 100) (- (15 / 100))"
  unfolding heyd_pt_ok_def reg_kobalt_50c_def
            c0_kobalt_50c_def c1_kobalt_50c_def c2_kobalt_50c_def
            c3_kobalt_50c_def c4_kobalt_50c_def eps_kobalt_50c_def
  by (simp_all add: power2_eq_square)

(* 2. Exakte 6-Punkt-Farkas-Optimalitaet fuer das Minimax-Residuum eps_kobalt_50c *)
lemma kobalt_50c_farkas_minimax_optimal:
  fixes c0 c1 c2 c3 c4 eps :: real
  assumes hf0: "0 \<le> heyd_lin_slack 1 (1521 / 10000) (819 / 5000) (21 / 50) (39 / 100) (441 / 2500) c0 c1 c2 c3 c4 eps"
    and hf1: "0 \<le> heyd_lin_slack (- 1) (- (2401 / 10000)) (539 / 10000) (11 / 100) (- (49 / 100)) (- (121 / 10000)) c0 c1 c2 c3 c4 eps"
    and hf2: "0 \<le> heyd_lin_slack 1 0 0 (- (71 / 100)) 0 (5041 / 10000) c0 c1 c2 c3 c4 eps"
    and hf3: "0 \<le> heyd_lin_slack (- 1) (- (81 / 400)) (- (261 / 2000)) (29 / 100) (9 / 20) (- (841 / 10000)) c0 c1 c2 c3 c4 eps"
    and hf4: "0 \<le> heyd_lin_slack 1 (529 / 2500) (- (621 / 5000)) (27 / 100) (- (23 / 50)) (729 / 10000) c0 c1 c2 c3 c4 eps"
    and hf5: "0 \<le> heyd_lin_slack (- 1) (- (9 / 400)) (183 / 2000) (- (61 / 100)) (3 / 20) (- (3721 / 10000)) c0 c1 c2 c3 c4 eps"
  shows "eps_kobalt_50c \<le> eps"
proof -
  have h_dual:
    "(113760201 / 704116730) * (441 / 2500)
     + (152755425 / 1126586768) * (- (121 / 10000))
     + (15825119 / 140823346) * (5041 / 10000)
     + (61910531 / 352058365) * (- (841 / 10000))
     + (159172569 / 704116730) * (729 / 10000)
     + (1062121299 / 5632933840) * (- (3721 / 10000)) \<le> eps"
    by (rule farkas_6pt_heydemann_weak_duality[
          of "113760201 / 704116730" "152755425 / 1126586768"
             "15825119 / 140823346"  "61910531 / 352058365"
             "159172569 / 704116730" "1062121299 / 5632933840",
          OF _ _ _ _ _ _ _ _ _ _ _ _ hf0 hf1 hf2 hf3 hf4 hf5],
        simp_all)
  have h_eq:
    "(113760201 / 704116730) * (441 / 2500)
     + (152755425 / 1126586768) * (- (121 / 10000))
     + (15825119 / 140823346) * (5041 / 10000)
     + (61910531 / 352058365) * (- (841 / 10000))
     + (159172569 / 704116730) * (729 / 10000)
     + (1062121299 / 5632933840) * (- (3721 / 10000)) = eps_kobalt_50c"
    unfolding eps_kobalt_50c_def by simp
  show ?thesis
    using h_dual unfolding h_eq .
qed

(* 3. Kompakte Vorbedingungs-Schranken fuer Schicht 3 (ohne 27-stellige Brueche) *)
lemma kobalt_50c_bridge_guards:
  shows "0 < reg_enc_c0 reg_kobalt_50c"
    and "0 < heyd_disc reg_kobalt_50c"
    and "7 < heyd_disc reg_kobalt_50c"
    and "1 < - reg_enc_c1 reg_kobalt_50c"
    and "reg_enc_c2 reg_kobalt_50c \<noteq> 0"
  unfolding reg_kobalt_50c_def heyd_disc_def
            c0_kobalt_50c_def c1_kobalt_50c_def c2_kobalt_50c_def
  by (simp_all add: power2_eq_square)

end