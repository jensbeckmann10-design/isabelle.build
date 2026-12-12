theory Werte_Uebergabe_Front_Back_Daempfung
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Chiral_Magneto_Suite.Spintronic_Sammeltheorie
begin

(* =========================================================================
   SCHICHT 2: WERTE-UEBERGABE VORDER-/RUECKSEITEN-DAEMPFUNG (STATIONAER)
   Datei: slots/front_back_daempfung/Werte_Uebergabe_Front_Back_Daempfung.thy

   Kapselt alle exakten gekuerzten Brueche, 21er-Stuetzstellenlisten und
   Farkas-Dualzeugen fuer die drei stationaeren Betriebspunkte:
     1. kobalt_50c        (Kobalt/Iridium-Bilayer, 50 C, d1 = 10 cm)
     2. kryo_80K          (Kryo-Supraleiter-Bilayer, 80 K < Tc = 92 K, d1 = 4 cm)
     3. oes_dunkelfenster (Stromloses Dunkelfenster, E0 = 0, isotherme Ruhelage)
   ========================================================================= *)

named_theorems fb_cert_defs
  "Rationale Uebergabewerte, Primal-Listen und Farkas-Zeugen fuer front_back_daempfung"

(* -------------------------------------------------------------------------
   1. GEMEINSAMES 21-PUNKTE-SCHEITELGITTER & PRIMAL-/FARKAS-OPERATOREN
      u_k = (k - 10) / 10 fuer k = 0..20 deckt sowohl das Zeitfenster
      tau in [3.50, 6.50] s als auch d1 in [0.5, 10.5] mm exakt ab.
   ------------------------------------------------------------------------- *)

definition fb_u_list_21 :: "real list" where
  "fb_u_list_21 =
     [- 1, - (9 / 10), - (4 / 5), - (7 / 10), - (3 / 5),
      - (1 / 2), - (2 / 5), - (3 / 10), - (1 / 5), - (1 / 10),
      0, 1 / 10, 1 / 5, 3 / 10, 2 / 5,
      1 / 2, 3 / 5, 7 / 10, 4 / 5, 9 / 10, 1]"

definition fb_schelk_d1_mm_21 :: "real list" where
  "fb_schelk_d1_mm_21 =
     [1 / 2, 1, 3 / 2, 2, 5 / 2,
      3, 7 / 2, 4, 9 / 2, 5,
      11 / 2, 6, 13 / 2, 7, 15 / 2,
      8, 17 / 2, 9, 19 / 2, 10, 21 / 2]"

definition fb_poly2 :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "fb_poly2 c0 c1 c2 u = c0 + c1 * u + c2 * (u ^ 2)"

fun fb_primal_band_ok ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> bool"
where
  "fb_primal_band_ok c0 c1 c2 eps [] [] = True"
| "fb_primal_band_ok c0 c1 c2 eps (u # us) (y # ys) =
     ((y - fb_poly2 c0 c1 c2 u \<le> eps) \<and>
      (fb_poly2 c0 c1 c2 u - y \<le> eps) \<and>
      fb_primal_band_ok c0 c1 c2 eps us ys)"
| "fb_primal_band_ok _ _ _ _ _ _ = False"

(* Ein Farkas-Zeugeneintrag ist (u_k, s_a, y_k, w_a) mit:
   s_a = +1 ("ober": y_k - P_2(u_k) <= eps),
   s_a = -1 ("unter": P_2(u_k) - y_k <= eps),
   w_a >= 0 (rationales Dualgewicht). *)

fun fb_witness_rows_valid ::
  "(real * real) list \<Rightarrow> (real * real * real * real) list \<Rightarrow> bool"
where
  "fb_witness_rows_valid uy_pairs [] = True"
| "fb_witness_rows_valid uy_pairs ((u, s, y, w) # ws) =
     (((u, y) \<in> set uy_pairs) \<and>
      (s = 1 \<or> s = - 1) \<and>
      (0 \<le> w) \<and>
      fb_witness_rows_valid uy_pairs ws)"

fun fb_witness_sum_w :: "(real * real * real * real) list \<Rightarrow> real" where
  "fb_witness_sum_w [] = 0"
| "fb_witness_sum_w ((u, s, y, w) # ws) = w + fb_witness_sum_w ws"

fun fb_witness_mom0 :: "(real * real * real * real) list \<Rightarrow> real" where
  "fb_witness_mom0 [] = 0"
| "fb_witness_mom0 ((u, s, y, w) # ws) = (w * s) + fb_witness_mom0 ws"

fun fb_witness_mom1 :: "(real * real * real * real) list \<Rightarrow> real" where
  "fb_witness_mom1 [] = 0"
| "fb_witness_mom1 ((u, s, y, w) # ws) = (w * s * u) + fb_witness_mom1 ws"

fun fb_witness_mom2 :: "(real * real * real * real) list \<Rightarrow> real" where
  "fb_witness_mom2 [] = 0"
| "fb_witness_mom2 ((u, s, y, w) # ws) = (w * s * (u ^ 2)) + fb_witness_mom2 ws"

fun fb_witness_obj :: "(real * real * real * real) list \<Rightarrow> real" where
  "fb_witness_obj [] = 0"
| "fb_witness_obj ((u, s, y, w) # ws) = (w * s * y) + fb_witness_obj ws"

definition fb_farkas_dual_cert_ok ::
  "real list \<Rightarrow> real list \<Rightarrow> real \<Rightarrow> (real * real * real * real) list \<Rightarrow> bool"
where
  "fb_farkas_dual_cert_ok us ys eps_star ws =
     (fb_witness_rows_valid (zip us ys) ws \<and>
      fb_witness_sum_w ws = 1 \<and>
      fb_witness_mom0 ws = 0 \<and>
      fb_witness_mom1 ws = 0 \<and>
      fb_witness_mom2 ws = 0 \<and>
      fb_witness_obj ws = eps_star)"

(* -------------------------------------------------------------------------
   2. STATIONAERER RUHE-WAECHTER, GEOMETRIE & ENCODER-21-REFERENZPAARE
   ------------------------------------------------------------------------- *)

definition fb_platte_fest :: bool where "fb_platte_fest = True"
definition fb_v_flight_max_ms :: real where "fb_v_flight_max_ms = 0"
definition fb_s_path_max_m :: real where "fb_s_path_max_m = 0"

definition fb_d1_kobalt_m :: real where "fb_d1_kobalt_m = 1 / 10"
definition fb_d1_kryo_m :: real where "fb_d1_kryo_m = 1 / 25"
definition fb_d_film_m :: real where "fb_d_film_m = 1 / 100000000"
definition fb_d_ci_m :: real where "fb_d_ci_m = 1 / 2000000"
definition fb_lambda_sd_kobalt_m :: real where "fb_lambda_sd_kobalt_m = 19 / 500000000"
definition fb_lambda_sd_kryo_m :: real where "fb_lambda_sd_kryo_m = 1 / 50000000"

(* Gekuerzte rationale Darstellung von CERTIFIED_ENCODER_UV_100 / 100 *)
definition fb_encoder_uv_21 :: "(real * real) list" where
  "fb_encoder_uv_21 =
     [(61 / 100, 4 / 25), (27 / 50, 7 / 25), (21 / 50, 39 / 100),
      (13 / 50, 23 / 50), (2 / 25, 1 / 2), (- (11 / 100), 49 / 100),
      (- (3 / 10), 9 / 20), (- (47 / 100), 37 / 100), (- (3 / 5), 27 / 100),
      (- (17 / 25), 7 / 50), (- (71 / 100), 0), (- (17 / 25), - (7 / 50)),
      (- (59 / 100), - (27 / 100)), (- (23 / 50), - (19 / 50)),
      (- (29 / 100), - (9 / 20)), (- (1 / 10), - (49 / 100)),
      (9 / 100, - (1 / 2)), (27 / 100, - (23 / 50)),
      (21 / 50, - (19 / 50)), (27 / 50, - (7 / 25)), (61 / 100, - (3 / 20))]"

(* -------------------------------------------------------------------------
   3. BETRIEBSPUNKT 1: KOBALT_50C (d1 = 10 cm, 50 C, stationaer)
   ------------------------------------------------------------------------- *)

definition fb_kobalt_T_amb_K :: real where "fb_kobalt_T_amb_K = 6463 / 20"
definition fb_kobalt_T_back_peak_K :: real where "fb_kobalt_T_back_peak_K = 161577113 / 500000"
definition fb_kobalt_T_front_peak_K :: real where "fb_kobalt_T_front_peak_K = 81046593 / 250000"
definition fb_kobalt_T_melt_K :: real where "fb_kobalt_T_melt_K = 35363 / 20"

definition fb_kobalt_peak_db :: real where "fb_kobalt_peak_db = 1618571 / 5000"
definition fb_kobalt_min_db_puls :: real where "fb_kobalt_min_db_puls = 3058357 / 10000"
definition fb_kobalt_puls_neg_c1 :: real where "fb_kobalt_puls_neg_c1 = 1819603 / 1000000"
definition fb_kobalt_puls_disc_D :: real where "fb_kobalt_puls_disc_D = 7278411 / 1000000"
definition fb_kobalt_u_cpass_uV :: real where "fb_kobalt_u_cpass_uV = 61251 / 10000"

(* 3A. Farkas-Zertifikat dT_junction [uK] fuer kobalt_50c *)
definition fb_kobalt_dt_c0 :: real where "fb_kobalt_dt_c0 = 855647 / 2000"
definition fb_kobalt_dt_c1 :: real where "fb_kobalt_dt_c1 = - (40 / 7)"
definition fb_kobalt_dt_c2 :: real where "fb_kobalt_dt_c2 = - (6621 / 70)"
definition fb_kobalt_dt_eps :: real where "fb_kobalt_dt_eps = 1753 / 2000"

definition fb_kobalt_dt_21 :: "real list" where
  "fb_kobalt_dt_21 =
     [339, 3557 / 10, 371, 1923 / 5, 1983 / 5,
      4067 / 10, 4151 / 10, 2107 / 5, 4259 / 10, 4283 / 10,
      4287 / 10, 4271 / 10, 847 / 2, 2089 / 5, 4103 / 10,
      4009 / 10, 1948 / 5, 1883 / 5, 362, 3459 / 10,
      1642 / 5]"

definition fb_kobalt_dt_witnesses :: "(real * real * real * real) list" where
  "fb_kobalt_dt_witnesses =
     [(7 / 10, - 1, 1883 / 5, 17 / 40),
      (0, 1, 4287 / 10, 51 / 200),
      (1, 1, 1642 / 5, 49 / 200),
      (- (7 / 10), - 1, 1923 / 5, 3 / 40)]"

(* 3B. Farkas-Zertifikat db_sig [dB] fuer kobalt_50c *)
definition fb_kobalt_db_c0 :: real where "fb_kobalt_db_c0 = 21365797 / 66000"
definition fb_kobalt_db_c1 :: real where "fb_kobalt_db_c1 = 211 / 2200"
definition fb_kobalt_db_c2 :: real where "fb_kobalt_db_c2 = - (871 / 660)"
definition fb_kobalt_db_eps :: real where "fb_kobalt_db_eps = 299 / 22000"

definition fb_kobalt_db_21 :: "real list" where
  "fb_kobalt_db_21 =
     [64459 / 200, 322571 / 1000, 322813 / 1000, 40378 / 125, 64641 / 200,
      323357 / 1000, 323481 / 1000, 161789 / 500, 323649 / 1000, 161847 / 500,
      323713 / 1000, 80927 / 250, 323677 / 1000, 161811 / 500, 323541 / 1000,
      80859 / 250, 40413 / 125, 323147 / 1000, 322963 / 1000, 322753 / 1000,
      161257 / 500]"

definition fb_kobalt_db_witnesses :: "(real * real * real * real) list" where
  "fb_kobalt_db_witnesses =
     [(1, 1, 161257 / 500, 27 / 374),
      (- 1, - 1, 64459 / 200, 3 / 11),
      (1 / 5, - 1, 323677 / 1000, 5 / 22),
      (- (7 / 10), 1, 40378 / 125, 80 / 187)]"

(* 3C. Farkas-Zertifikat Schelkunoff-Kennlinie (0.5..10.5 mm) [dB] fuer kobalt_50c *)
definition fb_kobalt_schelk_c0 :: real where "fb_kobalt_schelk_c0 = 839517 / 34000"
definition fb_kobalt_schelk_c1 :: real where "fb_kobalt_schelk_c1 = 74691 / 3400"
definition fb_kobalt_schelk_c2 :: real where "fb_kobalt_schelk_c2 = - (643 / 340)"
definition fb_kobalt_schelk_eps :: real where "fb_kobalt_schelk_eps = 28307 / 34000"

definition fb_kobalt_schelk_21 :: "real list" where
  "fb_kobalt_schelk_21 =
     [0, 1511 / 500, 6593 / 1000, 461 / 50, 571 / 50,
      13447 / 1000, 15443 / 1000, 4369 / 250, 4891 / 250, 10849 / 500,
      23861 / 1000, 26037 / 1000, 3527 / 125, 6079 / 200, 3257 / 100,
      4343 / 125, 9229 / 250, 39087 / 1000, 41259 / 1000, 4343 / 100,
      45601 / 1000]"

definition fb_kobalt_schelk_witnesses :: "(real * real * real * real) list" where
  "fb_kobalt_schelk_witnesses =
     [(- 1, - 1, 0, 3 / 11),
      (- (7 / 10), 1, 461 / 50, 15 / 34),
      (1 / 10, - 1, 26037 / 1000, 5 / 22),
      (1, 1, 45601 / 1000, 1 / 17)]"

(* -------------------------------------------------------------------------
   4. BETRIEBSPUNKT 2: KRYO_80K (d1 = 4 cm, 80 K < Tc = 92 K, stationaer)
   ------------------------------------------------------------------------- *)

definition fb_kryo_Tc_K :: real where "fb_kryo_Tc_K = 92"
definition fb_kryo_T_amb_K :: real where "fb_kryo_T_amb_K = 80"
definition fb_kryo_T_back_peak_K :: real where "fb_kryo_T_back_peak_K = 40004387 / 500000"
definition fb_kryo_T_front_peak_K :: real where "fb_kryo_T_front_peak_K = 11848131 / 125000"
definition fb_kryo_T_melt_K :: real where "fb_kryo_T_melt_K = 25463 / 20"
definition fb_kryo_meissner_screen_frames :: nat where "fb_kryo_meissner_screen_frames = 428"

definition fb_kryo_peak_db :: real where "fb_kryo_peak_db = 868705161 / 2500"
definition fb_kryo_min_db_puls :: real where "fb_kryo_min_db_puls = 3709817 / 10000"
definition fb_kryo_puls_neg_c1 :: real where "fb_kryo_puls_neg_c1 = 566597 / 500000"
definition fb_kryo_puls_disc_D :: real where "fb_kryo_puls_disc_D = 181311 / 40000"
definition fb_kryo_u_cpass_uV :: real where "fb_kryo_u_cpass_uV = 2687311 / 10000"

(* 4A. Farkas-Zertifikat dT_junction [uK] fuer kryo_80K *)
definition fb_kryo_dt_c0 :: real where "fb_kryo_dt_c0 = 798809 / 1260"
definition fb_kryo_dt_c1 :: real where "fb_kryo_dt_c1 = 169 / 35"
definition fb_kryo_dt_c2 :: real where "fb_kryo_dt_c2 = - (8798 / 63)"
definition fb_kryo_dt_eps :: real where "fb_kryo_dt_eps = 2273 / 1260"

definition fb_kryo_dt_21 :: "real list" where
  "fb_kryo_dt_21 =
     [4913 / 10, 5177 / 10, 1081 / 2, 5609 / 10, 579,
      5951 / 10, 6089 / 10, 6203 / 10, 6287 / 10, 6339 / 10,
      6357 / 10, 6343 / 10, 630, 6231 / 10, 6137 / 10,
      6017 / 10, 5867 / 10, 2843 / 5, 1095 / 2, 2617 / 5,
      498]"

definition fb_kryo_dt_witnesses :: "(real * real * real * real) list" where
  "fb_kryo_dt_witnesses =
     [(- (3 / 5), - 1, 579, 19 / 42),
      (- 1, 1, 4913 / 10, 25 / 126),
      (9 / 10, - 1, 2617 / 5, 1 / 21),
      (- (1 / 10), 1, 6339 / 10, 19 / 63)]"

(* 4B. Farkas-Zertifikat db_sig [dB] fuer kryo_80K *)
definition fb_kryo_db_c0 :: real where "fb_kryo_db_c0 = 3896161741 / 22400"
definition fb_kryo_db_c1 :: real where "fb_kryo_db_c1 = 239 / 2800"
definition fb_kryo_db_c2 :: real where "fb_kryo_db_c2 = - (743 / 560)"
definition fb_kryo_db_eps :: real where "fb_kryo_db_eps = 19437185249 / 112000"

definition fb_kryo_db_21 :: "real list" where
  "fb_kryo_db_21 =
     [388083 / 1000, 388357 / 1000, 347481169 / 1000, 347481379 / 1000, 347481559 / 1000,
      33186913 / 100, 389263 / 1000, 9734 / 25, 38943 / 100, 194737 / 500,
      43435258 / 125, 173741029 / 500, 173741013 / 500, 56211141 / 500, 389317 / 1000,
      38921 / 100, 389077 / 1000, 194459 / 500, 43435163 / 125, 347481091 / 1000,
      194139 / 500]"

definition fb_kryo_db_witnesses :: "(real * real * real * real) list" where
  "fb_kryo_db_witnesses =
     [(- 1, - 1, 388083 / 1000, 55 / 224),
      (2 / 5, - 1, 389317 / 1000, 57 / 224),
      (- (7 / 10), 1, 347481379 / 1000, 95 / 256),
      (9 / 10, 1, 347481091 / 1000, 33 / 256)]"

(* 4C. Farkas-Zertifikat Schelkunoff-Kennlinie (0.5..10.5 mm) [dB] fuer kryo_80K *)
definition fb_kryo_schelk_c0 :: real where "fb_kryo_schelk_c0 = 148153 / 6000"
definition fb_kryo_schelk_c1 :: real where "fb_kryo_schelk_c1 = 8787 / 400"
definition fb_kryo_schelk_c2 :: real where "fb_kryo_schelk_c2 = - (227 / 120)"
definition fb_kryo_schelk_eps :: real where "fb_kryo_schelk_eps = 833 / 1000"

definition fb_kryo_schelk_21 :: "real list" where
  "fb_kryo_schelk_21 =
     [0, 303 / 100, 1649 / 250, 9221 / 1000, 11419 / 1000,
      6723 / 500, 7721 / 500, 4369 / 250, 4891 / 250, 10849 / 500,
      23861 / 1000, 26037 / 1000, 3527 / 125, 6079 / 200, 3257 / 100,
      4343 / 125, 9229 / 250, 39087 / 1000, 41259 / 1000, 4343 / 100,
      45601 / 1000]"

definition fb_kryo_schelk_witnesses :: "(real * real * real * real) list" where
  "fb_kryo_schelk_witnesses =
     [(- 1, - 1, 0, 3 / 11),
      (1 / 10, - 1, 26037 / 1000, 5 / 22),
      (- (7 / 10), 1, 9221 / 1000, 15 / 34),
      (1, 1, 45601 / 1000, 1 / 17)]"

(* -------------------------------------------------------------------------
   5. BETRIEBSPUNKT 3: OES_DUNKELFENSTER (E0 = 0, isotherme Ruhelage)
   ------------------------------------------------------------------------- *)

definition fb_dark_T_front_K :: real where "fb_dark_T_front_K = 6463 / 20"
definition fb_dark_T_back_K :: real where "fb_dark_T_back_K = 6463 / 20"
definition fb_dark_j_front :: real where "fb_dark_j_front = 0"
definition fb_dark_j_back :: real where "fb_dark_j_back = 0"
definition fb_dark_u_cpass_uV :: real where "fb_dark_u_cpass_uV = 0"

definition fb_nachlauf_neg_c1 :: real where "fb_nachlauf_neg_c1 = 1"
definition fb_nachlauf_c2 :: real where "fb_nachlauf_c2 = 0"
definition fb_nachlauf_r_sq :: real where "fb_nachlauf_r_sq = 1 / 4"

(* 5A. Exaktes Null-Zertifikat dT_junction [uK] im Dunkelfenster *)
definition fb_dark_dt_c0 :: real where "fb_dark_dt_c0 = 0"
definition fb_dark_dt_c1 :: real where "fb_dark_dt_c1 = 0"
definition fb_dark_dt_c2 :: real where "fb_dark_dt_c2 = 0"
definition fb_dark_dt_eps :: real where "fb_dark_dt_eps = 0"

definition fb_dark_dt_21 :: "real list" where
  "fb_dark_dt_21 =
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]"

definition fb_dark_dt_witnesses :: "(real * real * real * real) list" where
  "fb_dark_dt_witnesses =
     [(0, 1, 0, 1 / 2),
      (0, - 1, 0, 1 / 2)]"

(* 5B. Exaktes Konstant-Zertifikat db_sig [dB] im Dunkelfenster *)
definition fb_dark_db_c0 :: real where "fb_dark_db_c0 = 56477 / 200"
definition fb_dark_db_c1 :: real where "fb_dark_db_c1 = 0"
definition fb_dark_db_c2 :: real where "fb_dark_db_c2 = 0"
definition fb_dark_db_eps :: real where "fb_dark_db_eps = 0"

definition fb_dark_db_21 :: "real list" where
  "fb_dark_db_21 =
     [56477 / 200, 56477 / 200, 56477 / 200, 56477 / 200, 56477 / 200,
      56477 / 200, 56477 / 200, 56477 / 200, 56477 / 200, 56477 / 200,
      56477 / 200, 56477 / 200, 56477 / 200, 56477 / 200, 56477 / 200,
      56477 / 200, 56477 / 200, 56477 / 200, 56477 / 200, 56477 / 200,
      56477 / 200]"

definition fb_dark_db_witnesses :: "(real * real * real * real) list" where
  "fb_dark_db_witnesses =
     [(0, 1, 56477 / 200, 1 / 2),
      (0, - 1, 56477 / 200, 1 / 2)]"

(* 5C. Schelkunoff-Dickenkennlinie im Dunkelfenster (identisches Kobalt-Substrat) *)
definition fb_dark_schelk_c0 :: real where "fb_dark_schelk_c0 = fb_kobalt_schelk_c0"
definition fb_dark_schelk_c1 :: real where "fb_dark_schelk_c1 = fb_kobalt_schelk_c1"
definition fb_dark_schelk_c2 :: real where "fb_dark_schelk_c2 = fb_kobalt_schelk_c2"
definition fb_dark_schelk_eps :: real where "fb_dark_schelk_eps = fb_kobalt_schelk_eps"
definition fb_dark_schelk_21 :: "real list" where "fb_dark_schelk_21 = fb_kobalt_schelk_21"
definition fb_dark_schelk_witnesses :: "(real * real * real * real) list" where
  "fb_dark_schelk_witnesses = fb_kobalt_schelk_witnesses"

(* -------------------------------------------------------------------------
   6. SAMMEL-REGISTRIERUNG FUER SCHICHT 3 (VERTEX_SLOT_FRONT_BACK_DAEMPFUNG)
   ------------------------------------------------------------------------- *)

lemmas [fb_cert_defs] =
  fb_u_list_21_def fb_schelk_d1_mm_21_def fb_poly2_def
  fb_farkas_dual_cert_ok_def
  fb_platte_fest_def fb_v_flight_max_ms_def fb_s_path_max_m_def
  fb_d1_kobalt_m_def fb_d1_kryo_m_def fb_d_film_m_def fb_d_ci_m_def
  fb_lambda_sd_kobalt_m_def fb_lambda_sd_kryo_m_def fb_encoder_uv_21_def
  fb_kobalt_T_amb_K_def fb_kobalt_T_back_peak_K_def
  fb_kobalt_T_front_peak_K_def fb_kobalt_T_melt_K_def
  fb_kobalt_peak_db_def fb_kobalt_min_db_puls_def
  fb_kobalt_puls_neg_c1_def fb_kobalt_puls_disc_D_def fb_kobalt_u_cpass_uV_def
  fb_kobalt_dt_c0_def fb_kobalt_dt_c1_def fb_kobalt_dt_c2_def fb_kobalt_dt_eps_def
  fb_kobalt_dt_21_def fb_kobalt_dt_witnesses_def
  fb_kobalt_db_c0_def fb_kobalt_db_c1_def fb_kobalt_db_c2_def fb_kobalt_db_eps_def
  fb_kobalt_db_21_def fb_kobalt_db_witnesses_def
  fb_kobalt_schelk_c0_def fb_kobalt_schelk_c1_def
  fb_kobalt_schelk_c2_def fb_kobalt_schelk_eps_def
  fb_kobalt_schelk_21_def fb_kobalt_schelk_witnesses_def
  fb_kryo_Tc_K_def fb_kryo_T_amb_K_def fb_kryo_T_back_peak_K_def
  fb_kryo_T_front_peak_K_def fb_kryo_T_melt_K_def fb_kryo_meissner_screen_frames_def
  fb_kryo_peak_db_def fb_kryo_min_db_puls_def
  fb_kryo_puls_neg_c1_def fb_kryo_puls_disc_D_def fb_kryo_u_cpass_uV_def
  fb_kryo_dt_c0_def fb_kryo_dt_c1_def fb_kryo_dt_c2_def fb_kryo_dt_eps_def
  fb_kryo_dt_21_def fb_kryo_dt_witnesses_def
  fb_kryo_db_c0_def fb_kryo_db_c1_def fb_kryo_db_c2_def fb_kryo_db_eps_def
  fb_kryo_db_21_def fb_kryo_db_witnesses_def
  fb_kryo_schelk_c0_def fb_kryo_schelk_c1_def
  fb_kryo_schelk_c2_def fb_kryo_schelk_eps_def
  fb_kryo_schelk_21_def fb_kryo_schelk_witnesses_def
  fb_dark_T_front_K_def fb_dark_T_back_K_def
  fb_dark_j_front_def fb_dark_j_back_def fb_dark_u_cpass_uV_def
  fb_nachlauf_neg_c1_def fb_nachlauf_c2_def fb_nachlauf_r_sq_def
  fb_dark_dt_c0_def fb_dark_dt_c1_def fb_dark_dt_c2_def fb_dark_dt_eps_def
  fb_dark_dt_21_def fb_dark_dt_witnesses_def
  fb_dark_db_c0_def fb_dark_db_c1_def fb_dark_db_c2_def fb_dark_db_eps_def
  fb_dark_db_21_def fb_dark_db_witnesses_def
  fb_dark_schelk_c0_def fb_dark_schelk_c1_def
  fb_dark_schelk_c2_def fb_dark_schelk_eps_def
  fb_dark_schelk_21_def fb_dark_schelk_witnesses_def

end
