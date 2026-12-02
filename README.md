# CPASS Chiral-Magneto & Spintronic Verification Suite (Python -> Isabelle2026)

Zweistufige Verifikations-Pipeline fuer spintronische Bilayer-Simulationen,
Millikan-geeichte Zwei-Linien-OES und rationale Minimax-LP-Zertifikate.

## 1. Aktuelle System- & Pipeline-Architektur

STUFEN-GATE (Python, vorab in CI & lokal)
  Spinmodul.py  +  Spintronic.py  +  Planck.py  +  GDOES_LP_PLANCK.py
  (SCBA-NEGF,      (Plasma, Helix,   (WKB-hbar,    (Millikan-h/e & Fowler-
   Kapitza, SML)    Kryo, OES, ISHE)  Tinkham-G0)   Detektoreichung)
         │                 │               │
         ▼                 ▼               ▼
  Tensor_Rahmen_Check.py (11 deterministische Invarianten-Checks + --slot Generator)
         │  schreibt gate_handover/cpass_gate_handover.json & prueft Stuetzstellen
         ▼
SESSION 1: Chiral_Magneto_Suite (Hauptordner ".", gecachtes Isabelle2026-Heap-Image)
  1. Optik_Drift_LP_Cert.thy       (29 Punkte / 37 Primal-Zeilen, 4-Punkt-Farkas, Hebelarm)
  2. Encoder_Helix_LP_Cert.thy     (21 Lissajous-Stuetzstellen, 6-Punkt-Farkas-Ellipse)
  3. Chiral_Magneto_CPASS.thy      (Bausteine 1, 2, 2B, 3A-3D, 4A-4D + Master-Locale)
  4. Spintronic_Sammeltheorie.thy  (Register, Isomorphismen 1-7, Bloecke 5A-5F: Doppler,
                                    Spin-Diode, Langevin-Metrik, Kryo, 5E Heydemann, 5F WKB/G0)
  5. Heydemann_Inversion_Bridge.thy(Schicht-1 SOS-Ellipsen- & Referenzkreis-Inversion)
  6. Toolbar_API_Core.thy          (AFP-freier Kern: Complex_Main + Number_Theory + Comp_Algebra)
         │
         ▼  erbt kompiliertes Heap-Image (~13-16 s Pruefzeit in GitHub Actions)
SESSION 2: Toolbar_Tests (Unterordner "slots/" + registrierte Subslot-"directories")
  ├── algebra_am_gm_01.thy
  ├── Drehimpuls_Quantenport_Bridge.thy  (J_L [N/m] <-> j_spin [A/m^2] <-> G_0 <-> Millikan h/e)
  ├── Werte_Uebergabe_<Slot>.thy  ──►  Vertex_Heydemann_Slot_<Slot>.thy
  │     (Slots: Kobalt_50C | Kryo_80K | Dunkelfenster — execute_task ohne assumes)
  └── oes_kobalt_50c/                    (Muster-Subslot: Python-Satellit + CSV + 2x .thy)
        ├── OES_Zwei_Linien_Subslot.py   (liest Spintronic.py ueber Elternordner-Suche ..\..)
        ├── OES_Zwei_Linien_Kobalt_50C.csv & OES_Zwei_Linien_Diagnose.png
        ├── Werte_Uebergabe_OES_Kobalt_50C.thy  (Schicht 2: Brueche, 37 Primal, Intervall-Guards)
        └── Vertex_OES_Slot_Kobalt_50C.thy      (Schicht 3: Locale-Instanz -> U_cpass > 0)

---

## 2. Schnittstellen-Spickzettel (erspart das Hochladen grosser Kerndateien)

### A. Python-Ausgangsschnittstelle (`Spintronic.fuehre_simulation_mit_option(regler)`)
* **Wichtige `regler`-Parameter:**
  `d1_val` [m], `diam_val` [m], `gas_pressure_pa`, `gas_distance` [m], `E0_val`,
  `lambda_val` [m], `theta_deg`, `theta_pol_deg`, `oam_ell`, `sam_sigma`,
  `ambient_temp` [C], `d_film_nm`, `d_ci_nm`, `material_typ`
  (`"Kobalt-Einkristall (hcp)"` | `"Supraleiter"` | `"Iridium"` | `"S235-Stahl"`),
  `gas_typ` (`"Iridium-Staub"` | `"Argon"` | `"Helium"` | `"Vakuum"`),
  `highz_active`, `eemd_active`, `platte_fest`
* **Zeitreihen in `res["signals"]` (NumPy-Arrays, `dt = 0.01 s`, Skalar `T_FRONT`):**
  - Geometrie & Encoder : `zeit`, `T_FRONT`, `d1_eff`, `Vx`, `Vy`, `Vx_raw`, `Vy_raw`,
                          `V_filt`, `lissajous_I`, `lissajous_Q`, `lissajous_ref`
  - CPASS & Quantenport : `j_L_sig` [N/m = J/m^2], `e_cpass_sig` [V/m], `u_cpass_sig` [V],
                          `zeta_sml_sig`, `wkb_iso_sig`, `dT_junction_sig`, `ed_shift_sig`,
                          `cluster_cov_sig`
  - Plasma, Feld & Optik: `oes_raw` [Photonen/(m^3*s)], `oes_emission`, `temperatur_kelvin`,
                          `b_tesla_sig`, `b_phi_sig`, `b_phonon_sig`, `db_sig`
  - Mechanik & Flug     : `geschwindigkeit_sig`, `beschleunigung_sig`, `drehzahl_rpm`,
                          `drehmoment_sig`, `sigma_biegung`

### B. Isabelle-Kernschnittstellen aus `Chiral_Magneto_Suite`
* **Pflicht-Praefixe fuer Importe in `slots/`:**
  `Chiral_Magneto_Suite.Toolbar_API_Core`, `Chiral_Magneto_Suite.Spintronic_Sammeltheorie`,
  `Chiral_Magneto_Suite.Heydemann_Inversion_Bridge`
* **Kalibrier-Records (`Spintronic_Sammeltheorie`):**
  - `lp_kalib_register`: Felder `reg_c0`, `reg_c1`, `reg_c2`, `reg_eps`
  - `enc_kalib_register`: Felder `reg_enc_c0` .. `reg_enc_c4`, `reg_enc_eps`
* **Zentrale Brueckensaetze & Locales:**
  - 4-Punkt-Drift-LP : `drift_poly c0 c1 c2 tau`, `lp_row_slack a0 a1 a2 rhs c0 c1 c2 eps`,
                       `farkas_4pt_weak_duality`, `oes_boltzmann_Te_lower_bound`
  - Master-Locale    : `chiral_magneto_cpass_experiment` (liefert `.eps_star`, `.Te_lp`,
                       `.T_back_ax`, `.T_R_eff`, `.J_s_forward`, `.J_ph_forward`,
                       `.certified_oes_Te_bound`, `.certified_kapitza_gradient`,
                       `.certified_lattice_melt_safety`, `.certified_positive_cpass_current`,
                       `.certified_meissner_back_sub_Tc`)
  - Port & Barrieren : `cpass_port_E_field`, `cpass_port_U_rim`, `cpass_port_U_rim_positive`,
                       `planck_wkb_tinkham_bilayer_monotonicity` (5F)
  - 6-Punkt-Heydemann: `heyd_lin_slack`, `farkas_6pt_heydemann_weak_duality`,
                       `eval_vertex_heydemann`, `vertex_heydemann_active_ellipse_cert`,
                       `vertex_heydemann_dark_circle_cert`

---

## 3. Fuenf Architektur-Regeln fuer neue Subslots (vermeidet Build- & Token-Fehler)

1. **Reines 7-Bit-ASCII in `.thy`:** Ausschliesslich `\<le>`, `\<ge>`, `\<noteq>`, `\<and>`,
   `\<longrightarrow>`, `\<Rightarrow>` und normales Minus `-` verwenden (keine Unicode-Symbole).
2. **Gekuerzte Brueche in `interpretation`:** Rationale Zahlen in Locale-Instanzen vorab gekuerzt
   eintragen (`1 / 20000000` statt `50 / 1000000000`) und Produkte ausmultiplizieren.
3. **Selektoren vor `rule` entfalten:** Record-Felder von `OUTPUT_CERT` erst per `have sel_x: ... by simp`
   aufloesen und Locale-Lemmata danach direkt per `by (rule ...)` statt `by (simp add: ...)` anwenden.
4. **Satelliten-Skripte schlank & ortsunabhaengig halten (~150 Zeilen):** Hauptmodule ueber
   Elternordner-Suche (`basis`, `..`, `..\..`, `os.getcwd()`) rein lesend importieren; bestehende
   verifizierte `.thy`-Dateien per `if not os.path.exists(...)` vor Ueberschreiben schuetzen.
5. **Ein Artefakt pro Schritt in KI-Chats:** Erst das kompakte `.py`-Skript (CSV + Plot), danach
   getrennt Schicht 2 und Schicht 3 (`.thy`) erzeugen.

---

## 4. Lokale Befehle & Minimales Startpaket fuer neue Chats (<= 5 Dateien)

```powershell
# 1. 11-Checks-Gate + optional Heydemann-Slots pruefen:
python -B Tensor_Rahmen_Check.py

# 2. Parallelen Zwei-Linien-OES-Subslot (CSV + PNG) aus beliebigem Arbeitsordner starten:
python -B C:\Users\MeinPC\Desktop\isabelle.build-main\slots\oes_kobalt_50c\OES_Zwei_Linien_Subslot.py
