# CPASS Chiral-Magneto & Spintronic Verification Suite (Python -> Isabelle2026)

Zweistufige Verifikations-Pipeline fuer spintronische Bilayer-Simulationen,
Millikan-geeichte Zwei-Linien-OES und rationale Minimax-LP-Zertifikate (Stand: `v5-main`).

## 1. Aktuelle System- & Pipeline-Architektur

```text
PHYSIK-BASISKERN (Alle 5F-Quantenbarrieren & Konstanten sitzen zentral in Spinmodul.py)
  Spinmodul.py (SCBA-NEGF, Kapitza, SML + Abschnitt-5F-Kern: WKB-hbar, Tinkham-G0, Schelkunoff)
    |
    +--> Planck.py (rein lesender 3-Skalen-Diagnoseplotter -> Planck_Quanten_Bruecke-v2.png;
    |               laedt ausschliesslich Spinmodul.py, wird NICHT vom Gate importiert)
    |
    +--> Spintronic.py (Plasma, Helix-Metrik, Kryo, OES, ISHE & Bilayer-Zeitschleife;
    |      |            erbt WKB-Isolation, Tinkham-G0 & Schelkunoff direkt aus Spinmodul.py)
    |      +--> Lissajous_Hysterese_Pruefung.py (10 Dashboard-Checks & 4-Panel-PNG)
    |      +--> slots/OES_Zwei_Linien_Subslot.py (+ optional GDOES_LP_PLANCK.py / Fallback
    |                                             -> 3x Zeitreihen-CSV & 3-Panel-Diagnose-PNGs)
    |
    +--> Tensor_Rahmen_Check.py (laedt Spinmodul.py + Spintronic.py: 11 deterministische
           |                     Invarianten-Checks inkl. Check 10 [5F] + --slot Generator)
           |  schreibt gate_handover/cpass_gate_handover.json & CI-Artefakte
           v
SESSION 1: Chiral_Magneto_Suite (Hauptordner ".", gecachtes Isabelle2026-Heap-Image)
  1. Optik_Drift_LP_Cert.thy        (29 Punkte / 37 Primal-Zeilen, 4-Punkt-Farkas, Hebelarm)
  2. Encoder_Helix_LP_Cert.thy      (21 Lissajous-Stuetzstellen, 6-Punkt-Farkas-Ellipse)
  3. Chiral_Magneto_CPASS.thy       (Bausteine 1, 2, 2B, 3A-3D, 4A-4D + Master-Locale)
  4. Spintronic_Sammeltheorie.thy   (Register, Isomorphismen 1-7, Bloecke 5A-5F: Doppler,
                                     Spin-Diode, Langevin-Metrik, Kryo, 5E Heydemann, 5F WKB/G0)
  5. Heydemann_Inversion_Bridge.thy (Schicht-1 SOS-Ellipsen- & Referenzkreis-Inversion)
  6. Toolbar_API_Core.thy           (AFP-freier Kern: Complex_Main + Number_Theory + Comp_Algebra)
           |
           v  erbt kompiliertes Heap-Image (~13-20 s Pruefzeit in GitHub Actions)
SESSION 2: Toolbar_Tests (Unterordner "slots/" + registrierte Subslot-"directories")
  +-- algebra_am_gm_01.thy
  +-- Drehimpuls_Quantenport_Bridge.thy  (J_L [N/m] <-> j_spin [A/m^2] <-> G_0 <-> Millikan h/e)
  +-- OES_Zwei_Linien_Subslot.py         (Zentraler OES-Generator fuer alle 3 Betriebspunkte)
  +-- Werte_Uebergabe_<Slot>.thy  -->  Vertex_Heydemann_Slot_<Slot>.thy
  |     (Saeule A - Heydemann-Quadratur: Kobalt_50C | Kryo_80K | Dunkelfenster)
  |
  +-- oes_kobalt_50c/                    (Saeule B.1 - Ferromagnetischer Bilayer-Puls, 50 C)
  |     +-- OES_Zwei_Linien_Subslot.csv & OES_Zwei_Linien_Diagnose.png
  |     +-- Werte_Uebergabe_OES_Kobalt_50C.thy  (Schicht 2: 37 Primal-Zeilen, Te_min >= 6/19 eV)
  |     +-- Vertex_OES_Slot_Kobalt_50C.thy      (Schicht 3: Kapitza-Schmelzschutz -> U_cpass > 0)
  |
  +-- oes_kryo_80K/                      (Saeule B.2 - Supraleiter-Bilayer unter Tc: 80 K < 92 K)
  |     +-- OES_Zwei_Linien_Subslot_Kryo_80K.csv & OES_Zwei_Linien_Diagnose_Kryo_80K.png
  |     +-- Werte_Uebergabe_OES_Kryo_80K.thy    (Schicht 2: 4-Punkt-Farkas, Te_min >= 8/25 eV)
  |     +-- Vertex_OES_Slot_Kryo_80K.thy        (Schicht 3: kappa_ph_bp, Gorter-Casimir, T_back < 92 K)
  |
  +-- oes_dunkelfenster/                 (Saeule B.3 - Stromlose Ruhelage, E0 = 0)
        +-- OES_Zwei_Linien_Subslot_Dunkelfenster.csv & OES_Zwei_Linien_Diagnose_Dunkelfenster.png
        +-- Werte_Uebergabe_OES_Dunkelfenster.thy (Schicht 2: 8-Punkt zweiseitig, KMS-Nullstrom-Bruecke)
        +-- Vertex_OES_Slot_Dunkelfenster.thy     (Schicht 3: Gamma_L > 0, |G^r|^2 > 0, J_s = U_cpass = 0)
```

---

## 2. Schnittstellen-Spickzettel (erspart das Hochladen grosser Kerndateien)

### A. Python-Modulkette (`Spinmodul.py` -> `Planck.py` / `Spintronic.py`)

* **Zentrale Abschnitt-5F-Funktionen in `Spinmodul.py` (Quelle fuer alle Abnehmer):**
  * Konstanten: `HBAR_SI`, `H_PLANCK`, `E_CHARGE`, `G_0_QUANTUM` ($2e^2/h$), `ALPHA_QED`, `MU_0`, `Z_VAKUUM`
  * `berechne_wkb_ci_isolation(d_ci_m, d_film_m, d1_sub, phi_b_ev=1.2, m_eff_rel=0.40)` -> `(eta_iso, p_wkb)`
  * `berechne_fuchs_sondheimer_tinkham_schirmung(d_film_m, sigma_bulk, l_mfp_m=22e-9)` -> `dict(G_sq, G_over_G0, T_tinkham, se_tinkham_db)`
  * `berechne_schelkunoff_mehrfachreflexion_db(d1_eff, delta_skin, sigma_dyn)` -> `(b_db, m_mult)`
  * *(Hinweis: `Planck.py` besitzt keine eigene Physik-Engine, sondern delegiert per `_lade_spinmodul_v4()` vollstaendig an diese drei Funktionen in `Spinmodul.py`, ohne `Spintronic.py` zu laden.)*

* **Wichtige `regler`-Parameter in `Spintronic.fuehre_simulation_mit_option(regler)`:**
  `d1_val` \[m\], `diam_val` \[m\], `gas_pressure_pa`, `gas_distance` \[m\], `E0_val`,
  `lambda_val` \[m\], `theta_deg`, `theta_pol_deg`, `oam_ell`, `sam_sigma`,
  `ambient_temp` \[C\], `d_film_nm`, `d_ci_nm`, `material_typ`
  (`"Kobalt-Einkristall (hcp)"` | `"Supraleiter"` | `"Iridium"` | `"S235-Stahl"`),
  `gas_typ` (`"Iridium-Staub"` | `"Argon"` | `"Stickstoff (N2)"` | `"Helium"` | `"Vakuum"`),
  `highz_active`, `eemd_active`, `platte_fest`

* **Zeitreihen in `res["signals"]` (NumPy-Arrays, `dt = 0.01 s`, Skalar `T_FRONT`):**
  * Geometrie & Encoder : `zeit`, `T_FRONT`, `d1_eff`, `Vx`, `Vy`, `Vx_raw`, `Vy_raw`,
    `V_filt`, `lissajous_I`, `lissajous_Q`, `lissajous_ref`
  * CPASS & Quantenport : `j_L_sig` \[N/m = J/m^2\], `e_cpass_sig` \[V/m\], `u_cpass_sig` \[V\],
    `zeta_sml_sig`, `wkb_iso_sig`, `dT_junction_sig`, `ed_shift_sig`,
    `cluster_cov_sig`
  * Plasma, Feld & Optik: `oes_raw` \[Photonen/(m^3\*s)\], `oes_emission`, `temperatur_kelvin`,
    `temperatur_sig` \[C\], `b_tesla_sig`, `b_phi_sig`, `b_phonon_sig`, `db_sig`
  * Mechanik & Flug     : `geschwindigkeit_sig`, `beschleunigung_sig`, `drehzahl_rpm`,
    `drehmoment_sig`, `sigma_biegung`, `auslastung_sig`, `defekte_sig`

### B. Isabelle-Kernschnittstellen aus `Chiral_Magneto_Suite`

* **Pflicht-Praefixe fuer Importe in `slots/`:**
  `Chiral_Magneto_Suite.Toolbar_API_Core`, `Chiral_Magneto_Suite.Spintronic_Sammeltheorie`,
  `Chiral_Magneto_Suite.Heydemann_Inversion_Bridge`

* **Kalibrier-Records (`Spintronic_Sammeltheorie`):**
  * `lp_kalib_register`: Felder `reg_c0`, `reg_c1`, `reg_c2`, `reg_eps`
  * `enc_kalib_register`: Felder `reg_enc_c0` .. `reg_enc_c4`, `reg_enc_eps`

* **Zentrale Brueckensaetze & Locales:**
  * 4-Punkt-Drift-LP : `drift_poly c0 c1 c2 tau`, `lp_row_slack a0 a1 a2 rhs c0 c1 c2 eps`,
    `farkas_4pt_weak_duality`, `oes_boltzmann_Te_lower_bound`
  * Master-Locale    : `chiral_magneto_cpass_experiment` (liefert `.eps_star`, `.Te_lp`,
    `.T_back_ax`, `.T_R_eff`, `.J_s_forward`, `.J_ph_forward`,
    `.certified_oes_Te_bound`, `.certified_kapitza_gradient`,
    `.certified_lattice_melt_safety`, `.certified_positive_cpass_current`,
    `.certified_meissner_back_sub_Tc`)
  * KMS & Kryo-Zweig : `cpass_detailed_balance_equilibrium`, `kappa_ph_bp`,
    `gorter_casimir_psi_sq`, `two_fluid_partition`, `london_screening`
  * Port & Barrieren : `cpass_port_E_field`, `cpass_port_U_rim`, `cpass_port_U_rim_positive`,
    `planck_wkb_tinkham_bilayer_monotonicity` (5F),
    `cpass_drehimpuls_landauer_port_isomorphism` (`Drehimpuls_Quantenport_Bridge`)
  * 6-Punkt-Heydemann: `heyd_lin_slack`, `farkas_6pt_heydemann_weak_duality`,
    `eval_vertex_heydemann`, `vertex_heydemann_active_ellipse_cert`,
    `vertex_heydemann_dark_circle_cert`

---

## 3. Sechs Architektur- & Beweis-Regeln fuer neue Subslots (vermeidet Build- & Token-Fehler)

1. **Reines 7-Bit-ASCII in `.thy`:** Ausschliesslich `\<le>`, `\<ge>`, `\<noteq>`, `\<and>`,
   `\<longrightarrow>`, `\<Rightarrow>` und normales Minus `-` verwenden (keine Unicode-Symbole).

2. **Gekuerzte Brueche & Case-Sensitivity in `ROOT`:** Rationale Zahlen in `interpretation`-Bloecken
   vorab gekuerzt und ausmultipliziert eintragen (`1 / 20000000` statt `50 / 1000000000`, `104904000`
   statt `22560 * 4650`). Ordnernamen unter `directories` in `ROOT` exakt gross-/kleinschreibungstreu
   zum Linux-Container halten (z. B. `"oes_kryo_80K"` vs. `"oes_kobalt_50c"`).

3. **Selektoren entfalten & gerade Potenzen absichern:** Record-Felder von `OUTPUT_CERT` erst per
   `have sel_x: ... by simp` aufloesen und Locale-Lemmata direkt per `by (rule ...)` anwenden. Bei
   geraden Potenzen `0 < (a / b) ^ 4` explizit `a \<noteq> 0` und `b \<noteq> 0` bereitstellen sowie
   rationale vierte Potenzen ueber `(x * x) * (x * x)` auswerten.

4. **Satelliten-Skripte schlank & ortsunabhaengig halten (~150-250 Zeilen):** Hauptmodule ueber
   Elternordner-Suche (`basis`, `..`, `..\..`, `os.getcwd()`) rein lesend importieren; bestehende
   verifizierte `.thy`-Dateien niemals ungefragt ueberschreiben (`if not os.path.exists(...)`).

5. **Kein `.py` oder `.csv` in `ROOT` eintragen:** In `ROOT` stehen ausschliesslich Unterordnernamen
   (`directories`) und `.thy`-Theorienamen ohne Dateiendung.

6. **Ein Artefakt pro Schritt in KI-Chats:** Erst das kompakte `.py`-Skript (CSV + Plot), danach
   getrennt Schicht 2 und Schicht 3 (`.thy`) erzeugen.

---

## 4. Lokale Befehle & Minimales Startpaket fuer neue Chats (<= 5 Dateien)

```powershell
# 1. 11-Checks-Gate + optional alle 3 Heydemann-Slots pruefen/erzeugen:
python -B Tensor_Rahmen_Check.py
python -B Tensor_Rahmen_Check.py --all-slots --slots-dir slots

# 2. 4-Panel-Lissajous- & Spin-Dioden-Dashboard (headless) pruefen:
python -B Lissajous_Hysterese_Pruefung.py --no-gui --out CPASS_Lissajous_Hysterese_Dashboard_v2.png

# 3. 3-Skalen-Quantenbarrieren-Plot (delegiert rein lesend an Spinmodul.py):
python -B Planck.py --no-gui --out Planck_Quanten_Bruecke-v2.png

# 4. Zentralen Zwei-Linien-OES-Generator fuer einzelne oder alle 3 Subslots starten:
python -B slots\OES_Zwei_Linien_Subslot.py --slot kobalt_50c
python -B slots\OES_Zwei_Linien_Subslot.py --slot kryo_80K
python -B slots\OES_Zwei_Linien_Subslot.py --slot dunkelfenster
python -B slots\OES_Zwei_Linien_Subslot.py --all-slots
```

### Minimales Upload-Paket beim Start eines neuen Chats (spart >80 % Input-Tokens)

1. `README.md` (bzw. `README.txt`) — Systemarchitektur, Modulkette, Signal-Keys & API-Spickzettel
2. `ROOT` (als `ROOT.txt` Kopie beim Browser-Upload) — aktuelle Session- und Subslot-Reihenfolge
3. `slots/OES_Zwei_Linien_Subslot.py` — Vorlage fuer Elternordner-Import, LP-Auswertung & CSV/PNG-Export
4. Eine passende Schicht-3-Vorlage (`Vertex_OES_Slot_Kryo_80K.thy` oder `Vertex_OES_Slot_Dunkelfenster.thy`)
5. *(Nur bei Bedarf)* die eine Kerntheorie (oder `Spinmodul.py`), an die direkt angedockt wird

---

## 5. Umsetzungsstand (`v5-main`) & Offene Subslot-Roadmap

### A. Abgeschlossen & in CI gruen verifiziert (`v5-main`)

* \[x\] **11-Punkte-Tensor- & Quantenbarrieren-Gate** (`Tensor_Rahmen_Check.py`, Abschnitte 5E/5F auf Basis von `Spinmodul.py` + `Planck.py`-Diagnose)
* \[x\] **Saeule A — Heydemann-Quadratur-Slots** (`Kobalt_50C`, `Kryo_80K`, `Dunkelfenster` in `slots/`)
* \[x\] **Einheiten- & Quantenport-Bruecke** (`Drehimpuls_Quantenport_Bridge.thy`: $J_L \leftrightarrow j_{\text{spin}} \leftrightarrow G_0 \leftrightarrow h/e$)
* \[x\] **Saeule B — Volle 3-Regime-Symmetrie der Live-Zwei-Linien-OES** (`oes_kobalt_50c/`, `oes_kryo_80K/`, `oes_dunkelfenster/` inkl. Gorter-Casimir-Zweifluessigkeitssatz, KMS-Ruhepunkt & `slots/OES_Zwei_Linien_Subslot.py`)

### B. Offene Ausbaustufen (naechste Subslots)

* \[ \] `slots/talbot_sheath/` (`Talbot_Sheath_LP_Cert.py` + `.thy`-Paar fuer Randschicht-Interferenz)
* \[ \] `slots/grasp_dualpol/` (`Grasp_DualPol_LP_Cert.py` + `.thy`-Paar fuer Dual-Polarisations-Trennung)
* \[ \] `slots/membran_moden/` (`Membran_Moden_LP_Cert.py` + `.thy`-Paar fuer duenne Folien-/Membranmoden)
* \[ \] **Physik-Satelliten:** Bayes-PDV-Zeitbereichsanalyse (5A) | Zone-1 3D-Hologramm-Superposition & Ion-Drag | Vier-Magnonen-Transistor (`lambda_sd_eff` / `K_eff`)
* \[ \] **Freier Scheibenflug (`platte_fest = False`):** Subslot-Auswertung & GUI-Checkbox (Abschnitt 5A)

### C. Vorgemerkte Modell-Pflegepunkte aus dem Systemaudit (bei Updates gegen 21 LP-Punkte pruefen!)

* **Zertifikatsneutral sofort umsetzbar:** Stetiger Phononensockel $k_{\text{ph}}(T_c)$ in `k_solid(T)` oberhalb $92\text{ K}$; normale Quasiteilchen-Leitfaehigkeit statt Suprafluidgewicht in `tinkham_G0_trans`; Eigenzeit-Faktor $\sqrt{1-\beta_z^2}$ in `phase_helix` und $\gamma_z^3$-Traegheit fuer `platte_fest = False`; echtes Phononen-Gitterrandresiduum als Zusatzdiagnose.
* **Stuetzstellensensitiv (nur mit Gate-Gegenpruefung):** Relative SCBA-Toleranz `tol`, Bereinigung der doppelten $(1 - |\psi|^2)$-Kuerzung im Kryo-Port sowie Abgleich der Supraleiter-Materialkonstanten.
