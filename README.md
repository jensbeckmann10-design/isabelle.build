[cpass_verification_suite_hauptordner_readme.md](https://github.com/user-attachments/files/35768543/cpass_verification_suite_hauptordner_readme.md)
# CPASS Chiral-Magneto & Spintronic Verification Suite (`v5-main`)

Zweistufige Verifikations-Pipeline (**Python 3.12 -> Isabelle2026**) fuer spintronische
Bilayer-Simulationen, relativistische Zylinder-Helix-Metriken, Millikan-Fowler-geeichte
Zwei-Linien-OES und exakte rationale Minimax-LP-Zertifikate.

> **Steckplatz- & Subslot-Handbuch:** Details zu Session 2 (`Toolbar_Tests`), der doppelten
> Vererbungskette aller `.thy`-Steckplaetze, der 3-Regime-Symmetrie und den Isabelle-Build-Regeln
> liegen direkt im Unterordner-Handbuch **[`slots/README.md`](slots/README.md)**.

---

## 1. Zweistufige CI-Pipeline & Ablauf (`.github/workflows/isabelle-check.yml`)

Bei jedem `push` und `pull_request` durchlaeuft das Repository zwei strikt getrennte Stufen:

1. **Stufe 1 — Python Bilayer-, Heydemann- & Tensor-Gate (`ubuntu-latest`):**
   * Fuehrt `Tensor_Rahmen_Check.py` aus (alle **11 deterministischen Invarianten-Checks**) und
     schreibt das Uebergabeprotokoll `cpass_gate_handover.json`.
   * Prueft headless das 4-Panel-Oszilloskop ueber `Lissajous_Hysterese_Pruefung.py --no-gui`
     (10 Zertifikats-Checks + `CPASS_CI_Dashboard.png`).
   * Erzeugt optional ueber `slots/OES_Zwei_Linien_Subslot.py --all-slots` alle drei
     Zwei-Linien-OES-Zeitreihen (`.csv`) und Diagnose-Plots (`.png`) als CI-Artefakte.
2. **Stufe 2 — Formale Isabelle2026-Verifikation (`makarius/isabelle:Isabelle2026`):**
   * Uebernimmt `gate_handover/cpass_gate_handover.json` und kompiliert ueber `isabelle build -v -D .`
     zuerst das Basis-Image **`Chiral_Magneto_Suite`** und darauf aufbauend alle modularen
     Steckplaetze und Subslots in **`Toolbar_Tests`** (`slots/`).

---

## 2. Python-Delegations- & Vererbungsbaum (`Spinmodul.py` als Basiskern)

In der Python-Architektur gibt es keine doppelten Physikformeln: **`Spinmodul.py`** bildet den
alleinigen mikroskopischen und quantenmechanischen Basiskern (inklusive aller Naturkonstanten und
der drei schichtdickenabhaengigen Abschnitt-5F-Mechanismen) und delegiert diese Funktionen rein
lesend an drei unabhaengige Abnehmer:

```text
PHYSIK-BASISKERN (Zentrale Quelle aller Naturkonstanten, NEGF- & Abschnitt-5F-Funktionen)
  Spinmodul.py
  [SCBA-NEGF, Kapitza-Teiler, 5d-Ir-SML, SMR-Modulation + Abschnitt-5F-Quantenbarrieren:
   berechne_wkb_ci_isolation | berechne_fuchs_sondheimer_tinkham_schirmung | berechne_schelkunoff_mehrfachreflexion_db]
    |
    +--> 1. Planck.py (Reiner 3-Skalen-Diagnoseplotter -> Planck_Quanten_Bruecke-v2.png)
    |       * Laedt AUSSCHLIESSLICH Spinmodul.py (_lade_spinmodul_v4), KEIN Spintronic.py
    |       * Vergleicht alte Sigmoid-Heuristik parameterfrei mit Schelkunoff-B_dB (0.5 mm Cu),
    |         Fuchs-Sondheimer/Tinkham-G0 (0.5..50 nm Co) und WKB-Tunneln (0.2..5 nm Oxid)
    |       * Wird NICHT vom CI-Gate oder von Spintronic.py importiert
    |
    +--> 2. Spintronic.py (Makro-Plasmadynamik, 3D-Helix-Metrik, Kryo, OES, Bilayer-Zeitschleife & GUI)
    |       * Erbt NEGF-Solver, Kapitza, SML, SMR sowie alle drei 5F-Funktionen aus Spinmodul.py
    |       |
    |       +--> Lissajous_Hysterese_Pruefung.py (laedt Spinmodul.py + Spintronic.py;
    |       |      prueft Kobalt-, Monolith- & Kryo-Lauf -> CPASS_Lissajous_Hysterese_Dashboard_v2.png)
    |       |
    |       +--> slots/OES_Zwei_Linien_Subslot.py (Elternordner-Suche ..\.. auf Spintronic.py;
    |              nutzt optional GDOES_LP_PLANCK.py oder eingebaute MillikanFallbackEichung
    |              fuer 3x Zeitreihen-CSV & 3-Panel-Diagnose-PNGs in slots/oes_*/)
    |
    +--> 3. Tensor_Rahmen_Check.py (11-Punkte-CI-Gate & Heydemann-Slot-Generator)
            * Laedt Spinmodul.py + Spintronic.py
            * Prueft Culcer-12-Term-Tensorrahmen (Checks 1-4), Bilayer/Heydemann-Trennung (Checks 5-7),
              21-Punkt-Sync & Fraction-Farkas-LP (Checks 8-9), 5F-Monotonie direkt gegen Spinmodul.py
              (Check 10) und Hochtemperatur-NEGF-Gitterguard > 750 K (Check 11)
            * Schreibt per --slot / --all-slots die 6 ASCII-.thy-Dateien nach slots/
```

---

## 3. Session 1 (`Chiral_Magneto_Suite`): Die 6 statischen Kerntheorien im Hauptordner

Die in `ROOT` definierte Hauptsession baut ohne externe AFP-Abhaengigkeiten direkt auf `HOL`,
`HOL-Number_Theory` und `HOL-Computational_Algebra` auf:

| Nr. | Kerntheorie (`.thy`) | Formal verifizierter Umfang in `Chiral_Magneto_Suite` |
| :--- | :--- | :--- |
| **1** | `Optik_Drift_LP_Cert.thy` | 29 Zeitstuetzstellen / 37 Primal-Ungleichungen der Zwei-Fenster-OES-Basislinie (`eps_opt = 1579/12800`), 4-Punkt-Farkas-Untergrenze, Parabel-Hebelarm (`> 4.22 * eta`) und lineare Spinstrom-Fehlerschranke (`1.19e7 * delta_Te`). |
| **2** | `Encoder_Helix_LP_Cert.thy` | 21 Lissajous-Stuetzstellen / 42 Primal-Zeilen des aktiven Pulsscheitels, 6-Punkt-Farkas-Dualitaet (`eps_enc`), arkustangensfreie verschobene Ellipsen-Identitaet, Dunkelfenster-Referenzkreis (`u^2 + v^2 = 1/4`) und 20-um-Wegskala. |
| **3** | `Chiral_Magneto_CPASS.thy` | **Baustein 1:** Kadanoff-Baym-Erhaltung $J_{\text{ph}}(E) = J_s(E)$; **Baustein 2:** Boltzmann-Stosskern-Faktorisierung & KMS-Ruhepunkt; **Baustein 2B:** Pauli-Bose-Kuerzung $\text{Im}\,\Sigma^r < 0$ & polfreier 1D-Tight-Binding-Propagator $|G^r|^2 > 0$; **Baustein 3:** Hartmann-Pinch, $\sin(2\theta)$-Chiralitaet & Kapitza-Schmelzschutz $T_{R,\text{eff}} < T_{\text{melt}}$; **Baustein 4:** allgemeine 4-Punkt-Farkas-Dualitaet, 3-Punkt-Millikan-Gewichte, OES-Boltzmann-Thermometrie & Master-Locale `chiral_magneto_cpass_experiment`. |
| **4** | `Spintronic_Sammeltheorie.thy` | Kalibrier-Records (`lp_kalib_register`, `enc_kalib_register`), **Isomorphismen 1-7** (Helmholtz, Harmonik, Euler-Helix, Zweifluessigkeit, Kryo-Phonon-Erosion, konvexe Mischung, Doppler-Gruppe) sowie **Bloecke 5A-5F** (Weltlinien-Doppler, Breit-Wigner-Spin-Diode, 3D-Born-Langevin-Metrik & Lorentz-invariante Bessel-Ringe, Kryo-Supraleiter unter $T_c$, `cpass_helix_heydemann_bridge` und `planck_wkb_tinkham_bilayer_monotonicity`). |
| **5** | `Heydemann_Inversion_Bridge.thy` | **Schicht-1-Bruecke** fuer quadratische Ellipsen- und Referenzkreis-Inversion (`heyd_disc`, `eval_vertex_heydemann`, aktive Ellipsen- & Dunkelkreis-Zertifikate). |
| **6** | `Toolbar_API_Core.thy` | Schlanker, AFP-freier API- und Typkern fuer alle nachgelagerten `execute_task`-Steckplaetze in `slots/`. |

---

## 4. Python-Schnittstellen-Spickzettel (erspart das Hochladen grosser Kerndateien)

### A. Exportierte Kernfunktionen aus `Spinmodul.py`
* **Naturkonstanten:** `HBAR_SI`, `H_PLANCK`, `E_CHARGE`, `M_ELEC`, `KB_BOLTZMANN`, `EPSILON_0`, `MU_0`, `C_LIGHT`, `Z_VAKUUM`, `G_0_QUANTUM` ($2e^2/h$), `ALPHA_QED`, `KB_MEV_K`
* **NEGF & Grenzflaeche:**
  * `CPASS_NEGF_Solver(material_prop, alpha_kopplung, b_field_tesla, temp_celsius, aspect_ratio, n_grid)`
    mit `.loese_selbstkonsistentes_system(T_L, T_R, mu_L, ed_shift, max_iter, tol, mix)` und
    `.berechne_dioden_kennlinie(T_0, delta_T_array, mu_L, ed_shift)`
  * `berechne_effektives_alpha_aus_reglern(regler_werte, material_prop, basis_alpha=5.0)`
  * `berechne_spin_diffusions_skalierung(material_prop, d1_eff, sigma_aktuell, sigma_ref, d_film, cluster_coverage, ...)` -> `(eta_spin, lambda_sd_eff)`
  * `berechne_iridium_spin_memory_loss(cluster_coverage, delta_sml=0.35)` -> `zeta_sml`
  * `berechne_smr_cpass_mod(theta_sh_eff, eta_spin, zeta_sml, u_cpass_volt, temp_ref_k)` -> `cpass_mod`
  * `berechne_kapitza_grenzflaechen_temperaturen(temp_front_k, temp_back_k, d1_eff, lambda_sd_eff, material_prop, ...)` -> `(T_L_eff, T_R_eff, ell_k)`
* **Abschnitt-5F-Quantenbarrieren:**
  * `berechne_wkb_ci_isolation(d_ci_m, d_film_m=None, d1_sub=0.1, phi_b_ev=1.2, m_eff_rel=0.40)` -> `(eta_iso, p_wkb)`
  * `berechne_fuchs_sondheimer_tinkham_schirmung(d_film_m, sigma_bulk, l_mfp_m=22.0e-9)` -> `dict(G_sq, G_over_G0, T_tinkham, se_tinkham_db)`
  * `berechne_schelkunoff_mehrfachreflexion_db(d1_eff, delta_skin, sigma_dyn, z_wave=None)` -> `(b_db, m_mult)`

### B. Hauptsimulation `Spintronic.fuehre_simulation_mit_option(regler)`
* **Unterstuetzte `regler`-Parameter:**
  `d1_val` [m], `diam_val` [m], `gas_pressure_pa` [Pa], `gas_distance` [m], `E0_val`,
  `lambda_val` [m], `theta_deg` [deg], `theta_pol_deg` [deg], `cone_deg` [deg],
  `oam_ell` [int], `sam_sigma` [-1..1], `ambient_temp` [C], `d_film_nm` [nm], `d_ci_nm` [nm],
  `material_typ` (`"Kobalt-Einkristall (hcp)"` | `"Supraleiter"` | `"Iridium"` | `"S235-Stahl"`),
  `gas_typ` (`"Iridium-Staub"` | `"Argon"` | `"Stickstoff (N2)"` | `"Helium"` | `"Vakuum"`),
  `highz_active` [bool], `eemd_active` [bool], `platte_fest` [bool, Default `True`]
* **Wichtige Top-Level-Rueckgabewerte in `res`:**
  `max_e_cpass` [V/m], `max_u_cpass` [V], `max_J_L` [N/m], `max_b_phonon` [T], `temperatur` [C],
  `eff_dB` [dB], `transmission_pct` [%], `k_eff` [J/m^3], `m_status`, `max_oes`, `signals` [dict]
* **Vollstaendige Zeitreihen in `res["signals"]` (NumPy-Arrays, `dt = 0.01 s`, Puls ab `T_FRONT` fuer `10.0 s`):**
  * *Zeit, Geometrie & Quadratur-Encoder:* `zeit`, `T_FRONT` (Skalar), `d1_eff`, `Vx`, `Vy`, `Vx_raw`, `Vy_raw`, `V_filt`, `lissajous_I`, `lissajous_Q`, `lissajous_ref`
  * *CPASS-Bilayer & Quantenport:* `j_L_sig` [N/m = J/m^2], `e_cpass_sig` [V/m], `u_cpass_sig` [V], `zeta_sml_sig`, `wkb_iso_sig`, `dT_junction_sig` [K], `ed_shift_sig` [meV], `cluster_cov_sig` [0..1]
  * *Elektrodynamik, Plasma & OES:* `j_front`, `j_back`, `rand_gegenstrom`, `induktion`, `joule`, `radial_strom`, `tangential_strom`, `radiale_spannung`, `tangenzialer_spannung`, `b_tesla_sig`, `b_phi_sig`, `b_phonon_sig`, `db_sig`, `oes_raw` [Photonen/(m^3*s)], `oes_emission`
  * *Thermomechanik, Defekte & Scheibenflug:* `temperatur_sig` [C], `temperatur_kelvin` [K], `max_temp` (Skalar [K]), `defekte_sig`, `sigma_biegung` [Pa], `auslastung_sig`, `beschleunigung_sig` [m/s^2], `geschwindigkeit_sig` [m/s], `drehzahl_rpm`, `drehmoment_sig` [Nm]
  * *2D-Kreisscheiben-Snapshots:* `gitter_coords`, `gitter_jf`, `gitter_ne`, `gitter_temp_map`

---

## 5. Lokale Schnellbefehle (Hauptordner)

```powershell
# 1. 11-Punkte-Tensor- & Abschnitt-5F-Gate ausfuehren:
python -B Tensor_Rahmen_Check.py

# 2. 4-Panel-Lissajous- & Spin-Dioden-Dashboard (headless) erzeugen:
python -B Lissajous_Hysterese_Pruefung.py --no-gui --out CPASS_Lissajous_Hysterese_Dashboard_v2.png

# 3. Parameterfreien 3-Skalen-Quantenbarrieren-Plot (Spinmodul.py -> Planck.py) rendern:
python -B Planck.py --no-gui --out Planck_Quanten_Bruecke-v2.png

# 4. Interaktive Tkinter-Hauptoberflaeche starten:
python -B Spintronic.py
```

---

## 6. Systemaudit-Merkzettel & Offene Ausbau-Roadmap

### A. Abgeschlossen & in CI gruen verifiziert (`v5-main`)
* [x] **11-Punkte-Tensor- & Quantenbarrieren-Gate** (`Tensor_Rahmen_Check.py`, Abschnitte 5E/5F + `Planck.py`-Diagnose)
* [x] **Saeule A — Heydemann-Quadratur-Steckplaetze** (`Kobalt_50C`, `Kryo_80K`, `Dunkelfenster` in `slots/`)
* [x] **Einheiten- & Quantenport-Bruecke** (`slots/Drehimpuls_Quantenport_Bridge.thy`)
* [x] **Saeule B — Volle 3-Regime-Symmetrie der Live-Zwei-Linien-OES** (`oes_kobalt_50c`, `oes_kryo_80K`, `oes_dunkelfenster` + `slots/OES_Zwei_Linien_Subslot.py`)

### B. Offene Ausbaustufen (neue Satelliten & Subslots — Details in `slots/README.md`)
* [ ] **Neue Minimax-LP-Zertifikate:** `slots/talbot_sheath/` | `slots/grasp_dualpol/` | `slots/membran_moden/`
* [ ] **Physik-Satelliten:** Bayessche Zeitbereichs-PDV-Analyse (5A) | Zone-1 3D-Hologramm-Superposition & Ion-Drag | Vier-Magnonen-Transistor (`lambda_sd_eff` / `K_eff`)
* [ ] **Freier Scheibenflug (`platte_fest = False`):** Subslot-Auswertung & Tkinter-Checkbox (Abschnitt 5A)

### C. Dokumentierte Modell-Nahtstellen aus dem Band-1-Systemaudit
Bei künftigen Pflege-Updates am Python-Kern zwischen **zertifikatsneutralen** und **stuetzstellensensitiven** Stellen unterscheiden:
1. **Zertifikatsneutral (aendert keinen der 21/29 LP-Punkte):**
   * *`k_solid`-Sprung bei $T_c = 92\text{ K}$:* Oberhalb von $T_c$ den Phononensockel $k_{\text{ph}}(T_c)$ stetig zum Wiedemann-Franz-Zweig addieren (`Spintronic.py` `berechne_festkoerper_waermeleitfaehigkeit`).
   * *Tinkham-$G_0$ unter $T_c$:* Normale Quasiteilchen-Leitfaehigkeit statt Cooper-Paar-Suprafluidgewicht ($\sim 10^{19}\text{ S/m}$) an `berechne_fuchs_sondheimer_tinkham_schirmung` uebergeben.
   * *Freiflug-Kinematik (`platte_fest = False`):* Eigenzeit-Dilatation $\sqrt{1-\beta_z^2}$ in `phase_helix` (gemaess `doppler_retarded_phase_invariance`) und longitudinalen Faktor $\gamma_z^3$ im Geschwindigkeits-Update ergaenzen.
   * *Echtes Gitter-Stossresiduum:* Neben `conservation_res` das direkte Mehrphonon-Randresiduum $I_\uparrow + I_\downarrow$ und `b_total_tesla` im NEGF-Zustandscache mitfuehren.
2. **Stuetzstellensensitiv (immer gegen `Tensor_Rahmen_Check.py` pruefen!):**
   * *SCBA-Fixpunktschwelle:* Umstellung von absoluter (`tol = 1e-5` auf $|G^r|$) auf relative Konvergenzpruefung sowie Beschraenkung des $-10^{-9}$-Kausalitaetsdeckels auf das aktive Leitungsband.
   * *Kryo-Zweifluessigkeits-Skalierung & Materialkonstanten:* Bereinigung der doppelten $(1 - |\psi|^2)$-Kuerzung zwischen `sigma_quasiparticles` und `london_screening`, exakte Muehlschlegel-Wurzel $\sqrt{T_c/T - 1}$ sowie Abgleich des `"Supraleiter"`-Woerterbuchs.
