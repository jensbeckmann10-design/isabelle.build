# CPASS Chiral-Magneto & Spintronic Verification Suite

Zweistufige Verifikations-Pipeline (**Python 3.12 -> Isabelle2026**) für spintronische
Dünnschicht-Bilayer-Simulationen ($d_{\text{film}} = 10\text{ nm}$, $d_{\text{ci}} = 500\text{ nm}$ auf $d_{\text{sub}} = 0{,}1\text{ m}$),
relativistische 3D-Born-Langevin-Helix-Metriken, photoelektrisch Millikan-Fowler-geeichte
Live-Zwei-Linien-OES, dimensionale Landauer-Quantenport-Kopplung ($h = 2\pi\hbar$, $s_M = h/e$,
$G_0 = 2e^2/h$) und exakte rationale Farkas-Minimax-LP-Zertifikate.

> **Weiterführende Systemdokumentation:**
> * **Steckplatz- & Subslot-Handbuch (`Toolbar_Tests`):** Details zur doppelten Vererbungskette aller `.thy`-Steckplätze, zum Isabelle-API-Spickzettel und zu den sechs Konstruktionsregeln stehen in **[`slots/README.md`](slots/README.md)**.
> * **Mathematisch-physikalisches Gesamthandbuch:** Die geschlossene Herleitung sämtlicher Gleichungen, Beweisstrukturen, Literaturabgleiche und Systemtabellen ist in **`docs/CPASS_Systemhandbuch.pdf`** dokumentiert.

---

## 1. Kanonische Repository-Topologie

Alle Kerntheorien von Session 1 und die Python-Hauptmodule liegen flach im Hauptverzeichnis `.`,
damit `isabelle build -v -D .` und die relative Elternordner-Suche der Subslot-Satelliten ohne
Pfadumleitung ineinandergreifen:

```text
chiral-magneto-suite/
├── .github/
│   └── workflows/
│       └── isabelle-check.yml                      # Zweistufige CI: 1. Python-Gate -> 2. Isabelle2026-Container
│
├── ROOT                                            # Definiert Session 1 (".") und Session 2 ("slots")
├── README.md                                       # Hauptordner-Manifest: Architektur, API, 3-Regime-Matrix & Audit
│
├── # --- SESSION 1: STATISCHER ISABELLE2026-BEWEISKERN (Chiral_Magneto_Suite in ".") ---
├── Optik_Drift_LP_Cert.thy                         # 29 Punkte / 37 Primal-Zeilen, 4-Punkt-Farkas-OES-Basislinie
├── Encoder_Helix_LP_Cert.thy                       # 21 Punkte / 42 Primal-Zeilen, 6-Punkt-Farkas & verschobene Ellipse
├── Chiral_Magneto_CPASS.thy                        # Kadanoff-Baym, KMS, Pauli-Bose, Kapitza & Master-Locale
├── Spintronic_Sammeltheorie.thy                    # Register, 7 Isomorphismen, Relativistik, Kryo, WKB/Tinkham-G0
├── Heydemann_Inversion_Bridge.thy                  # Schicht-1-Brücke für Ellipsen- und Dunkelkreis-Inversion
├── Toolbar_API_Core.thy                            # AFP-freier API- und Typkern (OUTPUT_CERT) für execute_task-Slots
│
├── # --- PYTHON-BASISKERN, HAUPTSIMULATION & PRÜFGATES (direkt in ".") ---
├── Spinmodul.py                                    # Alleiniger Physik-Basiskern: Konstanten, SCBA-NEGF, SML, SMR, WKB/G0
├── Spintronic.py                                   # Makro-Plasmadynamik, 3D-Helix-Metrik, Bilayer-Schleife, OES & GUI
├── Planck.py                                       # Rein lesender 3-Skalen-Diagnoseplotter (lädt nur Spinmodul.py)
├── GDOES_LP_PLANCK.py                              # Optionale photoelektrische Millikan-Fowler-Referenzeichung
├── Lissajous_Hysterese_Pruefung.py                 # 4-Panel-Oszilloskop & Hysterese-Prüfung (--no-gui, 10 Checks)
├── Tensor_Rahmen_Check.py                          # 11-Punkte-CI-Gate, Handover-JSON & Generator für Säule A
│
├── # --- SESSION 2: MODULARE STECKPLÄTZE & SUBSLOTS (Toolbar_Tests in "slots") ---
├── slots/
│   ├── README.md                                   # Steckplatz-Handbuch: Vererbungsketten, API & 6 Build-Regeln
│   ├── algebra_am_gm_01.thy                        # Algebraischer Referenz-Slot (Pipeline-Smoke-Test)
│   ├── Drehimpuls_Quantenport_Bridge.thy           # Landauer-Einheitenbrücke (J_L <-> j_spin <-> G_0/2 <-> s_M = h/e)
│   │
│   ├── # Säule A: Heydemann-Quadratur-Steckplätze (21 Punkte, 6-Punkt-Farkas, direkt in slots/)
│   ├── Werte_Uebergabe_Kobalt_50C.thy              # Schicht 2: Aktive Bilayer-Ellipse (50 °C, hcp-Co/Ir)
│   ├── Vertex_Heydemann_Slot_Kobalt_50C.thy        # Schicht 3: execute_task ohne assumes (7 < out_disc)
│   ├── Werte_Uebergabe_Kryo_80K.thy                # Schicht 2: Supraleiter-Ellipse (80 K < Tc = 92 K)
│   ├── Vertex_Heydemann_Slot_Kryo_80K.thy          # Schicht 3: execute_task ohne assumes (4 < out_disc)
│   ├── Werte_Uebergabe_Dunkelfenster.thy           # Schicht 2: Stromloser Nachlauf-Referenzkreis
│   ├── Vertex_Heydemann_Slot_Dunkelfenster.thy     # Schicht 3: execute_task ohne assumes (out_disc = 4, a^2 = b^2)
│   │
│   ├── # Säule B: Live-Zwei-Linien-OES & CPASS-Port-Subslots (29 Punkte, 4-Punkt-Farkas)
│   ├── OES_Zwei_Linien_Subslot.py                  # Satelliten-Generator (sucht ..\..; schützt verifizierte .thy)
│   ├── oes_kobalt_50c/                             # Case-sensitives directory in ROOT (kleines 'c')
│   │   ├── Werte_Uebergabe_OES_Kobalt_50C.thy      # Schicht 2: 37 Primal-Zeilen, Te_min >= 6/19 eV
│   │   ├── Vertex_OES_Slot_Kobalt_50C.thy          # Schicht 3: Master-Locale -> Schmelzschutz & U_cpass > 0
│   │   └── [Zeitreihen-.csv & 3-Panel-.png]        # 1247 Zeilen (Laufzeit-/CI-Artefakte, nicht in ROOT eintragen)
│   ├── oes_kryo_80K/                               # Case-sensitives directory in ROOT (großes 'K')
│   │   ├── Werte_Uebergabe_OES_Kryo_80K.thy        # Schicht 2: Te_min >= 8/25 eV, kappa_ph_BP = 40000/12167
│   │   ├── Vertex_OES_Slot_Kryo_80K.thy            # Schicht 3: Gorter-Casimir psi^2 + f_n = 1, T_back < 92 K
│   │   └── [Zeitreihen-.csv & 3-Panel-.png]        # 1243 Zeilen (Laufzeit-/CI-Artefakte, nicht in ROOT eintragen)
│   └── oes_dunkelfenster/                          # Case-sensitives directory in ROOT
│       ├── Werte_Uebergabe_OES_Dunkelfenster.thy   # Schicht 2: 8-Punkt-Einschluss, isotherme Ruhelage (q_f = 0)
│       ├── Vertex_OES_Slot_Dunkelfenster.thy       # Schicht 3: Wohlgestelltes Band bei KMS-Nullstrom (U_cpass = 0)
│       └── [Zeitreihen-.csv & 3-Panel-.png]        # 1247 Zeilen (Laufzeit-/CI-Artefakte, nicht in ROOT eintragen)
│
└── docs/                                           # Nicht in ROOT gelistet (für Isabelle-Compiler neutral)
    └── CPASS_Systemhandbuch.pdf                    # Konsolidierte, bandfreie Master-Fachdokumentation
```

---

## 2. Zweistufige CI-Pipeline & Zwei-Schichten-Verifikations-Vertrag

### 2.1 Automatisierter CI-Ablauf (`.github/workflows/isabelle-check.yml`)

Bei jedem `push` und `pull_request` durchläuft das Repository zwei getrennte Verifikationsstufen:

1. **Stufe 1 — Deterministisches Python-Prüfgate (`ubuntu-latest`):**
   * Führt `Tensor_Rahmen_Check.py` aus (11 Struktur-, Symmetrie- und Monotonie-Checks) und erzeugt das Übergabeprotokoll `cpass_gate_handover.json`.
   * Prüft kopflos die 4-Panel-Diagnosesuite über `Lissajous_Hysterese_Pruefung.py --no-gui` (10 Zertifikats-Checks + `CPASS_CI_Dashboard.png`).
   * Erzeugt optional über `slots/OES_Zwei_Linien_Subslot.py --all-slots` alle drei Zwei-Linien-OES-Vollzeitreihen (zusammen 3737 Zeilen, ~573,8 KB) und 3-Panel-Diagnose-Plots als CI-Artefakte.
2. **Stufe 2 — Formale Isabelle2026-Verifikation (`makarius/isabelle:Isabelle2026`):**
   * Übernimmt `gate_handover/cpass_gate_handover.json` und kompiliert über `isabelle build -v -D .` zuerst das gecachte Basis-Image **`Chiral_Magneto_Suite`** (~2 min Erstbau) und anschließend alle Steckplätze und Subslots in **`Toolbar_Tests`** (~13–20 s Prüfzeit).

### 2.2 Aufteilung der Beweislast (Zwei-Schichten-Verifikations-Vertrag)

Das System trennt scharf zwischen konstruktiven Beweisen über exakten rationalen bzw. reellen Zahlen
in `Complex_Main` und diskreten Gitter-Approximationen, die zur Laufzeit durch numerische Prüfgates
überwacht werden:

| Physikalische Ebene | Konstruktiv in Isabelle2026 (`Complex_Main`) bewiesen | Numerisch delegiert & per Laufzeit-Gate überwacht |
| :--- | :--- | :--- |
| **Retardierte Kausalität & Dyson-Propagator** | Exakte Pauli-Bose-Kürzung liefert $\text{Im}\,\Sigma_{\text{ph}}^r(E) < 0$ ohne künstliche Klemmung; polfreie Breit-Wigner-Auflösung sichert $\Vert{}G_\uparrow^r(E)\Vert{}^2 > 0$ im offenen 1D-Tight-Binding-Band $0 < E < 4t_{\text{hop}}$. | Selbstkonsistente 40-Schritt-Mehrphonon-SCBA-Iteration mit linearer Mischung $\alpha_{\text{mix}} = 0{,}4$; überwacht durch `fixed_point_diff < 1e-5` und `scba_clip_res == 0.0`. |
| **Drehimpuls-Erhaltung & Thermodynamik** | Punktweise Kadanoff-Baym-Gleichheit $J_{\text{ph}}(E) = J_s(E)$; exaktes KMS-Detailgleichgewicht $J_s = 0$ bei $T_L = T_R$; striktes Vorwärtspumpen $-J_s > 0$ für $T_L < T_R$. | Diskrete Langreth-Faltung auf 201 bzw. 401 Energiepunkten und Trapez-Integration; überwacht durch $\Vert{}I_s - I_{\text{ph}}\Vert{} \le 10^{-2}\Vert{}I_s\Vert{}$ und $\Vert{}I_s(T_L = T_R)\Vert{} < 10^{-13}\text{ meV}$. |
| **Thermomechanik, Optik & Quantenport** | 4- und 6-Punkt-Farkas-Optimalität; OES-Boltzmann-Untergrenze; Kapitza-Schmelzschutz $T_{R,\text{eff}} < T_{\text{melt}}$; Meissner-Schranke $T_{\text{back}} < T_c$; arkustangensfreie Heydemann-Inversion; Landauer-Port-Äquivalenz sowie WKB-/Tinkham-$G_0$-Monotonie. | Zeitabhängiger 1D-Crank-Nicolson-Newton-Löser auf dem $20 \times 32$-Kreisscheibengitter, Wide-Band-Näherung $\text{Re}\,\Sigma_R^r = 0$ im Phononenbad und effektive Kanalfläche $A_{\text{chan}}$. |

---

## 3. Python-Delegationskette & 11-Punkte-Prüfgate

### 3.1 Vererbungs- und Delegationsbaum (`Spinmodul.py` als alleiniger Physik-Basiskern)

In der Python-Architektur gibt es keine doppelt gepflegten Naturkonstanten oder Barriereformeln.
**`Spinmodul.py`** kapselt zentral sämtliche Fundamentalkonstanten, den mikroskopischen
Dyson-Keldysh-Löser sowie die parameterfreien Schichtdicken-Funktionen für WKB-Tunnelisolation,
Fuchs-Sondheimer-/Tinkham-Schirmung und Schelkunoff-Mehrfachreflexion:

```text
PHYSIK-BASISKERN (Zentrale Quelle aller Naturkonstanten, NEGF- & Quantenbarrieren-Funktionen)
  Spinmodul.py
  [SCBA-NEGF, Kapitza-Teiler, 5d-Ir-SML, SMR-Modulation + Dünnschicht-Quantenbarrieren:
   berechne_wkb_ci_isolation | berechne_fuchs_sondheimer_tinkham_schirmung | berechne_schelkunoff_mehrfachreflexion_db]
    |
    +--> 1. Planck.py (Reiner 3-Skalen-Diagnoseplotter -> Planck_Quanten_Bruecke-v2.png)
    |       * Lädt ausschließlich Spinmodul.py (_lade_spinmodul_v4), kein Spintronic.py
    |       * Vergleicht parameterfrei Schelkunoff-Mehrfachreflexion (0,5 mm Cu),
    |         Fuchs-Sondheimer/Tinkham-G0 (0,5..50 nm Co) und WKB-Tunnelisolation
    |         (0,2..5 nm Chiral-Isolator) mit einer logistischen Referenzkurve
    |       * Wird weder vom CI-Gate noch von Spintronic.py importiert
    |
    +--> 2. Spintronic.py (Makro-Plasmadynamik, 3D-Helix-Metrik, Kryo, OES, Bilayer-Zeitschleife & GUI)
    |       * Lädt Spinmodul.py (_lade_kompatibles_spinmodul) für NEGF, Kapitza, SML, SMR, E_back,
    |         absorption_db und den Zeitreihen-Kanal wkb_iso_sig
    |       |
    |       +--> Lissajous_Hysterese_Pruefung.py (lädt Spinmodul.py + Spintronic.py;
    |       |      prüft Kobalt-, Monolith- & Kryo-Lauf -> 4-Panel-Lissajous- & Dioden-Dashboard)
    |       |
    |       +--> slots/OES_Zwei_Linien_Subslot.py (Elternordner-Suche ..\.. auf Spintronic.py;
    |              bindet optional GDOES_LP_PLANCK.py ein oder nutzt die integrierte
    |              MillikanFallbackEichung für 3x CSV & 3-Panel-PNGs in slots/oes_*/)
    |
    +--> 3. Tensor_Rahmen_Check.py (11-Punkte-CI-Gate & Heydemann-Steckplatz-Generator)
            * Lädt Spinmodul.py + Spintronic.py (ohne Planck.py oder GDOES_LP_PLANCK.py)
            * Führt alle 11 Invarianten-Checks aus und schreibt per --slot / --all-slots
              die 6 ASCII-.thy-Dateien der Säule A nach slots/
```

### 3.2 Abdeckung des 11-Punkte-CI-Gates (`Tensor_Rahmen_Check.py`)

* **Checks 1–4 (Culcer-12-Term-Gradientenrahmen):** Prüfen koeffizientenfrei das Gradienten-Nullgesetz ($\nabla\mathbf{m} = 0 \Rightarrow \langle\mathbf{s}\rangle = 0$ inkl. $>2 \times 10^8$-fachem Bilayer-Feldgewinn gegenüber dem Vollblock), die Norm-Invarianz $\partial_z(\mathbf{m}\cdot\mathbf{m}) = 0$ auf räumlich rotierenden Einheitsfeldern $\Vert{}\mathbf{m}(z)\Vert{} = 1$, die ungerade Treiber-Linearität unter Polarisations- bzw. Helizitätsspiegelung ($U_{\text{cpass}}(+) + U_{\text{cpass}}(-) = 0$) sowie die Magnetisierungs-Parität $\mathbf{m} \to -\mathbf{m}$ zwischen Damping-like- und Field-like-Kanälen.
* **Checks 5–7 (Zwei-Kanal-Projektion & Bilayer-Kopplung):** Verifizieren die orthogonale Heydemann-Kanaltrennung ($c_1$ gerade in $\delta$, $c_2$ ungerade in $\delta$, Ellipsendiskriminante $4(-c_1) - c_2^2 > 0$, Kausalkegel $\Vert{}\delta\Vert{} < \pi/2$), die ungedämpfte In-Plane-Pumpaktivität dünner Kobalt-Filme ($K_{\text{eff}} < 0$), den 5d-Iridium-Spin-Memory-Loss $\zeta_{\text{SML}} \in (0, 1]$ sowie die parameterfreie SMR-Modulation über $k_B T_0 / e$.
* **Checks 8–9 (Rationale Stützstellen- & Farkas-LP-Synchronisation):** Prüfen die Übereinstimmung aller 21 Pulsscheitel-Stützstellen und die verschwindende Dualitätslücke der exakten `fractions.Fraction`-6-Punkt-Farkas-Zertifikate.
* **Check 10 (Quantenbarrieren-Monotonie):** Prüft direkt gegen `Spinmodul.py` die strenge Schichtdicken-Monotonie von WKB-Isolation $\eta_{\text{iso}}(d_{\text{ci}})$, Fuchs-Sondheimer-/Tinkham-Transmission $T_{\text{Tinkham}}(d_{\text{film}})$ über $G_0 = 2e^2/h$ und Schelkunoff-Mehrfachreflexion.
* **Check 11 (Hochtemperatur-Gitter-Guard):** Überwacht die numerische Randstabilität und Drehimpulserhaltung des NEGF-Energiegitter-Faltungskerns im Hochtemperaturbereich ($> 750\text{ K}$).

---

## 4. Formale Isabelle2026-Architektur & Drei-Regime-Symmetrie

### 4.1 Session 1 (`Chiral_Magneto_Suite`): Die sechs statischen Kerntheorien

Die Hauptsession baut ohne externe AFP-Pakete direkt auf `HOL`, `HOL-Number_Theory` und
`HOL-Computational_Algebra` auf:

| Nr. | Kerntheorie (`.thy`) | Formal bewiesene Sätze, Register & Invarianten |
| :--- | :--- | :--- |
| **1** | `Optik_Drift_LP_Cert.thy` | 29 Zeitstützstellen / 37 Primal-Ungleichungen der Zwei-Fenster-OES-Basislinie ($\epsilon_{\text{opt}} = 1579/12800$), 4-Punkt-Farkas-Untergrenze, Parabel-Hebelarm ($> 4{,}22\,\eta$ in der Pulsmitte) und lineare Spinstrom-Fehlerschranke ($1{,}19 \times 10^7\text{ A/(m}^2\cdot\text{eV)} \cdot \delta T_e$). |
| **2** | `Encoder_Helix_LP_Cert.thy` | 21 Lissajous-Stützstellen / 42 Primal-Zeilen des aktiven Pulsscheitels, 6-Punkt-Farkas-Dualität ($\epsilon_{\text{enc}} < 1/60$), arkustangensfreie verschobene Ellipsen-Identität (`heydemann_exact_shifted_ellipse`), Dunkelfenster-Referenzkreis ($u^2 + v^2 = 1/4$) und lineare $20\text{-}\mu\text{m}$-Wegskala. |
| **3** | `Chiral_Magneto_CPASS.thy` | Nennerfreie Kadanoff-Baym-Selbstenergie & punktweise Drehimpulserhaltung $J_{\text{ph}}(E) = J_s(E)$; rationale Fermi-Bose-Stoßkern-Faktorisierung & KMS-Ruhepunkt; exakte Pauli-Bose-Kürzung $\text{Im}\,\Sigma_{\text{ph}}^r < 0$ & polfreier 1D-Tight-Binding-Propagator $\Vert{}G_\uparrow^r\Vert{}^2 > 0$; Hartmann-Sheath-Pinch, $\sin(2\theta)$-Chiralität, akustischer Iridium-Kapitza-Boost ($F_{\text{Ir}} \ge 5/2$) & Schmelzschutz $T_{R,\text{eff}} < T_{\text{melt}}$; universelle 4-Punkt-Farkas-Dualität, geschlossene 3-Punkt-Millikan-Gewichte, OES-Boltzmann-Untergrenze & Master-Locale `chiral_magneto_cpass_experiment`. |
| **4** | `Spintronic_Sammeltheorie.thy` | Kalibrier-Records (`lp_kalib_register`, `enc_kalib_register`), **sieben Struktur-Isomorphismen** (`spintronic_isomorphisms`: Helmholtz, Harmonik, Euler-Helix, Zweiflüssigkeit, Kryo-Phonon-Erosion, konvexe Mischung, Doppler-Gruppe), relativistische Doppler-Weltlinie & Skin-Tiefe, Breit-Wigner-Spin-Dioden-Faktorisierung, 3D-Born-Langevin-Metrik & Lorentz-invariante Bessel-Ringe, Gorter-Casimir-Supraleiter unter $T_c$, Brückensatz `cpass_helix_heydemann_bridge`, memristives Hysterese-Lemma sowie `planck_wkb_tinkham_bilayer_monotonicity`. |
| **5** | `Heydemann_Inversion_Bridge.thy` | **Schicht-1-Brücke** für allgemeine quadratische Ellipsen- und Referenzkreis-Inversion (`heyd_disc`, `heyd_lin_slack`, `farkas_6pt_heydemann_weak_duality`, `eval_vertex_heydemann`, aktive Ellipsen- & Dunkelkreis-Zertifikate). |
| **6** | `Toolbar_API_Core.thy` | Schlanker, AFP-freier API- und Record-Kern (`OUTPUT_CERT`) für sämtliche nachgelagerten `execute_task`-Endpunkte in `slots/`. |

### 4.2 Quantenport-Brücke & Drei-Regime-Symmetrie in Session 2 (`Toolbar_Tests`)

In `slots/Drehimpuls_Quantenport_Bridge.thy` beweist `cpass_drehimpuls_landauer_port_isomorphism`,
dass das Plancksche Wirkungsquantum $h = 2\pi\hbar$ Eingangs- und Ausgangsdiagnose zu einem
geschlossenen Quantenkreis verbindet: Während die photoelektrische Millikan-Steigung $s_M = h/e \approx 4{,}136 \times 10^{-15}\text{ V}\cdot\text{s}$
(Photokathoden-Austrittsarbeit $W_0 \approx 1{,}820\text{ eV}$, Grenzwellenlänge $\lambda_{\text{grenz}} \approx 681{,}3\text{ nm}$)
das Iridium-Linienpaar im UV/VIS-Fenster ($\lambda_1 = 322{,}08\text{ nm}$, $\lambda_2 = 459{,}25\text{ nm}$, $\Delta E = 3/2\text{ eV}$)
eicht, übersetzt der Kehrwert über $e/\hbar = 2\pi/s_M$ und den halben Landauer-Quantenleitwert
$G_0/2 = e^2/h$ die Drehimpulsstromdichte $J_L = \hbar\dot{n}_s = I_L / A_{\text{chan}}$ ($\text{J/m}^2 = \text{N/m}$)
identisch in die äquivalente ISHE-Ladungsstromdichte $j_{\text{spin}} = (e/\hbar)J_L = (G_0/2)(I_V / A_{\text{chan}})$ ($\text{A/m}^2$) —
abgesichert gegen eine fehlerhafte doppelte $\hbar$-Division ($\sim 10^{34}$).

Darauf aufbauend verifiziert `Toolbar_Tests` alle drei Referenz-Betriebspunkte symmetrisch über
beide unabhängige Messsäulen (jeweils abgeschlossen durch `theorem execute_task:` ohne offene `assumes`):

| Betriebspunkt | Säule A: Heydemann-Quadratur (21 Punkte, 6-Punkt-Farkas) | Säule B: Live-Zwei-Linien-OES & CPASS-Port (29 Punkte, 4-Punkt-Farkas) | Verifizierte Laufzeit-Kenngrößen |
| :--- | :--- | :--- | :--- |
| **1. Kobalt-50C** ($323{,}15\text{ K}$, hcp-Co / Ir-Bilayer) | Aktive Bilayer-Ellipse: $-c_1 = 128016969/70411673 > 1$, Diskriminante $D > 7$, $\sin^2\delta > 0$, $\epsilon_{\text{enc}} \approx 0{,}01504$. | Ir-I-Paar $I_{1,\text{lp}} = 43/20$, $I_{2,\text{lp}} = 45/4$, $T_{e,\text{min}} \ge 6/19\text{ eV}$, Kapitza-Boost $F_{\text{Ir}} \ge 5/2$, Schmelzschutz $T_{R,\text{eff}} < 1768{,}15\text{ K}$, $J_{\text{ph}} = J_s > 0$. | $\Delta T_{\text{junc}} = 0{,}4288\text{ mK}$, $U_{\text{cpass}} = 6{,}12\,\mu\text{V}$ (Hysterese $1{,}87\times$), rel. OES-Abw. $1{,}03 \times 10^{-6}$. |
| **2. Kryo-80K** ($80\text{ K} < T_c = 92\text{ K}$, Supraleiter) | Supraleiter-Ellipse: $-c_1 = 16829068513/14810632960 > 1$, Diskriminante $D > 4$, $\sin^2\delta > 0$, $\epsilon_{\text{kryo}} \approx 0{,}00494$. | Ir-I-Paar $I_{1,\text{lp}} = 87/50$, $I_{2,\text{lp}} = 893/100$, $T_{e,\text{min}} \ge 8/25\text{ eV}$, Phononenleitung $\kappa_{\text{ph,BP}} = 40000/12167$, Gorter-Casimir $\psi^2 + f_n = 1$, $T_{\text{back}} < 92\text{ K}$. | $\Delta T_{\text{junc}} = 0{,}6361\text{ mK}$, $U_{\text{cpass}} = 388{,}97\,\mu\text{V}$ ($r_{\text{coeff}} = 0{,}85$), rel. OES-Abw. $6{,}81 \times 10^{-5}$. |
| **3. Dunkelfenster** ($E_0 = 0$, stromlose Ruhelage) | Exakter Referenzkreis: $c_0 = 501/2000$, $-c_1 = 1$, $c_2 = c_3 = c_4 = 0$, Diskriminante $D = 4$, $\sin^2\delta = 0$, $a^2 = b^2$. | Beidseitiger 8-Punkt-$L_\infty$-Einschluss ($\epsilon_{\text{opt}} = 1579/12800$), isotherme Ruhelage $q_f = 0 \Rightarrow T_R = T_{\text{back}} = 323{,}15\text{ K}$, wohlgestelltes Band ($\Gamma_L > 0$, $\Vert{}G^r\Vert{}^2 > 0$). | KMS-Detailgleichgewicht: $J_s = J_{\text{ph}} = 0$, $\delta_{\text{spin}} = 0$, $U_{\text{cpass}} = 0{,}00\,\mu\text{V}$ (Nachlaufkreis $\epsilon_\infty = 2{,}22 \times 10^{-16}$). |

---

## 5. Python-Schnittstellen-Manifest (Vollständige Signatur- & Signal-Referenz)

### 5.1 Exportierte Konstanten, Klassen & Funktionen aus `Spinmodul.py`
* **Naturkonstanten:** `HBAR_SI`, `H_PLANCK`, `E_CHARGE`, `M_ELEC`, `KB_BOLTZMANN`, `EPSILON_0`, `MU_0`, `C_LIGHT`, `Z_VAKUUM`, `G_0_QUANTUM` ($2e^2/h$), `ALPHA_QED`, `KB_MEV_K`
* **NEGF-Löser & Grenzflächen-Kopplung:**
  * `CPASS_NEGF_Solver(material_prop, alpha_kopplung, b_field_tesla, temp_celsius, aspect_ratio, n_grid)`
    * `.loese_selbstkonsistentes_system(T_L, T_R, mu_L, ed_shift, max_iter, tol, mix)`
    * `.berechne_dioden_kennlinie(T_0, delta_T_array, mu_L, ed_shift)`
  * `berechne_effektives_alpha_aus_reglern(regler_werte, material_prop, basis_alpha=5.0)`
  * `berechne_spin_diffusions_skalierung(material_prop, d1_eff, sigma_aktuell, sigma_ref, d_film, cluster_coverage, ...)` -> `(eta_spin, lambda_sd_eff)`
  * `berechne_iridium_spin_memory_loss(cluster_coverage, delta_sml=0.35)` -> `zeta_sml`
  * `berechne_smr_cpass_mod(theta_sh_eff, eta_spin, zeta_sml, u_cpass_volt, temp_ref_k)` -> `cpass_mod`
  * `berechne_kapitza_grenzflaechen_temperaturen(temp_front_k, temp_back_k, d1_eff, lambda_sd_eff, material_prop, ...)` -> `(T_L_eff, T_R_eff, ell_k)`
* **Dünnschicht-Quantenbarrieren & Mehrfachreflexion (`planck_wkb_tinkham_bilayer_monotonicity`):**
  * `berechne_wkb_ci_isolation(d_ci_m, d_film_m=None, d1_sub=0.1, phi_b_ev=1.2, m_eff_rel=0.40)` -> `(eta_iso, p_wkb)`
  * `berechne_fuchs_sondheimer_tinkham_schirmung(d_film_m, sigma_bulk, l_mfp_m=22.0e-9)` -> `dict(G_sq, G_over_G0, T_tinkham, se_tinkham_db)`
  * `berechne_schelkunoff_mehrfachreflexion_db(d1_eff, delta_skin, sigma_dyn, z_wave=None)` -> `(b_db, m_mult)`

### 5.2 Hauptsimulation `Spintronic.fuehre_simulation_mit_option(regler)`
* **Unterstützte `regler`-Schlüssel (18 Parameter):**
  `d1_val` [m], `diam_val` [m], `gas_pressure_pa` [Pa], `gas_distance` [m], `E0_val`,
  `lambda_val` [m], `theta_deg` [deg], `theta_pol_deg` [deg], `cone_deg` [deg],
  `oam_ell` [int], `sam_sigma` [-1..1], `ambient_temp` [°C], `d_film_nm` [nm, `<= 0` schaltet auf Monolith-Vergleichsmodus], `d_ci_nm` [nm],
  `material_typ` (`"Kobalt-Einkristall (hcp)"` | `"Supraleiter"` | `"Iridium"` | `"S235-Stahl"`),
  `gas_typ` (`"Iridium-Staub"` | `"Argon"` | `"Stickstoff (N2)"` | `"Helium"` | `"Vakuum"`),
  `highz_active` [bool], `eemd_active` [bool], `platte_fest` [bool, Default `True`]
* **Top-Level-Skalare in `res`:**
  `max_e_cpass` [V/m], `max_u_cpass` [V], `max_J_L` [N/m], `max_b_phonon` [T], `temperatur` [°C],
  `eff_dB` [dB], `transmission_pct` [%], `k_eff` [J/m^3], `m_status`, `max_oes`, `signals` [dict]
* **Vollständige Zeitreihen in `res["signals"]` (NumPy-Arrays, `dt = 0.01 s`, aktiver Puls ab `T_FRONT` für `10.0 s`):**
  * *Zeit, Geometrie & Quadratur-Encoder:* `zeit`, `T_FRONT` (Skalar), `d1_eff` (atomare Untergrenze $d_{\text{atomic}} > 0$), `Vx`, `Vy`, `Vx_raw`, `Vy_raw`, `V_filt`, `lissajous_I`, `lissajous_Q`, `lissajous_ref`
  * *CPASS-Bilayer & Quantenport:* `j_L_sig` [N/m = J/m^2], `e_cpass_sig` [V/m], `u_cpass_sig` [V], `zeta_sml_sig`, `wkb_iso_sig`, `dT_junction_sig` [K], `ed_shift_sig` [meV], `cluster_cov_sig` [0..1]
  * *Elektrodynamik, Plasma & OES:* `j_front`, `j_back`, `rand_gegenstrom`, `induktion`, `joule`, `radial_strom`, `tangential_strom`, `radiale_spannung`, `tangenzialer_spannung`, `b_tesla_sig`, `b_phi_sig`, `b_phonon_sig`, `db_sig`, `oes_raw` [Photonen/(m^3*s)], `oes_emission`
  * *Thermomechanik, Defekte & Scheibenflug:* `temperatur_sig` [°C], `temperatur_kelvin` [K], `max_temp` (Skalar [K]), `defekte_sig`, `sigma_biegung` [Pa], `auslastung_sig`, `beschleunigung_sig` [m/s^2], `geschwindigkeit_sig` [m/s], `drehzahl_rpm`, `drehmoment_sig` [Nm]
  * *2D-Kreisscheiben-Snapshots ($20 \times 32$-Gitter):* `gitter_coords`, `gitter_jf`, `gitter_ne`, `gitter_temp_map`

### 5.3 Verbindliche Konstruktions-Leitplanken für Subslots (Kurzreferenz zu `slots/README.md`)
1. **Reines 7-Bit-ASCII in `.thy`:** Mathematische Operatoren als Isabelle-Symbole (`\<le>`, `\<ge>`, `\<noteq>`, `\<and>`, `\<Rightarrow>`) und ASCII-Minus `-` notieren.
2. **Teilerfremde, ausmultiplizierte Brüche:** In `interpretation`-Blöcken rationale Werte vorab kürzen (`1 / 20000000` statt `50 / 1000000000`, `104904000` statt `22560 * 4650`).
3. **Explizite Record-Entfaltung & Potenz-Fakten:** `OUTPUT_CERT`-Selektoren einzeln per `have sel_x: ... by simp` entfalten und per `by (rule ...)` schließen; für `0 < (a / b) ^ 4` die Fakten `a \<noteq> 0` und `b \<noteq> 0` explizit bereitstellen.
4. **Case-sensitive `ROOT`-Trennung:** Ordnernamen in `ROOT` exakt nach Linux-Dateisystem schreiben (`"oes_kobalt_50c"` vs. `"oes_kryo_80K"`); keine `.py`-, `.csv`-, `.png`- oder `docs/`-Dateien in `ROOT` eintragen.
5. **Schreibschutz & Elternordner-Suche:** Satelliten suchen die Hauptmodule über `basis`, `..`, `..\..` sowie `os.getcwd()`, klammern schwache OES-Pulsflanken über `I_clean > 3 * eps_lp` und überschreiben keine verifizierten `.thy`-Dateien.

---

## 6. Lokale Ausführung & Generator-Kommandos (aus dem Hauptordner)

```powershell
# 1. 11-Punkte-Tensor- & Quantenbarrieren-Gate ausführen:
python -B Tensor_Rahmen_Check.py

# 2. Heydemann-Steckplätze (Säule A: 21 Punkte, 6-Punkt-Farkas) prüfen / aktualisieren:
python -B Tensor_Rahmen_Check.py --all-slots

# 3. Live-Zwei-Linien-OES-Subslots (Säule B: CSV + 3-Panel-PNG) einzeln oder gesamt erzeugen:
python -B slots\OES_Zwei_Linien_Subslot.py --slot kobalt_50c
python -B slots\OES_Zwei_Linien_Subslot.py --slot kryo_80K
python -B slots\OES_Zwei_Linien_Subslot.py --slot dunkelfenster
python -B slots\OES_Zwei_Linien_Subslot.py --all-slots

# 4. 4-Panel-Lissajous- & Spin-Dioden-Dashboard (headless) erzeugen:
python -B Lissajous_Hysterese_Pruefung.py --no-gui --out CPASS_Lissajous_Hysterese_Dashboard.png

# 5. Parameterfreien 3-Skalen-Quantenbarrieren-Plot (Spinmodul.py -> Planck.py) rendern:
python -B Planck.py --no-gui --out Planck_Quanten_Bruecke-v2.png

# 6. Interaktive Tkinter-Hauptoberfläche inkl. Live-4-Panel-Diagnosefenster starten:
python -B Spintronic.py
```

---

## 7. Verifikationsumfang, Ausbau-Architektur & Systemaudit-Register

### 7.1 Aktiver, CI-gesicherter Verifikationsumfang
* [x] **Statischer Isabelle2026-Beweiskern (`Chiral_Magneto_Suite`):** 6 Kerntheorien auf `Complex_Main`-Basis ohne externe AFP-Pakete.
* [x] **11-Punkte-Tensor- & Quantenbarrieren-Gate:** `Tensor_Rahmen_Check.py` inkl. `Planck.py`-3-Skalen-Diagnose und 4-Panel-Hysterese-Suite.
* [x] **Einheiten- & Landauer-Quantenport-Brücke:** `slots/Drehimpuls_Quantenport_Bridge.thy`.
* [x] **Symmetrische Drei-Regime-Verifikation (`Toolbar_Tests`):** Säule A (Heydemann-Quadratur) und Säule B (Live-Zwei-Linien-OES & CPASS-Port) über `Kobalt_50C`, `Kryo_80K` und `Dunkelfenster`.

### 7.2 Vorbereitete Modul-Erweiterungen (Subslots & Physik-Satelliten)
* [ ] **Pulsformung & Einhüllenden-Zertifizierung:** Glättung von `puls_envelope` und Abgleich gegen die 21/29 Stützstellen bzw. eigenständiger Subslot.
* [ ] **Minimax-LP-Subslots:** `slots/talbot_sheath/` | `slots/grasp_dualpol/` | `slots/membran_moden/`.
* [ ] **Physik-Satelliten:** Bayessche Zeitbereichs-PDV-Analyse (Relativistische Doppler-Weltlinie) | 3D-Hologramm-Superposition & Ion-Drag | Vier-Magnonen-Transistor (`lambda_sd_eff` / `K_eff`).
* [ ] **Freier Scheibenflug (`platte_fest = False`):** Subslot-Auswertung & Tkinter-Steuerung.

### 7.3 Register der sechs Modell-Nahtstellen (Physik- & Numerik-Systemaudit)

Der Zeilenabgleich zwischen dem analytischen Isabelle2026-Kern und der numerischen Python-Diskretisierung
unterscheidet strikt zwischen **zertifikatsneutralen** Anpassungen und **stützstellensensitiven** Eingriffen:

1. **Zertifikatsneutrale Nahtstellen (lassen die 21 Heydemann- und 29 OES-Stützstellen unverändert):**
   * **Unstetiger Wärmeleitfähigkeits-Sprung bei $T_c = 92\text{ K}$:** Für $d_1 = 0{,}04\text{ m}$ erreicht der kubische Phononenzweig bei $91{,}99\text{ K}$ den Wert $4{,}998\text{ W/(m}\cdot\text{K)}$, schaltet ab $92{,}00\text{ K}$ jedoch unvermittelt auf die Wiedemann-Franz-Untergrenze von $1{,}500\text{ W/(m}\cdot\text{K)}$ um (Sprungfaktor $3{,}33$ im radialen Newton-Raphson-Löser). *Pflege-Umsetzung:* Oberhalb von $T_c$ den Gitterleitwert $\kappa_{\text{ph}}(T_c)$ stetig als Sockel zum elektronischen Anteil addieren (`Spintronic.py`, `berechne_festkoerper_waermeleitfaehigkeit`).
   * **Suprafluidgewicht im Tinkham-Dünnschichtmodell unterhalb von $T_c$:** Im Kryo-Modus erhält `berechne_fuchs_sondheimer_tinkham_schirmung` derzeit die effektive Cooper-Paar-Leitfähigkeit ($\sim 1{,}10 \times 10^{19}\text{ S/m}$), was für einen $10\text{-nm}$-Film ($\ll \lambda_L = 150\text{ nm}$) zu unphysikalischen $G_\Box / G_0 = 7{,}76 \times 10^{14}$ bzw. $261{,}1\text{ dB}$ führt. *Pflege-Umsetzung:* Normale Quasiteilchen-Leitfähigkeit an das Drude-basierte Fuchs-Sondheimer-Modell übergeben und Meissner-Schirmung separat über $\lambda_L$ führen.
   * **Freiflug-Eigenzeit & relativistische Trägheit (`platte_fest = False`):** Gemäß `doppler_retarded_phase_invariance` ($\omega_0(1-\beta_z)t = \omega' \cdot \sqrt{1-\beta_z^2}\,t$) benötigt die rotverschobene Kreisfrequenz $\omega'$ in `phase_helix` die Platten-Eigenzeit statt der Laborzeit; zudem integriert der vorbereitete Freiflug-Zweig die Axialbeschleunigung bislang klassisch ohne longitudinalen Lorentzfaktor $\gamma_z^3$ (bei eingespannter Platte $\beta_z = 0$ inaktiv).
   * **Explizites Gitter-Stoßresiduum & Zeeman-Cache:** Da `conservation_res` im Code eine algebraisch identische Umformung auswertet ($0{,}0$ per Konstruktion), sollte ergänzend das reale Mehrphonon-Randresiduum am endlichen Energiegitter ($\approx 2{,}42 \times 10^{-7}\text{ meV}$ bzw. $0{,}04\,\%$) ausgewiesen und `b_total_tesla` im NEGF-Zustandscache mitgeführt werden.

2. **Stützstellensensitive Nahtstellen (vor Übernahme gegen `Tensor_Rahmen_Check.py` prüfen):**
   * **SCBA-Fixpunktschwelle & Bandkanten-Klemmung:** Bei hcp-Kobalt ($t_{\text{hop}} = 920{,}92\text{ meV}$, $\|G^r\| \sim 10^{-3}\text{ meV}^{-1}$) beendet die absolute Schwelle `tol = 1e-5` die gedämpfte Schleife ($\alpha_{\text{mix}} = 0{,}4$) nach 1–2 Schritten (~$0{,}15\text{–}0{,}23\,\%$ Mischungsverzug); zudem klemmt ein Sicherheitsdeckel exakte Nullwerte unterhalb der Bandkante ($E \le 0$) auf $-10^{-9}$ und sollte auf das offene Leitungsband beschränkt werden.
   * **Zweiflüssigkeits-Kürzung, Mühlschlegel-Energielücke & Supraleiter-Wörterbuch:** Zwischen `sigma_quasiparticles` (Nenner) und `london_screening` (Zähler) kürzt sich $(1 - \|\psi\|^2)$ in der Hauptzeitschleife auf einen nahezu temperaturunabhängigen Faktor ($\approx 0{,}9998$) heraus. Zudem nutzt die BCS-Lücke im Code $\sqrt{1 - T/T_c}$ statt Mühlschlegels $\sqrt{T_c/T - 1}$ ($\|\psi\|^2 \to 0{,}884$ statt $1{,}0$ für $T \to 0\text{ K}$; bei $80\text{ K}$: $0{,}3102$ vs. $0{,}4282$ nach Gorter-Casimir), und einzelne Einträge im `"Supraleiter"`-Wörterbuch ($d_{\text{atomic}} = 389\text{ pm} \to t_{\text{hop}} = 251{,}8\text{ meV}$, $v_{\text{sound}} = 4200\text{ m/s} \to l_{K0} = 63\text{ nm}$, $\hbar\omega_{\text{ph}} = 52{,}7\text{ meV}$, $\lambda_{\text{sd}} = 20\text{ nm}$) weichen leicht von den gerundeten Theorie-Parametern ($382\text{ pm}$, $261\text{ meV}$, $75\text{ nm}$, $36\text{ meV}$, $50\text{ nm}$) ab.
