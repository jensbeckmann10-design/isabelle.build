# CPASS Steckplatz- & Subslot-Handbuch (`slots/` — Session `Toolbar_Tests`)

Modulare Verifikations-Steckplaetze (**Schichten 2 & 3**) auf Basis des vorkompilierten
Isabelle2026-Heap-Images **`Chiral_Magneto_Suite`**.

> **Physik-Basiskern & Python-Delegationskette:** Details zu `Spinmodul.py`, `Planck.py`,
> `Spintronic.py`, allen `res["signals"]`-Kanaelen und dem Systemaudit stehen im Hauptordner-Handbuch
> **[`../README.md`](../README.md)**.

---

## 1. Architektur von Session 2 (`Toolbar_Tests` in `ROOT`)

Waehrend Session 1 (`Chiral_Magneto_Suite` im Hauptordner `.`) alle universellen physikalischen
Saetze statisch in einem gecachten Heap-Image kapselt (~2 min Erstbau), enthaelt der Ordner
**`slots/`** ausschliesslich konkrete Betriebspunkt-Zertifikate und Subslot-Bruecken:

* **Schnelle Pruefzeit (~13-20 s in GitHub Actions):** `session Toolbar_Tests in "slots" = Chiral_Magneto_Suite +`
  laedt das fertige Basis-Image ohne Neukompilierung der Kerntheorien.
* **Subslot-Kapselung ueber `directories`:** Jeder thematische Unterordner unterhalb von `slots/`
  (aktuell `"oes_kobalt_50c"`, `"oes_kryo_80K"`, `"oes_dunkelfenster"`) kapselt seine eigene
  Zeitreihen-CSV, sein Diagnose-PNG und sein `.thy`-Paar (Schicht 2 -> Schicht 3), ohne bestehende
  Dateien aufzublaehen.
* **Annahmenfreie Endpunkte (`execute_task`):** Jede `Vertex_*_Slot_*.thy` (Schicht 3) schliesst ihr
  Haupttheorem `theorem execute_task:` komplett **ohne offene `assumes`** ab.

---

## 2. Doppelte Vererbungskette & Zwei-Saeulen-Symmetrie in `slots/`

In `slots/` greifen zwei getrennte Vererbungs- bzw. Erzeugungspfade ineinander: **Python-Generatoren**
liefern die physikalischen Stuetzstellen und loesen die Minimax-LPs exakt in `fractions.Fraction`,
waehrend **Isabelle2026** die rationalen Zertifikate ueber `imports` formal gegen die Kernsaetze prueft.

### A. Gesamtschema beider Steckplatz-Familien (Saeule A vs. Saeule B)

```text
=============================================================================================
SAEULE A: HEYDEMANN-QUADRATUR-STECKPLAETZE (direkt in slots/*.thy)
=============================================================================================
  [Python-Herkunft]
    Spinmodul.py -> Spintronic.py (lissajous_I, lissajous_Q)
      --> Tensor_Rahmen_Check.py (--slot / --all-slots: 21 Punkte, exaktes 6-Punkt-Farkas-LP)
            schreibt automatisch alle 6 ASCII-.thy-Dateien direkt nach slots/

  [Formale Isabelle2026-Vererbung]
    Encoder_Helix_LP_Cert.thy
      └──► Spintronic_Sammeltheorie.thy [Block 5E: enc_kalib_register, Helix-Bruecke]
             └──► Heydemann_Inversion_Bridge.thy [SCHICHT 1 in Chiral_Magneto_Suite]
                    │  (heyd_disc, heyd_lin_slack, farkas_6pt_heydemann_weak_duality,
                    │   eval_vertex_heydemann, active_ellipse_cert, dark_circle_cert)
                    ▼
           Werte_Uebergabe_<Regime>.thy [SCHICHT 2 in slots/]
                    │  (Kobalt_50C | Kryo_80K | Dunkelfenster)
                    ▼
    Toolbar_API_Core.thy + Werte_Uebergabe_<Regime>.thy
      └──► Vertex_Heydemann_Slot_<Regime>.thy [SCHICHT 3: execute_task ohne assumes]

=============================================================================================
SAEULE B: LIVE-ZWEI-LINIEN-OES & CPASS-PORT-SUBSLOTS (in slots/oes_*/*.thy)
=============================================================================================
  [Python-Herkunft]
    Spinmodul.py -> Spintronic.py (oes_raw, T_e, Kapitza, CPASS-Port)
      --> slots/OES_Zwei_Linien_Subslot.py (+ optional GDOES_LP_PLANCK.py / MillikanFallback)
            erzeugt fuer --slot kobalt_50c | kryo_80K | dunkelfenster (--all-slots):
            je 1x Vollzeitreihen-CSV (1243/1247 Zeilen) + 1x 3-Panel-PNG (LP-SNR > 3*eps_lp);
            schuetzt vorhandene verifizierte .thy-Dateien vor Ueberschreiben!

  [Formale Isabelle2026-Vererbung]
    Optik_Drift_LP_Cert.thy + Chiral_Magneto_CPASS.thy [Bausteine 1-4, Master-Locale]
      └──► Spintronic_Sammeltheorie.thy [lp_kalib_register, Isomorphismen 1-7, Bloecke 5A-5F]
             │
             ▼
    Werte_Uebergabe_OES_<Regime>.thy [SCHICHT 2 in slots/oes_<regime>/]
             │  (4-Punkt-Farkas-Drift, Boltzmann-Te-Untergrenze / Gorter-Casimir / KMS-Ruhe)
             ▼
    Toolbar_API_Core.thy + Werte_Uebergabe_OES_<Regime>.thy
      └──► Vertex_OES_Slot_<Regime>.thy [SCHICHT 3: Locale-Instanz -> execute_task ohne assumes]
```

---

### B. Vollstaendige Datei- & Vererbungstabelle in `slots/`

| Pfad relativ zu `slots/` | Schicht & Rolle | Direkte `imports` | Geerbte / Zertifizierte Kerninhalte |
| :--- | :--- | :--- | :--- |
| `algebra_am_gm_01.thy` | Basis-Testslot | `Chiral_Magneto_Suite.Toolbar_API_Core` | Algebraischer Referenz-Check fuer den Pipeline-Smoke-Test. |
| `Drehimpuls_Quantenport_Bridge.thy` | Einheiten- & Quantenbruecke | `Chiral_Magneto_Suite.Toolbar_API_Core`, `Chiral_Magneto_Suite.Spintronic_Sammeltheorie` | Beweist $J_L$ [$\text{N/m} = \text{J/m}^2$] $\leftrightarrow$ $j_{\text{spin}} = (e/\hbar)J_L = (G_0/2)(I_V/A_{\text{chan}})$ [$\text{A/m}^2$] $\leftrightarrow$ Millikan $s_M = h/e$ inkl. $\hbar$-Doppeldivisions-Sperre. |
| **Saeule A (Heydemann)** | | | |
| `Werte_Uebergabe_Kobalt_50C.thy` | Schicht 2 (Ellipse 50 C) | `Chiral_Magneto_Suite.Heydemann_Inversion_Bridge` | 21 Primal-Punkte, 6-Punkt-Farkas (`eps_kobalt_50c`), Guards `-c1 > 1`, `heyd_disc > 7`, `c2 ~= 0`. |
| `Vertex_Heydemann_Slot_Kobalt_50C.thy` | Schicht 3 (Endpunkt) | `Chiral_Magneto_Suite.Toolbar_API_Core`, `Werte_Uebergabe_Kobalt_50C` | Zertifiziert `7 < out_disc`, `1 < out_axis_ratio_sq`, `0 < out_sin_sq_delta` und Zentrums-Gleichungen. |
| `Werte_Uebergabe_Kryo_80K.thy` | Schicht 2 (Ellipse 80 K) | `Chiral_Magneto_Suite.Heydemann_Inversion_Bridge` | 21 Primal-Punkte unter $T_c = 92\text{ K}$, 6-Punkt-Farkas (`eps_kryo_80k`), Guards `-c1 > 1`, `heyd_disc > 4`. |
| `Vertex_Heydemann_Slot_Kryo_80K.thy` | Schicht 3 (Endpunkt) | `Chiral_Magneto_Suite.Toolbar_API_Core`, `Werte_Uebergabe_Kryo_80K` | Zertifiziert `4 < out_disc`, `0 < out_b_sq < out_a_sq` und `0 < out_sin_sq_delta` im Meissner-Zustand. |
| `Werte_Uebergabe_Dunkelfenster.thy` | Schicht 2 (Referenzkreis) | `Chiral_Magneto_Suite.Heydemann_Inversion_Bridge` | 21 Nachlauf-Punkte, Kreis-Identitaeten `c0 = 501/2000`, `-c1 = 1`, `c2 = c3 = c4 = 0`, `eps = 11/2000`. |
| `Vertex_Heydemann_Slot_Dunkelfenster.thy` | Schicht 3 (Endpunkt) | `Chiral_Magneto_Suite.Toolbar_API_Core`, `Werte_Uebergabe_Dunkelfenster` | Zertifiziert `out_disc = 4`, `out_axis_ratio_sq = 1`, `out_sin_sq_delta = 0` und `out_b_sq = out_a_sq`. |
| **Saeule B (Zwei-Linien-OES)** | | | |
| `OES_Zwei_Linien_Subslot.py` | Gemeinsamer Python-Satellit | Laedt `Spinmodul.py` + `Spintronic.py` aus `..` | Erzeugt CSV + 3-Panel-PNG fuer `kobalt_50c`, `kryo_80K` und `dunkelfenster` (`--all-slots`). |
| `oes_kobalt_50c/Werte_Uebergabe_OES_Kobalt_50C.thy` | Schicht 2 (OES 50 C) | `Chiral_Magneto_Suite.Spintronic_Sammeltheorie` | 37 Primal-Zeilen, 4-Punkt-Farkas (`eps = 1579/12800`), `I1_lp = 43/20`, `I2_lp = 45/4`, `Te_min >= 6/19 eV`. |
| `oes_kobalt_50c/Vertex_OES_Slot_Kobalt_50C.thy` | Schicht 3 (Endpunkt) | `Chiral_Magneto_Suite.Toolbar_API_Core`, `Werte_Uebergabe_OES_Kobalt_50C` | Instanziiert `chiral_magneto_cpass_experiment` -> Schmelzschutz $T_{R,\text{eff}} < 1768{,}15\text{ K}$, $J_{\text{ph}} = J_s > 0$, $U_{\text{cpass}} > 0$. |
| `oes_kryo_80K/Werte_Uebergabe_OES_Kryo_80K.thy` | Schicht 2 (OES 80 K) | `Chiral_Magneto_Suite.Spintronic_Sammeltheorie` | 4-Punkt-Farkas, `I1_lp = 87/50`, `I2_lp = 893/100`, `Te_min >= 8/25 eV`, Phononenleitung `kappa_ph_BP = 40000/12167`. |
| `oes_kryo_80K/Vertex_OES_Slot_Kryo_80K.thy` | Schicht 3 (Endpunkt) | `Chiral_Magneto_Suite.Toolbar_API_Core`, `Werte_Uebergabe_OES_Kryo_80K` | Beweist Gorter-Casimir $\psi^2 + f_n = 1$, Kuehl-Antitonie $\psi^2(80\text{ K}) \le \psi^2(77\text{ K})$, $T_{\text{back}} < 92\text{ K}$ und $U_{\text{cpass}} > 0$. |
| `oes_dunkelfenster/Werte_Uebergabe_OES_Dunkelfenster.thy` | Schicht 2 (OES Ruhe) | `Chiral_Magneto_Suite.Spintronic_Sammeltheorie` | Beidseitiger 8-Punkt-Dunkelfenster-Einschluss, isotherme Kapitza-Ruhelage ($q_f = 0 \Rightarrow T_R = T_0$) & KMS-Nullstrom-Bruecke. |
| `oes_dunkelfenster/Vertex_OES_Slot_Dunkelfenster.thy` | Schicht 3 (Endpunkt) | `Chiral_Magneto_Suite.Toolbar_API_Core`, `Werte_Uebergabe_OES_Dunkelfenster` | Beweist wohlgestelltes Band ($\Gamma_L > 0$, $|G^r|^2 > 0$) bei exaktem Ruhepunkt $J_s = J_{\text{ph}} = \delta_{\text{spin}} = U_{\text{cpass}} = 0$. |

---

## 3. Isabelle-API-Spickzettel fuer neue Subslots

### A. Pflicht-Importpraefixe innerhalb von `slots/` und `slots/<subslot>/`
Theorien aus Session 1 muessen in `Toolbar_Tests` **immer** mit Session-Praefix importiert werden,
waehrend Schicht 2 im selben Subslot ohne Praefix geladen wird:

```isabelle
imports
  Chiral_Magneto_Suite.Toolbar_API_Core
  Chiral_Magneto_Suite.Spintronic_Sammeltheorie
  Chiral_Magneto_Suite.Heydemann_Inversion_Bridge
  Werte_Uebergabe_Mein_Neuer_Slot
```

### B. Zentrale Records, Definitionen & Brueckensaetze
* **Kalibrier-Records (`Spintronic_Sammeltheorie`):**
  * `lp_kalib_register`: Felder `reg_c0`, `reg_c1`, `reg_c2`, `reg_eps :: real`
  * `enc_kalib_register`: Felder `reg_enc_c0`, `reg_enc_c1`, `reg_enc_c2`, `reg_enc_c3`, `reg_enc_c4`, `reg_enc_eps :: real`
* **4-Punkt-Drift-LP & Boltzmann-OES (`Chiral_Magneto_CPASS`):**
  * `drift_poly c0 c1 c2 tau = c0 + c1 * tau + c2 * (tau ^ 2)`
  * `lp_row_slack a0 a1 a2 rhs c0 c1 c2 eps = a0 * c0 + a1 * c1 + a2 * c2 + eps - rhs`
  * `farkas_4pt_weak_duality` (4 Dualgewichte `y0..y3 >= 0` mit `sum y = 1` und verschwindenden Momenten `0..2`)
  * `oes_boltzmann_Te_lower_bound` & Hilfsungleichung `ln_le_minus_one` ($\ln x \le x - 1$ fuer $x > 0$)
* **Master-Locale `chiral_magneto_cpass_experiment` (`Chiral_Magneto_CPASS`):**
  * Stellt nach erfolgreicher `interpretation exp: chiral_magneto_cpass_experiment` bereit:
    `exp.eps_star`, `exp.Te_lp`, `exp.q_f_sheath`, `exp.T_front_ax`, `exp.T_back_ax`, `exp.T_R_eff`,
    `exp.J_s_forward`, `exp.J_ph_forward` sowie die Saetze `exp.certified_oes_Te_bound`,
    `exp.certified_kapitza_gradient`, `exp.certified_lattice_melt_safety`,
    `exp.certified_spin_phonon_conservation`, `exp.certified_positive_cpass_current` und
    `exp.certified_meissner_back_sub_Tc`.
* **CPASS-Ausgangsport & Abschnitt 5F (`Spintronic_Sammeltheorie`):**
  * `cpass_port_E_field J_s A_chan hbar_e_scale cov th_sub th_ir sig_qp x_sd psi_sq`
  * `cpass_port_U_rim E_cpass diam beta_phi` und Positivitaetssatz `cpass_port_U_rim_positive`
  * `kryo_phonon_kappa T Tc k_diff k_ball d1`, `cpass_spin_phase_kausalkegel`,
    `planck_wkb_tinkham_bilayer_monotonicity`
* **6-Punkt-Heydemann-Inversion (`Heydemann_Inversion_Bridge`):**
  * `heyd_lin_slack`, `farkas_6pt_heydemann_weak_duality`, `heyd_disc`, `eval_vertex_heydemann`,
    `vertex_heydemann_universal_cert`, `vertex_heydemann_active_ellipse_cert`,
    `vertex_heydemann_dark_circle_cert`

---

## 4. Sechs verbindliche Konstruktions- & Build-Regeln fuer neue Subslots

1. **Strikte 7-Bit-ASCII-Pflicht in `.thy`:** Ausschliesslich `\<le>`, `\<ge>`, `\<noteq>`, `\<and>`,
   `\<longrightarrow>`, `\<Rightarrow>` und normales Minus `-` verwenden (keine Unicode-Zeichen wie
   `≤`, `≠` oder Gedankenstriche `—` in Kommentaren).
2. **Brueche in `interpretation` vorab kuerzen & ausmultiplizieren:** Rationale Konstanten teilerfremd
   uebergeben (`1 / 20000000` statt `50 / 1000000000` und `104904000` statt `22560 * 4650`), damit
   Instanz-Terme ohne Nacharbeit mit Zielformeln unifizieren.
3. **Record-Selektoren vor `rule` entfalten:** Felder von `OUTPUT_CERT` zuerst einzeln per
   `have sel_x: "out_x OUTPUT_CERT = ..." unfolding OUTPUT_CERT_def by simp` aufloesen und
   anschliessend `by (rule ...)` statt grosser `simp`-Aufrufe nutzen.
4. **Gerade Potenzen `(a / b) ^ 4` in Isabelle2026:** Der Simplifier reduziert `0 < (T / Tc) ^ 4`
   zu `T \<noteq> 0 \<and> Tc \<noteq> 0` -> Nicht-Null-Fakten explizit bereitstellen und vierte Potenzen
   bei Bedarf ueber `x ^ 4 = (x * x) * (x * x)` auswerten.
5. **Case-Sensitivity & saubere `ROOT`-Eintraege:** Ordnernamen unter `directories` in `ROOT` muessen
   exakt mit der Linux-Gross-/Kleinschreibung uebereinstimmen (z. B. `"oes_kryo_80K"` vs.
   `"oes_dunkelfenster"`). In `ROOT` duerfen **niemals** `.py`- oder `.csv`-Dateien stehen — nur
   Unterordner und `.thy`-Namen ohne Dateiendung (jeweils Schicht 2 vor Schicht 3).
6. **Schlanke Satelliten mit Elternordner-Suche & Schreibschutz:** Neue Python-Satelliten suchen
   `Spinmodul.py` und `Spintronic.py` ueber `basis`, `..`, `..\..` und `os.getcwd()` und ueberschreiben
   niemals vorhandene, gruen verifizierte `.thy`-Dateien.

---

## 5. Lokale Befehle & Minimales Startpaket fuer neue KI-Chats (<= 5 Dateien)

### A. Lokale Generator-Befehle (aus dem Projekt-Hauptordner)

```powershell
# 1. Einzelnen Zwei-Linien-OES-Subslot (CSV + 3-Panel-PNG) neu berechnen:
python -B slots\OES_Zwei_Linien_Subslot.py --slot kobalt_50c
python -B slots\OES_Zwei_Linien_Subslot.py --slot kryo_80K
python -B slots\OES_Zwei_Linien_Subslot.py --slot dunkelfenster

# 2. Alle drei OES-Subslots in einem Durchlauf erzeugen:
python -B slots\OES_Zwei_Linien_Subslot.py --all-slots

# 3. Heydemann-Steckplaetze (21 Punkte, 6-Punkt-Farkas) pruefen / aktualisieren:
python -B Tensor_Rahmen_Check.py --all-slots
```

### B. Rezept fuer neue KI-Chats (kein Upload grosser Kerndateien noetig)
Fuer jeden neuen Subslot (z. B. `slots/talbot_sheath/`, `slots/grasp_dualpol/` oder `slots/membran_moden/`)
reichen zum Chat-Start **3 bis maximal 5 kleine Dateien**:
1. **`ROOT`** (zeigt registrierte Sessions, Ordner und Theorienreihenfolge)
2. **`slots/README.md`** (dieses Handbuch fuer neue `.thy`-Zertifikate — oder `../README.md` bei Fokus auf neuen Python-Signalen)
3. **1 Muster-Paar als Stilvorlage**, z. B. `Werte_Uebergabe_OES_Kryo_80K.thy` + `Vertex_OES_Slot_Kryo_80K.thy`
   (bzw. ein Heydemann-Paar bei quadratischen Mehrparameter-Inversionen)

*Arbeitsrhythmus im Chat:* **Ein Artefakt pro Nachricht** — Schritt 1: schlanker Python-Satellit (CSV + PNG),
Schritt 2: `Werte_Uebergabe_<Subslot>.thy` (Schicht 2), Schritt 3: `Vertex_<Typ>_Slot_<Subslot>.thy` (Schicht 3) + `ROOT`-Zeilen.
