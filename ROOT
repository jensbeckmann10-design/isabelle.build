(* =========================================================================
   PROJEKT-ANKER & CHAT-HANDOVER-MANIFEST (ISABELLE2026, REINES 7-BIT-ASCII)
   Hinweis: Im Repository zwingend als "ROOT" (ohne .txt-Endung) speichern!

   1. ORDNER- & SESSION-STRUKTUR:
      - Hauptordner "."       -> Session Chiral_Magneto_Suite (gecachtes Basis-Image)
        Python-Kern im Root   : Spinmodul.py, Spintronic.py, Planck.py,
                                Tensor_Rahmen_Check.py (11-Checks-Gate),
                                Lissajous_Hysterese_Pruefung.py
      - Unterordner "slots/"  -> Session Toolbar_Tests (schnelle Slot-Verifikation)
      - Subslots "slots/<x>/" -> kapseln pro Thema: Satelliten-.py + .csv + 2x .thy

   2. VERBINDLICHE PIPELINE-REGELN FUER NEUE CHATS:
      - Strikte 7-Bit-ASCII-Pflicht in allen .thy-Dateien (\<le>, \<ge>, \<Rightarrow>,
        \<noteq>, \<and>; keine rohen Unicode-Zeichen oder langen Gedankenstriche).
      - Importe aus der Hauptsession innerhalb von "slots/" immer mit Praefix:
          Chiral_Magneto_Suite.Toolbar_API_Core
          Chiral_Magneto_Suite.Spintronic_Sammeltheorie
          Chiral_Magneto_Suite.Heydemann_Inversion_Bridge
      - 3-Schichten-Muster pro Steckplatz (in ROOT immer Schicht 2 vor Schicht 3):
          Schicht 2: Werte_Uebergabe_<Name>.thy (exakte Brueche, Primal & Farkas)
          Schicht 3: Vertex_<Typ>_Slot_<Name>.thy (theorem execute_task ohne assumes;
                     Konstanten in locale-Interpretationen gekuerzt uebergeben)
      - Python-Satelliten kompakt halten (~150 Zeilen, Elternordner-Suche bis ..\..,
        rein lesend auf Spintronic.py/Spinmodul.py, Schreibschutz fuer vorhandene .thy).

   3. OFFENE SUBSLOT-BAUSTEINE (ROADMAP):
      - Neue LP-Zertifikate : talbot_sheath | grasp_dualpol | membran_moden
      - Physik-Satelliten   : bayes_pdv_5a | zone1_hologramm_iondrag | magnon_transistor
      - Flugdynamik / GUI   : platte_fest_flug (Abschnitt 5A)
   ========================================================================= *)

session Chiral_Magneto_Suite = HOL +
  options [timeout = 1800, document = false]
  sessions
    "HOL-Number_Theory"
    "HOL-Computational_Algebra"
  theories
    Optik_Drift_LP_Cert
    Encoder_Helix_LP_Cert
    Chiral_Magneto_CPASS
    Spintronic_Sammeltheorie
    Heydemann_Inversion_Bridge
    Toolbar_API_Core

session Toolbar_Tests in "slots" = Chiral_Magneto_Suite +
  options [timeout = 600, document = false]
  directories
    "oes_kobalt_50c"
    "oes_kryo_80K"
    "oes_dunkelfenster"
    "talbot_sheath"
    "grasp_dualpol"
    "fidelity_gate"
    "membran_moden"
    "planck_airy_5h"
    "front_back_daempfung"
    "register_2b_quantenport"
    "opal314_corder"
    "grin_faser"
  theories
    algebra_am_gm_01

    (* --- 1. Heydemann-Ellipsen- & Referenzkreis-Steckplaetze (slots/) --- *)
    Werte_Uebergabe_Kobalt_50C
    Vertex_Heydemann_Slot_Kobalt_50C
    Werte_Uebergabe_Kryo_80K
    Vertex_Heydemann_Slot_Kryo_80K
    Werte_Uebergabe_Dunkelfenster
    Vertex_Heydemann_Slot_Dunkelfenster

    (* --- 2. Einheiten-, Millikan-, Landauer- & Driftfreie OES-Boltzmann-Bruecke (slots/) --- *)
    Drehimpuls_Quantenport_Bridge
    OES_Boltzmann_Driftfrei_Bridge

    (* --- 3. Live-Zwei-Linien-OES Subslot Kobalt (slots/oes_kobalt_50c/) --- *)
    Werte_Uebergabe_OES_Kobalt_50C
    Vertex_OES_Slot_Kobalt_50C

    (* --- 4. Live-Zwei-Linien-OES Subslot Kryo (slots/oes_kryo_80K/) --- *)
    Werte_Uebergabe_OES_Kryo_80K
    Vertex_OES_Slot_Kryo_80K

    (* --- 5. Live-Zwei-Linien-OES Subslot Dunkelfenster (slots/oes_dunkelfenster/) --- *)
    Werte_Uebergabe_OES_Dunkelfenster
    Vertex_OES_Slot_Dunkelfenster

    (* --- 6. Subslot Grasp Dualpol (slots/grasp_dualpol/) --- *)
    Werte_Uebergabe_Grasp_Dualpol
    Vertex_Slot_Grasp_Dualpol

    Beth_Qudit_Tomographie_Bridge
    Co_Ir_Four_Rail_Lockin_Bus_Bridge
    Holstermann_Four_Rail_Arithmetic_Bridge
    Gauge_Muon_Holstermann_Bridge
    Vertex_Slot_Tensor_Mbob_Four_Rail

    (* --- 7. Subslot Talbot Sheath (slots/talbot_sheath/) --- *)
    Werte_Uebergabe_Talbot_Sheath
    Vertex_Slot_Talbot_Sheath

   (* --- 8. Subslot Fidelity Gate (slots/fidelity_gate/) --- *)
    Werte_Uebergabe_Fidelity_Gate
    Vertex_Slot_Fidelity_Gate

   (* --- 9. Subslot Membran Moden (slots/membran_moden/) --- *)
    Werte_Uebergabe_Membran_Moden
    Vertex_Slot_Membran_Moden

   (* --- 10. Subslot Planck Airy (slots/planck_airy_5h/) --- *)
    Werte_Uebergabe_Planck_Airy_5H
    Vertex_Slot_Planck_Airy_5H

   (* --- 11. Subslot Front Back Daempfung (slots/front_back_daempfung/) --- *)
    Werte_Uebergabe_Front_Back_Daempfung
    Vertex_Slot_Front_Back_Daempfung

   (* --- 12. Subslot Register 2B Quantenport (slots/register_2b_quantenport/) --- *)
    Werte_Uebergabe_Register_2B_Quantenport
    Vertex_Slot_Register_2B_Quantenport
    Werte_Uebergabe_Opal314_COrder_Quantenport

    Vertex_Bridge_Register_2B_Tomographie

    (* --- 13. Subslot Front Grin Faser (slots/grin_faser/) --- *)
    Vertex_Slot_Superdence_Fock_Holstermann_ML
    Werte_Uebergabe_Grin_Faser
    Vertex_Slot_Grin_Faser
    Qudit_Ladder_Five_Shell_Demux
