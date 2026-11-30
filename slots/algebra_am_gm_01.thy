(* =========================================================================
   VERTEX TOOLBAR METADATA (Für Vektorsuche & Tool-Routing)
   TOOL_ID:      algebra_am_gm_01
   KATEGORIE:    Algebra | Ungleichungen
   TRIGGER:      Minimum, Produkt, Summe, nichtnegativ, AM-GM
   INPUT_VARS:   param_1: real, param_2: real
   OUTPUT_TYP:   bool
   ========================================================================= *)

theory algebra_am_gm_01
  imports "Chiral_Magneto_Suite.Toolbar_API_Core"
begin

(* A. GEPRÜFTER KERN (allgemeiner Satz mit freien Variablen x, y - idealerweise schon in Toolbar_Base) *)
lemma am_gm_2_core:
  fixes x y :: real
  assumes "x \<ge> 0" and "y \<ge> 0"
  shows "x * y \<le> ((x + y) / 2)^2"
proof -
  have "0 \<le> (x - y)^2" by simp
  thus ?thesis by (simp add: power2_eq_square field_simps)
qed

(* B. STECKPLATZ: Hier trägt Vertex (gemini-3.1-pro-preview) nur die konkreten Werte ein *)
definition param_1 :: real where "param_1 = 3"
definition param_2 :: real where "param_2 = 5"

(* C. AUSFÜHRUNG: KEIN 'assumes' hier! Isabelle prüft die Vorbedingungen echt nach: *)
theorem execute_task:
  shows "param_1 * param_2 \<le> ((param_1 + param_2) / 2)^2"
  unfolding param_1_def param_2_def
  by (rule am_gm_2_core) simp_all

(* Optional für konkrete Ergebnis-Rückgabe an Vertex: *)
value "((param_1 + param_2) / 2)^2"

end
