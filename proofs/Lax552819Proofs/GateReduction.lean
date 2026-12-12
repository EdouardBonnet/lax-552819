import Lax552819.SharpCore
import Lax552819.PortConstruction
import Lax552819.ListRounding
import Lax552819.GateReduction
import Mathlib.Tactic

namespace Lax552819Proofs.GateReduction

open Lax552819 Lax552819.Widths Lax552819.Algorithms Lax552819.ProjectionGames
open Lax552819.PortConstruction Lax434930.PolynomialTime Lax429075.Satisfiability

private theorem value_of_lists {g : Game} {B R : ℕ} (hB : 0 < B) (hR : 0 < R)
    (h : ListsMeet g B R) : ValueAtLeast g (B*R) := by
  classical
  let : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  let : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  obtain ⟨a, b, meets⟩ := h
  obtain ⟨i, j, count⟩ := ListRounding.round (fun e i j => g.wins (a i) (b j) e) meets
  exact ⟨a i, b j, by simpa [ListRounding.score, Game.wins] using count⟩

private theorem reduce_games {c m₀ r a b : ℕ}
    (build : ∀ m ≥ m₀, ∀ (games : Word → Game) (alphabet : ℕ), Poly id Game.bits games →
      (∀ x, (games x).leftAlphabet ≤ alphabet ∧ (games x).rightAlphabet ≤ alphabet) →
      Nonempty (PortGraphs games m r c a b))
    {m : ℕ} (hm : m₀ ≤ m) (hm' : 2 ≤ m) :
    ∃ (games : Word → Game) (f : PortGraphs games m r c a b),
      (∀ x, x ∈ SAT → Perfect (games x)) ∧
      ∀ x, x ∉ SAT → 2^(m-2) < optimum (.merge 1) (f.twin.graph x) := by
  have hB : 0 < listSize m := by
    unfold listSize labelBound; exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by positivity))
  have hR : 0 < (m-1)*listSize m := Nat.mul_pos (by omega) hB
  obtain ⟨games, alphabet, write, h⟩ := fixed_soundness _ (Nat.mul_pos hB hR)
  obtain ⟨f⟩ := build m hm games alphabet write (fun x => ⟨(h x).1, (h x).2.1⟩)
  refine ⟨games, f, fun x => (h x).2.2.1, ?_⟩
  intro x hx
  by_contra! w
  exact (h x).2.2.2 hx (value_of_lists hB hR
    (LocalTests.list_lemma _ m (labelBound m) hm' (by unfold labelBound; positivity) (f.decode x w)))

/--
---
conclusion: Lax552819.GateReduction.base
---
Use the fixed-soundness game with denominator $B(\ell B)$. The rounded lists
exclude a low-width sequence on a NO instance. The radius-one conversion
incurs an additive 2 in the bound for the other base parameter.
-/
theorem base : ∃ c m₀ : ℕ, 0 < c ∧ ∀ m ≥ m₀, ∀ q : Base,
    Reduces SAT q.parameter (c*m*2^m) (fun G => optimum q.parameter G ≤ m+c)
      (fun G => 2^(m-2) < optimum q.parameter G + 2) := by
  let c : ℕ := 90
  let m₀ : ℕ := 88
  have hc : 0<c := by decide
  have build := Lax552819.SharpCore.base_construction
  refine ⟨c+2, max 2 m₀, by omega, ?_⟩
  intro m hm q
  obtain ⟨games, f, yes, no⟩ := reduce_games build ((le_max_right ..).trans hm) ((le_max_left ..).trans hm)
  have budget : c*m*2^m ≤ (c+2)*m*2^m := by gcongr; omega
  cases q with
  | twin =>
    refine ⟨f.twin, fun x => ⟨(f.coarseTwin x).trans budget, fun hx => ?_, fun hx => ?_⟩⟩
    · exact (f.perfectTwin _ (yes x hx)).trans (by omega)
    · exact (no x hx).trans_le (Widths.conversion _)
  | mergeOne =>
    refine ⟨f.one, fun x => ⟨(f.coarseOne x).trans budget, fun hx => ?_, fun hx => ?_⟩⟩
    · rw [f.sameOne]
      have upper := f.perfectTwin _ (yes x hx)
      exact (Widths.conversion _).trans (by omega)
    · rw [f.sameOne]
      exact (no x hx).trans_le (Nat.le_add_right _ _)

/--
---
conclusion: Lax552819.GateReduction.finite_radius
---
Read the radius-$r$ schedule of the same graph, preserving the radius-one
soundness threshold obtained from the lists.
-/
theorem finite_radius (r : ℕ) (hr : 0 < r) :
    ∃ a b m₀ : ℕ, 0 < a ∧ 0 < b ∧ ∀ m ≥ m₀,
      Reduces SAT (.merge r) (2^(b*m)) (fun G => optimum (.merge r) G ≤ a*m)
        (fun G => 2^(m-2) < optimum (.merge 1) G) := by
  obtain ⟨_, m₀, _, allR⟩ := construct
  obtain ⟨a, b, ha, hb, build⟩ := allR r hr
  refine ⟨a, b, max 2 m₀, ha, hb, ?_⟩
  intro m hm
  obtain ⟨_, f, yes, no⟩ := reduce_games build ((le_max_right ..).trans hm) ((le_max_left ..).trans hm)
  exact ⟨f.radius, fun x => ⟨f.coarseRadius x, f.sameRadius x ▸ fun hx => f.perfectRadius x (yes x hx),
    f.sameRadius x ▸ no x⟩⟩

end Lax552819Proofs.GateReduction
