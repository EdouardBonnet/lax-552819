import Lax552819.PortAssembly

/-!
---
title: Polynomial contraction certificates for the assembled port graph
type: lemma
---
For a possible family of tests, choose the orders of the formula addresses
and a length for the relay paths in the explicit graph. An impossible
test gives the fixed negative output. It remains to construct the
polynomial-time certificates and bound the widths of the positive
schedules on these graphs.
-/

set_option synthInstance.maxSize 1024
namespace Lax552819.PortSchedules
open Widths ProjectionGames PortAssembly PortConstruction Lax434930.PolynomialTime Algorithms

structure Layout (g : Game) (m : ℕ) where
  order : Order g m (labelBound m)
  length : ℕ
  count : ℕ
  numbering : Vertices order length (2^m) ≃ Fin count

noncomputable def negative (m : ℕ) (hm : 3≤m) := (impossible_test m hm).choose

noncomputable def output {g : Game} {m : ℕ} (hm : 3≤m) (s : Layout g m) : Graph := by
  classical
  exact if Possible g m then PortAssembly.output s.order (by omega) s.length (2^m) s.numbering else negative m hm

axiom sound {g : Game} {m : ℕ} (hm : 3≤m) (s : Layout g m) :
    optimum (.merge 1) (output hm s) ≤2^(m-2) → LocalTests.HasLocalWitnesses g m (labelBound m)

axiom build : ∃ c m₀ : ℕ, 0<c ∧ ∀ r : ℕ, 0<r → ∃ a b : ℕ, 0<a ∧ 0<b ∧
    ∀ m ≥ m₀, ∀ hm : 3≤m, ∀ (games : Word→Game) (alphabet : ℕ), Poly id Game.bits games →
    (∀x,(games x).leftAlphabet≤alphabet ∧ (games x).rightAlphabet≤alphabet) →
    ∃ (layout : ∀ x,Layout (games x) m) (s : Schedules games m r c a b), ∀ x,s.twin.graph x=output hm (layout x)

end Lax552819.PortSchedules
