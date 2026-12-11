import Lax552819.PortAssembly

/-!
---
title: Polynomial contraction certificates for the assembled port graph
type: lemma
---
For a possible family of tests, choose the orders of the formula addresses
and a length for the relay paths in the explicit graph. An impossible
test gives the fixed negative output. The explicit polynomial-time certificate handles every game.
On perfectly labeled games the sharper sequence supplies both red-degree
and finite-radius ball bounds.
-/

set_option synthInstance.maxSize 1024
namespace Lax552819.PortSchedules
open Widths ProjectionGames PortAssembly PortConstruction Lax434930.PolynomialTime Algorithms

structure Layout (g : Game) (m : ℕ) where
  order : Order g m (labelBound m)
  length : ℕ
  count : ℕ
  numbering : Vertices order length (2^m) ≃ Fin count

noncomputable def negative (m : ℕ) := dotGraph (m+1)

noncomputable def output {g : Game} {m : ℕ} (hm : 3≤m) (s : Layout g m) : Graph := by
  classical
  exact if Possible g m then PortAssembly.output s.order (by omega) s.length (2^m) s.numbering else negative m

axiom sound {g : Game} {m : ℕ} (hm : 3≤m) (s : Layout g m) :
    optimum (.merge 1) (output hm s) ≤2^(m-2) → LocalTests.HasLocalWitnesses g m (labelBound m)

/-- A single coarse contraction is supplied in polynomial time. A perfect
labeling gives a contraction with the stated red-degree and red-ball bounds. -/
structure Contractions (games : Word→Game) (m r c a : ℕ) where
  family : Family .twin
  coarse : ∀ x, width .twin (family.sequence x) ≤ c*m*2^m
  perfect : ∀ x, Perfect (games x) → ∃ d : ℕ, ∃ s : Lax228581.TwinWidth.PartitionSequence (family.graph x).edges d,
    d≤m+c ∧ RedBallBound s r (a*m)

axiom contractions : ∃ c m₀ : ℕ, 0<c ∧ ∀ r : ℕ, 0<r → ∃ a : ℕ, 0<a ∧
    ∀ m ≥ m₀, ∀ hm : 3≤m, ∀ (games : Word→Game) (alphabet : ℕ), Poly id Game.bits games →
    (∀x,(games x).leftAlphabet≤alphabet ∧ (games x).rightAlphabet≤alphabet) →
    ∃ (layout : ∀ x,Layout (games x) m) (s : Contractions games m r c a), ∀ x,s.family.graph x=output hm (layout x)

axiom build : ∃ c m₀ : ℕ, 0<c ∧ ∀ r : ℕ, 0<r → ∃ a b : ℕ, 0<a ∧ 0<b ∧
    ∀ m ≥ m₀, ∀ hm : 3≤m, ∀ (games : Word→Game) (alphabet : ℕ), Poly id Game.bits games →
    (∀x,(games x).leftAlphabet≤alphabet ∧ (games x).rightAlphabet≤alphabet) →
    ∃ (layout : ∀ x,Layout (games x) m) (s : Schedules games m r c a b), ∀ x,s.twin.graph x=output hm (layout x)

end Lax552819.PortSchedules
