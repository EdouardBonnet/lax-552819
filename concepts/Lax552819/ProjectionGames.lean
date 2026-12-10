import Lax552819.Algorithms
import Lax429075.Satisfiability

/-!
---
title: Fixed-soundness projection games
type: theorem
---
For every fixed positive soundness bound there is a polynomial-time reduction
from SAT to finite bipartite projection games. Perfect completeness holds,
the two alphabets have bounded size, and NO games have value strictly below
the given bound. This is the fixed-parameter specialization of Theorem 6.2 of
Dinur and Steurer. Edge indices allow repeated pairs of endpoints.
-/

namespace Lax552819.ProjectionGames

open Lax434930.PolynomialTime Lax429075.Encoding Lax429075.Satisfiability Algorithms

structure Game where
  leftSize : ℕ
  rightSize : ℕ
  edgeCount : ℕ
  leftAlphabet : ℕ
  rightAlphabet : ℕ
  edges_pos : 0 < edgeCount
  left_pos : 0 < leftAlphabet
  right_pos : 0 < rightAlphabet
  left : Fin edgeCount → Fin leftSize
  right : Fin edgeCount → Fin rightSize
  project : Fin edgeCount → Fin leftAlphabet → Fin rightAlphabet

abbrev LeftLabels (g : Game) := Fin g.leftSize → Fin g.leftAlphabet
abbrev RightLabels (g : Game) := Fin g.rightSize → Fin g.rightAlphabet

def Game.wins (g : Game) (a : LeftLabels g) (b : RightLabels g) (e : Fin g.edgeCount) : Prop :=
  g.project e (a (g.left e)) = b (g.right e)

def Perfect (g : Game) : Prop := ∃ a b, ∀ e, g.wins a b e

def ValueAtLeast (g : Game) (den : ℕ) : Prop := by
  classical
  exact ∃ (a : LeftLabels g) (b : RightLabels g),
    g.edgeCount ≤ den * (Finset.univ.filter fun e => g.wins a b e).card

def Game.bits (g : Game) : Word :=
  encodeNat g.leftSize ++ encodeNat g.rightSize ++ encodeNat g.leftAlphabet ++ encodeNat g.rightAlphabet ++
  encodeNat g.edgeCount ++ (List.ofFn fun e => encodeNat (g.left e).val ++ encodeNat (g.right e).val ++
    (List.ofFn fun i => encodeNat (g.project e i).val).flatten).flatten

/-- The two global lists can be indexed with repetitions to give each variable the same list size. -/
def ListsMeet (g : Game) (B R : ℕ) : Prop :=
  ∃ (a : Fin B → LeftLabels g) (b : Fin R → RightLabels g),
    ∀ e, ∃ i j, g.wins (a i) (b j) e

axiom fixed_soundness (den : ℕ) (hden : 0 < den) :
  ∃ (family : Word → Game) (alphabet : ℕ), Poly id Game.bits family ∧ ∀ x,
    (family x).leftAlphabet ≤ alphabet ∧ (family x).rightAlphabet ≤ alphabet ∧
    (x ∈ SAT → Perfect (family x)) ∧ (x ∉ SAT → ¬ValueAtLeast (family x) den)

end Lax552819.ProjectionGames
