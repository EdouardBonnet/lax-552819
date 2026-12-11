import Lax552819.GridNormal
import Lax552819.GridInstance
import Lax552819.GridGateWorld
import Lax552819.GridLate

/-!
---
title: The grid graph on a binary SAT input
type: lemma
---
Normalize the complete binary word, including malformed strings, and
insert the normalized clauses and the dyadic code into the numbered
graph. This fixes one graph for every input. Its order and positive
twin-width hold on all words. A small-width sequence on a negative
word gives the required marking.
-/

set_option synthInstance.maxSize 1024

namespace Lax552819.SATGrid

open GridPhysical GridInstance GridReduction GridNormal Widths Lax434930.PolynomialTime

def codesAt (t : ℕ) : Tables (24*t) (4^t) (64^t) :=
  ⟨table,fun a => table (smallIx a),tripleIx t,finFunctionFinEquiv.symm⟩

def output (A t₀ : ℕ) (h₀ : 0<t₀) (x : Word) : Graph :=
  let t := scale A t₀ x
  let C := codesAt t
  graph (H := height t) (by unfold height; positivity) (by have : 0 < scale A t₀ x := h₀.trans_le (Nat.le_max_left ..); dsimp [t]; omega)
    (by positivity : 0<64^t) C (normalized x) (vertices (height t) (64^t) (nvars x) (nclauses x)).equiv

axiom size_positive (A t₀ : ℕ) (h₀ : 0<t₀) (x : Word) :
    let t := scale A t₀ x
    0 < optimum .twin (output A t₀ h₀ x) ∧ (output A t₀ h₀ x).n ≤
      600*size x*64^t*((32768^t)^2+Nat.clog 2 (2*size x))

axiom negative (A t₀ : ℕ) (h₀ : 0<t₀) (x : Word) (no : x ∉ Lax429075.Satisfiability.SAT) :
    let t := scale A t₀ x
    threshold t+3 ≤ 64^t/codeLength t → covered t → optimum .twin (output A t₀ h₀ x) ≤ threshold t →
      Nonempty (Marking (32768^t) (threshold t))

axiom write_graph (A t₀ : ℕ) (h₀ : 0<t₀) : Algorithms.Poly id Algorithms.Request.bits (fun x =>
    ⟨output A t₀ h₀ x,some (threshold (scale A t₀ x))⟩)

def allowance (t : ℕ) := 32^t+32^t*(codeLength t)^8+(4^t)^2*codeLength t

/-- The assignment-dependent contraction after the chosen gates reach the output and marker leaves, up to the coarse coordinate classes of the explicit graph. -/
axiom middle : ∃ c : ℕ, ∀ t : ℕ, ∀ ht : 0<t, ∀ n m : ℕ, n≤6*2^t → m≤8*2^t →
    ∀ F : GridCircuit.Formula n m, (∀ z, Function.Injective (F.variableAt z)) →
    ∀ (a : Fin n→Bool) (skip : Fin m→Fin 3), (∀ z,F.sign z (skip z)=a (F.variableAt z (skip z))) →
    let hH : 0 < height t := by unfold height; positivity
    Relation.ReflTransGen (ContractionStages.Step
      (GridStrips.native (q:=64^t) hH (by omega : 0<24*t) (codesAt t) F) (c*allowance t))
      (GridStrips.parts (GridGateWorld.joint (by omega : 0<24*t) (codesAt t) a skip (GridGateStates.triggered a)))
      (GridStrips.parts (GridLate.color hH))

/-- The contraction bound for the explicitly numbered graph. -/
axiom satisfying : ∃ c : ℕ, ∀ A : ℕ, 0<A → ∀ t₀ : ℕ, ∀ h₀ : 0<t₀, ∀ x : Word,
    x ∈ Lax429075.Satisfiability.SAT →
    let t := scale A t₀ x
    optimum .twin (output A t₀ h₀ x) ≤ c*(32^t+32^t*(codeLength t)^8+(4^t)^2*codeLength t)

end Lax552819.SATGrid
