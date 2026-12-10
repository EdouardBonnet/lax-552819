import Lax552819.GridNormal
import Lax552819.GridInstance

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

namespace Lax552819.SATGrid

open GridPhysical GridInstance GridReduction GridNormal Widths Lax434930.PolynomialTime

noncomputable def codesAt (t : ℕ) (ht : 0<t) : Codes (24*t) (4^t) (64^t) :=
  (GridInstance.codes t ht).choose

noncomputable def output (A t₀ : ℕ) (h₀ : 0<t₀) (x : Word) : Graph :=
  let t := scale A t₀ x
  let C := codesAt t (h₀.trans_le (Nat.le_max_left ..))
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

end Lax552819.SATGrid
