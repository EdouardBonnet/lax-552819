import Lax552819.CircuitAccess
import Lax552819.GridNormal
import Lax429075.Satisfiability

/-!
---
title: A gap for grouped inputs of a monotone circuit
type: lemma
---
Let $n$ count the variables of the normalized formula and choose a positive
integer $p$. The circuit has $n q$ lists of length $q=O(np)$ and size
$O(n^7p^6)$. A satisfiable formula needs only 1 entry per list. Otherwise
every accepted assignment has more than $p$ entries in some list and
more than $pq$ entries in total.
-/

namespace Lax552819.Grouped
open MCP Algorithms CircuitAccess GridNormal Lax434930.PolynomialTime Lax429075.Satisfiability

structure Bounds (C : Circuit) (n p : ℕ) (yes : Prop) : Prop where
  width : C.arity ≤ 16*n*p
  count : C.lists = n*C.arity
  inputs : C.inputs ≤ 2^8*n^3*p^2
  size : C.size ≤ 2^28*n^7*p^6
  sat : yes → ∃ X, C.Accepts X ∧ ∀ i, (X i).card = 1
  unsat : ¬yes → ∀ X, C.Accepts X → (∃ i, p < (X i).card) ∧ C.arity*p < C.cost X

axiom grouped (p : Word → ℕ) (hp : ∀ x, 0 < p x) (time : Time p) :
  ∃ C : Word → Circuit, Regular C ∧ Poly id Circuit.bits C ∧
    ∀ x, Bounds (C x) (nvars x) (p x) (x ∈ SAT)

end Lax552819.Grouped
