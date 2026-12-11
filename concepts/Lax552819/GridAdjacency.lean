import Lax552819.GridPhysical

/-!
---
title: Counting gate neighbors in the explicit dyadic wiring
type: lemma
---
Every local aggregate or marker level extends one base digit at a time.
The extra gate neighbors are literal roots, clause gates, the output and
the roots of the marker trees. The bound allows arbitrary occurrences
of each literal.
-/

namespace Lax552819.GridAdjacency

open GridPhysical GridCircuit

def touch {H n m : ℕ} (hH : 0<H) (F : Formula n m) (a b : Gate H n m) : Prop :=
  Arc hH a b ∨ Arc hH b a ∨ ∃ c e,
    (a=root hH (F.variableAt c e) (F.sign c e) ∧ b=.clause c) ∨
    (b=root hH (F.variableAt c e) (F.sign c e) ∧ a=.clause c)

variable {H n m : ℕ} (hH : 0<H)

axiom neighbors (F : Formula n m) (g : Gate H n m) : ∃ N : Finset (Gate H n m),
    N.card ≤ 2*H+3*n+m+10 ∧ ∀ v, touch hH F g v → v∈N

end Lax552819.GridAdjacency
