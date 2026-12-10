import Lax552819.Algorithms
import Lax429075.Satisfiability

/-!
---
title: Projection-game gates and the width of their schedules
type: lemma
---
With $m$ input ports the banks have $2^m$ states. The first-touch argument
gives radius-one width greater than $2^{m-2}$ on negative instances. A
satisfying labeling supplies a contraction sequence of width $m+O(1)$, or a
radius-$r$ construction sequence of width $O_r(m)$. Forcing the final gate
supplies a polynomially writable certificate on both kinds of input.
-/

namespace Lax552819.GateReduction

open Widths Algorithms Lax429075.Satisfiability

/-- The additive 2 on the negative side allows conversion to twin-width. -/
axiom base : ∃ c m₀ : ℕ, 0 < c ∧ ∀ m ≥ m₀, ∀ q : Base,
  Reduces SAT q.parameter (c*m*2^m)
    (fun G => optimum q.parameter G ≤ m+c)
    (fun G => 2^(m-2) < optimum q.parameter G + 2)

axiom finite_radius (r : ℕ) (hr : 0 < r) :
  ∃ a b m₀ : ℕ, 0 < a ∧ 0 < b ∧ ∀ m ≥ m₀,
    Reduces SAT (.merge r) (2^(b*m))
      (fun G => optimum (.merge r) G ≤ a*m)
      (fun G => 2^(m-2) < optimum (.merge 1) G)

end Lax552819.GateReduction
