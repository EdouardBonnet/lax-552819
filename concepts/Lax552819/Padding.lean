import Lax552819.Algorithms

/-!
---
title: Exact-width padding by disjoint union
type: lemma
---
For either base parameter there is a fixed graph of each positive width $k$.
Adjoining it to a polynomially generated family replaces the optimum by its
maximum with $k$. The two component certificates concatenate with the same
maximum bound. The padding graph and its sequence may be precomputed for $k$.
-/

namespace Lax552819.Padding

open Widths Algorithms

/-- Each positive integer is attained by a finite nonempty graph. -/
axiom exact_width (q : Base) (k : ℕ) (hk : 0 < k) :
  ∃ G : Graph, optimum q.parameter G = k

axiom pad (q : Base) (k : ℕ) (hk : 0 < k) (f : Family q.parameter) :
  ∃ g : Family q.parameter, ∀ x,
    optimum q.parameter (g.graph x) = max k (optimum q.parameter (f.graph x)) ∧
    width q.parameter (g.sequence x) ≤ max k (width q.parameter (f.sequence x))

end Lax552819.Padding
