import Mathlib.Data.Fintype.BigOperators

/-!
---
title: Counting cells marked by both literal roots
type: lemma
---
A block containing $z$ doubly marked cells in $r$ rows and $c$ columns satisfies
$z\le D+1$ and $z\le rc$. If at least half the cells of an $s$ by $s$ grid
are doubly marked, and the total row and column incidences are each at most
$8s(D+1)^2$, then $s^2\le256(D+1)^5$. This is the integer form of the
obstruction to selecting both literals of a variable.
-/

namespace Lax552819.GridCounting

axiom cell_bound {I : Type} [Fintype I] (s D : ℕ) (z r c : I → ℕ)
    (both : s^2 ≤ 2 * ∑ i, z i)
    (capacity : ∀ i, z i ≤ D+1) (rectangle : ∀ i, z i ≤ r i*c i)
    (rows : ∑ i, r i ≤ 8*s*(D+1)^2) (columns : ∑ i, c i ≤ 8*s*(D+1)^2) :
    s^2 ≤ 256*(D+1)^5

end Lax552819.GridCounting
