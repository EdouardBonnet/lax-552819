import Lax552819.GridSnapshot
import Lax552819.TupleCycles
import Mathlib.InformationTheory.Hamming

/-!
---
title: Extracting marked cells from the eight line tests
type: lemma
---
The segment-to-test and segment-to-cell incidence rules imply that a
touched row marks at least three quarters of its cells in a bounded
number of parts. The same result applies to a column.
-/

namespace Lax552819.LineGadgets

open Widths TupleCycles GridSnapshot

/-- The incidence rules for one row or column, with $g$ intervals
of $h$ cells and $8$ test gates. -/
structure Line (G : Graph) (g h k q : ℕ) (hk : 0 < k) where
  order : Fin ((4*k)^8) ≃ Tuple (4*k)
  word : Fin q → Fin (4*k) → Bool
  segment : Fin g → Fin G.n
  cell : Fin g × Fin h → Fin G.n
  test : Fin 8 → Fin q → Fin G.n
  separated : ∀ a b, a ≠ b → k ≤ hammingDist (word a) (word b)
  testAdj : ∀ e a i, G.edges.Adj (test e a) (segment i) ↔
    word a (cycle (Nat.mul_pos (by decide) hk) order i.val e) = true
  cellAdj : ∀ i j v, G.edges.Adj (segment i) (cell (j,v)) ↔ i = j

axiom mark_line {G : Graph} {D g h k q : ℕ} {hk : 0 < k} (H : Snapshot G D)
    (L : Line G g h k q hk)
    (ineq : 49152*g + 524288*(D+1) + 58975*(4*k)^8 ≤ 58975*g)
    (hit : ∀ e, ∃ a b, a ≠ b ∧ H.color (L.test e a) = H.color (L.test e b)) :
    ∃ U : Finset (Fin g × Fin h), 3*(g*h) ≤ 4*U.card ∧
      (U.image (H.color ∘ L.cell)).card ≤ 8*(D+1)^2

end Lax552819.LineGadgets
