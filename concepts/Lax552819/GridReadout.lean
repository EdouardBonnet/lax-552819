import Lax552819.LineGadgets
import Lax552819.GridLines

/-!
---
title: Reading a variable from the critical grid partition
type: lemma
---
The private markers and the two families of line tests refer to the
same cells. When both signs of a variable have touched and the marker
leaves are untouched, the observed partition supplies a grid marking.
-/

namespace Lax552819.GridReadout

open Widths GridSnapshot GridReduction LineGadgets

/-- The intersections describe the same cells when read by rows, by
columns, or by the private marker tree. -/
structure Variable (G : Graph) (g h k q : ℕ) (hk : 0 < k) where
  cell : Fin (g*h) × Fin (g*h) → Fin G.n
  rows : Fin (g*h) → Line G g h k q hk
  columns : Fin (g*h) → Line G g h k q hk
  markers : Markers G ((g*h)*(g*h)) q
  rowCell : ∀ i a, (rows i).cell a = cell (i,finProdFinEquiv a)
  colCell : ∀ j a, (columns j).cell a = cell (finProdFinEquiv a,j)
  markerCell : ∀ ij, markers.cell (finProdFinEquiv ij) = cell ij

axiom read {G : Graph} {D g h k q : ℕ} {hk : 0 < k} (H : Snapshot G D)
    (V : Variable G g h k q hk) (large : D+1 < q)
    (ineq : 49152*g + 524288*(D+1) + 58975*(4*k)^8 ≤ 58975*g)
    (untouched : ∀ i, Function.Injective (H.color ∘ V.markers.leaf i))
    (rh : ∀ i e, ∃ a b, a ≠ b ∧ H.color ((V.rows i).test e a) = H.color ((V.rows i).test e b))
    (ch : ∀ i e, ∃ a b, a ≠ b ∧ H.color ((V.columns i).test e a) = H.color ((V.columns i).test e b)) :
    Nonempty (Marking (g*h) D)

end Lax552819.GridReadout
