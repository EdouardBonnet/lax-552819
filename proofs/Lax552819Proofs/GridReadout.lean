import Lax552819.GridReadout
import Mathlib.Tactic

namespace Lax552819Proofs.GridReadout

open Lax552819.Widths Lax552819.GridReduction Lax552819.GridLines Lax552819.GridSnapshot
open Lax552819.LineGadgets Lax552819.GridReadout

private theorem transport {g h c D : ℕ} (s : Fin g × Fin h → Fin c) (f : Fin (g*h) → Fin c)
    (equal : ∀ i, s i = f (finProdFinEquiv i)) (U : Finset (Fin g × Fin h))
    (dense : 3*(g*h) ≤ 4*U.card) (few : (U.image s).card ≤ 8*(D+1)^2) :
    ∃ W : Finset (Fin (g*h)), 3*(g*h) ≤ 4*W.card ∧ (W.image f).card ≤ 8*(D+1)^2 := by
  classical
  refine ⟨U.image finProdFinEquiv,by simpa [Finset.card_image_of_injective _ finProdFinEquiv.injective] using dense,?_⟩
  rw [Finset.image_image,← show s = f ∘ finProdFinEquiv from funext equal]
  exact few

/--
---
conclusion: Lax552819.GridReadout.read
---
Read a single variable at the critical partition. All row and column
tests have touched, and every private marker leaf is untouched. Number
the cells in interval order, transport the line bounds into the common
square, bound the cells per block by their private markers, and count
the resulting intersection.
-/
theorem read {G : Graph} {D g h k q : ℕ} {hk : 0 < k} (H : Snapshot G D)
    (V : Variable G g h k q hk) (large : D+1 < q)
    (ineq : 49152*g + 524288*(D+1) + 58975*(4*k)^8 ≤ 58975*g)
    (untouched : ∀ i, Function.Injective (H.color ∘ V.markers.leaf i))
    (rh : ∀ i e, ∃ a b, a ≠ b ∧ H.color ((V.rows i).test e a) = H.color ((V.rows i).test e b))
    (ch : ∀ i e, ∃ a b, a ≠ b ∧ H.color ((V.columns i).test e a) = H.color ((V.columns i).test e b)) :
    Nonempty (Marking (g*h) D) := by
  classical
  let block := H.color ∘ V.cell
  have r (i : Fin (g*h)) : ∃ U : Finset (Fin (g*h)), 3*(g*h) ≤ 4*U.card ∧
      (U.image (fun j => block (i,j))).card ≤ 8*(D+1)^2 := by
    obtain ⟨U,dense,few⟩ := mark_line H (V.rows i) ineq (rh i)
    exact transport _ _ (fun a => congrArg H.color (V.rowCell i a)) U dense few
  have col (j : Fin (g*h)) : ∃ U : Finset (Fin (g*h)), 3*(g*h) ≤ 4*U.card ∧
      (U.image (fun i => block (i,j))).card ≤ 8*(D+1)^2 := by
    obtain ⟨U,dense,few⟩ := mark_line H (V.columns j) ineq (ch j)
    exact transport _ _ (fun a => congrArg H.color (V.colCell j a)) U dense few
  choose R rd rf using r
  choose C cd cf using col
  apply marking (N := H.count)
  refine ⟨block,R,C,rd,cd,rf,cf,?_⟩
  intro b
  have cap := cell_capacity H V.markers large untouched b
  apply le_trans _ cap
  apply Finset.card_le_card_of_injOn finProdFinEquiv
  · intro ij hij
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [V.markerCell]; exact (Finset.mem_filter.mp hij).2⟩
  · exact finProdFinEquiv.injective.injOn

end Lax552819Proofs.GridReadout
