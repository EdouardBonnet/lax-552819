import Lax552819.LineGadgets
import Mathlib.Tactic

namespace Lax552819Proofs.LineGadgets

open Lax552819.Widths Lax552819.GridSnapshot Lax552819.LineGadgets Lax552819.TupleCycles

/--
---
conclusion: Lax552819.LineGadgets.mark_line
---
Choose two coalesced states in each of the eight tests. Every matching
interval index lies in one of their closed red neighborhoods. Discard
the at most one isolated segment per contributing block. Each remaining
segment has a companion in that block whose cell neighborhood is
disjoint. Its marked cells therefore occupy at most $8(D+1)^2$ blocks.
-/
theorem mark_line {G : Graph} {D g h k q : ℕ} {hk : 0 < k} (H : Snapshot G D)
    (L : Line G g h k q hk)
    (ineq : 49152*g + 524288*(D+1) + 58975*(4*k)^8 ≤ 58975*g)
    (hit : ∀ e, ∃ a b, a ≠ b ∧ H.color (L.test e a) = H.color (L.test e b)) :
    ∃ U : Finset (Fin g × Fin h), 3*(g*h) ≤ 4*U.card ∧
      (U.image (H.color ∘ L.cell)).card ≤ 8*(D+1)^2 := by
  classical
  choose a b diff same using hit
  let J (e : Fin 8) := Finset.univ.filter (fun i => L.word (a e) i ≠ L.word (b e) i)
  let E := Finset.univ.filter (fun i : Fin g => ∃ e,
    cycle (Nat.mul_pos (by decide) hk) L.order i.val e ∈ J e)
  have cover : 58975*g ≤ 65536*E.card + 58975*(4*k)^8 :=
    coverage k g hk L.order J (fun e => L.separated _ _ (diff e))
  let C := Finset.univ.biUnion (fun e : Fin 8 => H.contacts (H.color (L.test e (a e))))
  let color (i : Fin g) := H.color (L.segment i)
  have cap : C.card ≤ 8*(D+1) := by
    simpa [C] using Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin 8))
      (fun e => H.contacts (H.color (L.test e (a e)))) (D+1) (fun e _ => H.bound _)
  have contact {i} (hi : i ∈ E) : color i ∈ C := by
    obtain ⟨e,he⟩ := (Finset.mem_filter.mp hi).2
    apply Finset.mem_biUnion.mpr
    refine ⟨e,Finset.mem_univ _,H.mixed (same e) ?_⟩
    rw [L.testAdj,L.testAdj]
    simpa using (Finset.mem_filter.mp he).2
  let keep := E.filter fun i => ∃ j ∈ E, color j = color i ∧ j ≠ i
  let lost := E \ keep
  have cost : lost.card ≤ C.card := by
    apply Finset.card_le_card_of_injOn color
    · intro i hi; exact contact (Finset.mem_sdiff.mp hi).1
    · intro i hi j hj eq; by_contra ne
      obtain ⟨hi,alone⟩ := Finset.mem_sdiff.mp hi
      exact alone (Finset.mem_filter.mpr ⟨hi,⟨j,(Finset.mem_sdiff.mp hj).1,eq.symm,Ne.symm ne⟩⟩)
  have balance : lost.card + keep.card = E.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
  have density : 3*g ≤ 4*keep.card := by omega
  let U := keep ×ˢ (Finset.univ : Finset (Fin h))
  refine ⟨U,?_,?_⟩
  · simpa [U,Nat.mul_assoc] using Nat.mul_le_mul_right h density
  · have sub : U.image (H.color ∘ L.cell) ⊆ C.biUnion H.contacts := by
      intro x hx
      obtain ⟨⟨i,v⟩,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨ei,j,_,ji,ne⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hi).1
      exact Finset.mem_biUnion.mpr ⟨color i,contact ei,H.mixed ji.symm (by simp [L.cellAdj,ne])⟩
    calc
      _ ≤ (C.biUnion H.contacts).card := Finset.card_le_card sub
      _ ≤ C.card*(D+1) := Finset.card_biUnion_le_card_mul C H.contacts _ (fun c _ => H.bound c)
      _ ≤ 8*(D+1)^2 := by simpa [sq,Nat.mul_assoc] using Nat.mul_le_mul_right (D+1) cap

end Lax552819Proofs.LineGadgets
