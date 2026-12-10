import Lax552819.GridLines
import Mathlib.Tactic

namespace Lax552819Proofs.GridLines

open Lax552819.GridReduction Lax552819.GridLines

private lemma card_fibers {s : ℕ} (marks : Fin s → Finset (Fin s)) :
    (Finset.univ.filter (fun c : Fin s × Fin s => c.2 ∈ marks c.1)).card = ∑ i, (marks i).card := by
  classical
  simp only [Finset.card_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_filter]
  simp

private lemma incidence_sum {s n k : ℕ} (F : Fin s → Finset (Fin n)) (bound : ∀ i, (F i).card ≤ k) :
    (∑ b, (Finset.univ.filter fun i => b ∈ F i).card) ≤ s*k := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i, (F i).card := Finset.sum_congr rfl (fun i _ => by rw [← Finset.card_filter]; simp)
    _ ≤ ∑ _i : Fin s, k := Finset.sum_le_sum fun i _ => bound i
    _ = _ := by simp

/--
---
conclusion: Lax552819.GridLines.marking
---
Each direction marks at least three quarters of all cells. Their union
has at most $s^2$ cells, so at least half are doubly marked. Count these
cells by block. A block's cells lie in the product of its marked rows
and columns. Summing row-block incidences in row order, and column-block
incidences in column order, yields the two bounds in the marking.
-/
theorem marking {s D N : ℕ} (g : Lines s D N) : Nonempty (Marking s D) := by
  classical
  let H := Finset.univ.filter (fun c : Fin s × Fin s => c.2 ∈ g.rowMarks c.1)
  let V := Finset.univ.filter (fun c : Fin s × Fin s => c.1 ∈ g.colMarks c.2)
  let B := H ∩ V
  let S (b : Fin N) := B.filter (fun c => g.block c = b)
  let R (i : Fin s) := (g.rowMarks i).image (fun j => g.block (i,j))
  let C (j : Fin s) := (g.colMarks j).image (fun i => g.block (i,j))
  let rb (b : Fin N) := Finset.univ.filter (fun i => b ∈ R i)
  let cb (b : Fin N) := Finset.univ.filter (fun j => b ∈ C j)
  have vc : V.card = ∑ j, (g.colMarks j).card := by
    simp only [V,Finset.card_filter,Fintype.sum_prod_type]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl
    intro j _; rw [← Finset.card_filter]; simp
  have dense (f : Fin s → Finset (Fin s)) (hf : ∀ i, 3*s ≤ 4*(f i).card) :
      3*s^2 ≤ 4*∑ i, (f i).card := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)
    rw [Finset.mul_sum]
    simpa [sq,Nat.mul_left_comm,Nat.mul_assoc] using h
  have hs : 3*s^2 ≤ 4*H.card := (card_fibers g.rowMarks).symm ▸ dense _ g.rowSize
  have vs : 3*s^2 ≤ 4*V.card := vc ▸ dense _ g.colSize
  have union : (H ∪ V).card ≤ s^2 := by simpa [sq] using (H ∪ V).card_le_univ
  have split := Finset.card_union_add_card_inter H V
  have partition : B.card = ∑ b, (S b).card :=
    Finset.card_eq_sum_card_fiberwise (fun c _ => Finset.mem_univ (g.block c))
  refine ⟨⟨N,fun b => (S b).card,fun b => (rb b).card,fun b => (cb b).card,?_,?_,?_,?_,?_⟩⟩
  · rw [← partition]; dsimp [B]; omega
  · intro b; exact (Finset.card_le_card (fun c hc =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hc).2⟩)).trans (g.capacity b)
  · intro b
    have sub : S b ⊆ (rb b) ×ˢ (cb b) := by
      intro c hc
      obtain ⟨hc,hb⟩ := Finset.mem_filter.mp hc
      obtain ⟨hh,hv⟩ := Finset.mem_inter.mp hc
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hb ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mp hh).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mp hv).2⟩⟩
    simpa using Finset.card_le_card sub
  · simpa [Nat.mul_left_comm,Nat.mul_assoc] using incidence_sum R g.rowParts
  · simpa [Nat.mul_left_comm,Nat.mul_assoc] using incidence_sum C g.colParts

end Lax552819Proofs.GridLines
