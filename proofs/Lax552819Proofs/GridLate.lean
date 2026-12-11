import Lax552819.GridGeometry
import Mathlib.Tactic

namespace Lax552819Proofs.GridLate

open Lax552819.GridPhysical Lax552819.GridStrips Lax552819.GridCircuit Lax552819.GridLate Lax552819.GridCoordinates
open Lax552819.ContractionStages

open Lax552819.GridGeometry
variable {H q n m k p : ℕ} (hH : 0<H)

theorem visible_mask (s : Shape) : mask s ⊆ footprint s := by
  intro j hj
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have bound := (Finset.mem_filter.mp hj).2
  obtain ⟨a,i⟩ := j
  cases s <;> simp [keep,span] at bound ⊢ <;> (try split_ifs at * <;> simp_all)
  all_goals omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private theorem masks : ∀ a b : Shape, permitted a b=true →
    (mask b ⊆ mask a ∨ mask a ⊆ mask b) ∧ (mask b \ mask a).card ≤ 1 ∧ (mask a \ mask b).card ≤ 1 := by
  decide

private theorem unordered (hk : 0<k) (C : Tables k p q) (F : Formula n m)
    {u v : V H q n m} (e : (native hH hk C F).Adj u v) :
    let a := (tag u).2.1
    let b := (tag v).2.1
    (mask b ⊆ mask a ∨ mask a ⊆ mask b) ∧ (mask b \ mask a).card ≤ 1 ∧
    ((tag u).1=(tag v).1 ∨ mask a=∅ ∧ mask b=∅) ∧
    ∀ z∈mask a,z∈mask b → digits hH u z=digits hH v z := by
  obtain ⟨order,owner,pos⟩ := Lax552819.GridGeometry.across hH hk C F e
  have empty {s : Shape} (eq : footprint s=∅) : mask s=∅ := Finset.subset_empty.mp (eq ▸ visible_mask s)
  have oe : (tag u).1=(tag v).1 ∨ mask (tag u).2.1=∅ ∧ mask (tag v).2.1=∅ := owner.imp_right (fun h => ⟨empty h.1,empty h.2⟩)
  have same := fun z (hu : z∈mask (tag u).2.1) (hv : z∈mask (tag v).2.1) =>
    pos z (visible_mask _ hu) (visible_mask _ hv)
  rcases order with forward|back
  · have cap := masks _ _ forward
    exact ⟨cap.1,cap.2.1,oe,same⟩
  · have cap := masks _ _ back
    exact ⟨cap.1.symm,cap.2.2,oe,same⟩

noncomputable def nearby (hk : 0<k) (C : Tables k p q) (F : Formula n m) (a : Label n m) :=
  by classical
     exact Finset.univ.filter fun b : Label n m =>
       ∃ u v : V H q n m, tag u=a ∧ tag v=b ∧ (native hH hk C F).Adj u v

private theorem last_field (v : V H q n m) (pos : (footprint (tag v).2.1).Nonempty) : (tag v).2.2=none := by
  cases v with
  | state g u =>
    cases g <;> first | rfl | exact (by simp [tag,footprint,span] at pos)
  | _ => rfl

theorem pool (hk : 0<k) (C : Tables k p q) (F : Formula n m) (a : Label n m) (T : Shape→Finset Digit) (subMask : ∀ s,T s ⊆ footprint s) :
    (∑ b∈nearby hH hk C F a, if (T b.2.1).Nonempty then H else 1) ≤ cost H n m := by
  classical
  let S := nearby hH hk C F a
  let P := S.filter fun b => (T b.2.1).Nonempty
  have sub : P ⊆ Finset.univ.image (fun s : Shape => (a.1,s,none) : Shape → Label n m) := by
    intro b hb
    obtain ⟨hs,pos⟩ := Finset.mem_filter.mp hb
    obtain ⟨u,v,ha,eb,edge⟩ := (Finset.mem_filter.mp hs).2
    have nz : (footprint (tag v).2.1).Nonempty := (eb ▸ pos : (T (tag v).2.1).Nonempty).mono (subMask _)
    have owner := (Lax552819.GridGeometry.across hH hk C F edge).2.1.resolve_right (fun z => nz.ne_empty z.2)
    refine Finset.mem_image.mpr ⟨b.2.1,Finset.mem_univ _,?_⟩
    rw [←ha,←eb,owner,← last_field v nz]
  have sizeP : P.card ≤ Fintype.card Shape := (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))
  have sizeS : S.card ≤ (n+1)*Fintype.card Shape*(m+1) :=
    (Finset.card_le_univ S).trans_eq (by simp [Label,Nat.mul_assoc])
  calc
    _ ≤ ∑ b∈S, (1+(if (T b.2.1).Nonempty then H else 0)) := by
      apply Finset.sum_le_sum; intro b _; split <;> simp_all
    _ = S.card + P.card*H := by rw [Finset.sum_add_distrib]; simp [P,Finset.sum_ite]
    _ ≤ (n+1)*Fintype.card Shape*(m+1)+Fintype.card Shape*H := Nat.add_le_add sizeS (Nat.mul_le_mul_right _ sizeP)
    _ = cost H n m := by unfold cost; ring

/--
---
conclusion: Lax552819.GridLate.fold
---
For all 10 directed adjacency families, the endpoints agree on every common displayed digit. The masks of neighboring labels are nested and differ by at most 1 digit. Only labels of the same variable can contribute a nonempty neighboring mask. Thus these labels contribute at most the radix times the number of shapes; empty labels contribute at most the total number of labels. Apply coordinate contraction.
-/
theorem fold (hk : 0<k) (C : Tables k p q) (F : Formula n m) :
    Relation.ReflTransGen (Step (native hH hk C F) (2*cost H n m+1))
      (parts (Lax552819.GridLate.color (q:=q) (n:=n) (m:=m) hH)) (parts tag) := by
  classical
  let chart : Chart (I:=Digit) (B:=Label n m) (native hH hk C F) H :=
    { label := tag, digits := digits hH, mask := fun a => mask a.2.1, near := nearby hH hk C F,
      labelAdj := fun u v e => Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,v,rfl,rfl,e⟩,
      matchAdj := fun u v e => (unordered hH hk C F e).2.2.2 }
  apply Lax552819.GridCoordinates.collapse chart hH (cost H n m) _ _ (fun b => pool hH hk C F b mask visible_mask)
  · intro a b hb
    obtain ⟨u,v,rfl,rfl,e⟩ := (Finset.mem_filter.mp hb).2
    exact (unordered hH hk C F e).1
  · intro a b hb
    obtain ⟨u,v,rfl,rfl,e⟩ := (Finset.mem_filter.mp hb).2
    exact (unordered hH hk C F e).2.1

end Lax552819Proofs.GridLate
