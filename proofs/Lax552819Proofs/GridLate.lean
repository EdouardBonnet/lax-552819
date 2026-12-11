import Lax552819.GridLate
import Mathlib.Tactic

namespace Lax552819Proofs.GridLate

open Lax552819.GridPhysical Lax552819.GridStrips Lax552819.GridCircuit Lax552819.GridLate Lax552819.GridCoordinates
open Lax552819.ContractionStages

private def permitted : Shape → Shape → Bool
  | .test b _,.aggregate c d => b=c ∧ d.val=0
  | .aggregate b d,.aggregate c e => b=c ∧ d.val+1=e.val
  | .aggregate _ d,.clause => d.val=3
  | .clause,.output => true
  | .output,.tree d => d.val=0
  | .tree d,.tree e => d.val+1=e.val
  | .test b _,.segment c => b=c
  | .cell,.segment _ | .cell,.marker => true
  | .marker,.tree d => d.val=6
  | _,_ => false

variable {H q n m k p : ℕ} (hH : 0<H)
private def agrees (u : V H q n m) (loc : Bool→ℕ) :=
  ∀ b (i : Fin 3), i.val < keep (tag u).2.1 b →
    digits hH u (b,i)=readDigit hH i (loc b,0)

private def good (u v : V H q n m) :=
  permitted (tag u).2.1 (tag v).2.1=true ∧
  ((tag u).1=(tag v).1 ∨ mask (tag u).2.1=∅ ∧ mask (tag v).2.1=∅) ∧
  ∀ z∈mask (tag u).2.1, z∈mask (tag v).2.1 → digits hH u z=digits hH v z

private theorem localEdge {u v : V H q n m} {loc : Bool→ℕ}
    (h : permitted (tag u).2.1 (tag v).2.1=true) (same : (tag u).1=(tag v).1)
    (a : agrees hH u loc) (b : agrees hH v loc) : good hH u v :=
  ⟨h,.inl same,fun z hz hv => (a z.1 z.2 (Finset.mem_filter.mp hz).2).trans (b z.1 z.2 (Finset.mem_filter.mp hv).2).symm⟩

private theorem emptyEdge {u v : V H q n m}
    (h : permitted (tag u).2.1 (tag v).2.1=true) (mu : mask (tag u).2.1=∅) (mv : mask (tag v).2.1=∅) : good hH u v :=
  ⟨h,.inr ⟨mu,mv⟩,fun _ h _ => (Finset.notMem_empty _ (mu ▸ h)).elim⟩

private theorem prefix_digit (j : Fin 3) (r v : ℕ) (small : j.val+r<3) :
    readDigit hH j (v/H^r,r)=readDigit hH j (v,0) := by
  apply Fin.ext
  simp only [readDigit,Nat.sub_zero,Nat.div_div_eq_div_mul,←pow_add]
  rw [show r+(2-j.val-r)=2-j.val by omega]

private theorem agg_location (x : Fin n) (b : Bool) (i : Fin (side H)) (d : Fin 4) (u : Fin q) :
    agrees hH (.state (agg (m:=m) hH x b i d) u) (fun _ => i.val) := by
  intro f j hj
  change j.val < (if b=f then min 2 (3-d.val) else 0) at hj
  by_cases bf : b=f
  · simp [bf] at hj
    by_cases last : d.val=3
    · omega
    · change readDigit hH j ((if d.val=3 then first hH else quotient i (H^d.val)).val,d.val) = _
      rw [if_neg last]; apply prefix_digit; omega
  · simp [bf] at hj

private theorem tree_location (x : Fin n) (i j : Fin (side H)) (d : Fin 7) (u : Fin q) :
    agrees hH (.state (markerNode (m:=m) x (i,j) d) u) (fun b => if b then i.val else j.val) := by
  intro axis z hz
  change z.val < min 2 (3 - shift d axis) at hz
  cases axis <;> apply prefix_digit <;> simp [shift] at hz ⊢ <;> omega

private theorem arc_law {a b : Gate H n m} (edge : Arc hH a b) (u v : Fin q) :
    good hH (.state a u) (.state b v) := by
  cases edge with
  | test x b i e => exact localEdge hH (by simp [tag,agg,permitted]) rfl (fun _ _ _ => rfl) (agg_location hH x b i 0 v)
  | up x b i d => exact localEdge hH (by simp [tag,agg,permitted]) rfl (agg_location hH x b i _ u) (agg_location hH x b i _ v)
  | output c => exact emptyEdge hH rfl (by change mask .clause=∅; decide) (by change mask .output=∅; decide)
  | tree x ij => exact emptyEdge hH rfl (by change mask .output=∅; decide) (by change mask (.tree 0)=∅; decide)
  | down x ij d => exact localEdge hH (by simp [tag,markerNode,permitted]) rfl (tree_location hH x ij.1 ij.2 _ u) (tree_location hH x ij.1 ij.2 _ v)

private theorem root_clause (x : Fin n) (b : Bool) (c : Fin m) (u v : Fin q) :
    good hH (.state (root hH x b) u) (.state (.clause c) v) := by
  apply emptyEdge hH rfl _ (by change mask .clause=∅; decide)
  cases b <;> simp only [tag,root] <;> decide

private theorem cell_segment (x : Fin n) (i j : Fin (side H)) (b : Bool) :
    good hH (m:=m) (q:=q) (.cell x i j) (if b then .segment x true i (intervalOf j) else .segment x false j (intervalOf i)) := by
  cases b <;> refine localEdge (loc:=fun c => if c then i.val else j.val) hH ?_ ?_ ?_ ?_
  all_goals first | rfl | exact fun _ _ _ => rfl | (intro axis z hz; cases axis <;> first | rfl | (change z.val < 1 at hz; first | (change readDigit hH z (i.val/H,1) = readDigit hH z (i.val,0); simpa only [pow_one] using prefix_digit hH z 1 i.val (by omega)) | (change readDigit hH z (j.val/H,1) = readDigit hH z (j.val,0); simpa only [pow_one] using prefix_digit hH z 1 j.val (by omega))))

private theorem test_segment (x : Fin n) (b : Bool) (i : Fin (side H)) (e : Fin 8) (r : Fin (groups H)) (u : Fin q) :
    good hH (m:=m) (.state (.test x b i e) u) (.segment x b i r) := by
  refine ⟨by simp [tag,permitted],.inl rfl,?_⟩
  rintro ⟨c,j⟩ hc _
  have use := (Finset.mem_filter.mp hc).2
  change j.val < (if b=c then 2 else 0) at use
  by_cases bf : b=c
  · simp [digits,address,bf]
  · simp [bf] at use

private theorem all_laws (hk : 0<k) (C : Tables k p q) (F : Formula n m)
    {u v : V H q n m} (h : relation hH hk C F u v) : good hH u v := by
  cases u with
  | state g s =>
    cases v with
    | state d t =>
      rcases h with ⟨arc,_⟩|⟨c,j,eq,rfl,_⟩
      · exact arc_law hH arc s t
      · subst g; exact root_clause hH _ _ _ _ _
    | segment x b i r =>
      cases g <;> try contradiction
      rcases h with ⟨rfl,rfl,rfl,_⟩; apply test_segment
    | _ => contradiction
  | cell x i j =>
    cases v with
    | marker y a b =>
      rcases h with ⟨rfl,rfl,rfl⟩
      exact localEdge (loc:=fun b => if b then i.val else j.val) hH rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    | segment y b k r =>
      rcases h with ⟨rfl,h⟩
      cases b <;> obtain ⟨rfl,rfl⟩:=h
      · exact cell_segment hH _ _ _ false
      · exact cell_segment hH _ _ _ true
    | _ => contradiction
  | marker x i j =>
    cases v with
    | state g v =>
      change g=markerNode x (i,j) 6 at h
      subst g
      exact localEdge hH rfl rfl (fun _ _ _ => rfl) (tree_location hH x i j 6 v)
    | _ => contradiction
  | segment => cases v <;> contradiction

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
  rcases e.2 with forward|back
  · obtain ⟨allowed,owner,dig⟩ := all_laws hH hk C F forward
    have q := masks _ _ allowed
    exact ⟨q.1,q.2.1,owner,dig⟩
  · obtain ⟨allowed,owner,dig⟩ := all_laws hH hk C F back
    have q := masks _ _ allowed
    exact ⟨q.1.symm,q.2.2,owner.imp Eq.symm And.symm,fun z ha hb => (dig z hb ha).symm⟩

private noncomputable def nearby (hk : 0<k) (C : Tables k p q) (F : Formula n m) (a : Label n m) :=
  by classical
     exact Finset.univ.filter fun b : Label n m =>
       ∃ u v : V H q n m, tag u=a ∧ tag v=b ∧ (native hH hk C F).Adj u v

private theorem last_field (v : V H q n m) (pos : (mask (tag v).2.1).Nonempty) : (tag v).2.2=none := by
  cases v with
  | state g u =>
    cases g <;> first | rfl | exact (by simp [tag,mask,keep] at pos)
  | _ => rfl

private theorem pool (hk : 0<k) (C : Tables k p q) (F : Formula n m) (a : Label n m) :
    (∑ b∈nearby hH hk C F a, if (mask b.2.1).Nonempty then H else 1) ≤ cost H n m := by
  classical
  let S := nearby hH hk C F a
  let P := S.filter fun b => (mask b.2.1).Nonempty
  have sub : P ⊆ Finset.univ.image (fun s : Shape => (a.1,s,none) : Shape → Label n m) := by
    intro b hb
    obtain ⟨hs,pos⟩ := Finset.mem_filter.mp hb
    obtain ⟨u,v,ha,eb,edge⟩ := (Finset.mem_filter.mp hs).2
    have nz : (mask (tag v).2.1).Nonempty := eb ▸ pos
    have owner := (unordered hH hk C F edge).2.2.1.resolve_right (fun z => nz.ne_empty z.2)
    refine Finset.mem_image.mpr ⟨b.2.1,Finset.mem_univ _,?_⟩
    rw [←ha,←eb,owner,← last_field v nz]
  have sizeP : P.card ≤ Fintype.card Shape := (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))
  have sizeS : S.card ≤ (n+1)*Fintype.card Shape*(m+1) :=
    (Finset.card_le_univ S).trans_eq (by simp [Label,Nat.mul_assoc])
  calc
    _ ≤ ∑ b∈S, (1+(if (mask b.2.1).Nonempty then H else 0)) := by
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
  apply Lax552819.GridCoordinates.collapse chart hH (cost H n m) _ _ (pool hH hk C F)
  · intro a b hb
    obtain ⟨u,v,rfl,rfl,e⟩ := (Finset.mem_filter.mp hb).2
    exact (unordered hH hk C F e).1
  · intro a b hb
    obtain ⟨u,v,rfl,rfl,e⟩ := (Finset.mem_filter.mp hb).2
    exact (unordered hH hk C F e).2.1

end Lax552819Proofs.GridLate
