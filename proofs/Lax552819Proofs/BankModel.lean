import Lax552819.BankModel
import Lax552819Proofs.PortPhysical
import Mathlib.Tactic

namespace Lax552819Proofs.BankModel
open Lax552819 Lax552819.BankModel Lax552819.BankNetwork Lax552819.PortEvents Lax552819.PortPhysical Lax552819.ContractionStages
open Lax552819.GridStrips (bag parts)
variable {P E X : Type} {m l q N : ℕ} (d : Net P X E m l)

private theorem ordinary (e : E) (g : Fin (groups m)) (p : P) (j u : Fin q) (w : Bits m) :
    reads (role d (.ordinary e g) (.signal p)) j u w ↔
      PortPhysical.relation d (.bank e g j w) (.state p u) := by
  classical
  unfold PortPhysical.relation
  by_cases target : ∃t,p=d.target e t ∧ groupOf (d.bound e) t=g
  · obtain ⟨t,eq,gr⟩:=target
    have no (i : Fin m) : p≠d.input e i := fun h => d.disjoint e i t (h.symm.trans eq)
    simp only [role,if_pos (show ∃t,p=d.target e t ∧ groupOf (d.bound e) t=g from ⟨t,eq,gr⟩),reads]
    exact ⟨fun le=>.inr ⟨t,eq,gr,le⟩,fun h=>h.elim (fun ⟨_,i,pi,_⟩=>(no i pi).elim) (fun ⟨_,_,_,le⟩=>le)⟩
  · have no (t : Fin (d.arity e)) (eq : p=d.target e t) (gr : groupOf (d.bound e) t=g) : False := target ⟨t,eq,gr⟩
    by_cases src : (∃t,groupOf (d.bound e) t=g) ∧ ∃i,p=d.input e i
    · simp only [role,if_neg target,dif_pos src,reads]
      constructor
      · intro bit;exact .inl ⟨src.1,src.2.choose,src.2.choose_spec,bit⟩
      · rintro (⟨_,i,eq,bit⟩|⟨t,eq,gr,_⟩)
        · exact (d.inputInj e (src.2.choose_spec.symm.trans eq)).symm ▸ bit
        · exact (no t eq gr).elim
    · simp only [role,if_neg target,dif_neg src,reads]
      exact ⟨False.elim,fun h=>h.elim (fun ⟨occ,i,eq,_⟩=>src ⟨occ,i,eq⟩) (fun ⟨t,eq,gr,_⟩=>no t eq gr)⟩

private theorem raw (x : X) (b : Fin l) (g : Fin (groups m)) (p : P) (j u : Fin q) (w : Bits m) :
    reads (role d (.raw x b g) (.signal p)) j u w ↔
      PortPhysical.relation d (.raw x b (finProdFinEquiv (g,j)) w) (.state p u) := by
  classical
  by_cases guard : p=d.guard x b
  · simp [role,guard,reads,PortPhysical.relation]
  · simp only [role,PortPhysical.relation,guard,if_false,false_or,Equiv.symm_apply_apply,Prod.mk.injEq,and_true]
    split_ifs with target
    · exact ⟨fun small=>by obtain ⟨i,eq,h⟩:=target;exact ⟨i,eq,h.symm,small⟩,fun ⟨_,_,_,small⟩=>small⟩
    · exact ⟨False.elim,fun ⟨i,eq,gr,_⟩=>target ⟨i,eq,gr.symm⟩⟩

theorem relation_eq (a b : Points d q) :
    BankNetwork.rel (system d q) a b ↔ PortPhysical.relation d (toPhysical d a) (toPhysical d b) := by
  cases a with
  | port p u => cases p <;> cases b with
    | port v z => cases v <;> rfl
    | bank f j w => cases f <;> rfl
  | bank f j w =>
    cases f with
    | ordinary e g =>
      cases b with
      | bank v _ _ => cases v <;> rfl
      | port p u => cases p with
        | signal p => exact ordinary d e g p j u w
        | coordinate | spare => rfl
    | raw x label g =>
      cases b with
      | bank v _ _ => cases v <;> rfl
      | port p u => cases p with
        | signal p => exact raw d x label g p j u w
        | spare => rfl
        | coordinate y i =>
          by_cases eq : x=y <;> simp [BankNetwork.rel,system,role,reads,toPhysical,PortPhysical.relation,eq]

/--
---
conclusion: Lax552819.BankModel.numbered
---
Use one state for a coordinate and for the spare vertex. Split each raw bank index into its group and level. Case analysis on the two vertex names verifies the threshold, bit and private guard edges of the numbered graph.
-/
theorem numbered (num : Vertex P X E m q l≃Fin N) :
    (PortPhysical.graph d num).edges.comap ((equiv d).trans num) = BankNetwork.graph (system d q) q := by
  ext a b
  change (PortPhysical.graph d num).edges.Adj (num (toPhysical d a)) (num (toPhysical d b)) ↔
    a≠b ∧ (BankNetwork.rel _ a b ∨ BankNetwork.rel _ b a)
  rw [Lax552819Proofs.PortPhysical.numbered d num,relation_eq,relation_eq]
  exact and_congr_left' (not_congr (equiv d).injective.eq_iff)


def slice {a : ℕ} (bound : a≤m) (g : Fin (groups m)) : Finset (Fin a) := Finset.univ.filter fun t=>groupOf bound t=g

private theorem slice_size {a : ℕ} (bound : a≤m) (g : Fin (groups m)) : (slice bound g).card≤32 := by
  let r (t : Fin a) : Fin 32 := ⟨t.val%32,Nat.mod_lt _ (by decide)⟩
  have inj : Set.InjOn r (↑(slice bound g)) := by
    intro t ht u hu eq
    have et := congrArg Fin.val (Finset.mem_filter.mp ht).2
    have eu := congrArg Fin.val (Finset.mem_filter.mp hu).2
    have er:=congrArg Fin.val eq
    change t.val/32=g.val at et
    change u.val/32=g.val at eu
    change t.val%32=u.val%32 at er
    exact Fin.ext (by omega)
  rw [←Finset.card_image_of_injOn inj]
  exact Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin 32)

variable [Fintype P] [Fintype E] [Fintype X] [DecidableEq P] [DecidableEq E] [DecidableEq X]

omit [Fintype E] [DecidableEq E] [DecidableEq P] [DecidableEq X] in
/--
---
conclusion: Lax552819.BankModel.source_size
---
Ordinary bit-reading ports belong to the image of the $m$ input indices. The corresponding raw sources are the $m$ coordinates of one variable.
-/
theorem source_size (q : ℕ) (f : Family E X l m) : (sources (system d q) f).card≤m := by
  classical
  cases f with
  | ordinary e g =>
    let Z : Finset (Place P X m) := Finset.univ.image fun i=>Place.signal (d.input e i)
    have inc : sources (system d q) (.ordinary e g) ⊆ Z := by
      intro p mem
      obtain ⟨_,hit⟩ := Finset.mem_filter.mp mem
      cases p with
      | signal u =>
        by_cases target : ∃t,u=d.target e t ∧ groupOf (d.bound e) t=g
        · simp [system,role,target,sourceRole] at hit
        · by_cases src : (∃t,groupOf (d.bound e) t=g) ∧ ∃i,u=d.input e i
          · obtain ⟨i,rfl⟩:=src.2
            exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
          · simp [system,role,target,src,sourceRole] at hit
      | coordinate | spare => simp [system,role,sourceRole] at hit
    exact (Finset.card_le_card inc).trans (Finset.card_image_le.trans (by simp))
  | raw x b g =>
    let Z : Finset (Place P X m) := Finset.univ.image (Place.coordinate x)
    have inc : sources (system d q) (.raw x b g) ⊆ Z := by
      intro p mem
      obtain ⟨_,hit⟩:=Finset.mem_filter.mp mem
      cases p with
      | signal u =>
        simp only [system,role] at hit
        split_ifs at hit <;> try contradiction
      | coordinate y i =>
        by_cases e : x=y
        · subst y;exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        · simp [system,role,e,sourceRole] at hit
      | spare => simp [system,role,sourceRole] at hit
    exact (Finset.card_le_card inc).trans (Finset.card_image_le.trans (by simp))

omit [Fintype E] [DecidableEq E] [DecidableEq P] [DecidableEq X] in
/--
---
conclusion: Lax552819.BankModel.target_size
---
The threshold targets lie in one consecutive group. Division by 32 fixes the quotient of each index, so its residue modulo 32 determines it.
-/
theorem target_size (q : ℕ) (f : Family E X l m) : (targets (system d q) f).card≤32 := by
  classical
  cases f with
  | ordinary e g =>
    let Z : Finset (Place P X m) := (slice (d.bound e) g).image (fun i=>Place.signal (d.target e i))
    have inc : targets (system d q) (.ordinary e g) ⊆ Z := by
      intro p mem
      have hit := (Finset.mem_filter.mp mem).2
      cases p with
      | signal u =>
        by_cases target : ∃t,u=d.target e t ∧ groupOf (d.bound e) t=g
        · obtain ⟨i,rfl,eq⟩:=target
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
        · simp only [system,role,if_neg target] at hit
          split_ifs at hit
      | coordinate | spare => simp [system,role] at hit
    exact (Finset.card_le_card inc).trans (Finset.card_image_le.trans (slice_size _ _))
  | raw x b g =>
    let Z : Finset (Place P X m) := (slice le_rfl g).image (fun i=>Place.signal (d.source x b i))
    have inc : targets (system d q) (.raw x b g) ⊆ Z := by
      intro p mem
      have hit := (Finset.mem_filter.mp mem).2
      cases p with
      | signal u =>
        by_cases target : ∃i,u=d.source x b i ∧ groupOf le_rfl i=g
        · obtain ⟨i,rfl,eq⟩:=target
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
        · simp only [system,role,if_neg target] at hit
          split_ifs at hit
      | coordinate y i =>
        dsimp only [system,role] at hit
        split_ifs at hit
      | spare => simp [system,role] at hit
    exact (Finset.card_le_card inc).trans (Finset.card_image_le.trans (slice_size _ _))

omit [Fintype E] [DecidableEq E] [DecidableEq P] [DecidableEq X] in
theorem all_sources (hq : 0<q) (f : Family E X l m) :
    ∑p∈sources (system d q) f,(system d q).size p ≤ m*q := by
  have le (p : Place P X m) : (system d q).size p≤q := by cases p <;> first | exact le_rfl | exact hq
  have bound := Finset.sum_le_sum (s:=sources (system d q) f) (fun p _=>le p)
  simpa only [Finset.sum_const,nsmul_eq_mul] using bound.trans
    (show (∑ _p∈sources (system d q) f,q)≤m*q by simpa using Nat.mul_le_mul_right q (source_size d q f))

/--
---
conclusion: Lax552819.BankModel.physical_sweep
---
Apply the simultaneous sweep to the full numbered graph. A family has at most $m$ bit sources and 32 threshold targets. With $e$ incident active families per port the binary width is at most the maximum of $4e+1$ and $m+65$. For a forced sweep the second bound becomes $2mq+65$.
-/
theorem physical_sweep (num : Vertex P X E m q l≃Fin N) (hq : 0<q)
    (A : Cut (Place P X m) (Family E X l m) m) (D : Batch (Place P X m) (Family E X l m))
    (forced : Family E X l m→Bool) (coarse : Bool) (allowed : ∀ f,forced f=true → coarse=true)
    (ok : CanSweep (system d q) A D forced) (degree : ℕ)
    (inc : ∀ p,(incident (system d q) (sweepCut A D q q) p).card≤degree) :
    Relation.ReflTransGen (Step ((PortPhysical.graph d num).edges.comap ((equiv d).trans num))
      (max (4*degree+1) ((if coarse then 2*m*q else m)+65)))
      (parts (color (system d q) A)) (parts (color (system d q) (sweepCut A D q q))) := by
  rw [numbered d num]
  apply BankNetwork.sweep _ _ _ forced ok q
  · intro p
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (inc p)) 1).trans (le_max_left ..)
  · intro f
    apply le_trans _ (le_max_right ..)
    have t := target_size d q f
    have s := source_size d q f
    have all := all_sources d hq f
    cases flag : forced f with
    | true => simp [allowed f flag,Nat.mul_assoc];omega
    | false =>
      cases coarse
      · simp;omega
      · simp [Nat.mul_assoc]
        have u : m≤m*q := Nat.le_mul_of_pos_right m hq
        omega

end Lax552819Proofs.BankModel
