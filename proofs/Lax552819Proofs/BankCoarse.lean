import Lax552819.BankCoarse
import Lax552819Proofs.ContractionStages
import Lax552819Proofs.GridStrips
import Mathlib.Tactic

namespace Lax552819Proofs.BankCoarse
open Lax552819 Lax552819.BankCoarse
open ContractionStages Lax228581.TwinWidth GridStrips
variable {V B P : Type} [Fintype V] [DecidableEq V] [DecidableEq B] [DecidableEq P]
variable (G : SimpleGraph V) (label : V→B⊕P)

def first (v : V) : B⊕V := match label v with
  | .inl b => .inl b
  | .inr _ => .inr v

noncomputable def block {K : Type} [DecidableEq K] (key : V→K) (k : K) : Finset V :=
  Finset.univ.filter (fun v=>key v=k)

private theorem member {K : Type} [DecidableEq K] {key : V→K} {k : K} {v : V} :
    v∈block key k ↔ key v=k := by simp [block]

private theorem class_parts {K : Type} [DecidableEq K] (key : V→K) {C} (h : C∈parts key) :
    ∃ v,C=block key (key v) := by
  obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp h
  exact ⟨v,rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableEq B] [DecidableEq P] in
private theorem mono_parts_key {K H : Type} (key : V→K) (coarse : V→H) [Fintype V] [DecidableEq V] [DecidableEq K] [DecidableEq H]
    (refine : ∀x y,key x=key y → coarse x=coarse y) : Refines (parts key) (parts coarse) := by
  intro A hA
  obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hA
  refine ⟨bag coarse v,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩,?_⟩
  exact fun w hw=>member.mpr (refine w v (member.mp hw))

private theorem bank_same (b : B) : block (first label) (.inl b)=block label (.inl b) := by
  ext u
  simp only [member]
  cases eq : label u <;> simp [first,eq]

private theorem port_single (u : V) (p : P) (h : label u=.inr p) :
    block (first label) (.inr u)={u} := by
  ext v
  simp only [member,Finset.mem_singleton]
  constructor
  · intro eq
    cases ev : label v <;> simpa [first,ev] using eq
  · rintro rfl;simp [first,h]

variable {d : ℕ} (bd : Bounds G label d)
include bd in
private theorem bank_mixed (b : B) (Q : Blocks V) (pq : Partition Q) :
    (mixed G (block label (.inl b)) Q).ncard≤d := by
  apply (Lax552819Proofs.ContractionStages.mixed_witness_bound G _ Q pq (bd.bankNeighbors b) ?_).trans (bd.bankSize b)
  intro C hC
  obtain ⟨x,hx,y,hy,edge⟩:=Lax552819Proofs.ContractionStages.touches G hC.2
  exact ⟨y,bd.bank x y b (member.mp hx) edge,hy⟩

include bd in
private theorem port_mixed {p : P} {C : Finset V} (withinP : ∀v∈C,label v=.inr p)
    (Q : Blocks V) (whole : ∀z∈Q,∀w∈z,∀b,label w=.inl b → z=block label (.inl b)) :
    (mixed G C Q).ncard≤d := by
  classical
  let targets := (bd.portBanks p).image (fun b=>block label (.inl b))
  have sub : mixed G C Q⊆(targets : Set (Finset V)) := by
    intro z hz
    obtain ⟨v,hv,w,hw,edge⟩:=Lax552819Proofs.ContractionStages.touches G hz.2
    obtain ⟨b,hb,eq⟩:=bd.port _ _ _ (withinP v hv) edge
    exact Finset.mem_image.mpr ⟨b,hb,(whole z hz.1 w hw b eq).symm⟩
  have size:=Set.ncard_le_ncard sub
  rw [Set.ncard_coe_finset] at size
  exact size.trans (Finset.card_image_le.trans (bd.portSize p))

private theorem whole_first {Z} (hz : Z∈parts (first label)) (w : V) (hw : w∈Z) (b : B) (eq : label w=.inl b) :
    Z=block label (.inl b) := by
  obtain ⟨v,rfl⟩:=class_parts _ hz
  have hit:=member.mp hw
  rw [←hit]
  simpa [first,eq] using bank_same label b

private theorem whole_last {Z} (hz : Z∈parts label) (w : V) (hw : w∈Z) (b : B) (eq : label w=.inl b) :
    Z=block label (.inl b) := by
  obtain ⟨v,rfl⟩:=class_parts _ hz
  rw [←member.mp hw,eq]

include bd in
theorem firstBudget : ∀C∈parts (first label),
    (mixed G C (singletonPartition V)).ncard+(mixed G C (parts (first label))).ncard+1≤2*d+1 := by
  classical
  have hp:=Lax552819Proofs.GridStrips.partition_parts (first label)
  intro C hC
  obtain ⟨v,rfl⟩:=class_parts _ hC
  cases e : label v with
  | inl b =>
    simp only [first,e,bank_same]
    have left := bank_mixed G label bd b _ Lax228581Proofs.Main.isPartitionFamily_singletonPartition
    have right := bank_mixed G label bd b _ hp
    omega
  | inr p =>
    have single : first label v=.inr v := by simp [first,e]
    rw [single,port_single label v p e]
    have left : mixed G {v} (singletonPartition V)=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro Z ⟨hz,bad⟩
      obtain ⟨w,_,rfl⟩:=Finset.mem_image.mp hz
      by_cases edge : G.Adj v w
      · exact bad (.inl (by simpa using edge))
      · exact bad (.inr (by simpa using edge))
    have right:=port_mixed G label bd (C:={v}) (p:=p) (by simpa using e) _ (fun Z h=>whole_first label h)
    rw [left,Set.ncard_empty];omega

include bd in
theorem secondBudget : ∀C∈parts label,
    (mixed G C (parts (first label))).ncard+(mixed G C (parts label)).ncard+1≤2*d+1 := by
  classical
  have hp:=Lax552819Proofs.GridStrips.partition_parts (first label)
  have hq:=Lax552819Proofs.GridStrips.partition_parts label
  intro C hC
  obtain ⟨v,rfl⟩:=class_parts _ hC
  cases e : label v with
  | inl b =>
    have left:=bank_mixed G label bd b _ hp
    have right:=bank_mixed G label bd b _ hq
    omega
  | inr p =>
    have incl (v : V) (h : v∈block label (.inr p)) := member.mp h
    have left:=port_mixed G label bd incl _ (fun Z h=>whole_first label h)
    have right:=port_mixed G label bd incl _ (fun Z h=>whole_last label h)
    omega

theorem first_refines {x y : V} (h : first label x=first label y) : label x=label y := by
  cases ex : label x <;> cases ey : label y <;> simp [first,ex,ey] at h
  · exact congrArg Sum.inl h
  · subst y;exact ex.symm.trans ey

include bd in
/--
---
conclusion: Lax552819.BankCoarse.coalesce
---
A mixed neighbor of a bank block contains one of its potential neighbor vertices. After the banks have coalesced, a mixed neighbor of a port group belongs to one of its incident bank owners. Interpolating the two coarsenings yields binary width at most $2d+1$.
-/
theorem coalesce : Relation.ReflTransGen (Step G (2*d+1)) (singletonPartition V) (parts label) := by
  classical
  have hp := Lax552819Proofs.GridStrips.partition_parts (first label)
  have hq := Lax552819Proofs.GridStrips.partition_parts label
  have fromSingles : Relation.ReflTransGen (Step G (2*d+1)) (singletonPartition V) (parts (first label)) := by
    apply ContractionStages.interpolate G _ _ _ Lax228581Proofs.Main.isPartitionFamily_singletonPartition hp
    · intro C hC
      obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hC
      obtain ⟨Z,hZ,hv⟩:=hp.2.2 v
      exact ⟨Z,hZ,Finset.singleton_subset_iff.mpr hv⟩
    · exact firstBudget G label bd
  apply fromSingles.trans
  apply ContractionStages.interpolate G _ _ _ hp hq
  · exact mono_parts_key (first label) label (fun _ _ h=>first_refines label h)
  · exact secondBudget G label bd

end Lax552819Proofs.BankCoarse
