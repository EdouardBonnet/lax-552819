import Lax552819.GridStrips
import Mathlib.Tactic

namespace Lax552819Proofs.GridStrips

open Lax552819.GridPhysical Lax552819.GridStrips Lax552819.ContractionStages Lax552819.GridCircuit Lax228581.TwinWidth

theorem partition_parts {U X : Type} [Fintype U] [DecidableEq U] [DecidableEq X] (f : U→X) : Partition (parts f) := by
  classical
  have self (u : U) : u∈bag f u := by simp [bag]
  refine ⟨?_,?_,fun u => ⟨bag f u,Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩,self _⟩⟩
  · rintro _ ha; obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha; exact ⟨u,self u⟩
  · rintro _ _ ha hb ne
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha; obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hb
    apply Finset.disjoint_left.mpr
    intro w hu hv
    have eq : f u = f v := (Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hv).2
    exact ne (by ext z; simp [bag,eq])

variable {H q n m k p : ℕ}

private theorem size_line (x : Fin n) (b : Bool) (i : Fin (side H)) (r : Fin (groups H)) :
    (line (q := q) (m := m) x b i r).card ≤ H := by
  unfold line; exact Finset.card_image_le.trans (by simp)

private theorem in_line (x : Fin n) (b : Bool) (i j : Fin (side H)) :
    (if b then Vertex.cell x i j else Vertex.cell x j i : V H q n m) ∈ line x b i (intervalOf j) := by
  refine Finset.mem_image.mpr ⟨(finProdFinEquiv.symm j : Fin (groups H) × Fin H).2,Finset.mem_univ _,?_⟩
  have e : finProdFinEquiv (intervalOf j,(finProdFinEquiv.symm j : Fin (groups H) × Fin H).2) = j :=
    finProdFinEquiv.apply_symm_apply j
  rw [e]

private lemma member (a : Fin n → Bool) (v : V H q n m) (x : Fin n) (b : Bool) (i : Fin (side H)) (r : Fin (groups H))
    (hit : color a v = .inr (x,b,i,r)) : isCell v = true ∧ v ∈ line x b i r := by
  cases v with
  | state => contradiction
  | segment => contradiction
  | marker => contradiction
  | cell y s t =>
    cases h : a y <;> simp [color,h] at hit
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := hit; exact ⟨rfl,in_line _ false _ _⟩
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := hit; exact ⟨rfl,in_line _ true _ _⟩

private lemma free_only (a : Fin n → Bool) (u v : V H q n m) (e : color a u = .inl v) : u=v := by
  cases u <;> simp [color] at e <;> exact e

private theorem partition_widths (a : Fin n → Bool) (S : Finset (V H q n m))
    (eq : S ∈ parts (color a)) : (S ⊆ Finset.univ.filter (fun v => isCell v) ∧ S.card ≤ H) ∨ ∃ v,S={v} := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp eq
  cases h : color a v with
  | inl w =>
    right; refine ⟨v,?_⟩
    ext z
    simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro eq
      exact (free_only a z w (eq.trans h)).trans (free_only a v w h).symm
    · rintro rfl; rfl
  | inr s =>
    obtain ⟨x,b,i,r⟩ := s
    have spec (z) (hz : z ∈ bag (color (H := H) (q := q) (m := m) a) v) :=
      member a z x b i r ((Finset.mem_filter.mp hz).2.trans h)
    exact Or.inl ⟨fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(spec z hz).1⟩,
      (Finset.card_le_card (fun z hz => (spec z hz).2)).trans (size_line ..)⟩

variable (pH : 0<H) (hk : 0<k) (C : Tables k p q) (F : Formula n m)

private theorem cell_adj (x : Fin n) (i j : Fin (side H)) (v : V H q n m) :
    (native pH hk C F).Adj (.cell x i j) v ↔ v=.marker x i j ∨
      v=.segment x true i (intervalOf j) ∨ v=.segment x false j (intervalOf i) := by
  change (.cell x i j ≠ v ∧ (relation pH hk C F (.cell x i j) v ∨ relation pH hk C F v (.cell x i j))) ↔ _
  cases v with
  | state g u => cases g <;> simp [relation]
  | cell => simp [relation]
  | marker y l r => simp [relation,Vertex.marker.injEq,eq_comm]
  | segment y b t r => cases b <;> simp [relation,Vertex.segment.injEq,eq_comm]

private theorem cell_degree (x : Fin n) (i j : Fin (side H)) :
    (neighbors (native pH hk C F) (.cell x i j)).card ≤ 3 := by
  classical
  let hs : V H q n m := .segment x true i (intervalOf j)
  let vs : V H q n m := .segment x false j (intervalOf i)
  let mk : V H q n m := .marker x i j
  have sub : neighbors (native pH hk C F) (.cell x i j) ⊆ {mk,hs,vs} := by
    intro v hv
    exact (by simpa [mk,hs,vs] using (cell_adj pH hk C F x i j v).mp (Finset.mem_filter.mp hv).2)
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1))

private theorem incoming (v : V H q n m) :
    ((neighbors (native pH hk C F) v) ∩ Finset.univ.filter (fun w => isCell w)).card ≤ H := by
  classical
  let Z := neighbors (native pH hk C F) v ∩ Finset.univ.filter (fun w => isCell w)
  have hit (w : V H q n m) (hw : w∈Z) :
      ∃ x i j, w=.cell x i j ∧ (v=.marker x i j ∨ v=.segment x true i (intervalOf j) ∨ v=.segment x false j (intervalOf i)) := by
    obtain ⟨adj,act⟩ := Finset.mem_inter.mp hw
    have isCell := (Finset.mem_filter.mp act).2
    cases w <;> try contradiction
    rename_i x i j
    exact ⟨x,i,j,rfl,(cell_adj pH hk C F x i j v).mp ((Finset.mem_filter.mp adj).2.symm)⟩
  change Z.card ≤ H
  cases v with
  | state g u =>
    suffices Z=∅ by simp [this]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro w hw; obtain ⟨_,_,_,_,e|e|e⟩ := hit w hw <;> contradiction
  | cell x i j =>
    suffices Z=∅ by simp [this]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro w hw; obtain ⟨_,_,_,_,e|e|e⟩ := hit w hw <;> contradiction
  | marker x i j =>
    apply (Finset.card_le_card (t := {Vertex.cell x i j}) ?_).trans (by simp; omega)
    rintro w hw; obtain ⟨y,l,r,rfl,e|e|e⟩ := hit w hw <;> try contradiction
    obtain ⟨rfl,rfl,rfl⟩ := Vertex.marker.inj e; exact Finset.mem_singleton_self _
  | segment x b i r =>
    apply (Finset.card_le_card (t := line x b i r) ?_).trans (size_line ..)
    rintro w hw; obtain ⟨y,l,t,rfl,e|e|e⟩ := hit w hw
    · contradiction
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := Vertex.segment.inj e
      exact in_line _ true _ _
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := Vertex.segment.inj e
      exact in_line _ false _ _

/--
---
conclusion: Lax552819.GridStrips.first_stage
---
Each chosen segment contains at most $H$ cells. A cell sees its 2
segments and its private marker. Each outside vertex sees at most
$H$ cells. Apply sparse binary contraction to the partition into
chosen segments and the remaining singleton vertices.
-/
theorem first_stage (a : Fin n → Bool) :
    Relation.ReflTransGen (Step (native pH hk C F) (6*H+1)) (singletonPartition _) (parts (color a)) := by
  classical
  rw [show 6*H+1 = 2*(H*3)+1 by omega]
  refine Lax552819.ContractionStages.sparse _ _ (partition_parts _) _ H 3 (by decide) (partition_widths a) ?_ (incoming pH hk C F)
  intro v act
  have cell := (Finset.mem_filter.mp act).2
  cases v <;> try contradiction
  apply cell_degree

end Lax552819Proofs.GridStrips
