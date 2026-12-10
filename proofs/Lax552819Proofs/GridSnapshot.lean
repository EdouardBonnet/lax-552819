import Lax552819.GridSnapshot
import Lax228581Proofs.Main
import Mathlib.Tactic

namespace Lax552819Proofs.GridSnapshot

open Lax552819.Widths Lax552819.GridSnapshot Lax228581.TwinWidth Lax228581Proofs.Main

/--
---
conclusion: Lax552819.GridSnapshot.of_partition
---
Number the blocks and take the closed red neighborhood of each active
block. A distinguisher in a different block witnesses a mixed pair.
-/
theorem of_partition {G : Graph} {D : ℕ} (s : PartitionSequence G.edges D) (k : ℕ) (hk : k ≤ s.stepCount) :
    ∃ H : Snapshot G D, ∀ u v, H.color u = H.color v ↔
      ∃ B ∈ s.partition k, u ∈ B ∧ v ∈ B := by
  classical
  let P := s.partition k
  let F := isPartitionFamily_partition s k hk
  let part (v : Fin G.n) := (F.2.2 v).choose
  have spec (v : Fin G.n) : part v ∈ P ∧ v ∈ part v := (F.2.2 v).choose_spec
  have unique (u : Fin G.n) {B} (mem : B ∈ P) (hu : u ∈ B) : part u = B := by
    by_contra diff
    exact Finset.disjoint_left.mp (F.2.1 (spec u).1 mem diff) (spec u).2 hu
  let e := Fintype.equivFin (Finset (Fin G.n))
  let nbr (A : Finset (Fin G.n)) := P.filter (fun B => B ≠ A ∧ ¬Homogeneous G.edges A B)
  let contacts (c : Fin (Fintype.card (Finset (Fin G.n)))) :=
    if e.symm c ∈ P then (insert (e.symm c) (nbr (e.symm c))).image e else ∅
  have hbd (c) : (contacts c).card ≤ D+1 := by
    dsimp [contacts]; split
    · rename_i hc
      have card : (nbr (e.symm c)).card = redDegree G.edges P (e.symm c) := by
        rw [← Set.ncard_coe_finset]; congr 1; ext; simp [nbr]
      exact Finset.card_image_le.trans ((Finset.card_insert_le ..).trans
        (Nat.add_le_add_right (card ▸ s.redDegree_le k hk hc) 1))
    · simp
  refine ⟨⟨_,e ∘ part,contacts,hbd,?_⟩,?_⟩
  · intro x y z eq diff
    have xy := e.injective eq
    change e (part z) ∈ contacts (e (part x))
    simp only [contacts,Equiv.symm_apply_apply,if_pos (spec x).1]
    apply Finset.mem_image_of_mem
    by_cases same : part z = part x
    · exact Finset.mem_insert.mpr (.inl same)
    · apply Finset.mem_insert_of_mem
      refine Finset.mem_filter.mpr ⟨(spec z).1,same,?_⟩
      have hy : y ∈ part x := xy ▸ (spec y).2
      rintro (all | none)
      · exact diff (iff_of_true (all _ (spec x).2 _ (spec z).2) (all _ hy _ (spec z).2))
      · exact diff (iff_of_false (none _ (spec x).2 _ (spec z).2) (none _ hy _ (spec z).2))
  · intro u v
    change e (part u) = e (part v) ↔ _
    rw [e.injective.eq_iff]
    exact ⟨fun eq => ⟨part u,(spec u).1,(spec u).2,eq ▸ (spec v).2⟩,
      fun ⟨_,inP,hu,hv⟩ => (unique _ inP hu).trans (unique _ inP hv).symm⟩

/--
---
conclusion: Lax552819.GridSnapshot.cell_capacity
---
All states of one private leaf distinguish its marker from a different
marker. Untouched leaves therefore separate all marker colors. In a
part containing two or more cells, each of their private markers
distinguishes its cell from a different one. The markers occupy
distinct colors in a single closed red neighborhood.
-/
theorem cell_capacity {G : Graph} {D n q : ℕ} (H : Snapshot G D) (v : Markers G n q)
    (large : D+1 < q) (untouched : ∀ i, Function.Injective (H.color ∘ v.leaf i))
    (c : Fin H.count) : (Finset.univ.filter fun i => H.color (v.cell i) = c).card ≤ D+1 := by
  classical
  have mInj : Function.Injective (H.color ∘ v.marker) := by
    intro i j same; by_contra ne
    have sub : Finset.univ.image (H.color ∘ v.leaf i) ⊆ H.contacts (H.color (v.marker i)) := by
      intro a ha; obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ha
      exact H.mixed same (by simp [v.leafAdj,Ne.symm ne])
    have h := (Finset.card_le_card sub).trans (H.bound _)
    simp only [Finset.card_image_of_injective _ (untouched i),Finset.card_univ,Fintype.card_fin] at h
    omega
  let S := Finset.univ.filter (fun i => H.color (v.cell i) = c)
  by_cases few : S.card ≤ 1
  · exact few.trans (by omega)
  have two : 1 < S.card := by omega
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp two
  have sub : S.image (H.color ∘ v.marker) ⊆ H.contacts c := by
    intro p hp; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    have other : ∃ j ∈ S, j ≠ i := by
      by_cases e : a = i
      · exact ⟨b,hb,e ▸ ne.symm⟩
      · exact ⟨a,ha,e⟩
    obtain ⟨j,hj,ji⟩ := other
    have same := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    have reach := H.mixed same (z := v.marker i) (by simp [v.cellAdj,ji])
    change H.color (v.marker i) ∈ H.contacts c
    rw [← (Finset.mem_filter.mp hi).2]; exact reach
  simpa [S,Finset.card_image_of_injective _ mInj] using (Finset.card_le_card sub).trans (H.bound c)

end Lax552819Proofs.GridSnapshot
