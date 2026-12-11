import Lax552819.ContractionStages
import Lax228581Proofs.Main
import Mathlib.Tactic

namespace Lax552819Proofs.ContractionStages

open Lax552819.ContractionStages Lax228581.TwinWidth
variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem extend_mixed {G : SimpleGraph V} {A B C : Finset V} (small : A ⊆ C) (bad : ¬Homogeneous G A B) :
    ¬Homogeneous G C B := by
  rintro (all | none)
  · exact bad (.inl fun x hx y hy => all x (small hx) y hy)
  · exact bad (.inr fun x hx y hy => none x (small hx) y hy)

omit [DecidableEq V] in
private theorem stage_bound (G : SimpleGraph V) (P Q S : Blocks V) {d : ℕ}
    (budget : ∀ C ∈ Q, (mixed G C P ∪ mixed G C Q).ncard + 1 ≤ d) (refineS : Refines S Q)
    (exception : ∃ E, ∀ B ∈ S, B ∈ P ∨ B ∈ Q ∨ B = E) : ∀ A ∈ S, redDegree G S A ≤ d := by
  intro A ha
  obtain ⟨C,hC,sub⟩ := refineS A ha
  obtain ⟨E,ex⟩ := exception
  let Z := {B | B ∈ S ∧ B ≠ A ∧ ¬Homogeneous G A B}
  have inc : Z ⊆ insert E (mixed G C P ∪ mixed G C Q) := by
    rintro B ⟨hB,_,bad⟩
    rcases ex B hB with h|h|h
    · exact Or.inr (Or.inl ⟨h,extend_mixed sub bad⟩)
    · exact Or.inr (Or.inr ⟨h,extend_mixed sub bad⟩)
    · exact Or.inl h
  exact (Set.ncard_le_ncard inc).trans ((Set.ncard_insert_le ..).trans (budget C hC))

omit [Fintype V] in
private theorem unique {Q : Blocks V} (part : Partition Q) {C D : Finset V} (hC : C∈Q) (hD : D∈Q)
    {v : V} (vc : v ∈ C) (vd : v ∈ D) : C = D := by
  by_contra ne
  exact Finset.disjoint_left.mp (part.2.1 hC hD ne) vc vd

/--
---
conclusion: Lax552819.ContractionStages.tracked
---
During a binary coarsening, give priority to the single partially assembled block. Every intermediate partition refines the destination, and each block belongs to the starting or destination partition except for that one growing block. Any property proved under these conditions holds throughout the same bounded-width binary chain.
-/
theorem tracked (G : SimpleGraph V) (P Q : Blocks V) (d : ℕ) (hp : Partition P) (hq : Partition Q)
    (refineP : Refines P Q) (budget : ∀ C ∈ Q, (mixed G C P ∪ mixed G C Q).ncard + 1 ≤ d) :
    ∀ extra : Blocks V→Prop,(∀ S,Partition S → Refines S Q → (∃E,∀B∈S,B∈P ∨ B∈Q ∨ B=E) → extra S) →
      Relation.ReflTransGen (fun S T=>Step G d S T ∧ extra T) P Q := by
  intro extra mark
  classical
  let rec finish (S : Blocks V) (part : Partition S) (refineS : Refines S Q)
      (ex : ∃ E, ∀ B ∈ S, B ∈ P ∨ B ∈ Q ∨ B=E) : Relation.ReflTransGen (fun S T=>Step G d S T ∧ extra T) S Q := by
    by_cases done : S ⊆ Q
    · have rev : Q ⊆ S := by
        intro C hC
        obtain ⟨v,hv⟩ := hq.1 hC
        obtain ⟨A,hA,va⟩ := part.2.2 v
        exact unique hq (done hA) hC va hv ▸ hA
      rw [Finset.Subset.antisymm done rev]
    · obtain ⟨D,hD,unready⟩ := Finset.not_subset.mp done
      obtain ⟨E,exception⟩ := ex
      have choose : ∃ A∈S, A∉Q ∧ ∀B∈S, B ≠ A → B∈P ∨ B∈Q := by
        by_cases active : E ∈ S ∧ E ∉ P ∧ E ∉ Q
        · refine ⟨E,active.1,active.2.2,?_⟩
          intro B hb ne
          rcases exception B hb with h|h|h
          · exact .inl h
          · exact .inr h
          · exact (ne h).elim
        · refine ⟨D,hD,unready,?_⟩
          intro B hb _
          rcases exception B hb with h|h|rfl
          · exact .inl h
          · exact .inr h
          · by_contra! both; exact active ⟨hb,both⟩
      obtain ⟨A,hA,notQ,others⟩ := choose
      obtain ⟨C,hC,ac⟩ := refineS A hA
      have miss : ¬ C ⊆ A := fun h => notQ ((Finset.Subset.antisymm ac h) ▸ hC)
      obtain ⟨v,hv,vout⟩ := Finset.not_subset.mp miss
      obtain ⟨B,hB,vb⟩ := part.2.2 v
      have ne : A ≠ B := fun h => vout (h ▸ vb)
      obtain ⟨K,hK,bk⟩ := refineS B hB
      have same := unique hq hK hC (bk vb) hv
      subst K
      let T := insert (A ∪ B) ((S.erase A).erase B)
      have saved {Z} (hz : Z ∈ (S.erase A).erase B) : Z ∈ S ∧ Z≠A :=
        ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2,(Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1⟩
      have nextRef : Refines T Q := by
        intro Z hz
        obtain rfl|h := Finset.mem_insert.mp hz
        · exact ⟨C,hC,Finset.union_subset ac bk⟩
        · exact refineS Z (saved h).1
      have nextEx : ∃ E, ∀ Z ∈ T, Z∈P ∨ Z∈Q ∨ Z=E := by
        refine ⟨A∪B,?_⟩
        intro Z hz
        obtain rfl|h := Finset.mem_insert.mp hz
        · exact Or.inr (Or.inr rfl)
        · rcases others Z (saved h).1 (saved h).2 with l|r
          · exact .inl l
          · exact .inr (.inl r)
      have decrease : T.card < S.card := by
        have a := Finset.card_erase_add_one hA
        have b := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ne.symm,hB⟩ : B∈S.erase A)
        have c := Finset.card_insert_le (A∪B) ((S.erase A).erase B)
        dsimp [T]; omega
      have nextPart:=Lax228581Proofs.Main.isPartitionFamily_merge part hA hB ne
      exact (Relation.ReflTransGen.single ⟨⟨⟨A,hA,B,hB,ne,rfl⟩,stage_bound G P Q T budget nextRef nextEx⟩,
        mark T nextPart nextRef nextEx⟩).trans (finish T nextPart nextRef nextEx)
    termination_by S.card
  exact finish P hp refineP ⟨∅,fun B h => Or.inl h⟩

/--
---
conclusion: Lax552819.ContractionStages.interpolate_union
---
Choose an unfinished block, giving priority to the unique partially assembled block. Merge it with another block of the same coarse part. This strictly reduces the number of parts. Every red neighbor of an intermediate block belongs to the fine mixed contacts of its coarse part, its coarse mixed contacts, or the one growing part.
-/
theorem interpolate_union (G : SimpleGraph V) (P Q : Blocks V) (d : ℕ) (hp : Partition P) (hq : Partition Q)
    (refineP : Refines P Q) (budget : ∀ C ∈ Q, (mixed G C P ∪ mixed G C Q).ncard + 1 ≤ d) :
    Relation.ReflTransGen (Step G d) P Q := by
  have run:=tracked G P Q d hp hq refineP budget (fun _=>True) (fun _ _ _ _=>trivial)
  exact Relation.ReflTransGen.mono (fun _ _ h=>h.1) _ _ run

/--
---
conclusion: Lax552819.ContractionStages.interpolate
---
Bounding the two endpoint contact counts separately bounds the cardinality of their union.
-/
theorem interpolate (G : SimpleGraph V) (P Q : Blocks V) (d : ℕ) (hp : Partition P) (hq : Partition Q)
    (refineP : Refines P Q) (budget : ∀ C ∈ Q, (mixed G C P).ncard + (mixed G C Q).ncard + 1 ≤ d) :
    Relation.ReflTransGen (Step G d) P Q := by
  apply Lax552819.ContractionStages.interpolate_union G P Q d hp hq refineP
  intro C hC
  exact (Nat.add_le_add_right (Set.ncard_union_le ..) 1).trans (budget C hC)

theorem mixed_witness_bound (G : SimpleGraph V) (A : Finset V) (P : Blocks V) (p : Partition P) (Z : Finset V)
    (hit : ∀ B ∈ mixed G A P, ∃ z ∈ Z, z∈B) : (mixed G A P).ncard ≤ Z.card := by
  classical
  let bag (v : V) := (p.2.2 v).choose
  have inc : mixed G A P ⊆ (Z.image bag : Finset (Finset V)) := by
    intro B hB
    obtain ⟨z,hz,zb⟩ := hit B hB
    obtain ⟨hzP,zmem⟩ := (p.2.2 z).choose_spec
    exact Finset.mem_image.mpr ⟨z,hz,unique p hzP hB.1 zmem zb⟩
  have cap := Set.ncard_le_ncard inc
  rw [Set.ncard_coe_finset] at cap
  exact cap.trans Finset.card_image_le

omit [Fintype V] [DecidableEq V] in
theorem touches (G : SimpleGraph V) {A B : Finset V} (h : ¬Homogeneous G A B) :
    ∃ x∈A, ∃ y∈B, G.Adj x y := by
  by_contra! absent
  exact h (.inr absent)

omit [Fintype V] [DecidableEq V] in
private theorem singles (G : SimpleGraph V) (x y : V) : Homogeneous G {x} {y} := by
  classical
  by_cases e : G.Adj x y
  · exact .inl (by simpa using e)
  · exact .inr (by simpa using e)

/--
---
conclusion: Lax552819.ContractionStages.sparse
---
For a group of at most $h$ active vertices of degree at most $d$, the union of their neighborhoods has at most $hd$ vertices. Every mixed part contains one of them. A singleton can be mixed only with a nonsingleton group, and has at most $h$ neighbors among the active vertices. Apply binary interpolation.
-/
theorem sparse (G : SimpleGraph V) (Q : Blocks V) (p : Partition Q) (U : Finset V) (h d : ℕ) (hd : 0<d)
    (classes : ∀ A∈Q, (A ⊆ U ∧ A.card ≤ h) ∨ ∃ x, A={x})
    (degree : ∀ x∈U, (neighbors G x).card ≤ d)
    (incident : ∀ x, ((neighbors G x) ∩ U).card ≤ h) :
    Relation.ReflTransGen (Step G (2*(h*d)+1)) (singletonPartition V) Q := by
  classical
  let P := singletonPartition V
  have init : Partition P := Lax228581Proofs.Main.isPartitionFamily_singletonPartition
  apply interpolate G P Q _ init p
  · intro A ha; obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨B,hB,vb⟩ := p.2.2 v
    exact ⟨B,hB,Finset.singleton_subset_iff.mpr vb⟩
  · intro A ha
    rcases classes A ha with ⟨au,sz⟩|⟨v,rfl⟩
    · let Z := A.biUnion (neighbors G)
      have cap : Z.card ≤ h*d := (Finset.card_biUnion_le_card_mul A _ d (fun z hz => degree z (au hz))).trans
        (Nat.mul_le_mul_right _ sz)
      have count (S : Blocks V) (pS : Partition S) : (mixed G A S).ncard ≤ h*d := by
        apply (mixed_witness_bound G A S pS Z ?_).trans cap
        intro B hB
        obtain ⟨u,hu,v,hv,edge⟩ := touches G hB.2
        exact ⟨v,Finset.mem_biUnion.mpr ⟨u,hu,by simpa [neighbors] using edge⟩,hv⟩
      have p1 := count P init
      have p2 := count Q p
      omega
    · have empty : mixed G {v} P = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro B ⟨hB,bad⟩
        obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hB
        exact bad (singles G v y)
      have limit : (mixed G {v} Q).ncard ≤ h := by
        apply (mixed_witness_bound G {v} Q p ((neighbors G v) ∩ U) ?_).trans (incident v)
        intro B hB
        obtain ⟨u,hu,z,hz,edge⟩ := touches G hB.2
        have eq : u = v := Finset.mem_singleton.mp hu
        subst u
        rcases classes B hB.1 with ⟨bu,_⟩|⟨y,rfl⟩
        · exact ⟨z,Finset.mem_inter.mpr ⟨by simpa [neighbors] using edge,bu hz⟩,hz⟩
        · exact (hB.2 (singles G v y)).elim
      have hle := Nat.le_mul_of_pos_right h hd
      rw [empty,Set.ncard_empty]
      omega

end Lax552819Proofs.ContractionStages
