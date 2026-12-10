import Lax552819Proofs.Restriction
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Tactic

namespace Lax552819Proofs.DisjointUnion

open Lax552819.Widths Lax228581.TwinWidth Lax228581Proofs.Main
open Lax552819Proofs.Restriction

def left (n m : ℕ) : Fin n ↪ Fin (n+m) :=
  ⟨fun x => finSumFinEquiv (Sum.inl x),fun _ _ eq => Sum.inl.inj (finSumFinEquiv.injective eq)⟩

def right (n m : ℕ) : Fin m ↪ Fin (n+m) :=
  ⟨fun x => finSumFinEquiv (Sum.inr x),fun _ _ eq => Sum.inr.inj (finSumFinEquiv.injective eq)⟩

abbrev union (G T : Graph) : Graph where
  n := G.n+T.n
  nonempty := Nat.add_pos_left G.nonempty _
  edges := (G.edges ⊕g T.edges).comap finSumFinEquiv.symm

theorem left_graph (G T : Graph) : G.edges = (union G T).edges.comap (left G.n T.n) := by
  ext x y; simp [left]

theorem right_graph (G T : Graph) : T.edges = (union G T).edges.comap (right G.n T.n) := by
  ext x y; simp [right]

theorem different {n m : ℕ} (x : Fin n) (y : Fin m) : left n m x ≠ right n m y :=
  by intro eq; cases finSumFinEquiv.injective eq

theorem eitherSide {n m : ℕ} (z : Fin (n+m)) : (∃ x, left n m x = z) ∨ (∃ y, right n m y = z) := by
  obtain ⟨x | y,rfl⟩ := finSumFinEquiv.surjective z
  · exact .inl ⟨x,rfl⟩
  · exact .inr ⟨y,rfl⟩

def paired {n m : ℕ} (P : Finset (Finset (Fin n))) (Q : Finset (Finset (Fin m))) :=
  P.image (Finset.map (left n m)) ∪ Q.image (Finset.map (right n m))

private theorem separate {V W X : Type} (e : V ↪ X) (f : W ↪ X) (dis : ∀ x y, e x ≠ f y)
    {A : Finset V} (ha : A.Nonempty) {B : Finset W} : A.map e ≠ B.map f := by
  obtain ⟨x,hx⟩ := ha
  intro eq
  have hx' : e x ∈ B.map f := eq ▸ Finset.mem_map_of_mem _ hx
  obtain ⟨y,_,h⟩ := Finset.mem_map.mp hx'
  exact dis x y h.symm

private theorem map_step {V W X : Type} [DecidableEq V] [DecidableEq W] [DecidableEq X]
    (e : V ↪ X) (f : W ↪ X) (dis : ∀ x y, e x ≠ f y)
    {P P' : Finset (Finset V)} (Q : Finset (Finset W)) (part : IsPartitionFamily P) (step : Merges P P') :
    Merges (P.image (Finset.map e) ∪ Q.image (Finset.map f))
      (P'.image (Finset.map e) ∪ Q.image (Finset.map f)) := by
  classical
  obtain ⟨A,hA,B,hB,ne,rfl⟩ := step
  have outside {S : Finset V} (hs : S ∈ P) : S.map e ∉ Q.image (Finset.map f) := by
    rintro hm
    obtain ⟨Y,_,eq⟩ := Finset.mem_image.mp hm
    exact separate e f dis (part.1 hs) eq.symm
  refine ⟨A.map e,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hA),
    B.map e,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hB),
    fun eq => ne (Finset.map_injective e eq),?_⟩
  simp only [Finset.image_insert,Finset.map_union,Finset.image_erase (Finset.map_injective e),
    Finset.erase_union_distrib,Finset.erase_eq_of_notMem (outside hA),Finset.erase_eq_of_notMem (outside hB),
    Finset.insert_union]

private theorem lift_red {V X : Type} [Fintype V] [Fintype X] [DecidableEq V] [DecidableEq X]
    {J : SimpleGraph X} {G : SimpleGraph V} (e : V ↪ X) (he : G = J.comap e)
    (P : Finset (Finset V)) (Q : Finset (Finset X)) (A : Finset V)
    (cross : ∀ B ∈ Q, Homogeneous J (A.map e) B) :
    redDegree J (P.image (Finset.map e) ∪ Q) (A.map e) ≤ redDegree G P A := by
  classical
  let allred := {B | B ∈ P.image (Finset.map e) ∪ Q ∧ B ≠ A.map e ∧ ¬Homogeneous J (A.map e) B}
  let red := {B | B ∈ P ∧ B ≠ A ∧ ¬Homogeneous G A B}
  have sub : allred ⊆ Finset.map e '' red := by
    rintro B ⟨hB,ne,mixed⟩
    rcases Finset.mem_union.mp hB with hb | hb
    · obtain ⟨B,hpart,rfl⟩ := Finset.mem_image.mp hb
      refine ⟨B,⟨hpart,fun h => ne (congrArg _ h),?_⟩,rfl⟩
      rw [he]
      rintro (yes | no)
      · apply mixed; left; intro x hx y hy
        obtain ⟨x,hxA,rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨y,hyB,rfl⟩ := Finset.mem_map.mp hy
        exact yes x hxA y hyB
      · apply mixed; right; intro x hx y hy
        obtain ⟨x,hxA,rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨y,hyB,rfl⟩ := Finset.mem_map.mp hy
        exact no x hxA y hyB
    · exact (mixed (cross B hb)).elim
  exact (Set.ncard_le_ncard sub).trans Set.ncard_image_le

private theorem paired_bound {G T : Graph} {d : ℕ} {P : Finset (Finset (Fin G.n))} {Q : Finset (Finset (Fin T.n))}
    (hP : Bounded G.edges d P) (hQ : Bounded T.edges d Q) :
    Bounded (union G T).edges d (paired P Q) := by
  classical
  intro A hA
  rcases Finset.mem_union.mp hA with h | h
  · obtain ⟨A,hpart,rfl⟩ := Finset.mem_image.mp h
    apply (lift_red _ (left_graph G T) P _ A ?_).trans (hP _ hpart)
    intro B hb
    obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hb
    right
    intro x hx y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hy
    simp [left,right]
  · obtain ⟨A,hpart,rfl⟩ := Finset.mem_image.mp h
    rw [paired,Finset.union_comm]
    apply (lift_red _ (right_graph G T) Q _ A ?_).trans (hQ _ hpart)
    intro B hb
    obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hb
    right
    intro x hx y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hy
    simp [left,right]

private theorem paired_initial (n m : ℕ) :
    paired (singletonPartition (Fin n)) (singletonPartition (Fin m)) = singletonPartition (Fin (n+m)) := by
  ext B
  constructor
  · intro h
    obtain h | h := Finset.mem_union.mp h
    all_goals
      obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hA
      exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,(Finset.map_singleton ..).symm⟩
  · intro h
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨x,rfl⟩ | ⟨y,rfl⟩ := eitherSide z
    · apply Finset.mem_union_left; exact Finset.mem_image.mpr ⟨{x},Finset.mem_image_of_mem _ (Finset.mem_univ x),Finset.map_singleton ..⟩
    · apply Finset.mem_union_right; exact Finset.mem_image.mpr ⟨{y},Finset.mem_image_of_mem _ (Finset.mem_univ y),Finset.map_singleton ..⟩

theorem last_partition {G : Graph} {d : ℕ} (s : PartitionSequence G.edges d) :
    s.partition s.stepCount = {Finset.univ} := by
  let P := s.partition s.stepCount
  have part := isPartitionFamily_partition s s.stepCount le_rfl
  obtain ⟨A,hA,_⟩ := part.2.2 (⟨0,G.nonempty⟩ : Fin G.n)
  have same {B} (hB : B ∈ P) : B = A := Finset.card_le_one.mp s.ends _ hB _ hA
  have full : A = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro x
    obtain ⟨B,hB,hx⟩ := part.2.2 x
    exact same hB ▸ hx
  apply Finset.ext
  intro B; simp only [Finset.mem_singleton]
  exact ⟨fun hb => (same hb).trans full, fun h => (h.trans full.symm) ▸ hA⟩

private theorem final_merge (G T : Graph) :
    Merges (paired ({Finset.univ} : Finset (Finset (Fin G.n))) ({Finset.univ} : Finset (Finset (Fin T.n))))
      {Finset.univ} := by
  classical
  let A := Finset.univ.map (left G.n T.n)
  let B := Finset.univ.map (right G.n T.n)
  have la : (Finset.univ : Finset (Fin G.n)).Nonempty := ⟨⟨0,G.nonempty⟩,Finset.mem_univ _⟩
  have ne : A ≠ B := separate _ _ different la
  have all : A ∪ B = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro z
    obtain ⟨x,rfl⟩ | ⟨y,rfl⟩ := eitherSide z
    · exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (Finset.mem_univ x))
    · exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ (Finset.mem_univ y))
  have pair : paired ({Finset.univ} : Finset (Finset (Fin G.n))) ({Finset.univ} : Finset (Finset (Fin T.n))) = {A,B} := by simp [paired,A,B]
  rw [pair]
  exact ⟨A,by simp,B,by simp,ne,by simp [ne,all]⟩

def twinParts (G T : Graph) {d k : ℕ} (s : PartitionSequence G.edges d) (t : PartitionSequence T.edges k)
    (i : ℕ) : Finset (Finset (Fin (G.n+T.n))) :=
  if i ≤ s.stepCount+t.stepCount then paired (s.partition (min i s.stepCount)) (t.partition (i-s.stepCount))
  else {Finset.univ}

def twinSequence (G T : Graph) {d k : ℕ} (s : PartitionSequence G.edges d) (t : PartitionSequence T.edges k) :
    PartitionSequence (union G T).edges (max d k) where
  stepCount := s.stepCount+t.stepCount+1
  partition := twinParts G T s t
  starts := by simpa [twinParts,s.starts,t.starts] using paired_initial G.n T.n
  ends := by simp [twinParts]
  step_merges i hi := by
    change Merges _ _
    by_cases l : i < s.stepCount
    · have h₁ : i ≤ s.stepCount + t.stepCount := by omega
      have h₂ : i+1 ≤ s.stepCount + t.stepCount := by omega
      simp only [twinParts,if_pos h₁,if_pos h₂,Nat.min_eq_left (by omega : i ≤ s.stepCount),
        Nat.min_eq_left (by omega : i+1 ≤ s.stepCount),Nat.sub_eq_zero_of_le (by omega : i ≤ s.stepCount),
        Nat.sub_eq_zero_of_le (by omega : i+1 ≤ s.stepCount)]
      exact map_step _ _ different _ (isPartitionFamily_partition s _ (by omega)) (s.step_merges i l)
    · by_cases r : i < s.stepCount+t.stepCount
      · have h₁ : i ≤ s.stepCount+t.stepCount := by omega
        have h₂ : i+1 ≤ s.stepCount+t.stepCount := by omega
        simp only [twinParts,if_pos h₁,if_pos h₂,Nat.min_eq_right (by omega : s.stepCount ≤ i),
          Nat.min_eq_right (by omega : s.stepCount ≤ i+1),show i+1-s.stepCount = (i-s.stepCount)+1 by omega]
        have step := map_step (right G.n T.n) (left G.n T.n) (fun y x => (different x y).symm)
          (s.partition s.stepCount) (isPartitionFamily_partition t (i-s.stepCount) (by omega))
          (t.step_merges (i-s.stepCount) (by omega))
        simpa only [paired,Finset.union_comm] using step
      · have eq : i = s.stepCount+t.stepCount := by omega
        subst i
        simpa [twinParts,last_partition s,last_partition t] using final_merge G T
  redDegree_le i hi A hA := by
    by_cases le : i ≤ s.stepCount+t.stepCount
    · have hb := paired_bound (G := G) (T := T) (d := max d k)
        (P := s.partition (min i s.stepCount)) (Q := t.partition (i-s.stepCount))
        (fun B h => (s.redDegree_le _ (min_le_right ..) h).trans (le_max_left ..))
        (fun B h => (t.redDegree_le _ (by omega) h).trans (le_max_right ..))
      simpa [twinParts,le] using (hb A (by simpa [twinParts,le] using hA))
    · have a : A = Finset.univ := by simpa [twinParts,le] using hA
      simp [twinParts,le,a,redDegree,← and_assoc]

theorem measure {G : Graph} {d : ℕ} (s : PartitionSequence G.edges d) : contractionWidth s ≤ d :=
  Finset.sup_le fun i h => Finset.sup_le fun B hb =>
    s.redDegree_le i (by have := Finset.mem_range.mp h; omega) hb

def tighten {G : Graph} {d : ℕ} (s : PartitionSequence G.edges d) :
    PartitionSequence G.edges (contractionWidth s) := by
  refine {s with redDegree_le := ?_}
  intro i hi A h
  exact (Finset.le_sup h).trans
    (Finset.le_sup (f := fun j => (s.partition j).sup (redDegree G.edges (s.partition j)))
      (Finset.mem_range.mpr (by omega : i < s.stepCount+1)))

end Lax552819Proofs.DisjointUnion
