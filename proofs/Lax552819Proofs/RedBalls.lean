import Lax552819.Widths
import Mathlib.Tactic

namespace Lax552819Proofs.RedBalls
open Lax552819.Widths Lax228581.TwinWidth

noncomputable def next {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) := by
  classical
  exact Finset.univ.filter (G.Adj v)

private theorem next_mem {V : Type} [Fintype V] (G : SimpleGraph V) {x y : V} : y∈next G x ↔ G.Adj x y := by
  classical
  simp [next]

noncomputable def reach {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℕ) (v : V) : Finset V :=
  match r with
  | 0 => {v}
  | n+1 => insert v ((next G v).biUnion (reach G n))

private theorem covers {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℕ) {x y : V}
    (w : G.Walk x y) (le : w.length≤r) : y∈reach G r x := by
  induction r generalizing x y with
  | zero =>
    have e := w.eq_of_length_eq_zero (by omega)
    simp [reach,e]
  | succ h ih =>
    cases w with
    | nil => exact Finset.mem_insert_self ..
    | cons edge tail =>
      apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      exact ⟨_,(next_mem G).mpr edge,ih tail (by simpa using le)⟩

private theorem capacity {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (degree : ∀ v,(next G v).card≤d) (r : ℕ) (v : V) :
    (reach G r v).card ≤ ∑ j ∈ Finset.range (r+1), d^j := by
  induction r generalizing v with
  | zero => simp [reach]
  | succ r ih =>
    have one := Finset.card_insert_le v ((next G v).biUnion (reach G r))
    have two := Finset.card_biUnion_le (s:=next G v) (t:=reach G r)
    have three := Finset.sum_le_sum (s:=next G v) (fun w _ => ih w)
    have four := Nat.mul_le_mul_right (∑ j ∈ Finset.range (r+1), d^j) (degree v)
    simp only [Finset.sum_const, nsmul_eq_mul] at three
    have sum : (∑ j ∈ Finset.range (r+2),d^j) = d*(∑ j ∈ Finset.range (r+1),d^j)+1 := by
      rw [Finset.sum_range_succ',Finset.mul_sum]
      simp only [pow_succ',pow_zero]
    change (insert v ((next G v).biUnion (reach G r))).card ≤ _
    exact (one.trans (Nat.add_le_add_right (two.trans (three.trans four)) 1)).trans_eq sum.symm

variable {G : Graph} {d : ℕ}
private theorem reds {P : Finset (Finset (Fin G.n))} (A B : Finset (Fin G.n)) (e : (redGraph (G:=G) P).Adj A B) :
    A∈P ∧ B∈P ∧ B≠A ∧ ¬Homogeneous G.edges A B := by
  obtain ⟨ne,ab|ba⟩:=e
  · exact ⟨ab.1,ab.2.1,ne.symm,ab.2.2⟩
  · refine ⟨ba.2.1,ba.1,ne.symm,fun h=>ba.2.2 ?_⟩
    rcases h with yes|no
    · exact .inl fun b hb a ha => (yes a ha b hb).symm
    · exact .inr fun b hb a ha edge => no a ha b hb edge.symm

/--
---
conclusion: Lax552819.Widths.degree_balls
---
A red neighbor belongs to the current partition and counts towards its red degree. From a center, each of at most $d$ neighbors starts a walk of remaining length at most $r-1$. Induction bounds the number of reachable blocks by the geometric sum.
-/
theorem degree_balls (s : PartitionSequence G.edges d) (r : ℕ) :
    RedBallBound s r (∑ j ∈ Finset.range (r+1),d^j) := by
  classical
  intro i hi A hA
  let H := redGraph (G:=G) (s.partition i)
  have deg (x : Finset (Fin G.n)) : (next H x).card ≤ d := by
    by_cases hx : x∈s.partition i
    · have sub : (next H x : Set _) ⊆ {B | B ∈ s.partition i ∧ B ≠ x ∧ ¬Homogeneous G.edges x B} := by
        intro B hB
        exact (reds x B ((next_mem H).mp hB)).2
      have bound := Set.ncard_le_ncard sub
      rw [Set.ncard_coe_finset] at bound
      exact bound.trans (s.redDegree_le i hi hx)
    · have empty : next H x = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hx (reds x y ((next_mem H).mp hy)).1
      simp [empty]
  have sub : {K | ∃ w : H.Walk A K, w.length ≤ r} ⊆ (reach H r A : Set _) := by
    rintro K ⟨w,len⟩
    exact covers H r w len
  have bound := Set.ncard_le_ncard sub
  rw [Set.ncard_coe_finset] at bound
  exact bound.trans (capacity H d deg r A)

end Lax552819Proofs.RedBalls
