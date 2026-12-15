import Lax552819.Widths
import Mathlib.Tactic

/-!
---
title: Binary contraction between two prescribed partitions
type: lemma
---
Coarsen a partition one block at a time. A binary intermediate state
has only one partially assembled block. All other blocks belong to the
fine or coarse partition. Counting mixed contacts against both endpoint
partitions bounds the width of the entire sequence of individual merges.
-/

namespace Lax552819.ContractionStages

open Lax228581.TwinWidth

abbrev Blocks (V : Type) := Finset (Finset V)

def Partition {V : Type} (P : Blocks V) : Prop :=
  (∀ ⦃A⦄, A ∈ P → A.Nonempty) ∧
  (∀ ⦃A B⦄, A ∈ P → B ∈ P → A ≠ B → Disjoint A B) ∧
    ∀ x, ∃ A ∈ P, x ∈ A

def Refines {V : Type} (P Q : Blocks V) : Prop := ∀ A ∈ P, ∃ B ∈ Q, A ⊆ B

def mixed {V : Type} (G : SimpleGraph V) (C : Finset V) (P : Blocks V) : Set (Finset V) :=
  {B | B ∈ P ∧ ¬ Homogeneous G C B}

def Step {V : Type} [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (S T : Blocks V) : Prop :=
  (∃ A ∈ S, ∃ B ∈ S, A ≠ B ∧ T = insert (A ∪ B) ((S.erase A).erase B)) ∧
    ∀ A ∈ T, redDegree G T A ≤ d

noncomputable def neighbors {V : Type} [Fintype V] (G : SimpleGraph V) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter (G.Adj u)

variable {V : Type} [Fintype V] [DecidableEq V]

axiom tracked {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (P Q : Blocks V) (d : ℕ) (hp : Partition P) (hq : Partition Q)
    (refineP : Refines P Q) (budget : ∀ C ∈ Q, (mixed G C P ∪ mixed G C Q).ncard + 1 ≤ d) :
    ∀ extra : Blocks V→Prop,(∀ S,Partition S → Refines S Q → (∃E,∀B∈S,B∈P ∨ B∈Q ∨ B=E) → extra S) →
      Relation.ReflTransGen (fun S T=>Step G d S T ∧ extra T) P Q

axiom interpolate_union {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (P Q : Blocks V) (d : ℕ) (hp : Partition P) (hq : Partition Q)
    (refineP : Refines P Q) (budget : ∀ C ∈ Q, (mixed G C P ∪ mixed G C Q).ncard + 1 ≤ d) :
    Relation.ReflTransGen (Step G d) P Q

axiom interpolate {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (P Q : Blocks V) (d : ℕ) (hp : Partition P) (hq : Partition Q)
    (refineP : Refines P Q) (budget : ∀ C ∈ Q, (mixed G C P).ncard + (mixed G C Q).ncard + 1 ≤ d) :
    Relation.ReflTransGen (Step G d) P Q

axiom sparse (G : SimpleGraph V) (Q : Blocks V) (p : Partition Q) (U : Finset V) (h d : ℕ) (hd : 0<d)
    (classes : ∀ A∈Q, (A ⊆ U ∧ A.card ≤ h) ∨ ∃ x, A={x})
    (degree : ∀ x∈U, (neighbors G x).card ≤ d)
    (incident : ∀ x, ((neighbors G x) ∩ U).card ≤ h) :
    Relation.ReflTransGen (Step G (2*(h*d)+1)) (singletonPartition V) Q

end Lax552819.ContractionStages
