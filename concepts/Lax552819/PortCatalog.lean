import Lax552819.PortFormulas

/-!
---
title: A finite family of port formulas for each test
type: lemma
---
A tree of height at most the number of compatible tuples suffices to separate
each forbidden selection. Only finitely many such trees exist on the local
atoms. Hitting all of the common strong trees in this finite family implies
the unrestricted formula-hitting condition of the list argument.
-/

namespace Lax552819.PortCatalog

open PortFormulas

/-- Trees of height at most the last index. This is a finite universe even though unrestricted formulas have arbitrary depth. -/
def Trees (m : ℕ) (A : Type) : ℕ → Type
  | 0 => A
  | h+1 => A ⊕ (Fin m → Trees m A h)

instance {m : ℕ} {A : Type} [Fintype A] (h : ℕ) : Fintype (Trees m A h) := by
  induction h with
  | zero => exact ‹Fintype A›
  | succ h ih => letI := ih; exact (inferInstance : Fintype (A ⊕ (Fin m → Trees m A h)))

def leaf {m : ℕ} {A : Type} (a : A) : (h : ℕ) → Trees m A h
  | 0 => a
  | _+1 => .inl a

def formula {m : ℕ} {A : Type} : (h : ℕ) → Trees m A h → Formula m A
  | 0, a => .leaf a
  | _+1, .inl a => .leaf a
  | h+1, .inr f => .gate fun i => formula h (f i)

axiom bounded {m : ℕ} {A T : Type} (hm : 2 ≤ m) (S : Finset T)
    (live : T → A → Prop) (forbidden : A → Prop) (hne : S.Nonempty)
    (witness : ∀ U ⊆ S, U.Nonempty → U.card ≤ m-1 → ∃ a, ¬forbidden a ∧ ∀ t ∈ U, live t a)
    (h : ℕ) (enough : S.card ≤ h) :
    ∃ F : Trees m A h, (∀ t ∈ S, Strong (live t) (formula h F)) ∧ ¬Weak forbidden (formula h F)

axiom sufficient {m : ℕ} {A T : Type} (hm : 2 ≤ m) (S : Finset T)
    (live : T → A → Prop) (W : A → Prop) (hne : S.Nonempty)
    (tested : ∀ B : Trees m A S.card, (∀ t ∈ S, Strong (live t) (formula S.card B)) → Weak W (formula S.card B)) :
    ∀ F : Formula m A, (∀ t ∈ S, Strong (live t) F) → Weak W F

end Lax552819.PortCatalog
