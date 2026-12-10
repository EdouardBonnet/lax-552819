import Lax552819.LocalTests

/-!
---
title: Two evaluation rules for port formulas
type: lemma
---
A monotone formula of arity $m$ has two uses in the reduction. For a
compatible tuple, $m-1$ successful children suffice. For soundness, tracing
one successful child at each gate reaches a selected leaf. The variables of
one test are only the left endpoints of its $m$ edges.
-/

namespace Lax552819.PortFormulas

open ProjectionGames LocalTests

inductive Formula (m : ℕ) (A : Type)
  | leaf (a : A)
  | gate (children : Fin m → Formula m A)

def Strong {m : ℕ} {A : Type} (live : A → Prop) : Formula m A → Prop
  | .leaf a => live a
  | .gate f => ∃ I : Finset (Fin m), m-1 ≤ I.card ∧ ∀ i ∈ I, Strong live (f i)

def Weak {m : ℕ} {A : Type} (live : A → Prop) : Formula m A → Prop
  | .leaf a => live a
  | .gate f => ∃ i, Weak live (f i)

abbrev Endpoints (g : Game) (E : Finset (Fin g.edgeCount)) := ↥(E.image g.left)

abbrev Tuple (g : Game) (E : Finset (Fin g.edgeCount)) :=
  (Endpoints g E → Fin g.leftAlphabet) × Fin g.rightAlphabet

abbrev Atom (g : Game) (E : Finset (Fin g.edgeCount)) (L : ℕ) :=
  Endpoints g E × (Fin g.leftAlphabet → Fin (L+1)) × Fin (L+1)

def Compatible (g : Game) (E : Finset (Fin g.edgeCount)) (t : Tuple g E) : Prop :=
  ∀ e (he : e ∈ E), g.project e (t.1 ⟨g.left e,Finset.mem_image_of_mem _ he⟩) = t.2

def Carries {g : Game} {E : Finset (Fin g.edgeCount)} {L : ℕ} (t : Tuple g E) (a : Atom g E L) : Prop :=
  a.2.1 (t.1 a.1) = a.2.2

def Selected {g : Game} {E : Finset (Fin g.edgeCount)} {L : ℕ} (W : Selections g L) (a : Atom g E L) : Prop :=
  a.2.2 ∈ W a.1.val a.2.1

/-- A local formula separates any forbidden selection for which every small
nonempty subfamily has a common atom outside that selection. -/
axiom separate {m : ℕ} {A T : Type} [Fintype T] (hm : 2 ≤ m) (S : Finset T)
    (live : T → A → Prop) (forbidden : A → Prop) (hne : S.Nonempty)
    (witness : ∀ U ⊆ S, U.Nonempty → U.card ≤ m-1 → ∃ a, ¬forbidden a ∧ ∀ t ∈ U, live t a) :
    ∃ F : Formula m A, (∀ t ∈ S, Strong (live t) F) ∧ ¬Weak forbidden F

/-- Hitting every common strong formula in every test gives exactly the local
witnesses required by the list lemma. -/
axiom decode {g : Game} {m L : ℕ} (hm : 2 ≤ m) (W : Selections g L)
    (few : ∀ x f, (W x f).card ≤ L)
    (hit : ∀ (y : Fin g.rightSize) (E : Finset (Fin g.edgeCount)), E.card = m →
      (∀ e ∈ E, g.right e = y) →
        (∃ t : Tuple g E, Compatible g E t) ∧
        ∀ F : Formula m (Atom g E L), (∀ t : Tuple g E, Compatible g E t → Strong (Carries t) F) →
          Weak (Selected W) F) : HasLocalWitnesses g m L

end Lax552819.PortFormulas
