import Lax552819.ProjectionGames

/-!
---
title: Local projection tests and simultaneous label lists
type: lemma
---
Each test consists of $m$ distinct edges at one right variable. The formula
leaves force a nonempty set of at most $m-1$ compatible tuples. At each
left endpoint, every function constant on the tuple labels must have its
constant value among the selected atoms. If there are at most $L$ selected
values per function, lists of sizes $(m-1)L$ and $(m-1)^2L$ suffice
simultaneously for every edge.
-/

namespace Lax552819.LocalTests

open ProjectionGames

abbrev Selections (g : Game) (L : ℕ) :=
  Fin g.leftSize → (Fin g.leftAlphabet → Fin (L+1)) → Finset (Fin (L+1))

def HasLocalWitnesses (g : Game) (m L : ℕ) : Prop :=
  ∃ W : Selections g L, (∀ x f, (W x f).card ≤ L) ∧
    ∀ (y : Fin g.rightSize) (E : Finset (Fin g.edgeCount)),
      E.card = m → (∀ e ∈ E, g.right e = y) →
      ∃ T : Finset (LeftLabels g × Fin g.rightAlphabet), T.Nonempty ∧ T.card ≤ m-1 ∧
        (∀ e ∈ E, ∀ a ∈ T, g.project e (a.1 (g.left e)) = a.2) ∧
        ∀ e ∈ E, ∀ f b, (∀ a ∈ T, f (a.1 (g.left e)) = b) → b ∈ W (g.left e) f

axiom list_lemma (g : Game) (m L : ℕ) (hm : 2 ≤ m) (hL : 0 < L) :
  HasLocalWitnesses g m L → ListsMeet g ((m-1)*L) ((m-1)*((m-1)*L))

end Lax552819.LocalTests
