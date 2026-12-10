import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

/-!
---
title: Rounding two lists of projection-game labels
type: lemma
---
Pad the left and right lists to fixed lengths $B$ and $\ell B$ by repeating
entries. Choose one position for the entire left side and one for the right.
If every edge admits a compatible pair of positions, some such choice satisfies
at least a $1/(\ell B^2)$ fraction of the edge indices. Parallel edges are counted
separately.
-/

namespace Lax552819.ListRounding

noncomputable def score {E I J : Type} [Fintype E] (win : E → I → J → Prop) (i : I) (j : J) : ℕ := by
  classical exact (Finset.univ.filter fun e => win e i j).card

axiom round {E I J : Type} [Fintype E] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (win : E → I → J → Prop) (h : ∀ e, ∃ i j, win e i j) :
    ∃ i j, Fintype.card E ≤ Fintype.card I * Fintype.card J * score win i j

end Lax552819.ListRounding
