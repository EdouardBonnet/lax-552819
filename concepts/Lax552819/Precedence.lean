import Lax552819.Widths

/-!
---
title: First touches and distinguishers
type: lemma
---
When two states first share a block, every vertex distinguishing them has a
resolved pair to one of them. Its block is visible from one of the two states,
and the joint block is visible from the distinguisher. More than $2h+1$
distinguishers cannot all have had different colors immediately before this
step in a sequence of radius-1 width $h$. Applying this twice gives the
precedence of an input touch over a target touch.
-/

namespace Lax552819.Precedence

open Widths Lax185574.PartialGraphs Lax185574.ConstructionWidth

def Distinguishes (G : Graph) (z x y : Fin G.n) : Prop :=
  x ≠ z ∧ y ≠ z ∧ ¬(G.edges.Adj x z ↔ G.edges.Adj y z)

def visible {n : ℕ} (H : PartialGraph (Fin n)) (v : Fin n) : Set ℕ := H.color '' H.ball 1 v

axiom resolved_witness {G : Graph} (s : Construction G) (i : ℕ) (hi : i < s.val.length)
    {x y z : Fin G.n} (hxy : s.val[i].color x = s.val[i].color y) (hz : Distinguishes G z x y) :
    s.val[i].color z ∈ visible s.val[i] x ∪ visible s.val[i] y ∧
      s.val[i].color x ∈ visible s.val[i] z

axiom earlier_touch {G : Graph} (s : Construction G) (i : ℕ) (hi : i+1 < s.val.length)
    {x y : Fin G.n} (together : s.val[i+1].color x = s.val[i+1].color y)
    (Z : Finset (Fin G.n)) (hz : ∀ z ∈ Z, Distinguishes G z x y)
    (large : 2 * constructionWidth 1 s.val + 1 < Z.card) :
    ¬Set.InjOn s.val[i].color (Z : Set (Fin G.n))

end Lax552819.Precedence
