import Lax552819.GridStrips

/-!
---
title: Folding partitions indexed by base digits
type: lemma
---
For a given pair of labels, equal coordinates on the overlap leave only
the other displayed digits free. This bounds the number of neighboring
parts. For nested coordinate sets differing by at most 1 digit, remove
each digit in decreasing order of the number of coordinates of the labels.
The entire fold then costs at most one free digit per neighbor.
-/

namespace Lax552819.GridCoordinates

open GridStrips ContractionStages

/-- Every edge has one of the allowed pairs of labels; its endpoints agree on all their common coordinates. -/
structure Chart {V I B : Type} (G : SimpleGraph V) (H : ℕ) where
  label : V → B
  digits : V → I → Fin H
  mask : B → Finset I
  near : B → Finset B
  labelAdj : ∀ u v, G.Adj u v → label v ∈ near (label u)
  matchAdj : ∀ u v, G.Adj u v → ∀ i∈mask (label u), i∈mask (label v) → digits u i=digits v i

def key {V I B : Type} [DecidableEq I] {G : SimpleGraph V} {H : ℕ}
    (C : Chart (I:=I) (B:=B) G H) (hH : 0<H) (M : B→Finset I) (v : V) : B × (I → Fin H) :=
  (C.label v,fun i => if i∈M (C.label v) then C.digits v i else ⟨0,hH⟩)

variable {V I B : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [DecidableEq B]
  {G : SimpleGraph V} {H : ℕ} (C : Chart (I:=I) (B:=B) G H) (hH : 0<H)

axiom step (P Q : B→Finset I) (p : ∀ b,P b⊆C.mask b) (sub : ∀ b,Q b⊆P b) (d : ℕ)
    (budget : ∀ u, (∑ b∈C.near (C.label u), H^((P b) \ (Q (C.label u))).card) ≤ d) :
    Relation.ReflTransGen (Step G (2*d+1)) (parts (key C hH P)) (parts (key C hH Q))

axiom collapse (d : ℕ)
    (nested : ∀ a, ∀ b∈C.near a, C.mask b ⊆ C.mask a ∨ C.mask a ⊆ C.mask b)
    (one : ∀ a, ∀ b∈C.near a, (C.mask b \ C.mask a).card ≤ 1)
    (budget : ∀ a, (∑ b∈C.near a, if (C.mask b).Nonempty then H else 1) ≤ d) :
    Relation.ReflTransGen (Step G (2*d+1)) (parts (key C hH C.mask)) (parts C.label)

end Lax552819.GridCoordinates
