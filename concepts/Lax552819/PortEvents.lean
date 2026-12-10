import Lax552819.Precedence

/-!
---
title: Touching ports and counting raw labels
type: lemma
---
In a threshold connection a target collision forces an earlier collision
of two bank words and a still earlier input collision. Within a raw
variable, the private guards separate the selected labels and the common
coordinates bound how many of them a low-width sequence can select.
-/

namespace Lax552819.PortEvents

open Widths Lax185574.ConstructionWidth

abbrev Bits (m : ℕ) := Fin m → Bool

def Collision {G : Graph} (s : Construction G) (k : Fin s.val.length) {I : Type}
    (port : I → Fin G.n) : Prop :=
  ∃ x y, x ≠ y ∧ s.val[k.val].color (port x) = s.val[k.val].color (port y)

structure Connection (G : Graph) (m q : ℕ) where
  site : (Fin q ⊕ (Fin q × Bits m) ⊕ (Fin m × Fin q)) ↪ Fin G.n
  threshold : ∀ u j w, G.edges.Adj (site (.inl u)) (site (.inr (.inl (j,w)))) ↔ j ≤ u
  coordinate : ∀ j (w : Bits m) i u,
    G.edges.Adj (site (.inr (.inl (j,w)))) (site (.inr (.inr (i,u)))) ↔ w i = true

def Connection.target {G : Graph} {m q} (c : Connection G m q) (u : Fin q) := c.site (.inl u)
def Connection.bank {G : Graph} {m q} (c : Connection G m q) (j : Fin q) (w : Bits m) :=
  c.site (.inr (.inl (j,w)))
def Connection.input {G : Graph} {m q} (c : Connection G m q) (i : Fin m) (u : Fin q) :=
  c.site (.inr (.inr (i,u)))

/-- All banks of a label are adjacent to one private guard, and every raw
word has the prescribed incidences with the common coordinate vertices. -/
structure RawVariable (G : Graph) (m q labels banks : ℕ) where
  site : (Fin m ⊕ (Fin labels × Fin q) ⊕ (Fin labels × Fin banks × Bits m)) ↪ Fin G.n
  guardAdj : ∀ b j w b' u, G.edges.Adj (site (.inr (.inr (b,j,w)))) (site (.inr (.inl (b',u)))) ↔ b = b'
  coordAdj : ∀ b j (w : Bits m) i, G.edges.Adj (site (.inr (.inr (b,j,w)))) (site (.inl i)) ↔ w i = true

def RawVariable.bank {G : Graph} {m q l h} (v : RawVariable G m q l h) (b : Fin l) (j : Fin h) (w : Bits m) :=
  v.site (.inr (.inr (b,j,w)))
def RawVariable.guard {G : Graph} {m q l h} (v : RawVariable G m q l h) (b : Fin l) (u : Fin q) :=
  v.site (.inr (.inl (b,u)))
def RawVariable.coord {G : Graph} {m q l h} (v : RawVariable G m q l h) (i : Fin m) := v.site (.inl i)

axiom input_before {G : Graph} {m q : ℕ} (c : Connection G m q) (s : Construction G)
    (nq : 2*constructionWidth 1 s.val + 1 < q) (nb : 2*constructionWidth 1 s.val + 1 < 2^m)
    (k : Fin s.val.length) (hit : Collision s k c.target) :
    ∃ i, ∃ j < k, Collision s j (c.input i)

axiom selected_bound {G : Graph} {m q l h : ℕ} (v : RawVariable G m q l h)
    (s : Construction G) (k : Fin s.val.length) (large : 2*constructionWidth 1 s.val < q)
    (guards : ∀ b, ¬Collision s k (v.guard b)) (W : Finset (Fin l))
    (chosen : ∀ b ∈ W, ∃ j, Collision s k (v.bank b j)) :
    W.card ≤ m * constructionWidth 1 s.val

end Lax552819.PortEvents
