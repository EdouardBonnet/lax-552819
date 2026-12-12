import Lax552819.RestorationBalls

/-!
---
title: Counting red walks along completed inputs to a formula
type: lemma
---
When a formula is isolated in the graph obtained by removing the wire interiors, distinct formulas are more than $2r$ apart. An ordinary walk starting at its last wire position can reach only the last $r+1$ positions of that same input. The resulting red-ball bound is linear in the number of inputs.
-/

namespace Lax552819.InputArms
open Lax552819 GroupBalls RestorationBalls

variable {C E U:Type} {L:ℕ}
variable (G:SimpleGraph C) (s t:E→C) (K:SimpleGraph (Vertex C E L))
variable (edges:∀a b,K.Adj a b→edge G s t a b)
variable [Fintype C] [Fintype E] [DecidableEq C] [DecidableEq E] [DecidableEq U]

include edges in
axiom linear (H:SimpleGraph U) (tag:U→Vertex C E L) (cell:Vertex C E L→Finset U) (major:C→Prop)
    (r m d b A T B:ℕ) (hm:0<m) (space:2*r+1<L) (tip:Fin L) (endAt:tip.val+1=L)
    (neighbors:C→Finset C) (ends:C→Finset (E×Fin L)) (isolated:∀h,major h→∀v,¬G.Adj h v)
    (small:∀c,¬major c→(neighbors c).card≤d) (few:∀c,¬major c→(ends c).card≤b)
    (inside:∀a c,¬major a→¬major c→G.Adj a c→c∈neighbors a)
    (endpoints:∀a e j,¬major a→((a=s e ∧ j.val=0) ∨ (a=t e ∧ j.val+1=L))→(e,j)∈ends a)
    (step:∀x y,H.Adj x y → (tag x=tag y ∨ K.Adj (tag x) (tag y)) ∧ y∈cell (tag y))
    (size:∀i,(cell i).card≤A*m)
    (finished:C→Finset E) (extra:C→Finset (Vertex C E L))
    (atNode:∀h,major h→∀e∈finished h,t e=h)
    (counts:∀h,major h→(finished h).card≤m ∧ (extra h).card≤B)
    (arms:∀h,major h→∀z,z=.inl h ∨ K.Adj (.inl h) z →
      (∃e∈finished h,z=.inr (e,tip)) ∨ z∈extra h)
    (thin:∀h,major h→∀e∈finished h,∀j:Fin L,tip.val≤ j.val+r→(cell (.inr (e,j))).card≤T) (u:U):
    (ball H u r).ncard≤(1+(A+T+B*A)*(∑j∈Finset.range (r+1),(max (d+b) 5)^j))*m
end Lax552819.InputArms
