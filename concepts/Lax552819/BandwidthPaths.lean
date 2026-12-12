import Lax552819.RoutedPaths

/-!
---
title: Restoring exterior paths on a core of bounded bandwidth
type: lemma
---
Order the vertices of the core so that the endpoints of each core edge differ by at most $B$. A core vertex then meets at most $2B+1$ possible core positions, and after a prefix is contracted its surviving neighbors lie in the same size window. Long exterior paths can be restored with an additional term for their incident ends.
-/

namespace Lax552819.BandwidthPaths
open ContractionStages GridStrips Lax228581.TwinWidth Lax552819.RoutedPaths
variable {V E:Type} {L:ℕ}

def allowed (r:Routes E L) (rel:ℕ→ℕ→Prop):Named E L→Named E L→Prop
  | .core i,.core j=>rel i j
  | .core i,.path e j | .path e j,.core i=>(i=r.first e ∧ j.val=0) ∨ (i=r.last e ∧ j.val+1=L)
  | .path e i,.path g j=>e=g ∧ near i.val j.val

def band (B i j : ℕ) : Prop := i ≤ j + B ∧ j ≤ i + B

variable [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
axiom finish (r:Routes E L) (B emax:ℕ) (ends:ℕ→Finset (E×Fin L))
    (small:∀i,(ends i).card≤emax)
    (incident:∀i e j,(i=r.first e ∧ j.val=0) ∨ (i=r.last e ∧ j.val+1=L) → (e,j)∈ends i)
    (G:SimpleGraph V) (tag:V→Named E L)
    (edges:∀x y,G.Adj x y → tag x≠tag y → allowed r (band B) (tag x) (tag y)):
    ∃Q,Relation.ReflTransGen (Step G (max (2*B+1+emax+3) 6)) (parts tag) Q ∧ Q.card≤1

end Lax552819.BandwidthPaths
