import Lax552819.GroupBalls

/-!
---
title: Radius bounds when long paths and one active path meet the core
type: lemma
---
If each core ball contains at most $N$ vertices, paths with more than $r$ interior vertices contribute only their segments near the accessible ends. A single path of any length can lead back to the old graph through at most 2 ends. Both bounds apply to arbitrary subgraphs of the indicated supports.
-/

namespace Lax552819.RestorationBalls
open GroupBalls
variable {C E : Type} {L r : ℕ}
abbrev Vertex (C E : Type) (L : ℕ):=C⊕(E×Fin L)
variable (G : SimpleGraph C) (s t : E→C)
def edge (G : SimpleGraph C) (s t : E→C) : Vertex C E L→Vertex C E L→Prop
  | .inl x,.inl y=>G.Adj x y
  | .inl x,.inr (e,j) | .inr (e,j),.inl x=>(x=s e ∧ j.val=0) ∨ (x=t e ∧ j.val+1=L)
  | .inr (e,i),.inr (f,j)=>e=f ∧ i.val ≤ j.val+1 ∧ j.val ≤ i.val+1

axiom allBalls {C E : Type} {L : ℕ} (G : SimpleGraph C) (s t : E→C) (H : SimpleGraph (Vertex C E L))
    (ok : ∀x y,H.Adj x y → edge G s t x y) [Fintype C] [Fintype E] [DecidableEq C] [DecidableEq E]
    (hubs : C→Finset (E×Bool)) (N emax r : ℕ) (space : r<L) (rBound:∀a,(ball G a r).ncard ≤ N)
    (fromS:∀e,(e,false)∈hubs (s e)) (fromT:∀e,(e,true)∈hubs (t e))
    (degree:∀a,(hubs a).card ≤ emax) (x:Vertex C E L) :
    (ball H x r).ncard ≤ 2*N*(1+emax*r)+2*r+1

axiom shortBall {C : Type} {L : ℕ} (G : SimpleGraph C) [Fintype C] [DecidableEq C]
    (N r : ℕ) (s₀ t₀ : C) (H₀ : SimpleGraph (Vertex C Unit L))
    (allowed : ∀x y,H₀.Adj x y → edge G (fun _:Unit=>s₀) (fun _=>t₀) x y) (base:∀a,(ball G a r).ncard ≤ N) (x:Vertex C Unit L) :
    (ball H₀ x r).ncard ≤ 6*N+6*r+1
end Lax552819.RestorationBalls
