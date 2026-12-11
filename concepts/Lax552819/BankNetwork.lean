import Lax552819.BankSweep
import Mathlib.Tactic.DeriveFintype

/-!
---
title: Simultaneous threshold sweeps on a network of shared ports
type: lemma
---
A bank can read a word bit, a threshold, or a constant at a port. Advance all banks incident with the chosen targets before advancing their port prefixes. Count mixed contacts at the shared ports across the entire network.
-/

namespace Lax552819.BankNetwork
open PortEvents ContractionStages Lax228581.TwinWidth
open GridStrips (parts bag)
inductive Role (m : ℕ)
  | absent | uniform | source (i : Fin m) | target
  deriving DecidableEq,Fintype

variable {P F : Type} [Fintype P] [Fintype F] [DecidableEq P] [DecidableEq F] {m q : ℕ}

structure System (P F : Type) (m : ℕ) where
  size : P→ℕ
  role : F→P→Role m

inductive V (P F : Type) (m q : ℕ) (size : P→ℕ)
  | port (p : P) (u : Fin (size p))
  | bank (f : F) (j : Fin q) (w : Bits m)
  deriving DecidableEq,Fintype

inductive Key (P F : Type) (m q : ℕ) (size : P→ℕ)
  | port (p : P) (u : Option (Fin (size p)))
  | bank (f : F) (k : Bool ⊕ (Fin q × Bits m))
  deriving DecidableEq,Fintype

structure Cut (P F : Type) (m : ℕ) where
  take : P→ℕ
  group : F→ℕ
  mask : F→Bits m→Bool

variable (W : System P F m)
abbrev Vert (W : System P F m) (q : ℕ) := V P F m q W.size

def color (S : Cut P F m) : Vert W q → Key P F m q W.size
  | .port p u => .port p (if u.val<S.take p then none else some u)
  | .bank f j w => .bank f (if j.val<S.group f then .inl (S.mask f w) else .inr (j,w))

def reads (role : Role m) (j u : ℕ) (w : Bits m) : Prop :=
  match role with
  | .absent => False
  | .uniform => True
  | .source i => w i=true
  | .target => j≤u

def rel : Vert W q→Vert W q→Prop
  | .bank f j w,.port p u => reads (W.role f p) j.val u.val w
  | _,_ => False

def graph (q : ℕ) := SimpleGraph.fromRel (rel (q:=q) W)

def dynamic : Role m → Bool
  | .source _ | .target => true
  | _ => false
def sourceRole : Role m→Bool
  | .source _ => true
  | _ => false

def sources (f : F) : Finset P := Finset.univ.filter fun p=>sourceRole (W.role f p)
def targets (f : F) : Finset P := Finset.univ.filter fun p=>W.role f p=.target
def incident (S : Cut P F m) (p : P) : Finset F :=
  Finset.univ.filter fun f=>0<S.group f ∧ dynamic (W.role f p)=true

structure Window (A B : Cut P F m) (forced : F→Bool) : Prop where
  banks : ∀ f,A.group f≤B.group f
  ports : ∀ p,A.take p≤B.take p
  words : ∀ f,0<A.group f → ∀ w z,A.mask f w=A.mask f z → B.mask f w=B.mask f z
  ahead : ∀ f p,W.role f p=.target → B.group f≤A.take p+1
  behind : ∀ f p,W.role f p=.target → B.take p≤A.group f
  inputs : ∀ f p i,W.role f p=.source i → forced f=false →
    B.group f=0 ∨ (∀w z,B.mask f w=B.mask f z → w i=z i) ∨ W.size p≤A.take p

axiom interpolate (A B : Cut P F m) (forced : F→Bool) (win : Window W A B forced) (d : ℕ)
    (ports : ∀ p,4*(incident W B p).card+1≤d)
    (banks : ∀ f,(if forced f then 2*(∑p∈sources W f,W.size p) else (sources W f).card)
      +2*(targets W f).card+1≤d) :
    Relation.ReflTransGen (Step (graph W q) d) (parts (color W A)) (parts (color W B))

structure Batch (P F : Type) [DecidableEq P] [DecidableEq F] where
  ports : Finset P
  banks : Finset F

def sweepCut (A : Cut P F m) (D : Batch P F) (b t : ℕ) : Cut P F m where
  group f := if f∈D.banks then b else A.group f
  take p := if p∈D.ports then t else A.take p
  mask := A.mask

structure CanSweep (A : Cut P F m) (D : Batch P F) (forced : F→Bool) : Prop where
  portZero : ∀p∈D.ports,A.take p=0
  bankZero : ∀f∈D.banks,A.group f=0
  closed : ∀ f p,W.role f p=.target → (f∈D.banks ↔ p∈D.ports)
  synchronized : ∀ f p,W.role f p=.target → A.group f=A.take p
  prepared : ∀ f p i,W.role f p=.source i → forced f=false → f∈D.banks ∨ 0<A.group f →
    (∀ w z,A.mask f w=A.mask f z → w i=z i) ∨ W.size p≤A.take p

axiom sweep (A : Cut P F m) (D : Batch P F) (forced : F→Bool) (ok : CanSweep W A D forced)
    (h d : ℕ) (ports : ∀ p,4*(incident W (sweepCut A D h h) p).card+1≤d)
    (banks : ∀ f,(if forced f then 2*(∑p∈sources W f,W.size p) else (sources W f).card)
      +2*(targets W f).card+1≤d) :
    Relation.ReflTransGen (Step (graph W q) d) (parts (color W A)) (parts (color W (sweepCut A D h h)))

end Lax552819.BankNetwork
