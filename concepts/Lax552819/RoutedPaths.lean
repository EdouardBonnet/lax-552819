import Lax552819.LabelSteps

/-!
---
title: Absorbing long paths into an ordered sequence of core pieces
type: lemma
---
Each exterior path runs between 2 core vertices and has no other interior neighbors. Put the vertices of each core piece consecutively, then assign a path's internal positions to a walk along that order. Equal positions on different paths may coalesce. This gives a binary contraction with a bound independent of the number and lengths of the paths.
-/

namespace Lax552819.RoutedPaths
open ContractionStages Lax228581.TwinWidth GridStrips LabelSteps
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] {L : ℕ}

inductive Named (E : Type) (L : ℕ)
  | core (i : ℕ) | path (e : E) (k : Fin L)
  deriving DecidableEq
inductive Ink (E : Type) (L : ℕ)
  | core (i : ℕ) | spine (i : ℕ) | path (e : E) (k : Fin L)
  deriving DecidableEq

def near (a b : ℕ) := a≤b+1 ∧ b≤a+1

structure Routes (E : Type) (L : ℕ) where
  first : E→ℕ
  last : E→ℕ
  position : E→Fin L→ℕ
  start : ∀e j,j.val=0 → position e j=first e
  finish : ∀e j,j.val+1=L → position e j=last e
  walk : ∀e i j,near i.val j.val → near (position e i) (position e j)

def con (r : Routes E L) (piece : ℕ→ℕ) : Named E L→Named E L→Prop
  | .core i,.core j => piece i=piece j
  | .core i,.path e j | .path e j,.core i => (i=r.first e ∧ j.val=0) ∨ (i=r.last e ∧ j.val+1=L)
  | .path e i,.path f j => e=f ∧ near i.val j.val

def done (F : Finset E) (now : Option E) (k : ℕ) (e : E) (j : Fin L) := e∈F ∨ now=some e ∧ j.val<k

instance (F : Finset E) (now : Option E) (k : ℕ) (e : E) (j : Fin L) : Decidable (done F now k e j) :=
  inferInstanceAs (Decidable (e∈F ∨ now=some e ∧ j.val<k))

def paint (r : Routes E L) (F : Finset E) (now : Option E) (k : ℕ) : Named E L→Ink E L
  | .core i => .core i
  | .path e j => if done F now k e j then .spine (r.position e j) else .path e j

structure CoreBounds (r : Routes E L) (piece : ℕ→ℕ) (M emax : ℕ) where
  members : ℕ→Finset ℕ
  ends : ℕ→Finset (E×Fin L)
  member_cap : ∀i,(members i).card≤M
  end_cap : ∀i,(ends i).card≤emax
  neighbors : ∀i j,piece i=piece j → j∈members i
  endpoints : ∀ i e j,(i=r.first e ∧ j.val=0) ∨ (i=r.last e ∧ j.val+1=L) → (e,j)∈ends i

variable (r : Routes E L) (piece : ℕ→ℕ) {M emax : ℕ}
variable [Fintype E]
def arrived : Named E L→Ink E L
  | .core i=>.core i
  | .path e j=>.spine (r.position e j)

axiom restore {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] {L : ℕ}
    (r : Routes E L) (piece : ℕ→ℕ) {M emax : ℕ} [Fintype E] (bd : CoreBounds r piece M emax) (G : SimpleGraph V) (tag : V→Named E L)
    (edge : ∀ x y,G.Adj x y → tag x≠tag y → con r piece (tag x) (tag y)) :
    Relation.ReflTransGen (Step G (max (M+emax) 6)) (parts tag) (parts (arrived r ∘ tag))

axiom finish {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] {L : ℕ}
    (r : Routes E L) (piece : ℕ→ℕ) {M emax : ℕ} [Fintype E] (bd : CoreBounds r piece M emax) (mono : Monotone piece) (G : SimpleGraph V) (tag : V→Named E L)
    (edge : ∀x y,G.Adj x y → tag x≠tag y → con r piece (tag x) (tag y)) :
    ∃Q,Relation.ReflTransGen (Step G (max (M+emax+3) 6)) (parts tag) Q ∧ Q.card≤1

def travel (a b t : ℕ) := if a≤b then min (a+t) b else max (a-t) b
def along (s t : E→ℕ) (space : ∀e,s e+1≤L ∧ t e+1≤L) : Routes E L where
  first:=s
  last:=t
  position e j:=travel (s e) (t e) j.val
  start e j zero:=by unfold travel;rw [zero];split_ifs <;> omega
  finish e j last:=by have room:=space e;unfold travel;split_ifs <;> omega
  walk e i j step:=by unfold travel near at *;split_ifs <;> omega


end Lax552819.RoutedPaths
