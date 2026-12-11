import Lax552819.RawStart
import Lax552819.PortParents

/-!
---
title: Width of a schedule on the full port network
type: lemma
---
While a variable has at most 1 active raw label, each port meets at most 6 groups of links per target group. Orders on the physical signals can therefore be executed at red degree at most $m+65$ whenever the indicated source or its distinguishing bit is available.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.PortIncidence
open PortPaths PortPhysical PortProgram PortEvents BankModel BankNetwork ContractionStages
open GridStrips (parts)
variable {S X J E : Type} [Fintype E] [Fintype J] [DecidableEq E] [DecidableEq J] [DecidableEq S] [DecidableEq X]
variable {m l d q N : ℕ} (p : Plan S X J E m l)

structure Bounded (p : Plan S X J E m l) : Prop where
  starts : ∀s,(Finset.univ.filter (fun e=>p.start e=s)).card≤2
  stops : ∀s,(Finset.univ.filter (fun e=>p.stop e=s)).card≤2
  formulas : Function.Injective p.formulaOut
  raws : ∀x b y v,p.rawOut x b=p.rawOut y v → x=y ∧ b=v

axiom neighbors {S X J E : Type} [Fintype E] [Fintype J] [DecidableEq J] [DecidableEq S] [DecidableEq X]
    {m l d : ℕ} (p : Plan S X J E m l) (bounded : Bounded p) (hm : 0<m) (n : Name S X J E m l d) :
    ∃ Z : Finset (Link E J d), Z.card≤5 ∧
    (∀e i,(net p hm d).input e i=n → e∈Z) ∧ (∀e i,(net p hm d).target e i=n → e∈Z)

variable [Fintype X] [Fintype S]

abbrev Base (S X J E : Type) (m l d : ℕ) := Name S X J E m l d
abbrev Position (S X J E : Type) (m l d : ℕ) := Place (Base S X J E m l d) X m
abbrev NetworkCut (S X J E : Type) (m l d : ℕ) :=
  Cut (Position S X J E m l d) (Family (Link E J d) X l m) m

def Selected (cut : NetworkCut S X J E m l d) (pick : X→Fin l) :=
  ∀ x b g,0<cut.group (.raw x b g) → b=pick x

axiom incidence (bounded : Bounded p) (hm : 0<m) (q : ℕ) (cut : NetworkCut S X J E m l d)
    (pick : X→Fin l) (one : Selected cut pick) (place : Position S X J E m l d) :
    (incident (system (net p hm d) q) cut place).card≤6*groups m

axiom program_bounded {v f n : ℕ} (c : Program X m l v f) (ix : Atom X l≃Fin n)
    (edges : PortParents.TreeEdges c) : Bounded (plan c ix)

section Ranking
variable {P F : Type} [Fintype P] [Fintype F] [DecidableEq P] [DecidableEq F]
open Lax228581.TwinWidth
structure Times (P F : Type) (m : ℕ) where
  port : P→ℕ
  bank : F→ℕ
  mask : F→Bits m→Bool

def atTime (t : Times P F m) (q k : ℕ) : Cut P F m where
  take p := if t.port p<k then q else 0
  group f := if t.bank f<k then q else 0
  mask := t.mask

def due (t : Times P F m) (k : ℕ) : Batch P F :=
  ⟨Finset.univ.filter (fun p=>t.port p=k),Finset.univ.filter (fun f=>t.bank f=k)⟩

structure Ordered (W : System P F m) (t : Times P F m) (q final : ℕ) : Prop where
  size : ∀p,W.size p≤q
  target : ∀f p,W.role f p=.target → t.bank f=t.port p
  source : ∀f p i,W.role f p=.source i → t.bank f<final →
    t.port p<t.bank f ∨ ∀w z,t.mask f w=t.mask f z → w i=z i

variable {q N : ℕ}
axiom scheduled (bounded : Bounded p) (hm : 0<m) (hq : 0<q)
    (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d ≃ Fin N)
    (t : Times (Position S X J E m l d) (Family (Link E J d) X l m) m) (T : ℕ)
    (order : Ordered (system (net p hm d) q) t q T) (pick : X→Fin l)
    (one : Selected (atTime t q T) pick) :
    Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)) (m+65))
      (singletonPartition _) (parts (color (system (net p hm d) q) (atTime t q T)))

end Ranking
end Lax552819.PortIncidence
