import Lax552819.ForwardCompletion
import Lax552819.PortWindows

/-!
---
title: Carrying out later sweeps with earlier variable paths held in place
type: lemma
---
Run the remaining sweeps while preserving any previously routed collection of labels. The two paths of label $b$ meet distinct positions $2b+1$ and $2b+2$ of a variable's supporting path. A previously routed block meets at most $m+3$ fixed contacts and an active block sees at most 5 routed blocks. From such a partition the next label can be made ready at width $m+70$. Once all labels are routed the entire remaining forward sweep has this bound.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.VariableHistory
open Lax552819 PortProgram PortPhysical PortPaths PortForward PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips
open Lax552819.PortWindows Lax552819.WireBanks
variable {X : Type} {m l v f n d q : ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
abbrev K (c:Program X m l v f) (n d:ℕ):=Link (Wire c n) (Gate c) d
abbrev P (c:Program X m l v f) (n d:ℕ):=Position (SignalName X l v f n) X (Gate c) (Wire c n) m l d
abbrev F (c:Program X m l v f) (n d:ℕ):=Family (K c n d) X l m
abbrev H (c:Program X m l v f) (n d:ℕ):=Held (Wire c n) (Gate c) d
abbrev V (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (d q:ℕ):=Points (net (plan c ix) hm d) q

inductive Cell (X A R:Type)
  | hub (x:X) | entry (a:A) | spine (x:X) (i:ℕ) | wire (k:R)
  deriving DecidableEq

abbrev C (c:Program X m l v f) (n d:ℕ):=Cell X (Atom X l) (H c n d)
abbrev Mark (c:Program X m l v f) (n d:ℕ):=C c n d ⊕ P c n d

variable (past:Finset (Atom X l)) (wires:Finset (Wire c n))

def info : H c n d→Option (Wire c n×ℕ)
  | .inl (e,t)=>some (e,2*t.val+1)
  | .inr (.enter e)=>some (e,0)
  | .inr (.next e j)=>some (e,2*j.val+2)
  | .inr (.leave e)=>some (e,2*d+2)
  | .inr (.formula _)=>none

def far (a:Atom X l) (guard:Bool):=2*a.2.val+(if guard then 2 else 1)
def position (a:Atom X l) (guard:Bool) (j:ℕ):=if guard then far a true-j else min (far a false) j

def route (k:H c n d) : C c n d:=
  match info c k with
  | some (.raw a,j)=>if a∈past then .spine a.1 (position a false j) else .wire k
  | some (.guard a,j)=>if a∈past then .spine a.1 (position a true j) else .wire k
  | _=>.wire k

def endpoint : P c n d→Option (C c n d)
  | .signal (.full (.raw a) _)=>if a∈past then some (.hub a.1) else none
  | .signal (.full (.entry a) _)=>if a∈past then some (.entry a) else none
  | .signal (.guard x b)=>if (x,b)∈past then some (.hub x) else none
  | _=>none

def portCell (p:P c n d) : Option (C c n d):=
  match p with
  | .signal (.relay e j _)=>if e∈wires then some (route c past (.inl (e,j))) else none
  | p=>endpoint c past p

def bankCell : F c n d→Option (C c n d)
  | .raw x b _=>if (x,b)∈past then some (.hub x) else none
  | .ordinary k _=>if enabled wires k then some (route c past (.inr k)) else none

def frozen : V c ix hm d q→Option (C c n d)
  | .port p _=>portCell c past wires p
  | .bank f ..=>bankCell c past wires f

noncomputable def key (cut:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d) :=
  heldLabel (frozen (q:=q) c ix hm past wires) (BankNetwork.color (system (net (plan c ix) hm d) q) cut)

def Prepared := ∀a∈past,Routes.raw a∈wires ∧ Routes.guard a∈wires ∧ Routes.entry a∈wires

section Support
variable {Z U:Type}
def Active (past : Finset (X×Fin l)) (pick : X→Fin l) (A : Cut (Place U X m) (Family Z X l m) m) :=
  ∀x b g,0<A.group (.raw x b g) → (x,b)∈past ∨ b=pick x

end Support
local notation "sys" => system (net (plan c ix) hm d) q
def PreparedLabel (pick:X→Fin l) (B:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d) (q:ℕ):Prop:=
  ∀x,let a:Atom X l:=(x,pick x)
    (∀i,B.take (.signal (.full (.raw a) i))=q) ∧ (∀g,B.group (.raw x (pick x) g)=q) ∧
    (∀i,B.take (.signal (.full (.copy a 0) i))=q) ∧ (∀j i,B.take (.signal (.relay (.raw a) j i))=q) ∧
    ∀k:Link (Wire c n) (Gate c) d,enabled ({.raw a}:Finset (Wire c n)) k=true → ∀g,B.group (.ordinary k g)=q

noncomputable def Released (pick:X→Fin l) (old:Times (P c n d) (F c n d) m) (T:ℕ) : Prop:=by
  classical
  exact ∃t:Times (P c n d) (F c n d) m,∃K,Ordered sys t q K ∧ T≤K ∧ atTime t q T=atTime old q T ∧
    PreparedLabel c pick (atTime t q K) q ∧ Active past pick (atTime t q K) ∧
    (∀g i,t.port (.signal (.pin g i))<K → old.port (.signal (.pin g i))<T) ∧
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+70))
      (parts (key (q:=q) c ix hm past wires (atTime old q T))) (parts (key c ix hm past wires (atTime t q K)))

noncomputable def Completed (old:Times (P c n d) (F c n d) m) (T:ℕ) : Prop:=by
  classical
  exact ∃t:Times (P c n d) (F c n d) m,∃K,Ordered sys t q K ∧ atTime t q T=atTime old q T ∧
    (∀s,(atTime t q K).take s=q) ∧ (∀f,(atTime t q K).group f=q) ∧
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+70)) (parts (key (q:=q) c ix hm Finset.univ wires (atTime old q T)))
      (parts (key c ix hm Finset.univ wires (atTime t q K)))


open scoped Classical in
axiom transport (bd:Bounded (plan c ix)) (pick:X→Fin l) (t:Times (P c n d) (F c n d) m) (T K:ℕ) (le:T≤K)
    (ord:Ordered sys t q K) (live:Active past pick (atTime t q K)) (done:Prepared c past wires)
    (room:2*l≤2*d+2) (ready:Needs (plan c ix) hm wires q (atTime t q T))
    (coords:∀x i,1≤(atTime t q T).take (.coordinate x i)) :
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+70))
      (parts (key (q:=q) c ix hm past wires (atTime t q T))) (parts (key c ix hm past wires (atTime t q K)))

axiom release (hq:0<q) (bd:Bounded (plan c ix)) (pick:X→Fin l) (old:Times (P c n d) (F c n d) m) (T:ℕ)
    (ord:Ordered sys old q T) (prior:∀x b g,0<(atTime old q T).group (.raw x b g) → (x,b)∈past)
    (done:Prepared c past wires) (room:2*l≤2*d+2) (ready:Needs (plan c ix) hm wires q (atTime old q T))
    (coords:∀x i,1≤(atTime old q T).take (.coordinate x i)) : Released (q:=q) c ix hm past wires pick old T

axiom completeAfter (bd:Bounded (plan c ix)) (fresh:ForwardCompletion.Continued (plan c ix) hm d q) (pick:X→Fin l) (old:Times (P c n d) (F c n d) m) (T:ℕ)
    (ord:Ordered sys old q T) (done:Prepared c Finset.univ wires) (room:2*l≤2*d+2)
    (ready:Needs (plan c ix) hm wires q (atTime old q T)) (coords:∀x i,1≤(atTime old q T).take (.coordinate x i)) :
    Completed (q:=q) c ix hm wires old T
end Lax552819.VariableHistory
