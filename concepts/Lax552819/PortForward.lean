import Lax552819.PortIncidence
import Lax552819.PortActivation

/-!
---
title: Contraction up to the collector output and every private guard
type: lemma
---
A perfectly labeled game supplies an explicit forward phase of the binary contraction. Every selected occurrence travels along its relays. At each formula gate at most 1 input can be omitted, each collector receives both inputs, and the output reaches all private guards. The full physical graph has red degree at most $m+65$ during this phase.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.PortForward
open PortPaths PortPhysical PortProgram PortEvents BankModel BankNetwork PortIncidence ContractionStages
open GridStrips (parts)
variable {S X J E : Type} {m l d q N : ℕ} (p : Plan S X J E m l)
abbrev Site (S X J E : Type) (m l d : ℕ) := Sink S X J m l ⊕ (E×Fin (d+1))
abbrev Full (s : S) : Site S X J E m l d := .inl (.full s)

def site : Name S X J E m l d→Site S X J E m l d
  | .full s _ => Full s
  | .pin j i => .inl (.pin j i)
  | .guard x b => .inl (.guard x b)
  | .relay e t _ => .inr (e,t)

def source : Link E J d→Fin m→Site S X J E m l d
  | .enter e,_ => Full (p.start e)
  | .next e k,_ => .inr (e,k.castSucc)
  | .leave e,_ => .inr (e,Fin.last d)
  | .formula j,i => .inl (.pin j i)

def target : Link E J d→Site S X J E m l d
  | .enter e => .inr (e,0)
  | .next e k => .inr (e,k.succ)
  | .leave e => .inl (p.stop e)
  | .formula j => Full (p.formulaOut j)

variable (pick : X→Fin l)
def Allowed (z : Site S X J E m l d) := ∀x b,z=Full (p.rawOut x b) → b=pick x

def Rule (live : Site S X J E m l d→Prop) (z : Site S X J E m l d) :=
  Allowed p pick z ∧ ∀e,target p e=z → ∃ skip : Option (Fin m),∀i,skip=some i ∨ live (source p e i)

def round : ℕ→Site S X J E m l d→Prop
  | 0,_ => False
  | k+1,z => Rule p pick (round k) z

def Live (z : Site S X J E m l d) := ∃k,round p pick k z

variable [Fintype S] [Fintype X] [Fintype J] [Fintype E]
section Program
variable {v f n : ℕ} [DecidableEq X] (c : Program X m l v f) (ix : Atom X l≃Fin n)
abbrev Active (pick : X→Fin l) (s : Sink (SignalName X l v f n) X (Gate c) m l) :=
  Live (d:=d) (plan c ix) pick (.inl s)

axiom expression {X : Type} {m l d : ℕ} (pick : X→Fin l) [Fintype X] {v f n : ℕ}
    [DecidableEq X] (c : Program X m l v f) (ix : Atom X l≃Fin n) (k : ℕ) (j : Fin v)
    (live : PortActivation.round c (fun a=>pick a.1=a.2) k j) : Active (d:=d) c ix pick (.full (.expr j))

end Program

open Lax228581.TwinWidth
variable [DecidableEq S] [DecidableEq X] [DecidableEq J] [DecidableEq E]
noncomputable def BeforeRelease (hm : 0<m)
    (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d ≃ Fin N)
    (places : Finset (Site S X J E m l d)) := ∃ s : Cut (Position S X J E m l d) (Family (Link E J d) X l m) m,
    Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)) (m+65))
      (singletonPartition _) (parts (color (system (net p hm d) q) s)) ∧
    (∀n : Name S X J E m l d,site n∈places → s.take (.signal n)=q) ∧ Selected s pick

axiom realize (hm : 0<m) (hq : 0<q)
    (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d ≃ Fin N)
    (bounded : Bounded p) (places : Finset (Site S X J E m l d)) (live : ∀ z∈places,Live p pick z) :
    BeforeRelease p pick hm num places

section Forest
open PortAssembly ProjectionGames
variable {g : Game} {m L d N : ℕ} (o : Order g m L) (hm : 0<m) (num : Vertices o d (2^m)≃Fin N)

noncomputable abbrev forestPlan := plan (program o) o.atoms
noncomputable def frontier (d : ℕ) : Finset (Site (SignalName (Var g L) (L+1) (nsite g m L) (nroot g m L) (natom g L))
    (Var g L) (Gate (program o)) (Wire (program o) (natom g L)) m (L+1) d) := by
  classical
  exact insert (Full .output) ((Finset.univ.image (fun i=>Full (.expr ((program o).root i)))) ∪
    (Finset.univ.image (fun a : Atom (Var g L) (L+1)=>Sum.inl (Sink.guard a.1 a.2))))

axiom perfect_frontier (yes : Perfect g) : ∃pick : Var g L→Fin (L+1),
    BeforeRelease (forestPlan o) pick hm num (frontier o d)

end Forest
end Lax552819.PortForward
