import Lax552819.VariableEnds

/-!
---
title: Coalescing raw banks, outputs and private guards at each variable
type: lemma
---
Choose one label at every variable after the initial forward pass. A binary sequence of width at most $m+88$ merges that label's raw bank, its raw output and its private guard into one block. Its occurrence-chain input still has $m$ ready ports. Its entry and the previously delivered wire interiors stay compressed.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.VariableHubs
open Lax552819 PortProgram PortPhysical PortPaths PortForward PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableEnds Lax228581.TwinWidth
section Network
variable {X : Type} {m l v f n d q N:ℕ}
variable [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
abbrev K (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (d q:ℕ):=Atom X l⊕Key₂ c ix hm d q
def hub (pick:X→Fin l) : K c ix hm d q→Option X
  | .inl a | .inr (.inl (a,false))=>if a.2=pick a.1 then some a.1 else none
  | .inr (.inr (.inr (.port (.signal (.guard x b)) _)))=>if b=pick x then some x else none
  | _=>none

noncomputable def combined (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)
    (kept:Finset (Wire c n)) (fresh:X→Fin l) :=
  heldLabel (hub (d:=d) (q:=q) c ix hm fresh) id ∘ VariableEnds.complete c ix hm A kept fresh

open SerialDelivery InterleavedDelivery RawRoutes
noncomputable def Settled (num:PortProgram.V c n d q≃Fin N) (old:X→Fin l) : Prop:=by
  classical
  let p:=plan c ix
  exact ∃z:Delivery p hm d q old,∀fresh:X→Fin l,
    ∃A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d,
    let start:=atTime z.schedule q z.cutoff
    let kept:=delivered p hm d q old z z.cutoff∪freshW c fresh
    (∀s,start.take s≤A.take s) ∧ (∀f,start.group f≤A.group f) ∧
    (∀x i,A.take (.signal (.full (.copy (x,fresh x) 0) i))=q) ∧
    (∀x g,A.group (.raw x (fresh x) g)=q) ∧
    Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)) (m+88))
      (singletonPartition _) (parts (combined c ix hm A kept fresh))
end Network

section Forest
open PortAssembly ProjectionGames
variable {g:Game} {m L d N : ℕ} (o:Order g m L) (hm:2≤m) (num:Vertices o d (2^m)≃Fin N)
axiom perfect (yes:Perfect g) : ∃pick:Var g L→Fin (L+1),
    Settled (program o) o.atoms (by omega) num pick ∧ ∀u∈frontier o d,Live (forestPlan o) pick u
end Forest
end Lax552819.VariableHubs
