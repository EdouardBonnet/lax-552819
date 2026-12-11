import Lax552819.RawRoutes

/-!
---
title: Grouping the raw banks and near endpoints after a label is released
type: lemma
---
For one additional label per variable, group the raw output ports and entry ports into their respective single blocks. Then group its entire raw bank into 1 block while keeping the occurrence-chain input ports separate and earlier wire interiors compressed. A single binary contraction from the singleton partition reaches this state at width at most $m+85$.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.VariableEnds
open Lax552819 PortProgram PortPhysical PortPaths PortForward PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips
open Lax552819.PortWindows Lax552819.WireBanks Lax228581.TwinWidth
open Lax552819.SerialDelivery Lax552819.RawRoutes Lax552819.InterleavedDelivery
section Network
variable {X : Type} {m l v f n d q N:ℕ}
variable [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
abbrev NName (c:Program X m l v f) (n d:ℕ) := Name (SignalName X l v f n) X (Gate c) (Wire c n) m l d
def portOwner : NName c n d→Option (Atom X l×Bool)
  | .full (.raw a) _=>some (a,false)
  | .full (.entry a) _=>some (a,true)
  | _=>none

abbrev BaseKey (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (d q:ℕ):=
  Key (Position (SignalName X l v f n) X (Gate c) (Wire c n) m l d) (Family (Link (Wire c n) (Gate c) d) X l m) m q (system (net (plan c ix) hm d) q).size
abbrev Palette (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (d q:ℕ):=
  Held (Wire c n) (Gate c) d ⊕ BaseKey c ix hm d q

def localColor (pick:X→Fin l) : Palette c ix hm d q→Option (Atom X l×Bool)
  | .inr (.port (.signal s) _)=>(portOwner c s).bind (fun a=>if a.1.2=pick a.1.1 then some a else none)
  | _=>none

abbrev Key₂ (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (d q:ℕ):=(Atom X l×Bool) ⊕ Palette c ix hm d q
def rawOf (pick:X→Fin l) : Key₂ c ix hm d q→Option (Atom X l)
  | .inr (.inr (.bank (.raw x b _) _))=>if b=pick x then some (x,b) else none
  | _=>none

noncomputable def complete (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d) (past:Finset (Wire c n)) (pick:X→Fin l) :=
  heldLabel (rawOf (d:=d) (q:=q) c ix hm pick) id ∘ heldLabel (localColor c ix hm pick) id ∘ locked (plan c ix) hm past q A

noncomputable def Initial (num:PortProgram.V c n d q≃Fin N) (old:X→Fin l) : Prop:=by
  classical
  let p:=plan c ix
  exact ∃z:Lax552819.SerialDelivery.Delivery p hm d q old,∀fresh:X→Fin l,
    ∃A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d,
    let kept:=delivered p hm d q old z z.cutoff∪freshW c fresh
    (∀x i,A.take (.signal (.full (.copy (x,fresh x) 0) i))=q) ∧
    Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)) (m+85))
      (singletonPartition _) (parts (complete c ix hm A kept fresh))


end Network

section Forest
open PortAssembly ProjectionGames
variable {g:Game} {m L d N : ℕ} (o:Order g m L) (hm:2≤m) (num:Vertices o d (2^m)≃Fin N)
axiom perfect (yes:Perfect g) : ∃pick:Var g L→Fin (L+1),
    Initial (program o) o.atoms (by omega) num pick ∧ ∀u∈frontier o d,Live (forestPlan o) pick u
end Forest
end Lax552819.VariableEnds
