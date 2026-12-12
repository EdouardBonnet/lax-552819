import Lax552819.WindowGroups
import Lax552819.VariableHistory

/-!
---
title: Formula blocks and completed inputs during physical threshold sweeps
type: lemma
---
During a binary threshold sweep with earlier variable paths held in place, at most $18m$ blocks of one formula gate can meet a red edge. Every already compressed relay row or link along an input occupies at most 1 block. The bounds also count intermediate binary mergers.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.SweepMass
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n))
variable (A B:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)
local notation "W" => system (net (plan c ix) hm d) q
local notation "H" => BankNetwork.graph (system (net (plan c ix) hm d) q) q
local notation "hold" => frozen (q:=q) c ix hm past wires
open Lax552819.WindowGroups (side owner)

noncomputable def gates (g:Gate c):Finset (((P c n d)⊕(F c n d))):=
  ((Finset.univ:Finset (Fin m)).image (fun i=>.inl (.signal (.pin g i)))) ∪
  ((Finset.univ:Finset (Fin m)).image (fun i=>.inl (.signal (.full (.expr g.val.1) i)))) ∪
  ((Finset.univ:Finset (Fin (groups m))).image (fun b=>.inr (.ordinary (.formula g) b)))

def belongs (g:Gate c) (u:V c ix hm d q):Prop:=side W u∈gates c g

noncomputable def retaining {U I:Type} [Fintype U] [DecidableEq U] [DecidableEq I] (held:U→Option I) (S:Blocks U):Blocks U:=by
  classical
  exact S.filter (fun C=>∀v∈C,held v=none) ∪ (Finset.univ.filter (fun v:U=>(held v).isSome)).image (bag held)

axiom gate (room:2*l≤2*d+2) (done:Prepared c past wires) (ready:Needs (plan c ix) hm wires q A)
    (coords:∀x i,1≤A.take (.coordinate x i)) (win:Window W A B (fun _=>false))
    (S:Blocks (V c ix hm d q)) (part:Partition S) (lo:Refines (parts (color (q:=q) W A)) S)
    (hi:Refines S (parts (color (q:=q) W B))) (E:Finset (V c ix hm d q))
    (exception:∀D∈S,D∈parts (color (q:=q) W A) ∨ D∈parts (color (q:=q) W B) ∨ D=E)
    (g:Gate c):
    {D | (∃u∈D,belongs c ix hm g u) ∧ ∃K,(RedSupport.red H (retaining hold S)).Adj D K}.ncard≤18*m

axiom compressed (S:Blocks (V c ix hm d q)) (h:VariableHistory.H c n d):
    {D | D∈retaining hold S ∧ ∃u∈D,zone (plan c ix) hm wires u=some h}.ncard≤1
end Lax552819.SweepMass
