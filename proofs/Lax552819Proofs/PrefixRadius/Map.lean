import Lax552819Proofs.PrefixRadius.Paint
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.RouteMap
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork
open Lax552819.VariableHistory Lax552819.PortWindows Lax552819.WireBanks Lax552819.RestorationBalls
open SweepGroups (Site Core Group cellGroup point)
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (labels:Finset (Atom X l)) (wires seen:Finset (Wire c n)) (now:Option (Wire c n)) (k:ℕ)
local notation "W" => system (net (plan c ix) hm d) q
local notation "hold" => VariableSpine.holdAt (q:=q) c ix hm labels wires (VariableSpine.assigned c labels seen now k)
local notation "label" => RoutePaint.place (q:=q) c ix hm labels wires seen now k
local notation "wire" => RouteWalk.pos (d:=d) c labels seen now k
local notation "store" => VariableSpine.assigned (d:=d) c labels seen now k

theorem placed (h:VariableHistory.H c n d) (e:Wire c n) (j:Fin (2*d+3)) (atJ:SharpCore.pos c h=some (e,j)):
    cellGroup c (store h)=wire e j:=by
  have desc (s:Finset (Atom X l)):=SweepMap.routeAt c s h e j atJ
  have loc:info c h=some (e,j.val):=by rw [←SharpCore.restorePos c h e j atJ];exact VariableSpine.location c e j
  have bare:route c ∅ h=.wire h:=by cases e <;> simp [route,loc]
  have plain:=desc ∅;rw [bare] at plain
  by_cases used:RouteWalk.marked c seen now k e j.val
  · have yes:e∈seen ∨ now=some e ∧ j.val<k:=used
    have finished:store h=route c labels h:=by simp only [VariableSpine.assigned,loc,if_pos yes]
    rw [finished,desc labels]
    cases e with
    | raw a|guard a=>by_cases l:a∈labels <;> simp [SweepMap.wire,RouteWalk.pos,RouteWalk.localPos,RouteWalk.localWire,RouteWalk.spine,l,used]
    | _=>rfl
  · have no:¬(e∈seen ∨ now=some e ∧ j.val<k):=used
    have start:store h=.wire h:=by simp only [VariableSpine.assigned,loc,if_neg no]
    rw [start,plain]
    cases e with
    | raw a|guard a=>simp [SweepMap.wire,RouteWalk.pos,RouteWalk.localPos,RouteWalk.localWire,used]
    | _=>rfl

theorem missing (done:Prepared c labels wires) (e:Wire c n) (j:Fin (2*d+3)) (off:e∉wires):point c e j=wire e j:=by
  cases e with
  | raw a=>have h:a∉labels:=fun z=>off (done _ z).1;simp [point,RouteWalk.pos,RouteWalk.localPos,h]
  | guard a=>have h:a∉labels:=fun z=>off (done _ z).2.1;simp [point,RouteWalk.pos,RouteWalk.localPos,h]
  | _=>rfl

theorem row (done:Prepared c labels wires) (e:Wire c n) (j:Fin (d+1)) (i:Fin m) (z:Fin q):
    label (.port (.signal (.relay e j i)) z)=wire e (SharpCore.rowIx j):=by
  by_cases on:e∈wires
  · simpa only [RoutePaint.place,VariableSpine.holdAt,zone,if_pos on] using placed c labels seen now k (.inl (e,j)) e (SharpCore.rowIx j) rfl
  · simpa only [RoutePaint.place,VariableSpine.holdAt,zone,frozen,portCell,if_neg on,Lax552819.WindowGroups.side,SweepGroups.slot,SweepGroups.toPort]
      using missing c labels wires seen now k done e (SharpCore.rowIx j) on

def link : Link (Wire c n) (Gate c) d→Group c n d
  | .enter e=>wire e 0
  | .next e j=>wire e (SharpCore.linkIx j)
  | .leave e=>wire e (Fin.last (2*d+2))
  | .formula g=>.inl (.signal (.expr g.val.1))
theorem bank (done:Prepared c labels wires) (s:Link (Wire c n) (Gate c) d) (b:Fin (groups m)) (j:Fin q) (w:Bits m):
    label (.bank (.ordinary s b) j w)=link c labels seen now k s:=by
  cases s with
  | enter e|next e t|leave e=>
    by_cases on:e∈wires
    · simp only [RoutePaint.place,VariableSpine.holdAt,zone,enabled,decide_eq_true_eq,if_pos on,link]
      apply placed c labels seen now k;rfl
    · simp only [RoutePaint.place,VariableSpine.holdAt,zone,frozen,bankCell,enabled,decide_eq_true_eq,if_neg on,Lax552819.WindowGroups.side,SweepGroups.slot,SweepGroups.toLink,link]
      exact missing c labels wires seen now k done e _ on
  | formula=>rfl

theorem full (s:SignalName X l v f n) (i:Fin m) (z:Fin q):
    label (.port (.signal (.full (d:=d) s i)) z)=.inl (SweepGroups.nearName labels s):=by
  cases s with
  | raw a|entry a=>by_cases old:a∈labels <;>
      simp [RoutePaint.place,VariableSpine.holdAt,zone,frozen,portCell,endpoint,old,cellGroup,Lax552819.WindowGroups.side,SweepGroups.slot,SweepGroups.toPort,SweepGroups.nearName]
  | _=>rfl
theorem guard (x:X) (b:Fin l) (z:Fin q):
    label (.port (.signal (.guard (d:=d) x b)) z)=.inl (SweepGroups.guardName labels (x,b)):=by
  by_cases old:(x,b)∈labels <;> simp [RoutePaint.place,VariableSpine.holdAt,zone,frozen,portCell,endpoint,old,cellGroup,Lax552819.WindowGroups.side,SweepGroups.slot,SweepGroups.toPort,SweepGroups.guardName]
theorem target (s:Sink (SignalName X l v f n) X (Gate c) m l) (i:Fin (slots s)) (z:Fin q):
    label (.port (.signal (terminal d s i)) z)=.inl (SweepGroups.sink c labels s):=by
  cases s with
  | full s=>exact full (d:=d) c ix hm labels wires seen now k s i z
  | pin=>rfl
  | guard x b=>exact guard (d:=d) c ix hm labels wires seen now k x b z
theorem raw (x:X) (b:Fin l) (g:Fin (groups m)) (j:Fin q) (w:Bits m):
    label (.bank (.raw (E:=K c n d) x b g) j w)=.inl (.hub x):=by
  by_cases old:(x,b)∈labels <;> simp [RoutePaint.place,VariableSpine.holdAt,zone,frozen,bankCell,old,cellGroup,Lax552819.WindowGroups.side,SweepGroups.slot]

end Lax552819Proofs.RouteMap
