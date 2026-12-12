import Lax552819Proofs.SweepTrace.Cells
import Lax552819Proofs.SweepTrace.Support
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.SweepMap
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork
open Lax552819.VariableHistory Lax552819.PortWindows Lax552819.WireBanks Lax552819.RestorationBalls
open SweepGroups (Site Core Group Slot capPos cellGroup point)
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n)) (pick:X→Fin l)
local notation "W" => system (net (plan c ix) hm d) q
local notation "near" => Lax552819.VariableSpine.nextLabels past pick
local notation "label" => SweepCells.place (q:=q) c ix hm past wires pick

def wire (e:Wire c n) (j:Fin (2*d+3)):Group c n d:=match e with
  | .raw a=>if a∈past then .inl (.spine a.1 (capPos (m:=m) (position a false j.val))) else .inl (.localPath a false j)
  | .guard a=>if a∈past then .inl (.spine a.1 (capPos (m:=m) (position a true j.val))) else .inl (.localPath a true j)
  | _=>.inr (e,j)

theorem routeAt (h:H c n d) (e:Wire c n) (j:Fin (2*d+3)) (pos:SharpCore.pos c h=some (e,j)):
    cellGroup c (route c past h)=wire c past e j:=by
  have eq:info c h=some (e,j.val):=by rw [←SharpCore.restorePos c h e j pos];exact VariableSpine.location c e j
  have same:cellGroup c (.wire h)=point c e j:=by
    cases h with
    | inl b=>obtain ⟨x,i⟩:=b;obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj pos);rfl
    | inr k=>cases k with
      | enter x|next x i|leave x=>obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj pos);rfl
      | formula=>contradiction
  cases e with
  | raw a|guard a=>
    by_cases prior:a∈past
    · simp only [route,wire,eq,if_pos prior,cellGroup]
    · simpa only [wire,route,eq,if_neg prior,SweepGroups.point] using same
  | _=>simpa only [wire,route,eq,SweepGroups.point] using same

theorem missing (done:Prepared c past wires) (e:Wire c n) (j:Fin (2*d+3)) (off:e∉wires):point c e j=wire c past e j:=by
  cases e with
  | raw a=>have h:a∉past:=fun ha=>off (done a ha).1;simp [point,wire,h]
  | guard a=>have h:a∉past:=fun ha=>off (done a ha).2.1;simp [point,wire,h]
  | _=>rfl

theorem row (done:Prepared c past wires) (e:Wire c n) (j:Fin (d+1)) (i:Fin m) (z:Fin q):
    label (.port (.signal (.relay e j i)) z)=wire c past e (SharpCore.rowIx j):=by
  by_cases on:e∈wires
  · simpa only [SweepCells.place,frozen,portCell,if_pos on] using routeAt c past (.inl (e,j)) e (SharpCore.rowIx j) rfl
  · simpa only [SweepCells.place,frozen,portCell,if_neg on,Lax552819.WindowGroups.side,SweepGroups.slot,SweepGroups.toPort]
      using missing c past wires done e (SharpCore.rowIx j) on

def link : Link (Wire c n) (Gate c) d→Group c n d
  | .enter e=>wire c past e 0
  | .next e j=>wire c past e (SharpCore.linkIx j)
  | .leave e=>wire c past e (Fin.last (2*d+2))
  | .formula g=>.inl (.signal (.expr g.val.1))

theorem bank (done:Prepared c past wires) (k:Link (Wire c n) (Gate c) d) (b:Fin (groups m)) (j:Fin q) (w:Bits m):
    label (.bank (.ordinary k b) j w)=link c past k:=by
  cases k with
  | enter e|next e t|leave e=>
    by_cases on:e∈wires
    · simp only [SweepCells.place,frozen,bankCell,enabled,decide_eq_true_eq,if_pos on,link]
      apply routeAt c past;rfl
    · simp only [SweepCells.place,frozen,bankCell,enabled,decide_eq_true_eq,if_neg on,Lax552819.WindowGroups.side,SweepGroups.slot,SweepGroups.toLink,link]
      exact missing c past wires done e _ on
  | formula=>rfl

theorem full (s:SignalName X l v f n) (i:Fin m) (z:Fin q):
    label (.port (.signal (.full (d:=d) s i)) z)=.inl (SweepGroups.nearName near s):=by
  cases s with
  | raw a=>
    by_cases old:a∈past
    · have h:a∈near:=Finset.mem_union_left _ old
      simp [SweepCells.place,frozen,portCell,endpoint,old,cellGroup,SweepGroups.nearName,h]
    · simp [SweepCells.place,frozen,portCell,endpoint,old,Lax552819.WindowGroups.side,SweepGroups.slot,SweepGroups.toPort]
  | entry a=>by_cases old:a∈past <;> simp [SweepCells.place,frozen,portCell,endpoint,old,cellGroup,Lax552819.WindowGroups.side,SweepGroups.slot,SweepGroups.toPort,SweepGroups.nearName]
  | _=>rfl

theorem guard (x:X) (b:Fin l) (z:Fin q):
    label (.port (.signal (.guard (d:=d) x b)) z)=.inl (SweepGroups.guardName near (x,b)):=by
  by_cases old:(x,b)∈past
  · have h:(x,b)∈near:=Finset.mem_union_left _ old
    simp [SweepCells.place,frozen,portCell,endpoint,old,cellGroup,SweepGroups.guardName,h]
  · simp [SweepCells.place,frozen,portCell,endpoint,old,Lax552819.WindowGroups.side,SweepGroups.slot,SweepGroups.toPort]

theorem target (s:Sink (SignalName X l v f n) X (Gate c) m l) (i:Fin (slots s)) (z:Fin q):
    label (.port (.signal (terminal d s i)) z)=.inl (SweepGroups.sink c near s):=by
  cases s with
  | full s=>exact full (d:=d) c ix hm past wires pick s i z
  | pin=>rfl
  | guard x b=>exact guard (d:=d) c ix hm past wires pick x b z

theorem raw (x:X) (b:Fin l) (g:Fin (groups m)) (j:Fin q) (w:Bits m):
    label (.bank (.raw (E:=K c n d) x b g) j w)=.inl (.hub x):=by
  by_cases old:(x,b)∈past <;> simp [SweepCells.place,frozen,bankCell,old,cellGroup,Lax552819.WindowGroups.side,SweepGroups.slot]

end Lax552819Proofs.SweepMap
