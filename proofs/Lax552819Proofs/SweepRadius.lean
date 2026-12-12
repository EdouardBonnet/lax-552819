import Lax552819.SweepRadius
import Lax552819Proofs.SweepTrace
import Lax552819Proofs.SweepTrace.Balls

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.SweepRadius
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.SweepTrace Lax552819.RadiusFinish
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n))
local notation "W" => system (net (plan c ix) hm d) q
local notation "H" => BankNetwork.graph W q
local notation "R" => RawHistory.remaining (net (plan c ix) hm d) q past
local notation "hold" => frozen (d:=d) (q:=q) c ix hm past wires

/--
---
conclusion: Lax552819.SweepRadius.interval
---
Project the red graph of each intermediate partition to the variable paths, formula groups, and exterior wires. A group has at most $25m$ incident blocks and an interior position of a completed wire has at most 1. Each ordinary group has at most 19 neighbors in the variable paths and 4 exterior ends. At a formula only its central group, its at most 2 outputs, and the child whose pin is due can be exceptional. Applying the red-walk count to each merger gives the stated bound.
-/
theorem interval (pick:X→Fin l) (tree:PortParents.TreeEdges c) (r:ℕ) (space:2*r+1<2*d+3)
    (t:Times (P c n d) (F c n d) m) (T K:ℕ) (le:T≤K) (ord:Ordered W t q K)
    (live:Active past pick (atTime t q K)) (done:Prepared c past wires) (room:2*l≤2*d+2)
    (ready:Needs (plan c ix) hm wires q (atTime t q T)) (coords:∀x i,1≤(atTime t q T).take (.coordinate x i))
    (pins:∀k,T≤k→k<K→∀g:Gate c,∃due:Finset (Fin m),due.card≤1 ∧
       ∀i,t.port (.signal (.pin g i))≤k→Routes.child g i∈wires ∨ i∈due):
    Relation.ReflTransGen (fun S U=>Step H (m+70) S U ∧ Good H r (Lax552819.SweepRadius.budget r*m) U)
      (parts (key (q:=q) c ix hm past wires (atTime t q T))) (parts (key c ix hm past wires (atTime t q K))):=by
  have walk:=Lax552819.SweepTrace.interval c ix hm past wires (Lax552819.PortIncidence.program_bounded c ix tree) pick t T K le ord live done room ready coords
  apply Relation.ReflTransGen.mono _ _ _ walk
  rintro _ _ ⟨step,k,clock,hk,A,B,w,limits,bankLimit,S,part,lo,hi,⟨E,exc⟩,rfl⟩
  refine ⟨step,?_⟩
  rw [GateWindow.keeps]
  have start (p):(atTime t q T).take p≤A.take p:=(SweepTrace.previous t T k clock p).trans (limits p).1
  have act:Active past pick B:=fun x b j h=>live _ _ _ (h.trans_le ((bankLimit _).trans (SweepTrace.previousF t (k+1) K hk _)))
  let front (g:Gate c):=Classical.choose (pins k clock hk g)
  have list (g:Gate c):=(Classical.choose_spec (pins k clock hk g))
  have same (C:CutOf c n d):parts (color (q:=q) R C)=parts (color (q:=q) W C):=by
    apply GateWindow.sameParts
    funext x;cases x <;> rfl
  rw [←same A] at lo
  rw [←same B] at hi
  rw [←same A,←same B] at exc
  apply SweepBalls.good c ix hm wires front past pick A B r space room tree done
    (fun e h p z=>(ready e h p z).trans (start _)) (fun x i=>(coords x i).trans (start _))
    (RawHistory.window (net (plan c ix) hm d) past A B _ q w) act (fun g=>(list g).1) _ S part lo hi E exc
  intro g i b nonzero hit
  have time:=ord.target _ _ hit
  have reached:0<(atTime t q (k+1)).group (.ordinary (.leave (.child g i)) b):=nonzero.trans_le (bankLimit _)
  apply (list g).2 i
  change 0<(if t.bank _<k+1 then q else 0) at reached
  split at reached <;> omega
end Lax552819Proofs.SweepRadius
