import Lax552819.VariableDelivery
import Lax552819Proofs.VariableDelivery.Packing
import Lax552819Proofs.VariableDelivery.Transport

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.VariableDelivery
open Lax552819 PortProgram PortPhysical PortPaths PortForward PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (kept fresh:Finset (Wire c n))
variable (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)
local notation "sys" => system (net (plan c ix) hm d) q
open Lax552819.RawRoutes Lax552819.VariableDelivery
open scoped Classical

/--
---
conclusion: Lax552819.VariableDelivery.compress
---
Compress the new relay rows and then their incident link banks in the graph with the earlier raw incidences suppressed. Every active block that touches a held cell keeps its original bag throughout the compression. Earlier routed cells have at most $m+3$ contacts and an active block can touch at most 5 of them. Lift all binary mergers to the original graph and identify their last partition with the union of the old and new held wires.
-/
theorem compress (hq:0<q) (bd:Bounded (plan c ix)) (pick:X→Fin l) (t:Times (P c n d) (F c n d) m) (K:ℕ)
    (ord:Ordered sys t q K) (act:Active past pick (atTime t q K)) (done:Prepared c past kept) (room:2*l≤2*d+2)
    (oldReady:Needs (plan c ix) hm kept q (atTime t q K)) (freshReady:Needs (plan c ix) hm fresh q (atTime t q K))
    (coords:∀x i,1≤(atTime t q K).take (.coordinate x i))
    (banks:∀k:Link (Wire c n) (Gate c) d,enabled fresh k=true → ∀g,q≤(atTime t q K).group (.ordinary k g)):
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+79)) (parts (key (q:=q) c ix hm past kept (atTime t q K)))
      (parts (key c ix hm past (kept∪fresh) (atTime t q K))):=by
  exact attach c ix hm past kept fresh (atTime t q K) bd done room oldReady coords
    (packed c ix hm hq past fresh bd pick t K ord act freshReady banks)

theorem readyPaths (pick:X→Fin l) (full:PreparedLabel c pick A q):
    Needs (plan c ix) hm (freshW c pick) q A ∧
    ∀k:Link (Wire c n) (Gate c) d,enabled (freshW c pick) k=true → ∀g,q≤A.group (.ordinary k g):=by
  have belongs {e:Wire c n} (inside:e∈freshW c pick):∃x,e=.raw (x,pick x):=by
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp inside
    exact ⟨x,rfl⟩
  constructor
  · intro k on s ends
    cases k with
    | formula=>contradiction
    | enter e=>
      obtain ⟨x,rfl⟩:=belongs (by simpa [enabled] using on)
      rcases ends with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact ((full x).1 i).symm.le
      · exact ((full x).2.2.2.1 0 i).symm.le
    | next e j=>
      obtain ⟨x,rfl⟩:=belongs (by simpa [enabled] using on)
      rcases ends with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact ((full x).2.2.2.1 j.castSucc i).symm.le
      · exact ((full x).2.2.2.1 j.succ i).symm.le
    | leave e=>
      obtain ⟨x,rfl⟩:=belongs (by simpa [enabled] using on)
      rcases ends with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact ((full x).2.2.2.1 (Fin.last d) i).symm.le
      · exact ((full x).2.2.1 i).symm.le
  · intro k on g
    cases k with
    | formula=>contradiction
    | enter e|leave e|next e _=>
      obtain ⟨x,rfl⟩:=belongs (by simpa [enabled] using on)
      exact ((full x).2.2.2.2 _ (by simp [enabled]) g).symm.le

/--
---
conclusion: Lax552819.VariableDelivery.deliver
---
Choose the next label at each variable and extend the ordered timetable through all its raw banks and occurrence inputs. At that cut the endpoints and banks of each chosen raw path are ready. Compress those paths with the previously routed variable blocks held in place and concatenate the binary sequences.
-/
theorem deliver (hq:0<q) (bd:Bounded (plan c ix)) (pick:X→Fin l) (old:Times (P c n d) (F c n d) m) (T:ℕ)
    (ord:Ordered sys old q T) (prior:∀x b g,0<(atTime old q T).group (.raw x b g) → (x,b)∈past)
    (done:Prepared c past kept) (room:2*l≤2*d+2) (ready:Needs (plan c ix) hm kept q (atTime old q T))
    (coords:∀x i,1≤(atTime old q T).take (.coordinate x i)) : Delivered (q:=q) c ix hm past kept pick old T:=by
  classical
  obtain ⟨t,K,order,le,atT,full,act,pins,run⟩:=VariableHistory.release c ix hm past kept hq bd pick old T ord prior done room ready coords
  have mon (s:P c n d):(atTime old q T).take s≤(atTime t q K).take s:=by
    rw [←atT]
    dsimp only [atTime];split_ifs <;> omega
  have oldReady:Needs (plan c ix) hm kept q (atTime t q K):=fun k h s atEnd=>(ready k h s atEnd).trans (mon _)
  have dims:∀x i,1≤(atTime t q K).take (.coordinate x i):=fun x i=>(coords x i).trans (mon _)
  obtain ⟨newReady,banks⟩:=readyPaths c ix hm (atTime t q K) pick full
  have next:=compress c ix hm past kept (freshW c pick) hq bd pick t K order act done room oldReady newReady dims banks
  have sweep:=Relation.ReflTransGen.mono (fun U V (s:Step (BankNetwork.graph sys q) (m+70) U V)=>
    show Step (BankNetwork.graph sys q) (m+79) U V from ⟨s.1,fun a ha=>(s.2 a ha).trans (by omega)⟩) _ _ run
  refine ⟨t,K,le,order,atT,full,act,pins,?_⟩
  exact Relation.ReflTransGen.trans (b:=parts (key (q:=q) c ix hm past kept (atTime t q K)))
    (VariableHistory.retype _ (m+79) _ _ sweep) (VariableHistory.retype _ (m+79) _ _ next)

end Lax552819Proofs.VariableDelivery
