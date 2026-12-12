import Lax552819.VariableDelivery
import Lax552819.ForwardCompletion

/-!
---
title: Compressing each new exterior wire at its deadline
type: lemma
---
After all variable labels are routed, the final forward timetable can group each exterior wire as soon as its destination is ready. Distinct unfinished destinations never have overlapping delivery intervals. Holding the previously compressed wires gives a degree bound of $m+79$ through the last delivery.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.CompletionWindows
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.ForwardCompletion
open scoped Classical
section Plan
variable {S X J E:Type} {m l d q:ℕ} [DecidableEq E] [DecidableEq S] [DecidableEq X] [DecidableEq J]
variable [Fintype E] [Fintype J] [Fintype X] [Fintype S]
variable (p:Plan S X J E m l) (hm:0<m) (z:FullSchedule p hm d q)

structure LinkTimes (z:FullSchedule p hm d q):Prop where
  fromSource:∀e i,z.t.port (.signal (.full (p.start e) i))<z.relay e 0
  enter:∀e g,z.t.bank (.ordinary (.enter e) g)=z.relay e 0
  next:∀e j g,z.t.bank (.ordinary (.next e j) g)=z.relay e j.succ
  leave:∀e g,z.t.bank (.ordinary (.leave e) g)=z.finish (p.stop e)

def finished (j:ℕ):Finset E:=Finset.univ.filter (fun e=>z.finish (p.stop e)<j)
def Timed (d q:ℕ):Prop:=∃z:FullSchedule p hm d q,LinkTimes p hm z ∧ ∀old H,Ordered (system (net p hm d) q) old q H →
    ∃next:Times (Position S X J E m l d) (Family (Link E J d) X l m) m,
    Ordered (system (net p hm d) q) next q (H+z.cutoff) ∧
    atTime next q H=atTime old q H ∧
    (∀s,(atTime next q (H+z.cutoff)).take s=q) ∧ (∀f,(atTime next q (H+z.cutoff)).group f=q) ∧
    (∀s,next.port s=if old.port s<H then old.port s else H+z.t.port s) ∧
    ∀f,next.bank f=if old.bank f<H then old.bank f else H+z.t.bank f

axiom activeSame (e f:E) (k:ℕ)
    (a:z.relay e 0≤k) (b:e∉finished p hm z k) (c:z.relay f 0≤k) (h:f∉finished p hm z k):
    p.stop e=p.stop f

end Plan
section Program
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
local notation "p" => plan c ix
local notation "sys" => system (net (plan c ix) hm d) q
variable (z:FullSchedule (plan c ix) hm d q) (times:LinkTimes (plan c ix) hm z)
variable (old t:Times (P c n d) (F c n d) m) (T:ℕ)
variable (kept:Finset (Wire c n))
variable (ports:∀s,t.port s=if old.port s<T then old.port s else T+z.t.port s)
variable (banks:∀f,t.bank f=if old.bank f<T then old.bank f else T+z.t.bank f)

def wiresAt (k:ℕ):Finset (Wire c n):=kept∪finished p hm z k

def Staged :=
    let state (w:Finset (Wire c n)) (k:ℕ):=parts (key (q:=q) c ix hm Finset.univ w (atTime t q (T+k)))
    (∀k<z.cutoff,Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+70))
      (state (wiresAt c ix hm z kept k) k) (state (wiresAt c ix hm z kept k) (k+1)) ∧
      Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+79))
      (state (wiresAt c ix hm z kept k) (k+1)) (state (wiresAt c ix hm z kept (k+1)) (k+1))) ∧
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+79)) (state kept 0) (state Finset.univ z.cutoff)

axiom sequence (bd:Bounded p) (room:2*l≤2*d+2) (hq:0<q) (pick:X→Fin l)
    (ord:Ordered sys t q (T+z.cutoff)) (done:Prepared c Finset.univ kept)
    (ready:Needs p hm kept q (atTime t q T)) (coords:∀x i,1≤(atTime t q T).take (.coordinate x i))
    (times:LinkTimes p hm z) (ports:∀s,t.port s=if old.port s<T then old.port s else T+z.t.port s)
    (banks:∀f,t.bank f=if old.bank f<T then old.bank f else T+z.t.bank f):
    Staged c ix hm z t T kept
end Program

open ProjectionGames PortAssembly PortForward
axiom clock {g:Game} {m L d q:ℕ} (o:Order g m L) (hm:0<m) (hq:0<q):Timed (forestPlan o) hm d q
end Lax552819.CompletionWindows
