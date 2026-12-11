import Lax552819.SerialDelivery

/-!
---
title: Finishing the forward timetable after all labels are available
type: lemma
---
Order the occurrence chains, formula gates, collector and private guards so every input of a newly operated bank is ready. All wire deliveries have disjoint relay intervals. The timetable can be appended to any prior ordered prefix while preserving its cut and all earlier operations.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.ForwardCompletion
open PortPaths PortPhysical PortForward PortIncidence BankModel BankNetwork PortEvents ContractionStages
section Result
variable {S X J E : Type} {m l d q:ℕ}
variable [Fintype S] [Fintype X] [Fintype J] [Fintype E] [DecidableEq S] [DecidableEq X] [DecidableEq J] [DecidableEq E]
structure FullSchedule (p:Plan S X J E m l) (hm:0<m) (d q:ℕ) where
  t : Times (Position S X J E m l d) (Family (Link E J d) X l m) m
  cutoff : ℕ
  ordered : Ordered (system (net p hm d) q) t q cutoff
  allPorts : ∀n,t.port n<cutoff
  allBanks : ∀f,t.bank f<cutoff
  earlier : ∀f n i,(system (net p hm d) q).role f n=.source i → t.port n<t.bank f
  relay : E→Fin (d+1)→ℕ
  finish : Sink S X J m l→ℕ
  atRelay : ∀e j i,t.port (.signal (.relay e j i))=relay e j
  endTime : ∀s i,t.port (.signal (terminal d s i))=finish s
  beforeEnd : ∀e j,relay e j<finish (p.stop e)
  consecutive : ∀e (j:Fin d),relay e j.succ=relay e j.castSucc+1
  disjoint : ∀e f i j a,relay e 0≤a → a≤relay e i → relay f 0≤a → a≤relay f j → e=f
  destinations : ∀e f,p.stop e≠p.stop f → finish (p.stop e)<relay f 0 ∨ finish (p.stop f)<relay e 0

def Continued (p:Plan S X J E m l) (hm:0<m) (d q:ℕ) : Prop :=
  ∃z:FullSchedule p hm d q,∀old H,Ordered (system (net p hm d) q) old q H →
    ∃next:Times (Position S X J E m l d) (Family (Link E J d) X l m) m,
    Ordered (system (net p hm d) q) next q (H+z.cutoff) ∧
    atTime next q H=atTime old q H ∧
    (∀s,(atTime next q (H+z.cutoff)).take s=q) ∧ (∀f,(atTime next q (H+z.cutoff)).group f=q) ∧
    (∀s,next.port s=if old.port s<H then old.port s else H+z.t.port s) ∧
    ∀f,next.bank f=if old.bank f<H then old.bank f else H+z.t.bank f
end Result

section Forest
open PortAssembly ProjectionGames
variable {g:Game} {m L d q:ℕ} (o:Order g m L) (hm:0<m)
axiom allForward (hq:0<q) : Continued (forestPlan o) hm d q
end Forest
end Lax552819.ForwardCompletion
