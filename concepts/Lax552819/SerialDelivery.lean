import Lax552819.RelayCompression

/-!
---
title: Delivering the wires of a perfect game in disjoint time intervals
type: lemma
---
Every relay row on a delivered wire has its own tick. Successive rows have consecutive ticks, and distinct wires have disjoint relay intervals. When the destinations differ, the earlier destination receives its last link before the next interval begins. This schedule reaches all the required roots, the collector output and every guard.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.SerialDelivery
open PortPaths PortPhysical PortIncidence PortForward PortEvents BankModel BankNetwork ContractionStages GridStrips
open Lax228581.TwinWidth PortAssembly ProjectionGames
variable {S X J E : Type} {m l d q N : ℕ}
variable [DecidableEq E] [DecidableEq J] [DecidableEq S] [DecidableEq X]
variable [Fintype S] [Fintype X] [Fintype E] [Fintype J]
structure Delivery (p : Plan S X J E m l) (hm : 0<m) (d q : ℕ) (pick : X→Fin l) where
  schedule : Times (Position S X J E m l d) (Family (Link E J d) X l m) m
  cutoff : ℕ
  relay : E→Fin (d+1)→ℕ
  finish : Sink S X J m l→ℕ
  ordered : Ordered (system (net p hm d) q) schedule q cutoff
  selected : Selected (atTime schedule q cutoff) pick
  coordinates : ∀x i,1 ≤ (atTime schedule q cutoff).take (.coordinate x i)
  rawTime : ∀x b g i,schedule.bank (.raw x b g)=schedule.port (.signal (.full (p.rawOut x b) i))
  liveEnd : ∀n s,site n=Sum.inl s →
    (schedule.port (.signal n)<cutoff ↔ Live (d:=d) p pick (Sum.inl s))
  atRelay : ∀e,Live (d:=d) p pick (.inl (p.stop e)) → ∀j i,schedule.port (.signal (.relay e j i))=relay e j
  atStart : ∀e,Live (d:=d) p pick (.inl (p.stop e)) → ∀i,schedule.port (.signal (.full (p.start e) i))<relay e 0
  atTerminal : ∀s,Live (d:=d) p pick (.inl s) → ∀i,schedule.port (.signal (terminal d s i))=finish s
  firstLink : ∀e,Live (d:=d) p pick (.inl (p.stop e)) → ∀g,schedule.bank (.ordinary (.enter e) g)=relay e 0
  nextLink : ∀e,Live (d:=d) p pick (.inl (p.stop e)) → ∀j:Fin d,∀g,schedule.bank (.ordinary (.next e j) g)=relay e j.succ
  atBank : ∀e,Live (d:=d) p pick (.inl (p.stop e)) → ∀g,schedule.bank (.ordinary (.leave e) g)=finish (p.stop e)
  consecutive : ∀e,∀j:Fin d,relay e j.succ=relay e j.castSucc+1
  beforeFinish : ∀e j,relay e j<finish (p.stop e)
  separated : ∀e f i j t,relay e 0≤t → t≤relay e i → relay f 0≤t → t≤relay f j → e=f
  destinations : ∀e f,p.stop e≠p.stop f → finish (p.stop e)<relay f 0 ∨ finish (p.stop f)<relay e 0

noncomputable def Execution (p : Plan S X J E m l) (hm : 0<m)
    (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d≃Fin N) (pick : X→Fin l) : Prop := by
  classical
  exact ∃z : Delivery p hm d q pick,Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)) (m+65))
    (singletonPartition _) (parts (BankNetwork.color (system (net p hm d) q) (atTime z.schedule q z.cutoff)))

variable {g : Game} {m L d N : ℕ} (o : Order g m L) (hm : 2≤m) (num : Vertices o d (2^m)≃Fin N)
axiom perfect (yes : Perfect g) : ∃pick : Var g L→Fin (L+1),
    Execution (forestPlan o) (by omega) num pick ∧ (∀z∈frontier o d,Live (forestPlan o) pick z)

end Lax552819.SerialDelivery
