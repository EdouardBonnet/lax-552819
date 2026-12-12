import Lax552819.PortPositive
import Lax552819Proofs.PrefixRadius.Rounds
import Lax552819Proofs.ReadyBalls
import Lax552819Proofs.RadiusNumber
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.PortPositive
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.VariableSpine Lax552819.RadiusFinish
open Lax552819.PortForward Lax552819.InterleavedDelivery Lax552819.SerialDelivery
open ProjectionGames PortAssembly ForestOrder Widths
open scoped Classical
local notation "cost" => Lax552819.PackRadius.budget
local notation "limit" => fun r:ℕ=>max (cost r) (Lax552819.ReadyBalls.budget r)

private theorem fromSingleton {U K:Type} {F₁ F₂:Fintype U} {D₁ D₂:DecidableEq U} {J₁ J₂:DecidableEq K}
    (H:SimpleGraph U) (bound:ℕ) (test:Blocks U→Prop) (f:U→K)
    (run:Relation.ReflTransGen (fun S T=>@Step U D₁ H bound S T ∧ test T) (@singletonPartition U F₁ D₁) (@parts U K F₁ D₁ J₁ f)):
    Relation.ReflTransGen (fun S T=>@Step U D₂ H bound S T ∧ test T) (@singletonPartition U F₂ D₂) (@parts U K F₂ D₂ J₂ f):=by
  obtain rfl:F₁=F₂:=Subsingleton.elim _ _
  obtain rfl:D₁=D₂:=Subsingleton.elim _ _
  obtain rfl:J₁=J₂:=Subsingleton.elim _ _
  exact run

set_option maxHeartbeats 1000000 in
theorem fromRound {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
    (c:Program X m l v f) (ix:Atom X l≃Fin n) (mpos:0<m)
    (tree:PortParents.TreeEdges c) (r:ℕ) (space:2*r+1<2*d+3) (room:2*l≤2*d+2)
    (hq:0<q) (pick:X→Fin l) (clock:CompletionWindows.Timed (plan c ix) mpos d q)
    (all:RadiusRounds.Round c ix mpos d q r Finset.univ):
    EarlyRadius.Prefix c ix mpos d q r (limit r):=by
  let H:=BankNetwork.graph (system (net (plan c ix) mpos d) q) q
  obtain ⟨finalClock,links,extend⟩:=clock
  obtain ⟨t,ord,atT,ports,banks,pt,bt⟩:=extend all.t all.K all.ordered
  have steps:=RadiusLast.follow c ix mpos finalClock all.t t all.K all.wires tree r space room hq pick ord all.routed
    (atT.symm ▸ all.ready) (atT.symm ▸ all.coords) links pt bt all.pins
  rw [atT] at steps
  have last:=Lax552819.ReadyBalls.cleanup c ix mpos r space room hq tree pick t (all.K+finalClock.cutoff) ord ports banks
  let start:=key (q:=q) c ix mpos Finset.univ all.wires (atTime all.t q all.K)
  let delivered:=key (q:=q) c ix mpos Finset.univ Finset.univ (atTime t q (all.K+finalClock.cutoff))
  let core:=FinishSignals.label (q:=q) (d:=d) c ix mpos
  let test:=Good H r (limit r*m)
  let relation:=fun S U=>Step H (m+88) S U ∧ test U
  have first:Relation.ReflTransGen relation (singletonPartition _) (parts start):=
    fromSingleton H (m+88) test start (RadiusFirst.grow H r m (le_refl (m+88))
      (Nat.le_max_left (cost r) (Lax552819.ReadyBalls.budget r)) all.chain)
  have next:Relation.ReflTransGen relation (parts start) (parts delivered):=
    VariableSpine.checkedRetype H (m+88) test start delivered (RadiusFirst.grow H r m (by omega:m+79≤m+88)
      (Nat.le_max_left (cost r) (Lax552819.ReadyBalls.budget r)) steps)
  have terminal:Relation.ReflTransGen relation (parts delivered) (parts core):=
    VariableSpine.checkedRetype H (m+88) test delivered core (RadiusFirst.grow H r m (le_refl (m+88))
      (Nat.le_max_right (cost r) (Lax552819.ReadyBalls.budget r)) last)
  exact fromSingleton H (m+88) test core ((first.trans next).trans terminal)

set_option maxHeartbeats 1200000 in
theorem finish {g:Game} {m L d N:ℕ} (o:Order g m L) (hm:2≤m) (num:Vertices o d (2^m)≃Fin N)
    (r:ℕ) (space:2*r+1<2*d+3) (room:2*(L+1)≤2*d+2) (yes:Perfect g):
    EarlyRadius.Prefix (program o) o.atoms (by omega) d (2^m) r (limit r):=by
  let c:=program o
  let ix:=o.atoms
  have mpos:0<m:=by omega
  let q:=2^m
  have hq:0<q:=Nat.two_pow_pos _
  have tree:=PortParents.forest_edges o
  have bd:=Lax552819.PortIncidence.program_bounded c ix tree
  obtain ⟨pick,_,front,_,raw⟩:=Lax552819.RelayCompression.perfect o mpos num yes
  obtain ⟨z,startup⟩:=SerialDelivery.timetable (d:=d) (forestPlan o) hm hq bd pick
  have out:PortForward.Active (d:=d) c ix pick (.full .output):=front _ (Finset.mem_insert_self ..)
  have init:=RadiusRounds.start c ix mpos tree r space room pick z out raw hq startup
  obtain ⟨all⟩:=RadiusRounds.enumerate c ix mpos hq tree r space room 0 pick init
  exact fromRound c ix mpos tree r space room hq pick (Lax552819.CompletionWindows.clock o mpos hq) all

/--
---
conclusion: Lax552819.PortPositive.perfect
---
Use the numbered layout with paths long enough for radius $r$. On a perfect game the initial delivery selects 1 label at each variable. Route these labels, then route every remaining label in successive rounds. Close the final forward clock and contract the ready network. All these binary steps share degree bound $m+88$ and a radius coefficient independent of the game and $m$. Append the verified restoration to the last block and transfer the full sequence through its explicit numbering.
-/
theorem perfect : ∃ c m₀ : ℕ, 0<c ∧ ∀ r : ℕ, 0<r → ∃ a : ℕ, 0<a ∧
    ∀ m ≥ m₀, ∀ hm : 3≤m, ∀ (A : ℕ) [Catalogues m A] (g : Game)
      (hl : g.leftAlphabet≤A) (hr : g.rightAlphabet≤A), Perfect g →
      ∃ d : ℕ, ∃ s : PartitionSequence (PortSchedules.output hm (PortNumber.layout hm hl hr r)).edges d,
        d≤m+c ∧ RedBallBound s r (a*m):=by
  refine ⟨88,3,by decide,?_⟩
  intro r _
  have positive:0<limit r:=lt_of_lt_of_le (by unfold Lax552819.PackRadius.budget;omega) (Nat.le_max_left ..)
  refine ⟨max (limit r) (Lax552819.RadiusFinish.factor r),positive.trans_le (Nat.le_max_left ..),?_⟩
  intro m _ hm A inst g hl hr yes
  let s:=PortNumber.layout hm hl hr r
  have space:2*r+1<2*s.length+3:=by
    change 2*r+1<2*((_+1)*(3*(PortConstruction.labelBound m+1)+m+2)+8*r+10)+3
    omega
  have checked:=finish s.order (by omega) s.numbering r space (VariableRounds.layoutRoom hm hl hr r) yes
  obtain ⟨seq,bound⟩:=Lax552819.EarlyRadius.conclude hm hl hr r (limit r) positive yes checked
  exact ⟨m+88,seq,le_rfl,bound⟩
end Lax552819Proofs.PortPositive
