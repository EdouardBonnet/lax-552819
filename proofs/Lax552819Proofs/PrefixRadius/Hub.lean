import Lax552819Proofs.PrefixRadius.HubPalette
import Lax552819Proofs.VariableJoin
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.HubRadius
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.SweepTrace Lax552819.VariableSpine Lax552819.RadiusFinish
open SweepGroups (Group)
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n)) (pick:X→Fin l) (A:CutOf c n d)
local notation "W" => system (net (plan c ix) hm d) q
local notation "H" => BankNetwork.graph W q
local notation "V₀" => VariableHistory.V c ix hm d q
local notation "near" => nextLabels past pick
local notation "R" => RawHistory.remaining (net (plan c ix) hm d) q near
local notation "old" => key (q:=q) c ix hm past wires A
local notation "pending" => pendingKey (q:=q) c ix hm past wires pick A
local notation "seen" => VariableSpine.previous (n:=n) c past
local notation "atStage" => RoutePaint.tag (q:=q) c ix hm near wires seen none 0
local notation "Q₀" => parts pending

theorem gatherBetween (tree:PortParents.TreeEdges c) (r:ℕ) (space:2*r+1<2*d+3) (room:2*l≤2*d+2)
    (win:Window R A A (fun _=>false)) (live:Active near pick A) (done:Prepared c near wires) (ready:Needs (plan c ix) hm wires q A)
    (coords:∀x i,1≤A.take (.coordinate x i)) (banks:∀x g,q≤A.group (.raw x (pick x) g)) (guards:∀x,q≤A.take (.signal (.guard x (pick x))))
    (pins:∀(g:Gate c)(i:Fin m)(b:Fin (groups m)),0<A.group (.ordinary (.leave (.child g i)) b) →
      (W).role (.ordinary (.leave (.child g i)) b) (.signal (.pin g i))=.target→Routes.child g i∈wires)
    (S:Blocks (VariableHistory.V c ix hm d q)) (part:Partition S) (lo:Refines (parts old) S) (hi:Refines S Q₀):
    Good H r (PackingGrowth.budget r*m) S:=by
  let base:V₀:=.port .spare (0:Fin 1)
  let K:=SweepBalls.projection (RedSupport.red H Q₀) atStage
  let tag:=atStage∘PackingBounds.host base pending
  have first:=VariableSpine.pendingAt (q:=q) c ix hm past wires pick A
  have chosen (x:X):(x,pick x)∈near:=Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have history:VariableSpine.Previously c near pick seen:=VariableSpine.pastIncluded c past pick seen (Finset.Subset.refl _)
  have bound (i:SweepGroups.Group c n d):(PackingBounds.mixedAt H S tag i).card≤
      (PackingBounds.mixedAt H Q₀ atStage i).card+(HubPalette.pool (q:=q) c ix hm pick i).card:=
    PackingBounds.bound base H old pending atStage part lo hi i _ (HubPalette.covers c ix hm past wires pick A done ready banks guards i)
  apply PackingGrowth.balls c ix hm H S tag pick (RouteWalk.cut (d:=d) c none 0) K tree r space wires (fun _=>∅)
  · dsimp only [K];rw [←first]
    exact RouteStage.projected c ix hm near wires seen none 0 pick A room chosen history done win live
  · exact fun _ _ e=>PackingBounds.project base H pending atStage part hi e
  · simp
  · intro g i edge
    left;by_contra off
    dsimp only [K] at edge;rw [←first] at edge
    obtain ⟨b,on,target⟩:=RouteTransfer.pin c ix hm near wires seen none 0 pick A chosen done win g i off edge
    exact off (pins g i b on target)
  · intro i
    have one:=RouteMass.mass c ix hm near wires seen none 0 pick A chosen done ready room coords win live i
    rw [first] at one
    exact (bound i).trans ((Nat.add_le_add one (HubPalette.cap (q:=q) c ix hm pick i)).trans (by omega))
  · intro e on j
    have small:=RouteMass.thin (q:=q) c ix hm near wires seen none 0 A e j on
    rw [first] at small
    simpa only [HubPalette.pool,Finset.card_empty,Nat.add_zero] using (bound (.inr (e,j))).trans (Nat.add_le_add_right small _)
end Lax552819Proofs.HubRadius
