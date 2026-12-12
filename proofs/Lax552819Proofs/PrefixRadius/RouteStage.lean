import Lax552819Proofs.PrefixRadius.Edges
import Lax552819Proofs.PrefixRadius.Transfer
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.RouteStage
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.SweepTrace Lax552819.RadiusFinish
open SweepGroups (Site Core Group)
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (labels:Finset (Atom X l)) (wires seen:Finset (Wire c n)) (now:Option (Wire c n)) (k:ℕ) (pick:X→Fin l)
variable (A:CutOf c n d)
local notation "W" => system (net (plan c ix) hm d) q
local notation "R" => RawHistory.remaining (net (plan c ix) hm d) q labels
local notation "H" => BankNetwork.graph W q
local notation "V₀" => VariableHistory.V c ix hm d q
local notation "paint" => VariableSpine.paint (q:=q) c ix hm labels wires A seen now k
local notation "tag" => RoutePaint.tag (q:=q) c ix hm labels wires seen now k
local notation "S₀" => parts paint
local notation "K₀" => SweepBalls.projection (RedSupport.red H S₀) tag
local notation "cut" => RouteWalk.cut (d:=d) c now k

theorem projected (room:2*l≤2*d+2) (given:∀x,(x,pick x)∈labels) (old:VariableSpine.Previously c labels pick seen)
    (done:Prepared c labels wires) (win:Window R A A (fun _=>false)) (live:Active labels pick A)
    (a b:Group c n d) (edge:(K₀).Adj a b):RestorationBalls.edge (LocalSupport.graph c pick cut) (ReadyShape.src c ix) (ReadyShape.dst c ix) a b:=by
  obtain ⟨diff,D,Z,red,rfl,rfl⟩:=edge
  have cross {C M:Finset V₀} (ed:(RedSupport.red H S₀).Adj C M) (p:P c n d) (u:Fin ((W).size p)) (f:F c n d)
      (j:Fin q) (w:Bits m) (pp:BankNetwork.V.port p u∈C) (bb:BankNetwork.V.bank f j w∈M)
      (adj:(H).Adj (.port p u) (.bank f j w)):RouteWalk.Allows c ix pick now k (tag M) (tag C):=by
    rw [RoutePaint.value c ix hm labels wires seen now k A (RedSupport.edge_mixed ed).2.1 bb,
        RoutePaint.value c ix hm labels wires seen now k A (RedSupport.edge_mixed ed).1 pp]
    apply RouteEdges.crossEdge c ix hm labels wires seen now k pick done old room f j w p u _ adj.symm
    rintro x b g rfl
    exact RouteTransfer.near c ix hm labels wires seen now k pick A given live win ed p u x b g j w pp bb adj
  obtain ⟨x,hx,y,hy,adj⟩:=ContractionStages.touches H (RedSupport.edge_mixed red).2.2
  cases x with
  | port p u=>cases y with
    | port=>simp [BankNetwork.graph,SimpleGraph.fromRel,BankNetwork.rel] at adj
    | bank f j w=>exact (RouteWalk.symm c ix pick now k (cross red p u f j w hx hy adj)).resolve_left diff
  | bank f j w=>cases y with
    | port p u=>exact (cross red.symm p u f j w hy hx adj.symm).resolve_left diff
    | bank=>simp [BankNetwork.graph,SimpleGraph.fromRel,BankNetwork.rel] at adj

theorem good (tree:PortParents.TreeEdges c) (r:ℕ) (space:2*r+1<2*d+3) (room:2*l≤2*d+2)
    (given:∀x,(x,pick x)∈labels) (old:VariableSpine.Previously c labels pick seen) (done:Prepared c labels wires)
    (ready:Needs (plan c ix) hm wires q A) (coords:∀x i,1≤A.take (.coordinate x i))
    (win:Window R A A (fun _=>false)) (live:Active labels pick A)
    (pins:∀(g:Gate c)(i:Fin m)(b:Fin (groups m)),0<A.group (.ordinary (.leave (.child g i)) b) →
      (W).role (.ordinary (.leave (.child g i)) b) (.signal (.pin g i))=.target→Routes.child g i∈wires):
    Good H r (PackingGrowth.budget r*m) S₀:=by
  apply PackingGrowth.balls c ix hm H S₀ tag pick cut K₀ tree r space wires (fun _=>∅)
    (projected c ix hm labels wires seen now k pick A room given old done win live) (fun _ _ ed=>SweepBalls.projects _ _ ed) (by simp)
  · intro g i ed
    left
    by_contra off
    obtain ⟨b,on,target⟩:=RouteTransfer.pin c ix hm labels wires seen now k pick A given done win g i off ed
    exact off (pins g i b on target)
  · intro i
    exact (RouteMass.mass c ix hm labels wires seen now k pick A given done ready room coords win live i).trans (by omega)
  · exact fun e on j=>RouteMass.thin c ix hm labels wires seen now k A e j on
end Lax552819Proofs.RouteStage
