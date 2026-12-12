import Lax552819.ReadyBalls
import Lax552819Proofs.ReadyBalls.Edges
import Lax552819Proofs.ReadyBalls.Ends
import Lax552819Proofs.ReadyBalls.Between
import Lax552819.InputArms
import Lax552819Proofs.FinishSignals
namespace Lax552819Proofs.ReadyBalls
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.VariableHistory Lax552819.PortWindows Lax552819.WireBanks Lax552819.FinishSignals Lax552819.RestorationBalls Lax552819.RadiusFinish
open ReadyShape
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
local notation "W" => system (net (plan c ix) hm d) q
local notation "H" => BankNetwork.graph W q
local notation "chart" => group (d:=d) c ∘ label (q:=q) c ix hm
variable (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)
local notation "old" => key (q:=q) c ix hm Finset.univ Finset.univ A

theorem up {V I J:Type} [Fintype V] [DecidableEq V] [DecidableEq I] [DecidableEq J] (f:V→I) (g:I→J):
    Refines (parts f) (parts (g∘f)):=by
  rintro D mem
  obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp mem
  refine ⟨bag (g∘f) x,Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
  intro y hy
  have id:f y=f x:=by simpa only [bag,Finset.mem_filter,Finset.mem_univ,true_and] using hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg g id⟩

set_option maxHeartbeats 1300000 in
theorem good (r:ℕ) (space:2*r+1<2*d+3) (room:2*l≤2*d+2) (hq:0<q) (tree:PortParents.TreeEdges c)
    (ports:∀p,A.take p=q) (banks:∀f,A.group f=q) (S:Blocks (VariableHistory.V c ix hm d q)) (part:Partition S)
    (lo:Refines (parts old) S) (hi:Refines S (parts (label c ix hm))):
    Good H r (Lax552819.ReadyBalls.budget r*m) S:=by
  let base:VariableHistory.V c ix hm d q:=.port .spare (0:Fin 1)
  let cells:=Between.cells base chart S
  let K:=ReadyEdges.graph (d:=d) c ix
  have edges:=fun a b (h:K.Adj a b)=>h.2
  have high:=Between.trans hi (up (label (d:=d) (q:=q) c ix hm) (group c))
  have step:=Between.project base H K chart S (ReadyEdges.physical c ix hm room) part high
  have count (i:SweepGroups.Group c n d):(cells i).card≤(pool (q:=q) c ix hm i).card:=by
    apply Between.cellSize base old chart S part lo
    intro x e
    rw [←e];exact palette c ix hm A hq ports banks x
  intro D _
  have cap:=Lax552819.InputArms.linear CoreLine.graph (src c ix) (dst c ix) K edges
    (RedSupport.red H S) (chart ∘ Between.point base) cells (SweepGroups.major c) r m 12 4 4 1 3 hm space
    (Fin.last (2*d+2)) rfl CoreLine.neighbors (ReadyEnds.ends c ix) (fun _ yes=>CoreLine.isolated yes)
    (fun u _=>CoreLine.small u) (fun u _=>ReadyEnds.few c ix tree u) (fun _ _ _ _ adj=>CoreLine.contains adj)
    (ReadyEnds.endpoints c ix) step (fun i=>(count i).trans (mass c ix hm i))
    (ReadyEnds.finished c) (ReadyEnds.extra c ix) (ReadyEnds.atNode c ix) (ReadyEnds.counts c ix tree)
    (ReadyEnds.arms c ix K edges) (fun _ _ e _ j _=>(count _).trans (proper c ix hm e j)) D
  exact cap

end Lax552819Proofs.ReadyBalls
