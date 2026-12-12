import Lax552819Proofs.PrefixRadius.Between
import Lax552819.PackRadius
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.PackingGrowth
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.SweepTrace Lax552819.RadiusFinish Lax552819.RestorationBalls
open SweepGroups (Core Group)
open scoped Classical
variable {X:Type} {m l v f n d:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
abbrev budget:=Lax552819.PackRadius.budget
include hm in
theorem balls {V:Type} [Fintype V] [DecidableEq V] (H:SimpleGraph V) (S:Blocks V) (tag:Finset V→Group c n d)
    (pick:X→Fin l) (cut:Option (Core X l v f n d×Core X l v f n d)) (K:SimpleGraph (Group c n d)) (tree:PortParents.TreeEdges c)
    (r:ℕ) (space:2*r+1<2*d+3) (kept:Finset (Wire c n)) (front:Gate c→Finset (Fin m))
    (edges:∀a b,K.Adj a b→edge (LocalSupport.graph c pick cut) (ReadyShape.src c ix) (ReadyShape.dst c ix) a b)
    (walk:∀D Z,(RedSupport.red H S).Adj D Z→tag D=tag Z ∨ K.Adj (tag D) (tag Z))
    (one:∀g,(front g).card≤1)
    (due:∀(g:Gate c)(i:Fin m),K.Adj (.inl (.signal (.expr g.val.1))) (.inr (.child g i,Fin.last (2*d+2)))→
      Routes.child g i∈kept ∨ i∈front g)
    (size:∀i,(PackingBounds.mixedAt H S tag i).card≤32*m)
    (thin:∀e∈kept,∀j:Fin (2*d+3),(PackingBounds.mixedAt H S tag (.inr (e,j))).card≤1):
    Good H r (budget r*m) S:=by
  intro D _
  exact Lax552819.InputArms.linear (LocalSupport.graph c pick cut) (ReadyShape.src c ix) (ReadyShape.dst c ix) K edges
    (RedSupport.red H S) tag (PackingBounds.mixedAt H S tag) (SweepGroups.major c) r m 19 4 32 1 4 hm space
    (Fin.last (2*d+2)) rfl (LocalSupport.neighbors pick cut) (ReadyEnds.ends c ix)
    (fun _ y=>LocalSupport.isolated c pick cut y) (fun a _=>LocalSupport.small pick cut a)
    (fun a _=>ReadyEnds.few c ix tree a) (fun _ _ _ _ e=>LocalSupport.contains c pick cut e) (ReadyEnds.endpoints c ix)
    (fun x y e=>⟨walk x y e,Finset.mem_filter.mpr ⟨(RedSupport.edge_mixed e).2.1,rfl,x,e.symm⟩⟩) size
    (fun a=>ReadyEnds.finished c a∩kept) (SweepBalls.exceptional c ix front)
    (fun a yes e mem=>ReadyEnds.atNode c ix a yes e (Finset.mem_inter.mp mem).1) (SweepBalls.counts c ix kept front tree one)
    (SweepBalls.arms c ix kept front pick cut K edges due) (fun _ _ e mem j _=>thin e (Finset.mem_inter.mp mem).2 j) D
end Lax552819Proofs.PackingGrowth
