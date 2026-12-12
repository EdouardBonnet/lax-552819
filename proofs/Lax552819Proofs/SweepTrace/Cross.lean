import Lax552819Proofs.SweepTrace.Edges
import Lax552819Proofs.SweepTrace.Mass
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.SweepCross
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.VariableHistory Lax552819.PortWindows Lax552819.WireBanks Lax552819.SweepTrace
open SweepGroups (Site Core Group)
open Lax552819.WindowGroups (side)
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n)) (pick:X→Fin l)
local notation "W" => system (net (plan c ix) hm d) q
local notation "R" => RawHistory.remaining (net (plan c ix) hm d) q past
local notation "H" => BankNetwork.graph W q
local notation "V₀" => VariableHistory.V c ix hm d q
local notation "hold" => frozen (d:=d) (q:=q) c ix hm past wires
local notation "near" => Lax552819.VariableSpine.nextLabels past pick
local notation "tag" => SweepCells.tag (q:=q) c ix hm past wires pick
local notation "label" => SweepCells.place (q:=q) c ix hm past wires pick
variable (A B:CutOf c n d) (S:Blocks (VariableHistory.V c ix hm d q))
local notation "U" => HoldChain.keep hold S

theorem atPoint (hi:Refines S (parts (color (q:=q) R B))) {D:Finset V₀} (mem:D∈U) {x:V₀} (inside:x∈D):
    tag D=label x:=by
  rcases Finset.mem_union.mp mem with moving|static
  · obtain ⟨ds,off⟩:=Finset.mem_filter.mp moving
    have own:=GateWindow.ownerAt (q:=q) c ix hm past B S hi D ds x inside
    exact (SweepCells.freeTag c ix hm past wires pick D ⟨x,inside⟩ off (side W x) own).trans
      (by simp only [SweepCells.place,off _ inside])
  · obtain ⟨h,non,atH⟩:=SweepCells.heldCase hold static
    have held:hold x=some h:=by
      have atCell:x∈FrozenSweep.cell hold h:=atH ▸ inside
      simpa only [FrozenSweep.cell,Finset.mem_filter,Finset.mem_univ,true_and] using atCell
    exact (SweepCells.fixedTag c ix hm past wires pick h D non atH).1.trans (by simp only [SweepCells.place,held])

theorem freeBlock {Y I:Type} [Fintype Y] [DecidableEq Y] [DecidableEq I] (h:Y→Option I) (parts:Blocks Y)
    {D:Finset Y} (mem:D∈HoldChain.keep h parts) {x:Y} (inside:x∈D) (off:h x=none):D∈parts ∧ HoldChain.free h D:=by
  rcases Finset.mem_union.mp mem with moving|static
  · exact Finset.mem_filter.mp moving
  · obtain ⟨i,_,atI⟩:=SweepCells.heldCase h static
    have eq:h x=some i:=(Finset.mem_filter.mp (atI ▸ inside:x∈FrozenSweep.cell h i)).2
    simp [off] at eq

theorem activePair (win:Window R A B (fun _=>false)) (hi:Refines S (parts (color (q:=q) R B))) {D Z:Finset V₀}
    (red:(RedSupport.red H U).Adj D Z) (p:P c n d) (u:Fin ((W).size p)) (f:F c n d) (j:Fin q) (w:Bits m)
    (hp:BankNetwork.V.port p u∈D) (hf:BankNetwork.V.bank f j w∈Z) (portOff:hold (.port p u)=none)
    (bankOff:hold (.bank f j w)=none):0<B.group f ∧ dynamic ((R).role f p)=true:=by
  obtain ⟨dm,zm,bad⟩:=RedSupport.edge_mixed red
  obtain ⟨ds,df⟩:=freeBlock hold S dm hp portOff
  obtain ⟨zs,zf⟩:=freeBlock hold S zm hf bankOff
  have reduced:¬Homogeneous (BankNetwork.graph R q) D Z:=by
    rintro (yes|no)
    · exact bad (.inl fun x hx y hy=>(VariableHistory.agree c ix hm past wires x y (df x hx) (zf y hy)).mpr (yes x hx y hy))
    · exact bad (.inr fun x hx y hy e=>no x hx y hy ((VariableHistory.agree c ix hm past wires x y (df x hx) (zf y hy)).mp e))
  have pair:=WindowGroups.pair R A B win hi ds zs p u f j w hp hf reduced
  exact ⟨pair.1,pair.2.1⟩

theorem rawNear (win:Window R A B (fun _=>false)) (hi:Refines S (parts (color (q:=q) R B))) (live:Active past pick B)
    {D Z:Finset V₀} (red:(RedSupport.red H U).Adj D Z) (p:P c n d) (u:Fin ((W).size p)) (x:X) (b:Fin l) (g:Fin (groups m))
    (j:Fin q) (w:Bits m) (hp:BankNetwork.V.port p u∈D) (hf:BankNetwork.V.bank (.raw x b g) j w∈Z)
    (phys:(H).Adj (.port p u) (.bank (.raw x b g) j w)):(x,b)∈near:=by
  by_cases old:(x,b)∈past
  · exact Finset.mem_union_left _ old
  · have bankOff:hold (.bank (.raw x b g) j w)=none:=by simp [frozen,bankCell,old]
    have portOff:hold (.port p u)=none:=by
      rcases VariableEnds.rawEnds c ix hm phys with ⟨i,rfl⟩|⟨i,rfl⟩|rfl <;> simp [frozen,portCell,endpoint,old]
    have active:=activePair c ix hm past wires A B S win hi red p u _ j w hp hf portOff bankOff
    obtain eq:b=pick x:=(live x b g active.1).resolve_left old
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,congrArg (Prod.mk x) eq.symm⟩)

theorem projected (room:2*l≤2*d+2) (done:Prepared c past wires) (win:Window R A B (fun _=>false))
    (hi:Refines S (parts (color (q:=q) R B))) (live:Active past pick B)
    {D Z:Finset V₀} (red:(RedSupport.red H U).Adj D Z):SweepEdges.Allowed c ix pick (tag D) (tag Z):=by
  have cross {C K:Finset V₀} (r:(RedSupport.red H U).Adj C K) (p:P c n d) (u:Fin ((W).size p)) (f:F c n d)
      (j:Fin q) (w:Bits m) (pp:BankNetwork.V.port p u∈C) (bb:BankNetwork.V.bank f j w∈K)
      (adj:(H).Adj (.port p u) (.bank f j w)):SweepEdges.Allowed c ix pick (tag K) (tag C):=by
    rw [atPoint c ix hm past wires pick B S hi (RedSupport.edge_mixed r).2.1 bb,
        atPoint c ix hm past wires pick B S hi (RedSupport.edge_mixed r).1 pp]
    apply SweepEdges.crossEdge c ix hm past wires pick done room f j w p u _ adj.symm
    rintro x b g rfl
    exact rawNear c ix hm past wires pick A B S win hi live r p u x b g j w pp bb adj
  obtain ⟨x,hx,y,hy,adj⟩:=ContractionStages.touches H (RedSupport.edge_mixed red).2.2
  cases x with
  | port p z=>cases y with
    | port=>simp [BankNetwork.graph,SimpleGraph.fromRel,BankNetwork.rel] at adj
    | bank f j w=>exact SweepEdges.symm c ix pick (cross red p z f j w hx hy adj)
  | bank f j w=>cases y with
    | port p z=>exact cross red.symm p z f j w hy hx adj.symm
    | bank=>simp [BankNetwork.graph,SimpleGraph.fromRel,BankNetwork.rel] at adj

end Lax552819Proofs.SweepCross
