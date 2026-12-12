import Lax552819Proofs.RadiusFinish.Sequence
import Lax552819Proofs.SharpCore

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.RadiusFinish
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.RadiusFinish Lax552819.RoutedPaths Lax552819.FinishSignals
open SharpCore
open scoped Classical

theorem linearBudget (m r:ℕ) (hm:0<m):budget r (span m) 4≤factor r*m:=by
  have d:span m≤4*m:=by unfold span;omega
  have reach:r*span m≤r*(4*m):=Nat.mul_le_mul_left _ d
  have window:2*(r*span m)+1≤(8*r+1)*m:=by
    calc 2*(r*span m)+1 ≤ 2*(r*(4*m))+m:=Nat.add_le_add (Nat.mul_le_mul_left _ reach) hm
         _ = _:=by ring
  have extra:=Nat.le_mul_of_pos_right (2*(2*r+1)) hm
  calc _ ≤ ((8*r+1)*m)*(2+4*(2*r+1))+(2*(2*r+1))*m:=
        Nat.add_le_add (Nat.mul_le_mul_right _ window) extra
       _ = _:=by unfold factor;ring

section Program
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
local notation "G" => BankNetwork.graph (system (net (plan c ix) hm d) q) q

theorem suffix (r:ℕ) (edges:PortParents.TreeEdges c) (room:2*l≤2*d+2) (space:2*Lax552819.PortCore.length X l v f n m≤2*d+2):
    Suffix (d:=d) (q:=q) c ix hm r:=by
  classical
  obtain ⟨ends,small,incident⟩:=inlets c ix space edges
  let tag:=SharpCore.tag (d:=d) c ∘ FinishSignals.label (q:=q) c ix hm
  obtain ⟨Q,tail,one⟩:=Lax552819.RadiusFinish.finish (pathMap c ix space) (span m) 4 r
    (by unfold span;omega) ends small incident G tag (fun x y h _=>physical c ix hm space room x y h)
  have width:max (2*span m+1+4+3) 6≤m+88:=by dsimp [span];omega
  have run:Relation.ReflTransGen (fun S T=>Step G (m+88) S T ∧ Good G r (factor r*m) T) (parts tag) Q:=by
    apply Relation.ReflTransGen.mono _ _ _ tail
    rintro _ _ ⟨⟨merge,red⟩,balls⟩
    exact ⟨⟨merge,fun A h=>(red A h).trans width⟩,fun A h=>(balls A h).trans (linearBudget m r hm)⟩
  rw [show parts tag=parts (FinishSignals.label (d:=d) (q:=q) c ix hm) from (charts c ix hm).symm] at run
  exact ⟨Q,run,one⟩
end Program

open ProjectionGames PortAssembly ForestOrder
/--
---
conclusion: Lax552819.RadiusFinish.numbered
---
Apply the ball estimate to the physical core of the numbered reduction. Its bandwidth is at most $4m$, and at most 4 exterior wire ends meet any position. The resulting post-merge radius bound is $a_r m$ all the way to the last block.
-/
theorem numbered {g:Game} {m a:ℕ} [Catalogues m a] (hm:3≤m) (hl:g.leftAlphabet≤a) (hr:g.rightAlphabet≤a) (r:ℕ):
    let s:=PortNumber.layout hm hl hr r
    Suffix (d:=s.length) (q:=2^m) (program s.order) s.order.atoms (by omega) r:=by
  intro s
  exact suffix (program s.order) s.order.atoms (by omega) r (PortParents.forest_edges _)
    (VariableRounds.layoutRoom hm hl hr r) (layoutSpace hm hl hr r)

end Lax552819Proofs.RadiusFinish
