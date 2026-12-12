import Lax552819Proofs.PrefixRadius.Between
import Lax552819Proofs.SweepRadius
import Lax552819Proofs.VariableDelivery
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.Settled
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.SweepTrace Lax552819.RadiusFinish
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n)) (pick:X→Fin l)
local notation "W" => system (net (plan c ix) hm d) q
local notation "R" => RawHistory.remaining (net (plan c ix) hm d) q past
local notation "H" => BankNetwork.graph W q
local notation "hold" => frozen (d:=d) (q:=q) c ix hm past wires
local notation "tag" => SweepCells.tag (q:=q) c ix hm past wires pick
local notation "place" => SweepCells.place (q:=q) c ix hm past wires pick
variable (A:CutOf c n d)
local notation "P₀" => parts (key (q:=q) c ix hm past wires A)
local notation "S₀" => parts (color (q:=q) R A)
local notation "tip" => Fin.last (2*d+2)

theorem partsAt:P₀=HoldChain.keep hold S₀:=by
  rw [HoldChain.represents hold _ (VariableHistory.uniform (q:=q) c ix hm past wires A)]
  apply GateWindow.sameParts
  funext x;cases x <;> rfl

theorem atPoint (x:VariableHistory.V c ix hm d q):
    tag (bag (key (q:=q) c ix hm past wires A) x)=place x:=by
  apply SweepCross.atPoint c ix hm past wires pick A S₀ (Between.refl _)
  · rw [←partsAt c ix hm past wires A]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
  · simp [bag]

theorem mass (done:Prepared c past wires) (ready:Needs (plan c ix) hm wires q A) (room:2*l≤2*d+2)
    (coords:∀x i,1≤A.take (.coordinate x i)) (win:Window R A A (fun _=>false)) (live:Active past pick A) (i:SweepGroups.Group c n d):
    (PackingBounds.mixedAt H P₀ tag i).card≤25*m:=by
  rw [partsAt c ix hm past wires A]
  exact SweepBlocks.mass c ix hm past wires pick A A room done ready coords win live S₀ (GridStrips.partition_parts _)
    (Between.refl _) (Between.refl _) ∅ (fun _ h=>.inl h) i
theorem thin (e:Wire c n) (j:Fin (2*d+3)) (mem:e∈wires):
    (PackingBounds.mixedAt H P₀ tag (.inr (e,j))).card≤1:=by
  rw [partsAt c ix hm past wires A]
  exact SweepBlocks.thin c ix hm past wires pick S₀ (GridStrips.partition_parts _) e j mem

theorem edges (room:2*l≤2*d+2) (done:Prepared c past wires) (win:Window R A A (fun _=>false)) (live:Active past pick A)
    (x y:SweepGroups.Group c n d) (edge:(SweepBalls.projection (RedSupport.red H P₀) tag).Adj x y):
    RestorationBalls.edge (LocalSupport.graph c pick none) (ReadyShape.src c ix) (ReadyShape.dst c ix) x y:=by
  obtain ⟨ne,D,Z,mixed,rfl,rfl⟩:=edge
  rw [partsAt c ix hm past wires A] at mixed
  exact (SweepCross.projected c ix hm past wires pick A A S₀ room done win (Between.refl _) live mixed).resolve_left ne
theorem pin (done:Prepared c past wires) (win:Window R A A (fun _=>false)) (g:Gate c) (i:Fin m) (off:Routes.child g i∉wires)
    (edge:(SweepBalls.projection (RedSupport.red H P₀) tag).Adj (.inl (.signal (.expr g.val.1))) (.inr (.child g i,tip))):
    ∃b:Fin (groups m),0<A.group (.ordinary (.leave (.child g i)) b) ∧
      (W).role (.ordinary (.leave (.child g i)) b) (.signal (.pin g i))=.target:=by
  obtain ⟨_,D,Z,mixed,gD,gZ⟩:=edge
  rw [partsAt c ix hm past wires A] at mixed
  exact SweepPins.lastContact c ix hm past wires pick A A S₀ done win (Between.refl _) g i mixed gD gZ off
end Lax552819Proofs.Settled
