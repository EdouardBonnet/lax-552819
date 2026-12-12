import Lax552819Proofs.SweepTrace.Mass
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.SweepBlocks
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.VariableHistory Lax552819.PortWindows Lax552819.WireBanks
open SweepGroups (Core Site Group Slot)
open Lax552819.WindowGroups (side)
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n)) (pick:X→Fin l)
local notation "W" => system (net (plan c ix) hm d) q
local notation "hold" => frozen (q:=q) c ix hm past wires
local notation "near" => Lax552819.VariableSpine.nextLabels past pick
local notation "tag" => SweepCells.tag (q:=q) c ix hm past wires pick

theorem readWire (e f:Wire c n) (i j:Fin (2*d+3)) (eq:SweepGroups.point c e i=.inr (f,j)):e=f:=by
  cases e <;> first | contradiction | exact (Prod.mk.inj (Sum.inr.inj eq)).1

theorem freeWire (u:VariableHistory.V c ix hm d q) (free:hold u=none)
    (e:Wire c n) (j:Fin (2*d+3)) (kept:e∈wires):SweepGroups.slot c near (side W u)≠.inr (e,j):=by
  intro hit
  cases u with
  | port p z=>cases p with
    | coordinate|spare=>contradiction
    | signal s=>cases s with
      | guard|pin|full=>contradiction
      | relay f i k=>
        obtain rfl:f=e:=readWire c f e (SharpCore.rowIx i) j hit
        simp [frozen,portCell,kept] at free
  | bank f z w=>cases f with
    | raw=>contradiction
    | ordinary l b=>cases l with
      | enter f=>
        obtain rfl:f=e:=readWire c f e 0 j hit
        simp [frozen,bankCell,enabled,kept] at free
      | next f i=>
        obtain rfl:f=e:=readWire c f e (SharpCore.linkIx i) j hit
        simp [frozen,bankCell,enabled,kept] at free
      | leave f=>
        obtain rfl:f=e:=readWire c f e (Fin.last _) j hit
        simp [frozen,bankCell,enabled,kept] at free
      | formula=>contradiction

theorem thin (S:Blocks (VariableHistory.V c ix hm d q)) (part:Partition S) (e:Wire c n) (j:Fin (2*d+3)) (kept:e∈wires):
    (occupied c ix hm past wires pick (HoldChain.keep hold S) (.inr (e,j))).card≤1:=by
  have sub:occupied c ix hm past wires pick (HoldChain.keep hold S) (.inr (e,j)) ⊆ SweepCells.fixed c ix hm past wires (.inr (e,j)):=by
    intro D here
    obtain ⟨mem,grp,_⟩:=Finset.mem_filter.mp here
    rcases Finset.mem_union.mp mem with moving|static
    · obtain ⟨ds,off⟩:=Finset.mem_filter.mp moving
      have non:=part.1 ds
      have invalid:=freeWire c ix hm past wires pick non.choose (off _ non.choose_spec) e j kept
      exact False.elim (invalid (by simpa only [SweepCells.tag,Between.point,dif_pos non,SweepCells.place,off _ non.choose_spec] using grp))
    · obtain ⟨h,non,actual⟩:=SweepCells.heldCase hold static
      obtain ⟨same,within⟩:=SweepCells.fixedTag c ix hm past wires pick h D non actual
      rw [←grp,same];exact within
  exact (Finset.card_le_card sub).trans (SweepCells.fixedCount c ix hm past wires _)
end Lax552819Proofs.SweepBlocks
