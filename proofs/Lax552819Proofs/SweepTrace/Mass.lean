import Lax552819Proofs.SweepTrace.Cells
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.SweepBlocks
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.VariableHistory Lax552819.PortWindows Lax552819.WireBanks Lax552819.SweepTrace
open SweepGroups (Core Site Group Slot)
open Lax552819.WindowGroups (side owner)
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n)) (pick:X→Fin l)
local notation "W" => system (net (plan c ix) hm d) q
local notation "R" => RawHistory.remaining (net (plan c ix) hm d) q past
local notation "H" => BankNetwork.graph W q
local notation "hold" => frozen (q:=q) c ix hm past wires
local notation "near" => Lax552819.VariableSpine.nextLabels past pick
local notation "tag" => SweepCells.tag (q:=q) c ix hm past wires pick

theorem atPort (p:P c n d) (j:Fin ((W).size p)) (off:hold (.port p j)=none):
    SweepSlots.active c past pick (Sum.inl p):=by
  cases p with
  | spare|coordinate=>trivial
  | signal s=>cases s with
    | guard x b=>simpa [frozen,portCell,endpoint,SweepSlots.active] using off
    | full s i=>cases s with
      | raw a=>simpa [frozen,portCell,endpoint,SweepSlots.active] using off
      | _=>trivial
    | _=>trivial

theorem atBank (B:CutOf c n d) (live:Active past pick B) (f:F c n d) (p:P c n d) (lit:0<B.group f)
    (dyn:dynamic ((R).role f p)=true):SweepSlots.active c past pick (Sum.inr f):=by
  cases f with
  | ordinary=>trivial
  | raw x b g=>
    by_cases h:(x,b)∈past
    · simp [RawHistory.remaining,RawHistory.silent,h,dynamic] at dyn
    · exact (live x b g lit).resolve_left h

theorem eligible (D:Finset (VariableHistory.V c ix hm d q)) (non:D.Nonempty) (free:HoldChain.free hold D)
    (p:P c n d) (own:owner R D=some (.inl p)):SweepSlots.active c past pick (.inl p):=by
  have sideEq:side R non.choose=.inl p:=Option.some.inj ((SweepCells.chooseOwner R D non).symm.trans own)
  have off:=free non.choose non.choose_spec
  cases id:non.choose with
  | bank f j w=>rw [id] at sideEq;contradiction
  | port s j=>
    rw [id] at off sideEq
    obtain rfl:s=p:=Sum.inl.inj sideEq
    exact atPort c ix hm past wires pick _ j off

noncomputable def occupied (U:Blocks (VariableHistory.V c ix hm d q)) (i:Group c n d):Finset (Finset (VariableHistory.V c ix hm d q)):=
  U.filter (fun D=>tag D=i ∧ ∃Z,(RedSupport.red H U).Adj D Z)

theorem inOccupied (U:Blocks (VariableHistory.V c ix hm d q)) (D Z:Finset (VariableHistory.V c ix hm d q))
    (h:(RedSupport.red H U).Adj D Z):Z∈occupied c ix hm past wires pick U (tag Z):=
  Finset.mem_filter.mpr ⟨(RedSupport.edge_mixed h).2.1,rfl,D,h.symm⟩

set_option maxHeartbeats 1500000 in
theorem mass (A B:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d) (room:2*l≤2*d+2) (done:Prepared c past wires)
    (ready:Needs (plan c ix) hm wires q A) (coords:∀x i,1≤A.take (.coordinate x i))
    (win:Window R A B (fun _=>false)) (live:Active past pick B)
    (S:Blocks (VariableHistory.V c ix hm d q)) (part:Partition S) (lo:Refines (parts (color (q:=q) R A)) S)
    (hi:Refines S (parts (color (q:=q) R B))) (E:Finset (VariableHistory.V c ix hm d q))
    (exc:∀D∈S,D∈parts (color (q:=q) R A) ∨ D∈parts (color (q:=q) R B) ∨ D=E)
    (i:Group c n d):(occupied c ix hm past wires pick (HoldChain.keep hold S) i).card≤25*m:=by
  obtain ⟨cell,small,cover⟩:=HeldWindows.classify (q:=q) c ix hm past wires A B room done ready coords win S part lo hi E exc
  let all (s:Slot c n d):=cell s ∪ GateWindow.extra (q:=q) c ix hm s
  let poss:=SweepSlots.candidates c pick i
  let fixed:=SweepCells.fixed (q:=q) c ix hm past wires i
  have cap (s:Slot c n d):(all s).card≤6:=by
    have extra:(GateWindow.extra (q:=q) c ix hm s).card≤1:=by cases s <;> simp [GateWindow.extra]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add (small s) extra)
  have within:occupied c ix hm past wires pick (HoldChain.keep hold S) i⊆fixed∪poss.biUnion all:=by
    intro D here
    obtain ⟨mem,grp,Z,edge⟩:=Finset.mem_filter.mp here
    have fixedOk (h:C c n d) (non:D.Nonempty) (eq:D=FrozenSweep.cell hold h):D∈fixed:=by
      have data:=SweepCells.fixedTag c ix hm past wires pick h D non eq
      dsimp only [fixed];rw [←grp,data.1];exact data.2
    rcases Finset.mem_union.mp mem with moving|static
    · obtain ⟨ds,off⟩:=Finset.mem_filter.mp moving
      have non:=part.1 ds
      have useIt (s:Slot c n d) (own:owner R D=some s) (act:SweepSlots.active c past pick s) (belongs:D∈all s):D∈poss.biUnion all:=by
        have same:tag D=SweepGroups.slot c near s:=SweepCells.freeTag c ix hm past wires pick D non off s own
        apply Finset.mem_biUnion.mpr
        refine ⟨s,?_,belongs⟩
        dsimp only [poss];rw [←grp,same];exact SweepSlots.useful c past pick s act
      rcases cover edge with (liveD|liveZ)|border|border
      · obtain ⟨p,f,lit,dyn,dOwn,zOwn,dMem,zMem⟩:=liveD
        exact Finset.mem_union_right _ (useIt _ dOwn (eligible c ix hm past wires pick D non off p dOwn) (Finset.mem_union_left _ dMem))
      · obtain ⟨p,f,lit,dyn,zOwn,dOwn,zMem,dMem⟩:=liveZ
        exact Finset.mem_union_right _ (useIt _ dOwn (atBank c ix hm past pick B live f p lit dyn) (Finset.mem_union_left _ dMem))
      · obtain ⟨h,z,_,eq,_⟩:=border
        exact Finset.mem_union_left _ (fixedOk h non eq)
      · obtain ⟨h,z,_,_,eq⟩:=border
        cases z with
        | inl h=>exact Finset.mem_union_left _ (fixedOk h non eq)
        | inr p=>
          have full:D=BankNetwork.full (q:=q) W p:=eq
          have atX:non.choose∈BankNetwork.full (q:=q) W p:=full ▸ non.choose_spec
          obtain ⟨z,_,hit⟩:=Finset.mem_image.mp atX
          have own:owner R D=some (.inl p):=(SweepCells.chooseOwner R D non).trans (congrArg (fun u:VariableHistory.V c ix hm d q=>some (side R u)) hit.symm)
          have used:=eligible c ix hm past wires pick D non off p own
          exact Finset.mem_union_right _ (useIt _ own used (Finset.mem_union_right _ (Finset.mem_singleton.mpr full)))
    · obtain ⟨h,non,actual⟩:=SweepCells.heldCase hold static
      exact Finset.mem_union_left _ (fixedOk h non actual)
  have num:poss.card≤4*m:=SweepSlots.cap c pick hm i
  have total:=(Finset.card_biUnion_le_card_mul poss all 6 (fun s _=>cap s)).trans (Nat.mul_le_mul_right 6 num)
  have one:fixed.card≤1:=SweepCells.fixedCount c ix hm past wires i
  exact (Finset.card_le_card within).trans ((Finset.card_union_le ..).trans ((Nat.add_le_add one total).trans (by omega)))

end Lax552819Proofs.SweepBlocks
