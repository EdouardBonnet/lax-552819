import Lax552819Proofs.PrefixRadius.Paint
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.RouteMass
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.SweepTrace Lax552819.RadiusFinish
open SweepGroups (Site Core Group cellGroup)
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (labels:Finset (Atom X l)) (wires seen:Finset (Wire c n)) (now:Option (Wire c n)) (k:ℕ) (pick:X→Fin l)
variable (A:CutOf c n d)
local notation "W" => system (net (plan c ix) hm d) q
local notation "R" => RawHistory.remaining (net (plan c ix) hm d) q labels
local notation "H" => BankNetwork.graph W q
local notation "V₀" => VariableHistory.V c ix hm d q
local notation "store" => VariableSpine.assigned (d:=d) c labels seen now k
local notation "hold" => VariableSpine.holdAt (q:=q) c ix hm labels wires store
local notation "paint" => VariableSpine.paint (q:=q) c ix hm labels wires A seen now k
local notation "coarse" => key (q:=q) c ix hm labels wires A
local notation "base" => (BankNetwork.V.port BankModel.Place.spare (0:Fin 1):V₀)
local notation "tag" => RoutePaint.tag (q:=q) c ix hm labels wires seen now k
local notation "loc" => SweepCells.tag (q:=q) c ix hm labels wires pick
local notation "host" => PackingBounds.host base coarse
local notation "S₀" => parts paint
local notation "Q₀" => parts coarse

theorem includesPick (given:∀x,(x,pick x)∈labels):Lax552819.VariableSpine.nextLabels labels pick=labels:=by
  apply Finset.union_eq_left.mpr
  rintro a mem;obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp mem;exact given x

theorem isBag {D:Finset V₀} (mem:D∈S₀):D=bag paint (Between.point base D):=by
  have x:=Between.inBlock base (GridStrips.partition_parts _) mem
  exact BankRegions.exact_bag paint mem x

noncomputable def static (i:Group c n d):Finset (Finset V₀):=
  (S₀).filter (fun D=>tag D=i ∧ (hold (Between.point base D)).isSome)
theorem unique (i:Group c n d):(static (q:=q) c ix hm labels wires seen now k A i).card≤1:=by
  apply Finset.card_le_one.mpr
  intro D dMem Z zMem
  obtain ⟨dm,atD,heldD⟩:=Finset.mem_filter.mp dMem
  obtain ⟨zm,atZ,heldZ⟩:=Finset.mem_filter.mp zMem
  cases dx:hold (Between.point base D) with
  | none=>simp [dx] at heldD
  | some a=>cases zx:hold (Between.point base Z) with
    | none=>simp [zx] at heldZ
    | some b=>
      have sd:cellGroup c a=i:=by simpa only [RoutePaint.tag,RoutePaint.place,dx] using atD
      have sz:cellGroup c b=i:=by simpa only [RoutePaint.tag,RoutePaint.place,zx] using atZ
      have aRead:=RoutePaint.reads c ix hm labels wires seen now k _ a dx
      have bRead:=RoutePaint.reads c ix hm labels wires seen now k _ b zx
      obtain rfl:a=b:=Option.some.inj (aRead.symm.trans ((congrArg (SweepCells.read c) (sd.trans sz.symm)).trans bRead))
      have eq:paint (Between.point base D)=paint (Between.point base Z):=by simp only [VariableSpine.paint,heldLabel,dx,zx]
      exact (isBag c ix hm labels wires seen now k A dm).trans ((PackingBounds.agrees paint _ _ eq).trans (isBag c ix hm labels wires seen now k A zm).symm)

theorem freeTag (given:∀x,(x,pick x)∈labels) {D:Finset V₀} (mem:D∈S₀) (off:hold (Between.point base D)=none):
    D=host D ∧ tag D=loc D:=by
  let x:=Between.point base D
  have fixed:frozen c ix hm labels wires x=none:=(RoutePaint.finalAt c ix hm labels wires seen now k x).trans (by rw [show hold x=none from off];rfl)
  refine ⟨(isBag c ix hm labels wires seen now k A mem).trans (RoutePaint.sameFree c ix hm labels wires seen now k A x off),?_⟩
  change RoutePaint.place c ix hm labels wires seen now k x=SweepCells.place c ix hm labels wires pick x
  simp only [RoutePaint.place,SweepCells.place,show hold x=none from off,fixed,includesPick labels pick given]

theorem mass (given:∀x,(x,pick x)∈labels) (done:Prepared c labels wires) (ready:Needs (plan c ix) hm wires q A)
    (room:2*l≤2*d+2) (coords:∀x i,1≤A.take (.coordinate x i)) (win:Window R A A (fun _=>false)) (live:Active labels pick A)
    (i:Group c n d):(PackingBounds.mixedAt H S₀ tag i).card≤26*m:=by
  have part:=GridStrips.partition_parts paint
  have high:=RoutePaint.high (q:=q) c ix hm labels wires seen now k A
  have sub:PackingBounds.mixedAt H S₀ tag i⊆PackingBounds.mixedAt H Q₀ loc i∪static (q:=q) c ix hm labels wires seen now k A i:=by
    intro D member
    obtain ⟨dm,atD,Z,red⟩:=Finset.mem_filter.mp member
    cases fixed:hold (Between.point base D) with
    | some h=>exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨dm,atD,by simp [fixed]⟩)
    | none=>
      obtain ⟨isHost,same⟩:=freeTag c ix hm labels wires seen now k pick A given dm fixed
      have zm:Z∈S₀:=(RedSupport.edge_mixed red).2.1
      have ne:host D≠host Z:=by
        intro eq
        have sub:Z⊆D:=by rw [isHost,eq];exact PackingBounds.sits base coarse part high zm
        obtain ⟨x,hx⟩:=part.1 zm
        exact red.1 (Between.sameBlock part dm zm (sub hx) hx)
      have ed:=PackingBounds.redAbove base H coarse part high red ne
      have atQ:loc (host D)=i:=by rw [←isHost,←same];exact atD
      exact Finset.mem_union_left _ (isHost.symm ▸ (Finset.mem_filter.mpr ⟨PackingBounds.member base coarse D,atQ,_,ed⟩):D∈PackingBounds.mixedAt H Q₀ loc i)
  have large:=Settled.mass c ix hm labels wires pick A done ready room coords win live i
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans ((Nat.add_le_add large (unique (q:=q) c ix hm labels wires seen now k A i)).trans (by omega)))

theorem thin (e:Wire c n) (j:Fin (2*d+3)) (on:e∈wires):(PackingBounds.mixedAt H S₀ tag (.inr (e,j))).card≤1:=by
  have sub:PackingBounds.mixedAt H S₀ tag (.inr (e,j))⊆static (q:=q) c ix hm labels wires seen now k A (.inr (e,j)):=by
    intro D member
    obtain ⟨dm,atD,_⟩:=Finset.mem_filter.mp member
    cases fixed:hold (Between.point base D) with
    | some s=>exact Finset.mem_filter.mpr ⟨dm,atD,by simp [fixed]⟩
    | none=>
      have off:frozen c ix hm labels wires (Between.point base D)=none:=by rw [RoutePaint.finalAt c ix hm labels wires seen now k _,fixed];rfl
      have same:SweepGroups.slot c labels (Lax552819.WindowGroups.side W (Between.point base D))=.inr (e,j):=by
        simpa only [RoutePaint.tag,RoutePaint.place,fixed] using atD
      cases xEq:Between.point base D with
      | port p u=>cases p with
        | spare|coordinate=>rw [xEq] at same;contradiction
        | signal s=>cases s with
          | full|pin|guard=>rw [xEq] at same;contradiction
          | relay f t a=>
            rw [xEq] at same off
            obtain rfl:f=e:=SweepBlocks.readWire c f e (SharpCore.rowIx t) j same
            simp [frozen,portCell,on] at off
      | bank f t w=>cases f with
        | raw=>rw [xEq] at same;contradiction
        | ordinary l b=>cases l with
          | enter f|next f _|leave f=>
            rw [xEq] at same off
            obtain rfl:f=e:=SweepBlocks.readWire c f e _ j same
            simp [frozen,bankCell,enabled,on] at off
          | formula=>rw [xEq] at same;contradiction
  exact (Finset.card_le_card sub).trans (unique (q:=q) c ix hm labels wires seen now k A _)
end Lax552819Proofs.RouteMass
