import Lax552819Proofs.PrefixRadius.RouteMass
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.RouteTransfer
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
local notation "tip" => Fin.last (2*d+2)
def fixed : Group c n d→Prop
  | .inl (.localPath ..)=>False
  | _=>True
theorem cell (s:C c n d) (stay:fixed c (cellGroup c s)):
    cellGroup c (RoutePaint.finish c labels s)=cellGroup c s:=by
  cases s with
  | wire h=>cases h with
    | inl z=>obtain ⟨e,j⟩:=z;cases e <;> first | exact stay.elim | rfl
    | inr t=>cases t with
      | formula=>rfl
      | enter e|next e _|leave e=>cases e <;> first | exact stay.elim | rfl
  | _=>rfl
theorem hostTag (D:Finset V₀) (given:∀x,(x,pick x)∈labels) (unchanged:fixed c (tag D)):
    loc (host D)=tag D:=by
  let x:=Between.point base D
  have ep:=Settled.atPoint c ix hm labels wires pick A x
  apply ep.trans
  have finalValue:=RoutePaint.finalAt c ix hm labels wires seen now k x
  change SweepCells.place c ix hm labels wires pick x=RoutePaint.place c ix hm labels wires seen now k x
  cases eq:hold x with
  | none=>simp only [RoutePaint.place,SweepCells.place,finalValue,eq,Option.map_none,RouteMass.includesPick labels pick given]
  | some h=>
    simp only [RoutePaint.place,SweepCells.place,finalValue,eq,Option.map_some]
    apply cell c labels
    change fixed c (RoutePaint.place c ix hm labels wires seen now k x) at unchanged
    simpa only [RoutePaint.place,eq] using unchanged

theorem near (given:∀x,(x,pick x)∈labels) (live:Active labels pick A) (win:Window R A A (fun _=>false))
    {D Z:Finset V₀} (red:(RedSupport.red H S₀).Adj D Z) (p:P c n d) (u:Fin ((W).size p))
    (x:X) (b:Fin l) (g:Fin (groups m)) (j:Fin q) (w:Bits m)
    (pp:BankNetwork.V.port p u∈D) (bb:BankNetwork.V.bank (.raw x b g) j w∈Z)
    (adj:(H).Adj (.port p u) (.bank (.raw x b g) j w)):(x,b)∈labels:=by
  by_contra off
  have part:=GridStrips.partition_parts paint
  have high:=RoutePaint.high (q:=q) c ix hm labels wires seen now k A
  have xm:BankNetwork.V.port p u∈host D:=PackingBounds.sits base coarse part high (RedSupport.edge_mixed red).1 pp
  have ym:BankNetwork.V.bank (.raw x b g) j w∈host Z:=PackingBounds.sits base coarse part high (RedSupport.edge_mixed red).2.1 bb
  have diff:host D≠host Z:=by
    intro eq
    have same:coarse (.port p u)=coarse (.bank (.raw x b g) j w):=by
      have hh:BankNetwork.V.port p u∈host Z:=eq ▸ xm
      exact (Finset.mem_filter.mp hh).2.trans (Finset.mem_filter.mp ym).2.symm
    have bankOff:frozen (d:=d) (q:=q) c ix hm labels wires (.bank (.raw x b g) j w)=none:=by simp [frozen,bankCell,off]
    cases atP:frozen (q:=q) c ix hm labels wires (.port p u) <;> simp [key,heldLabel,atP,bankOff,BankNetwork.color] at same
  have above:=PackingBounds.redAbove base H coarse part high red diff
  rw [Settled.partsAt c ix hm labels wires A] at above
  have allowed:=SweepCross.rawNear c ix hm labels wires pick A A _ win (Between.refl _) live above p u x b g j w xm ym adj
  exact off ((RouteMass.includesPick labels pick given) ▸ allowed)
theorem pin (given:∀x,(x,pick x)∈labels) (done:Prepared c labels wires) (win:Window R A A (fun _=>false)) (g:Gate c) (i:Fin m)
    (off:Routes.child g i∉wires)
    (edge:(SweepBalls.projection (RedSupport.red H S₀) tag).Adj (.inl (.signal (.expr g.val.1))) (.inr (.child g i,tip))):
    ∃b:Fin (groups m),0<A.group (.ordinary (.leave (.child g i)) b) ∧
      (W).role (.ordinary (.leave (.child g i)) b) (.signal (.pin g i))=.target:=by
  obtain ⟨ng,D,Z,red,gd,gz⟩:=edge
  have sd:=hostTag c ix hm labels wires seen now k pick A D given (by rw [gd];trivial)
  have sz:=hostTag c ix hm labels wires seen now k pick A Z given (by rw [gz];trivial)
  have ne:host D≠host Z:=fun eq=>ng (gd.symm.trans (sd.symm.trans ((congrArg loc eq).trans (sz.trans gz))))
  have up:=PackingBounds.redAbove base H coarse (GridStrips.partition_parts _) (RoutePaint.high c ix hm labels wires seen now k A) red ne
  exact Settled.pin c ix hm labels wires pick A done win g i off ⟨ng,_,_,up,sd.trans gd,sz.trans gz⟩
end Lax552819Proofs.RouteTransfer
