import Lax552819Proofs.SweepTrace.Cross
import Lax552819Proofs.PinWindows
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.SweepPins
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.VariableHistory Lax552819.PortWindows Lax552819.WireBanks Lax552819.SweepTrace
open SweepGroups (Group Site Core)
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
local notation "place" => SweepCells.place (q:=q) c ix hm past wires pick
local notation "tip" => Fin.last (2*d+2)

theorem readPos (e f:Wire c n) (i j:Fin (2*d+3)) (eq:SweepMap.wire c past e i=.inr (f,j)):e=f ∧ i=j:=by
  cases e with
  | raw a|guard a=>by_cases old:a∈past <;> simp [SweepMap.wire,old] at eq
  | _=>exact Prod.mk.inj (Sum.inr.inj eq)

theorem lastPoint (done:Prepared c past wires) (x:V₀) (e:Wire c n) (last:place x=.inr (e,tip)):
    ∃b:Fin (groups m),∃z:Fin q,∃w:Bits m,x=.bank (.ordinary (.leave e) b) z w:=by
  cases x with
  | port p t=>cases p with
    | coordinate|spare=>cases last
    | signal s=>cases s with
      | full s i=>have impossible:=(SweepMap.full (d:=d) c ix hm past wires pick s i t).symm.trans last;cases impossible
      | guard x b=>have impossible:=(SweepMap.guard (d:=d) c ix hm past wires pick x b t).symm.trans last;cases impossible
      | pin=>cases last
      | relay f i b=>
        have h:=readPos c past f e (SharpCore.rowIx i) tip ((SweepMap.row c ix hm past wires pick done f i b t).symm.trans last)
        have z:=congrArg Fin.val h.2
        dsimp only [SharpCore.rowIx,Fin.val_last] at z
        omega
  | bank f z w=>cases f with
    | raw x b g=>have impossible:=(SweepMap.raw (d:=d) c ix hm past wires pick x b g z w).symm.trans last;cases impossible
    | ordinary k b=>
      have eq:=(SweepMap.bank c ix hm past wires pick done k b z w).symm.trans last
      cases k with
      | formula=>cases eq
      | enter f=>
        have h:=readPos c past f e 0 tip eq
        have k:=congrArg Fin.val h.2
        dsimp only [Fin.val_zero,Fin.val_last] at k;omega
      | next f i=>
        have h:=readPos c past f e (SharpCore.linkIx i) tip eq
        have k:=congrArg Fin.val h.2
        dsimp only [Fin.val_last,SharpCore.linkIx] at k
        have le:=i.isLt;omega
      | leave f=>
        obtain rfl:f=e:=(readPos c past f e tip tip eq).1
        exact ⟨b,z,w,rfl⟩

variable (A B:CutOf c n d) (S:Blocks (VariableHistory.V c ix hm d q))
local notation "U" => HoldChain.keep hold S

theorem lastContact (done:Prepared c past wires) (win:Window R A B (fun _=>false)) (hi:Refines S (parts (color (q:=q) R B)))
    (g:Gate c) (i:Fin m) {D Z:Finset V₀} (red:(RedSupport.red H U).Adj D Z)
    (gate:tag D=.inl (.signal (.expr g.val.1))) (last:tag Z=.inr (.child g i,tip)) (off:Routes.child g i∉wires):
    ∃b:Fin (groups m),0<B.group (.ordinary (.leave (.child g i)) b) ∧
      (W).role (.ordinary (.leave (.child g i)) b) (.signal (.pin g i))=.target:=by
  obtain ⟨x,hx,y,hy,adj⟩:=ContractionStages.touches H (RedSupport.edge_mixed red).2.2
  have gx:place x=.inl (.signal (.expr g.val.1)):=(SweepCross.atPoint c ix hm past wires pick B S hi (RedSupport.edge_mixed red).1 hx).symm.trans gate
  have ly:place y=.inr (.child g i,tip):=(SweepCross.atPoint c ix hm past wires pick B S hi (RedSupport.edge_mixed red).2.1 hy).symm.trans last
  obtain ⟨b,z,w,rfl⟩:=lastPoint c ix hm past wires pick done y (.child g i) ly
  cases x with
  | bank=>simp [BankNetwork.graph,SimpleGraph.fromRel,BankNetwork.rel] at adj
  | port p u=>
    obtain ⟨s,rfl,ends⟩:=WireBanks.fromPort (plan c ix) hm adj
    rcases ends with ⟨j,rfl⟩|⟨j,rfl⟩
    · have row:=SweepMap.row c ix hm past wires pick done (.child g i) (Fin.last d) j u
      have impossible:=row.symm.trans gx
      cases impossible
    · have pin:BankNetwork.V.port (.signal (.pin g i)) u∈D:=hx
      have bankOff:hold (.bank (.ordinary (.leave (.child g i)) b) z w)=none:=by
        simp [frozen,bankCell,enabled,off]
      have pair:=SweepCross.activePair c ix hm past wires A B S win hi red (.signal (.pin g i)) u _ z w pin hy rfl bankOff
      exact ⟨b,pair.1,(Lax552819.PinWindows.targeted (d:=d) (q:=q) c ix hm g i b (.child g i) pair.2).2⟩

end Lax552819Proofs.SweepPins
