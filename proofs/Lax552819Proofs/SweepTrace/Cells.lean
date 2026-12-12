import Lax552819.SweepTrace
import Lax552819Proofs.SweepTrace.Slots
import Lax552819Proofs.ReadyBalls.Between
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.SweepCells
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.VariableHistory Lax552819.PortWindows Lax552819.WireBanks Lax552819.SweepMass
open SweepGroups (Site Core Group Slot capPos cellGroup)
open Lax552819.WindowGroups (side)
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n)) (pick:X→Fin l)
local notation "W" => system (net (plan c ix) hm d) q
local notation "R" => RawHistory.remaining (net (plan c ix) hm d) q past
local notation "hold" => frozen (q:=q) c ix hm past wires
local notation "near" => Lax552819.VariableSpine.nextLabels past pick

def read : Group c n d→Option (C c n d)
  | .inr (e,j)=>some (.wire (VariableSpine.interior c e j))
  | .inl (.localPath a b j)=>some (.wire (VariableSpine.interior c (if b then .guard a else .raw a) j))
  | .inl (.spine x j)=>some (.spine x j.val)
  | .inl (.hub x)=>some (.hub x)
  | .inl (.signal (.entry a))=>some (.entry a)
  | _=>none

theorem wire (h:H c n d) (e:Wire c n) (j:Fin (2*d+3)) (pos:SharpCore.pos c h=some (e,j)):
    read c (cellGroup c (route c past h))=some (route c past h):=by
  have eq:info c h=some (e,j.val):=by rw [←SharpCore.restorePos c h e j pos];exact VariableSpine.location c e j
  have decoded:read c (cellGroup c (.wire h))=some (.wire h):=by
    have rev:read c (SweepGroups.point c e j)=some (.wire h):=by
      have back:=SharpCore.restorePos c h e j pos
      cases e <;> simp [read,SweepGroups.point,back]
    have name:cellGroup c (.wire h)=SweepGroups.point c e j:=by
      cases h with
      | inl b=>obtain ⟨x,i⟩:=b; obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj pos);rfl
      | inr k=>cases k with
        | enter x|next x i|leave x=>
          obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj pos);rfl
        | formula=>contradiction
    exact name ▸ rev
  cases e with
  | raw a|guard a=>by_cases prior:a∈past <;> simp [route,eq,prior,read,cellGroup,capPos,Nat.min_eq_left (SharpCore.dose a _ _)] <;> exact decoded
  | _=>simpa only [route,eq] using decoded

theorem identifies (u:VariableHistory.V c ix hm d q) (h:C c n d) (atU:hold u=some h):
    read c (cellGroup c h)=some h:=by
  cases u with
  | port p z=>cases p with
    | coordinate|spare=>contradiction
    | signal s=>cases s with
      | full s i=>cases s with
        | raw a|entry a=>by_cases ha:a∈past <;> simp [frozen,portCell,endpoint,ha] at atU <;> subst h <;> rfl
        | _=>contradiction
      | pin=>contradiction
      | guard x b=>by_cases ha:(x,b)∈past <;> simp [frozen,portCell,endpoint,ha] at atU <;> subst h <;> rfl
      | relay e j i=>
        by_cases on:e∈wires
        · simp only [frozen,portCell,if_pos on,Option.some.injEq] at atU
          exact atU ▸ wire c past (.inl (e,j)) e (SharpCore.rowIx j) rfl
        · simp [frozen,portCell,on] at atU
  | bank f j w=>cases f with
    | raw x b i=>by_cases ha:(x,b)∈past <;> simp [frozen,bankCell,ha] at atU <;> subst h <;> rfl
    | ordinary k b=>
      by_cases on:enabled wires k=true
      · simp only [frozen,bankCell,if_pos on,Option.some.injEq] at atU
        subst h
        cases k with
        | enter e=>exact wire c past _ e (0:Fin (2*d+3)) rfl
        | next e t=>exact wire c past _ e (SharpCore.linkIx t) rfl
        | leave e=>exact wire c past _ e (Fin.last (2*d+2)) rfl
        | formula=>contradiction
      · simp [frozen,bankCell,on] at atU

noncomputable def place (u:VariableHistory.V c ix hm d q):Group c n d:=match hold u with
  | some h=>cellGroup c h
  | none=>SweepGroups.slot c near (side W u)
noncomputable def tag (D:Finset (VariableHistory.V c ix hm d q)):Group c n d:=
  place c ix hm past wires pick (Between.point (.port .spare (0:Fin 1)) D)
noncomputable def fixed (i:Group c n d):Finset (Finset (VariableHistory.V c ix hm d q)):=
  (read c i).toFinset.image (FrozenSweep.cell hold)
theorem fixedCount (i:Group c n d):(fixed (q:=q) c ix hm past wires i).card≤1:=by
  unfold fixed
  apply Finset.card_image_le.trans
  cases h:read c i <;> simp

theorem heldCase {U I:Type} [Fintype U] [DecidableEq U] [DecidableEq I] (f:U→Option I)
    {D:Finset U} (inside:D∈HoldChain.allHeld f):∃h,D.Nonempty ∧ D=FrozenSweep.cell f h:=by
  obtain ⟨x,on,rfl⟩:=Finset.mem_image.mp inside
  cases hx:f x with
  | none=>simp [hx] at on
  | some h=>
    refine ⟨h,⟨x,?_⟩,?_⟩
    · simp [bag]
    · ext y;simp [bag,FrozenSweep.cell,hx]

theorem fixedTag (h:C c n d) (D:Finset (VariableHistory.V c ix hm d q)) (non:D.Nonempty) (eq:D=FrozenSweep.cell hold h):
    tag c ix hm past wires pick D=cellGroup c h ∧ D∈fixed c ix hm past wires (cellGroup c h):=by
  let x:=Between.point (.port .spare (0:Fin 1)) D
  have mem:x∈D:=by simp only [x,Between.point,dif_pos non,non.choose_spec]
  have atX:hold x=some h:=by rw [eq] at mem;simpa only [FrozenSweep.cell,Finset.mem_filter,Finset.mem_univ,true_and] using mem
  refine ⟨?_,Finset.mem_image.mpr ⟨h,?_,eq.symm⟩⟩
  · change place c ix hm past wires pick x=_
    simp [place,atX]
  · simp [identifies c ix hm past wires x h atX]

theorem chooseOwner {P F:Type} {m q:ℕ} [Fintype P] [DecidableEq P] [Fintype F] [DecidableEq F]
    (sys:System P F m) (D:Finset (Vert sys q)) (non:D.Nonempty):
    Lax552819.WindowGroups.owner sys D=some (side sys non.choose):=by
  unfold Lax552819.WindowGroups.owner
  split <;> first | rfl | contradiction

theorem sideSame (u:VariableHistory.V c ix hm d q):side R u=side W u:=by cases u <;> rfl
theorem ownedAt (D:Finset (VariableHistory.V c ix hm d q)) (non:D.Nonempty):
    Lax552819.WindowGroups.owner R D=some (side W (Between.point (BankNetwork.V.port .spare (0:Fin 1):VariableHistory.V c ix hm d q) D)):=by
  rw [chooseOwner R D non]
  simp only [Between.point,dif_pos non]
  exact congrArg some (sideSame c ix hm past non.choose)
theorem freeTag (D:Finset (VariableHistory.V c ix hm d q)) (non:D.Nonempty) (off:HoldChain.free hold D)
    (k:Slot c n d) (own:Lax552819.WindowGroups.owner R D=some k):
    tag c ix hm past wires pick D=SweepGroups.slot c near k:=by
  have eq:side W non.choose=k:=by
    have e:side R non.choose=k:=Option.some.inj ((chooseOwner R D non).symm.trans own)
    exact (sideSame c ix hm past non.choose).symm.trans e
  simp only [tag,Between.point,dif_pos non,place,off _ non.choose_spec,eq]

end Lax552819Proofs.SweepCells
