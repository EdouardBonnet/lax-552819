import Lax552819Proofs.PrefixRadius.Walk
import Lax552819Proofs.PrefixRadius.Settled
import Lax552819Proofs.ReadyBalls.Radius
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.RoutePaint
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.SweepTrace Lax552819.RadiusFinish
open SweepGroups (Site Core Group cellGroup)
open Lax552819.WindowGroups (side)
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (labels:Finset (Atom X l)) (wires seen:Finset (Wire c n)) (now:Option (Wire c n)) (k:ℕ)
variable (A:CutOf c n d)
local notation "W" => system (net (plan c ix) hm d) q
local notation "H" => BankNetwork.graph W q
local notation "V₀" => VariableHistory.V c ix hm d q
local notation "store" => VariableSpine.assigned (d:=d) c labels seen now k
local notation "hold" => VariableSpine.holdAt (q:=q) c ix hm labels wires store
local notation "paint" => VariableSpine.paint (q:=q) c ix hm labels wires A seen now k
local notation "coarse" => key (q:=q) c ix hm labels wires A
local notation "base" => (BankNetwork.V.port BankModel.Place.spare (0:Fin 1):V₀)

def finish: C c n d→C c n d
  | .wire h=>route c labels h
  | s=>s
theorem stored (h:VariableHistory.H c n d):finish c labels (store h)=route c labels h:=by
  have late:finish c labels (route c labels h)=route c labels h:=by
    rcases VariableDelivery.routeKind c labels h with eq|⟨x,j,eq⟩
    · simpa only [eq,finish] using eq
    · simp only [eq,finish]
  cases atH:info c h with
  | none=>simp only [VariableSpine.assigned,atH,finish]
  | some loc=>by_cases done:loc.1∈seen ∨ now=some loc.1 ∧ loc.2<k <;> simp only [VariableSpine.assigned,atH,done,if_true,if_false] <;> first | exact late | rfl
theorem nearKind (x:V₀) (z:zone (plan c ix) hm wires x=none) (s:C c n d) (h:frozen c ix hm labels wires x=some s):
    finish c labels s=s:=by
  cases x with
  | bank f t w=>cases f with
    | raw x b g=>by_cases old:(x,b)∈labels <;> simp [frozen,bankCell,old] at h <;> subst s <;> rfl
    | ordinary l g=>by_cases on:enabled wires l=true <;> simp_all [zone,frozen,bankCell]
  | port p t=>cases p with
    | spare|coordinate=>contradiction
    | signal n=>cases n with
      | pin=>contradiction
      | relay e j i=>by_cases on:e∈wires <;> simp_all [zone,frozen,portCell]
      | full n i=>cases n with
        | raw a|entry a=>by_cases old:a∈labels <;> simp [frozen,portCell,endpoint,old] at h <;> subst s <;> rfl
        | _=>contradiction
      | guard x b=>by_cases old:(x,b)∈labels <;> simp [frozen,portCell,endpoint,old] at h <;> subst s <;> rfl

theorem finalAt (x:V₀):frozen c ix hm labels wires x=(hold x).map (finish c labels):=by
  cases z:zone (plan c ix) hm wires x with
  | some h=>simp only [VariableSpine.holdAt,z,Option.map_some,stored,VariableHistory.fromWire c ix hm labels wires x h z]
  | none=>
    cases h:frozen c ix hm labels wires x with
    | none=>simp only [VariableSpine.holdAt,z,h,Option.map_none]
    | some s=>simp only [VariableSpine.holdAt,z,h,Option.map_some,nearKind c ix hm labels wires x z s h]

theorem factor : coarse=Sum.map (finish c labels) id ∘ paint:=by
  funext x
  cases h:hold x <;> simp only [key,VariableSpine.paint,heldLabel,finalAt c ix hm labels wires seen now k x,h,Option.map_none,Option.map_some,
    Function.comp_apply,Sum.map_inl,Sum.map_inr,id_eq]

def readKey : Key (P c n d) (F c n d) m q (W).size→SweepGroups.Slot c n d
  | .port p _=>.inl p
  | .bank f _=>.inr f
def view : ReadyShape.Fine c ix hm d q→Group c n d
  | .inl h=>cellGroup c h
  | .inr z=>SweepGroups.slot c labels (readKey c ix hm z)
noncomputable def place (x:V₀):Group c n d:=match hold x with
  | some h=>cellGroup c h
  | none=>SweepGroups.slot c labels (side W x)
noncomputable def tag (D:Finset V₀):Group c n d:=place c ix hm labels wires seen now k (Between.point base D)
theorem shows (x:V₀):view c ix hm labels (paint x)=place c ix hm labels wires seen now k x:=by
  cases whereAt:hold x with
  | some h=>simp only [VariableSpine.paint,place,heldLabel,whereAt,view]
  | none=>cases x <;> simp only [VariableSpine.paint,place,heldLabel,whereAt,view,BankNetwork.color,readKey,side]

theorem value {D:Finset V₀} (mem:D∈parts paint) {x:V₀} (inside:x∈D):
    tag c ix hm labels wires seen now k D=place c ix hm labels wires seen now k x:=by
  unfold tag
  have stable:=Between.tagAt base paint (Between.refl _) (GridStrips.partition_parts _) mem inside
  exact (shows c ix hm labels wires seen now k A _).symm.trans ((congrArg (view c ix hm labels) stable).trans (shows c ix hm labels wires seen now k A x))
theorem high:Refines (parts paint) (parts coarse):=by
  rw [factor c ix hm labels wires seen now k A]
  exact ReadyBalls.up paint _
theorem sameFree (x:V₀) (off:hold x=none):bag paint x=bag coarse x:=by
  have eq:=factor (q:=q) c ix hm labels wires seen now k A
  have atX:paint x=.inr (color W A x):=by simp only [VariableSpine.paint,heldLabel,off]
  ext y
  simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and,eq,Function.comp_apply,atX,Sum.map_inr,id_eq]
  cases paint y <;> simp

theorem readStored (h:VariableHistory.H c n d) (e:Wire c n) (j:Fin (2*d+3)) (pos:SharpCore.pos c h=some (e,j)):
    SweepCells.read c (cellGroup c (store h))=some (store h):=by
  have loc:info c h=some (e,j.val):=by rw [←SharpCore.restorePos c h e j pos];exact VariableSpine.location c e j
  have plain:route c (∅:Finset (Atom X l)) h=.wire h:=by cases e <;> simp [route,loc]
  by_cases processed:e∈seen ∨ now=some e ∧ j.val<k
  · simpa only [VariableSpine.assigned,loc,if_pos processed] using SweepCells.wire c labels h e j pos
  · simpa only [VariableSpine.assigned,loc,if_neg processed,plain] using SweepCells.wire c ∅ h e j pos
theorem zonePosition (x:V₀) (h:VariableHistory.H c n d) (z:zone (plan c ix) hm wires x=some h):
    ∃e j,SharpCore.pos c h=some (e,j):=by
  cases x with
  | port p u=>cases p with
    | coordinate|spare=>contradiction
    | signal s=>cases s with
      | full|guard|pin=>contradiction
      | relay e j i=>by_cases on:e∈wires <;> simp [zone,on] at z <;> subst h <;> exact ⟨e,SharpCore.rowIx j,rfl⟩
  | bank f j w=>cases f with
    | raw=>contradiction
    | ordinary l b=>
      by_cases on:enabled wires l=true
      · obtain rfl:=Option.some.inj (by simpa only [zone,if_pos on] using z)
        cases l with
        | enter e=>exact ⟨e,0,rfl⟩
        | next e i=>exact ⟨e,SharpCore.linkIx i,rfl⟩
        | leave e=>exact ⟨e,Fin.last _,rfl⟩
        | formula=>contradiction
      · simp [zone,on] at z
theorem reads (x:V₀) (h:C c n d) (atH:hold x=some h):SweepCells.read c (cellGroup c h)=some h:=by
  cases z:zone (plan c ix) hm wires x with
  | some s=>
    obtain rfl:store s=h:=Option.some.inj (by simpa only [VariableSpine.holdAt,z] using atH)
    obtain ⟨e,j,pos⟩:=zonePosition c ix hm wires x s z
    exact readStored c labels seen now k s e j pos
  | none=>exact SweepCells.identifies c ix hm labels wires x h (by simpa only [VariableSpine.holdAt,z] using atH)
end Lax552819Proofs.RoutePaint
