import Lax552819Proofs.SharpCore.Index
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.SharpCore
open Lax552819 PortProgram PortPhysical PortPaths PortEvents BankModel BankNetwork GridStrips ContractionStages Lax228581.TwinWidth
open Lax552819.VariableHistory Lax552819.FinishSignals Lax552819.RoutedPaths Lax552819.BandwidthPaths
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)

abbrev len (d:ℕ):=2*d+3
def pos (h:H c n d):Option (Wire c n×Fin (len d)):=match h with
  | .inl (e,t)=>some (e,⟨2*t.val+1,by have:=t.isLt;unfold len;omega⟩)
  | .inr (.enter e)=>some (e,0)
  | .inr (.next e t)=>some (e,⟨2*t.val+2,by have:=t.isLt;unfold len;omega⟩)
  | .inr (.leave e)=>some (e,Fin.last (2*d+2))
  | .inr (.formula _)=>none

theorem restorePos (h:H c n d) (e:Wire c n) (i:Fin (len d)) (atPos:pos c h=some (e,i)):VariableSpine.interior c e i=h:=by
  have eq:info c h=some (e,i.val):=by
    have read:(pos c h).map (fun v=>(v.1,v.2.val))=info c h:=by
      cases h with | inl w=>obtain ⟨e,k⟩:=w;rfl | inr k=>cases k <;> rfl
    rw [←read,atPos];rfl
  obtain ⟨j,val,back⟩:=VariableSpine.atInterior c h e i.val eq
  obtain rfl:j=i:=Fin.ext val
  exact back

def asLoc : NameIn c n d→Loc c n
  | .routed (.hub x)=>.hub x
  | .routed (.spine x k)=>.spine x k
  | .routed (.entry a)=>.entry a
  | .routed (.wire _)=>.spare
  | .full s=>.signal s
  | .pin j i=>.pin j i
  | .formula j=>.gate j
  | .spare=>.spare

def coreName : Loc c n→Option (NameIn c n d)
  | .hub x=>some (.routed (.hub x))
  | .spine x k=>some (.routed (.spine x k))
  | .entry a=>some (.routed (.entry a))
  | .signal s=>some (.full s)
  | .pin j i=>some (.pin j i)
  | .gate j=>some (.formula j)
  | .spare=>some .spare
  | .guard _=>none

noncomputable def tag (k:NameIn c n d):Named (Wire c n) (len d):=match k with
  | .routed (.wire h)=>match pos c h with
    | some (e,i)=>.path e i
    | none=>.core 0
  | k=>.core (number c (asLoc c k))

def realized (k:NameIn c n d):Prop:=match k with
  | .routed (.wire h)=>(pos c h).isSome=true
  | k=>finiteLoc c (asLoc c k)

theorem dose (a:Atom X l) (b:Bool) (j:ℕ):position a b j≤2*l:=by
  have outside:=a.2.isLt
  cases b <;> simp [position,far] <;> omega

theorem actualWire (h:H c n d) (known:(pos c h).isSome=true):realized c (.routed (route c Finset.univ h)):=by
  cases eq:info c h with
  | none=>simpa [realized,route,eq] using known
  | some z=>
    obtain ⟨e,j⟩:=z
    cases e with
    | raw a|guard a=>simpa [realized,route,eq,asLoc,finiteLoc] using (dose a _ j)
    | _=>simpa [realized,route,eq] using known

theorem present (u:V c ix hm d q):realized c (label c ix hm u):=by
  cases u with
  | bank f j w=>cases f with
    | raw=>trivial
    | ordinary k g=>cases k with
      | enter|next|leave=>apply actualWire;rfl
      | formula=>trivial
  | port p j=>cases p with
    | coordinate|spare=>trivial
    | signal s=>cases s with
      | relay=>apply actualWire;rfl
      | full s i=>cases s <;> trivial
      | _=>trivial

noncomputable def readNumber (u:ℕ):Option (Loc c n):=if yes:∃a:Loc c n,finiteLoc c a ∧ number c a=u then some yes.choose else none

theorem readBack (a:Loc c n) (valid:finiteLoc c a):readNumber c (number c a)=some a:=by
  have yes:∃b,finiteLoc c b ∧ number c b=number c a:=⟨a,valid,rfl⟩
  simp only [readNumber,dif_pos yes,Option.some.injEq]
  exact unique c _ _ yes.choose_spec.1 valid yes.choose_spec.2

noncomputable def back : Named (Wire c n) (len d)→Option (NameIn c n d)
  | .path e i=>some (.routed (.wire (VariableSpine.interior c e i)))
  | .core j=>(readNumber c j).bind (coreName c)

theorem retraction (k:NameIn c n d) (valid:realized c k):back c (tag c k)=some k:=by
  have fixed (a:NameIn c n d) (bound:finiteLoc c (asLoc c a)) (core:tag c a=.core (number c (asLoc c a))) (name:coreName c (asLoc c a)=some a):
      back c (tag c a)=some a:=by
    rw [core];change (readNumber c (number c (asLoc c a))).bind (coreName c)=_
    rw [readBack c (asLoc c a) bound];exact name
  cases k with
  | routed h=>cases h with
    | hub|entry|spine=>exact fixed _ valid rfl rfl
    | wire h=>
      cases eq:pos c h with
      | none=>simp [realized,eq] at valid
      | some z=>obtain ⟨e,i⟩:=z;simp [tag,eq,back,restorePos c h e i eq]
  | full|pin|formula|spare=>exact fixed _ valid rfl rfl

theorem charts:parts (label (d:=d) (q:=q) c ix hm)=parts (tag c ∘ label (d:=d) (q:=q) c ix hm):=by
  apply Finset.image_congr
  intro x _;ext y
  simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply]
  refine ⟨congrArg _,fun same=>?_⟩
  exact Option.some.inj ((retraction c _ (present c ix hm y)).symm.trans ((congrArg _ same).trans (retraction c _ (present c ix hm x))))

noncomputable def pathMap (space:2*Lax552819.PortCore.length X l v f n m≤2*d+2):Routes (Wire c n) (len d):=
  along (fun e=>number c (signalLoc c ((plan c ix).start e))) (fun e=>number c (sinkLoc c ((plan c ix).stop e))) (by
    intro e
    have s:=limit c _ (signalPossible c ((plan c ix).start e))
    have t:=limit c _ (sinkPossible c ((plan c ix).stop e))
    unfold len;omega)



end Lax552819Proofs.SharpCore
