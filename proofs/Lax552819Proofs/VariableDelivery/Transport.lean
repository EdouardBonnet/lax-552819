import Lax552819Proofs.VariableHistory
import Lax552819Proofs.InterleavedDelivery
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.VariableDelivery
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory
open Lax552819Proofs.InterleavedDelivery Lax552819Proofs.RelayCompression
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (kept fresh:Finset (Wire c n))
local notation "sys" => system (net (plan c ix) hm d) q
local notation "hold" => frozen (q:=q) c ix hm past kept
local notation "BK" => BaseKey (plan c ix) hm d q
variable (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)

def nearKey : BK→Option (C c n d)
  | .port p _=>endpoint c past p
  | .bank (.raw x b _) _=>if (x,b)∈past then some (.hub x) else none
  | .bank (.ordinary ..) _=>none

def fixedAt (k:BK) : Option (C c n d):=
  match owner (plan c ix) hm k with
  | some h=>if selected kept h then some (route c past h) else none
  | none=>nearKey c ix hm past k

theorem fixedFactor (x:V c ix hm d q) : hold x=fixedAt c ix hm past kept (color sys A x):=by
  cases x with
  | bank f j w=>cases f <;> rfl
  | port p u=>cases p with
    | coordinate|spare=>rfl
    | signal s=>cases s <;> first | rfl | simp [frozen,portCell,fixedAt,owner,selected,BankNetwork.color]

theorem newlyUniform : HoldChain.uniform hold (parts (WireBanks.combined (plan c ix) hm A fresh q)):=by
  let read : K c n d ⊕ (Row (Wire c n) d ⊕ BK)→Option (C c n d)
    | .inl k=>if selected kept (Sum.inr k : H c n d) then some (route c past (.inr k)) else none
    | .inr (.inl z)=>if selected kept (Sum.inl z : H c n d) then some (route c past (.inl z)) else none
    | .inr (.inr k)=>fixedAt c ix hm past kept k
  have fact (k:BK): read (encode (plan c ix) hm fresh k)=fixedAt c ix hm past kept k:=by
    cases orig:owner (plan c ix) hm k with
    | none=>simp [encode,tag,orig,read]
    | some h=>
      cases h with
      | inl z=>cases new:selected fresh (Sum.inl z : H c n d) <;> simp [encode,tag,orig,read,new,fixedAt]
      | inr z=>cases new:selected fresh (Sum.inr z : H c n d) <;> simp [encode,tag,orig,read,new,fixedAt]
  intro B hB x hx y hy
  obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hB
  have eq:=(Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  rw [encoded (plan c ix) hm A fresh x,encoded (plan c ix) hm A fresh y] at eq
  rw [fixedFactor c ix hm past kept A x,fixedFactor c ix hm past kept A y,←fact,←fact,eq]

theorem routeKind (h:H c n d) : route c past h=.wire h ∨ ∃x k,route c past h=.spine x k:=by
  cases e:info c h with
  | none=>simp [route,e]
  | some z=> obtain ⟨w,j⟩:=z;cases w <;> simp [route,e] <;> split <;> simp_all

theorem newWire (done:Prepared c past kept) (h:H c n d) (off:selected kept h=false) : route c past h=.wire h:=by
  have raw (a:Atom X l) (h:(Routes.raw a:Wire c n)∉kept):a∉past:=fun mem=>h (done a mem).1
  have guard (a:Atom X l) (h:(Routes.guard a:Wire c n)∉kept):a∉past:=fun mem=>h (done a mem).2.1
  cases h with
  | inl z=>obtain ⟨w,j⟩:=z;cases w <;> simp [selected,enabled] at off <;> simp_all [route,info]
  | inr k=>cases k with
    | formula=>rfl
    | enter w|next w _|leave w=>cases w <;> simp [selected,enabled] at off <;> simp_all [route,info]

def back (k:C c n d) : C c n d ⊕ (K c n d ⊕ (Row (Wire c n) d ⊕ BK)) :=
  match k with
  | .wire h=>if selected kept h then .inl k else match h with
    | .inl z=>.inr (.inr (.inl z))
    | .inr i=>.inr (.inl i)
  | _=>.inl k

theorem backHeld {h:H c n d} (on:selected kept h=true) :
    back (q:=q) c ix hm kept (route c past h)=.inl (route c past h):=by
  rcases routeKind c past h with eq|⟨x,j,eq⟩ <;> simp [eq,back,on]

theorem backNear (k:BK) (i:C c n d) (owns:nearKey c ix hm past k=some i) :
    back (q:=q) c ix hm kept i=.inl i:=by
  cases k with
  | bank f _=>cases f with
    | ordinary=>contradiction
    | raw x b g=>simp only [nearKey] at owns;split at owns <;> first | (cases owns;rfl) | contradiction
  | port p _=>cases p with
    | coordinate|spare=>contradiction
    | signal s=>cases s with
      | pin|relay=>contradiction
      | guard x b=>simp only [nearKey,endpoint] at owns;split at owns <;> first | (cases owns;rfl) | contradiction
      | full s j=>cases s <;> simp only [nearKey,endpoint] at owns <;> first | contradiction | (split at owns <;> first | (cases owns;rfl) | contradiction)

def flatten : C c n d ⊕ (K c n d ⊕ (Row (Wire c n) d ⊕ BK))→ C c n d ⊕ BK
  | .inl i=>.inl i
  | .inr (.inl k)=>.inl (.wire (.inr k))
  | .inr (.inr (.inl z))=>.inl (.wire (.inl z))
  | .inr (.inr (.inr k))=>.inr k

theorem mergedParts (done:Prepared c past kept) :
    HoldChain.keep hold (parts (WireBanks.combined (plan c ix) hm A fresh q))=parts (key (q:=q) c ix hm past (kept∪fresh) A):=by
  rw [HoldChain.represents _ _ (newlyUniform c ix hm past kept fresh A)]
  let a:=heldLabel hold (WireBanks.combined (plan c ix) hm A fresh q)
  let b:=key (q:=q) c ix hm past (kept∪fresh) A
  let undo : C c n d ⊕ BK→C c n d ⊕ (K c n d ⊕ (Row (Wire c n) d ⊕ BK)):=fun z=>match z with
    | .inl i=>back c ix hm kept i
    | .inr k=>.inr (.inr (.inr k))
  have maps (k:BK) :
      flatten c ix hm (heldLabel (fixedAt c ix hm past kept) (encode (plan c ix) hm fresh) k)=heldLabel (fixedAt c ix hm past (kept∪fresh)) id k ∧
      undo (heldLabel (fixedAt c ix hm past (kept∪fresh)) id k)=heldLabel (fixedAt c ix hm past kept) (encode (plan c ix) hm fresh) k:=by
    cases orig:owner (plan c ix) hm k with
    | none=>
      cases near:nearKey c ix hm past k with
      | none=>simp [undo,flatten,heldLabel,fixedAt,encode,tag,orig,near]
      | some i=>simp [undo,flatten,heldLabel,fixedAt,encode,tag,orig,near,backNear c ix hm past kept k i near]
    | some h=>
      cases h with
      | inl z=>cases old:selected kept (Sum.inl z : H c n d) <;> cases new:selected fresh (Sum.inl z : H c n d) <;>
          simp [heldLabel,undo,flatten,fixedAt,encode,tag,orig,seenUnion,old,new,newWire c past kept done, *] <;> first | exact backHeld c ix hm past kept old | simp [back,old]
      | inr z=>cases old:selected kept (Sum.inr z : H c n d) <;> cases new:selected fresh (Sum.inr z : H c n d) <;>
          simp [heldLabel,undo,flatten,fixedAt,encode,tag,orig,seenUnion,old,new,newWire c past kept done, *] <;> first | exact backHeld c ix hm past kept old | simp [back,old]
  have both (x:V c ix hm d q):flatten c ix hm (a x)=b x ∧ undo (b x)=a x:=by
    simp only [a,b,key,heldLabel,encoded,fixedFactor c ix hm past kept A x,fixedFactor c ix hm past (kept∪fresh) A x]
    exact maps _
  apply Finset.image_congr
  intro x _;ext y
  simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun eq=>(both y).1.symm.trans ((congrArg _ eq).trans (both x).1),
    fun eq=>(both y).2.symm.trans ((congrArg _ eq).trans (both x).2)⟩
open Lax552819Proofs.RelayCompression
variable (bd:Bounded (plan c ix))

private theorem partsEqual {U K:Type} {F₁ F₂:Fintype U} {D₁ D₂:DecidableEq U} {K₁ K₂:DecidableEq K}
    (f g:U→K) (eq:f=g): @parts U K F₁ D₁ K₁ f=@parts U K F₂ D₂ K₂ g:=by
  obtain rfl:F₁=F₂:=Subsingleton.elim _ _
  obtain rfl:D₁=D₂:=Subsingleton.elim _ _
  obtain rfl:K₁=K₂:=Subsingleton.elim _ _
  cases eq
  rfl

theorem bagRetype {U K L:Type} [Fintype U] {K₁ K₂:DecidableEq K} {L₁ L₂:DecidableEq L}
    (k:U→K) (l:U→L) (x:U) (eq:@bag U K _ K₁ k x=@bag U L _ L₁ l x):
    @bag U K _ K₂ k x=@bag U L _ L₂ l x:=by
  obtain rfl:K₁=K₂:=Subsingleton.elim _ _
  obtain rfl:L₁=L₂:=Subsingleton.elim _ _
  exact eq

include bd in
theorem borderBag (done:Prepared c past kept) (x y:V c ix hm d q) (h:C c n d) (free:hold x=none) (fixed:hold y=some h)
    (edge:(BankNetwork.graph sys q).Adj x y):
    bag (WireBanks.combined (plan c ix) hm A fresh q) x=bag (color sys A) x:=by
  cases x with
  | bank f j w=>
    have bad:=VariableHistory.boundary c ix hm past kept bd done A (.bank f j w) y h free fixed edge
    simp [VariableHistory.possible,BankNetwork.color] at bad
  | port p u=>
    have outside:atRow (WireBanks.rowsFor d fresh) p=none:=by
      cases p with
      | coordinate|spare=>rfl
      | signal s=>cases s with
        | full|pin|guard=>rfl
        | relay e j i=>
          cases y with
          | port=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at edge
          | bank f b a=>
            obtain ⟨k,g,rfl,near⟩:=InterleavedDelivery.classified (plan c ix) hm edge
            by_cases old:enabled kept k=true
            · have used:=(InterleavedDelivery.onRow kept near).mp old
              simp [frozen,portCell,used] at free
            · simp [frozen,bankCell,old] at fixed
    rw [show bag (WireBanks.combined (plan c ix) hm A fresh q) (.port p u)=bag (WireBanks.fine (plan c ix) hm A fresh q) (.port p u) from
      bagRetype _ _ _ (SiteCompression.ungrouped _ _ _ (WireBanks.portFree (plan c ix) hm A fresh p u))]
    exact bagRetype _ _ _ (SiteCompression.ungrouped _ _ _ outside)

include bd in
theorem attach (done:Prepared c past kept) (room:2*l≤2*d+2) (ready:Needs (plan c ix) hm kept q A)
    (coords:∀x i,1≤A.take (.coordinate x i))
    (run:Relation.ReflTransGen (Step (BankNetwork.graph (RawHistory.remaining (net (plan c ix) hm d) q past) q) (m+74))
      (parts (color sys A)) (parts (WireBanks.combined (plan c ix) hm A fresh q))) :
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+79)) (parts (key (q:=q) c ix hm past kept A))
      (parts (key c ix hm past (kept∪fresh) A)):=by
  classical
  let reduced:=RawHistory.remaining (net (plan c ix) hm d) q past
  let base:=color (q:=q) sys A
  let next:=WireBanks.combined (plan c ix) hm A fresh q
  let H:=BankNetwork.graph sys q
  have eq:color (q:=q) reduced A=base:=by funext x;cases x <;> rfl
  have uP:=VariableHistory.uniform (q:=q) c ix hm past kept A
  rw [eq] at uP
  have first:=HoldChain.represents hold base uP
  have r:Relation.ReflTransGen (Step H (max (m+74+5) (m+3))) (HoldChain.keep hold (parts base)) (HoldChain.keep hold (parts next)):=by
    apply HoldChain.protectAcross hold H (BankNetwork.graph reduced q) (m+74) 5 (m+3) (GridStrips.partition_parts _) (GridStrips.partition_parts _)
      (newlyUniform c ix hm past kept fresh A) (VariableHistory.agree c ix hm past kept) _ _ _ run
    · intro C hc free
      obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hc
      refine ⟨VariableHistory.possible c ix hm past bd (base v),VariableHistory.possibleBound c ix hm past bd _,?_⟩
      intro x hx y i edge owned
      have same:base x=base v:=(Finset.mem_filter.mp hx).2
      rw [←same]
      exact VariableHistory.boundary c ix hm past kept bd done A x y i (free x hx) owned edge
    · intro i
      refine ⟨(VariableHistory.contacts c ix past kept i).image (VariableHistory.box (q:=q) c ix hm past kept),
        Finset.card_image_le.trans (VariableHistory.contactBound c ix hm past kept i),?_⟩
      intro x y owned adj D hd inside
      obtain ⟨z,mem,atY,complete⟩:=VariableHistory.coverage c ix hm past kept A room done ready coords x y i owned adj
      have sameParts:parts (color (q:=q) reduced A)=parts base:=
        partsEqual (color (q:=q) reduced A) base eq
      have refl:Refines (parts base) (parts base):=fun U hU=>⟨U,hU,fun _ h=>h⟩
      have lo:Refines (parts (color (q:=q) reduced A)) (parts base):=sameParts.symm ▸ refl
      have hi:Refines (parts base) (parts (color (q:=q) reduced A)):=sameParts.symm ▸ refl
      exact Finset.mem_image.mpr ⟨z,mem,VariableHistory.boxAt c ix hm past kept A A (fun _=>le_rfl) _ (GridStrips.partition_parts _) lo hi D hd y inside z atY complete⟩
    · intro x y i free fixed adj D hd inside
      obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hd
      have eq:base x=base v:=(Finset.mem_filter.mp inside).2
      have same:bag base x=bag base v:=by ext u;simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and,eq]
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,(borderBag c ix hm past kept fresh A bd done x y i free fixed adj).trans same⟩
  rw [first,show max (m+74+5) (m+3)=m+79 by omega] at r
  have last:=mergedParts (q:=q) c ix hm past kept fresh A done
  change HoldChain.keep hold (parts next)=_ at last
  rw [last] at r
  exact VariableHistory.retype H (m+79) (key c ix hm past kept A) (key c ix hm past (kept∪fresh) A) r

end Lax552819Proofs.VariableDelivery
