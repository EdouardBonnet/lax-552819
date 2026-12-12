import Lax552819Proofs.VariableSpine.Positions
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.VariableSpine
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.RoutedPaths Lax552819.LabelSteps
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (labels:Finset (Atom X l)) (wires:Finset (Wire c n))
local notation "sys" => system (net (plan c ix) hm d) q


noncomputable def nextCell (now:Option (Wire c n)) (k:ℕ):Finset (Mark c n d):=by
  classical
  match now with
  | none=>exact ∅
  | some e=>if room:k<2*d+3 then exact {.inl (.wire (interior c e ⟨k,room⟩))} else exact ∅

theorem nextSize (now:Option (Wire c n)) (k:ℕ):(nextCell (d:=d) c now k).card≤1:=by
  cases now with
  | none=>exact Nat.zero_le _
  | some e=>by_cases room:k<2*d+3 <;> simp [nextCell,room]

def marker (stage:H c n d→C c n d) : PortWindows.Marker (SignalName X l v f n) X (Gate c) (Wire c n) m l d→Mark c n d
  | .inl h=>.inl (stage h)
  | .inr p=>VariableHistory.markPort c labels wires p

theorem ownSpine (seen:Finset (Wire c n)) (now:Option (Wire c n)) (k:ℕ) (h:H c n d) (x:X) (i:ℕ)
    (owned:assigned c labels seen now k h=.spine x i):
    ∃e j,info c h=some (e,j) ∧ (e∈seen ∨ now=some e ∧ j<k) ∧ route c labels h=.spine x i:=by
  cases pos:info c h with
  | none=>simp [assigned,pos] at owned
  | some z=>
    obtain ⟨e,j⟩:=z
    by_cases on:e∈seen ∨ now=some e ∧ j<k
    · exact ⟨e,j,rfl,on,by simpa [assigned,pos,on] using owned⟩
    · simp [assigned,pos,on] at owned

include hm in
theorem spineContacts (room:2*l≤2*d+2) (seen:Finset (Wire c n)) (now:Option (Wire c n)) (k:ℕ) (x:X) (i:ℕ):
    ∃S:Finset (Mark c n d),S.card≤m+4 ∧ ∀h,assigned c labels seen now k h=.spine x i →
      ∀s∈PortWindows.caps (plan c ix) h,marker c labels wires (assigned c labels seen now k) s∈S:=by
  classical
  let M:=VariableHistory.contacts (d:=d) c ix labels wires (.spine x i)
  let one:=nextCell (d:=d) c now k
  refine ⟨M∪one,(Finset.card_union_le ..).trans
    ((Nat.add_le_add (VariableHistory.contactBound c ix hm labels wires (.spine x i)) (nextSize (d:=d) c now k)).trans (by omega)),?_⟩
  intro h own s has
  obtain ⟨e,j,loc,on,whereAt⟩:=ownSpine c labels seen now k h x i own
  have final:=VariableHistory.trace c ix labels wires room h s has
  rw [whereAt] at final
  cases s with
  | inr p=>exact Finset.mem_union_left _ final
  | inl z=>
    rcases VariableHistory.wireStep c ix h e j loc (.inl z) has with ⟨h',t,eq,coord,close⟩|⟨_,a,bad⟩|⟨_,a,bad⟩
    · obtain rfl:=Sum.inl.inj eq
      by_cases visited:e∈seen ∨ now=some e ∧ t<k
      · apply Finset.mem_union_left
        simpa only [M,marker,VariableHistory.portMark,assigned,coord,if_pos visited] using final
      · obtain ⟨out,later⟩:=not_or.mp visited
        obtain ⟨rfl,earlier⟩:=on.resolve_left out
        have equals:t=k:=by unfold Lax552819.RoutedPaths.near at close;have low:¬t<k:=fun p=>later ⟨rfl,p⟩;omega
        subst t
        obtain ⟨r,place,eq⟩:=atInterior c z e k coord
        have fits:k<2*d+3:=place ▸ r.isLt
        apply Finset.mem_union_right
        have same:r=⟨k,fits⟩:=Fin.ext place
        rw [same] at eq
        simp [one,nextCell,fits,marker,assigned,coord,out,eq]
    · contradiction
    · contradiction

abbrev Base (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (d q:ℕ):=InterleavedDelivery.BaseKey (plan c ix) hm d q
def readMark : Mark c n d→C c n d ⊕ Base c ix hm d q
  | .inl i=>.inl i
  | .inr p=>.inr (.port p none)

theorem offCap (h:H c n d) (p:P c n d) (u:Fin ((sys).size p))
    (inside:Sum.inr p∈PortWindows.caps (plan c ix) h):zone (plan c ix) hm wires (.port p u)=none:=by
  cases h with
  | inl z=>simp [PortWindows.caps] at inside
  | inr k=>cases k with
    | formula|next=>simp [PortWindows.caps] at inside
    | enter e=>simp [PortWindows.caps] at inside;obtain ⟨i,rfl⟩:=inside;rfl
    | leave e=>
      simp [PortWindows.caps] at inside;obtain ⟨i,rfl⟩:=inside
      generalize endAt:(plan c ix).stop e=z at i ⊢
      cases z <;> rfl

variable (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)
theorem adjacentMark (ready:Needs (plan c ix) hm wires q A) (stage:H c n d→C c n d)
    (x y:V c ix hm d q) (h:H c n d) (owned:zone (plan c ix) hm wires x=some h)
    (edge:(BankNetwork.graph sys q).Adj x y):
    ∃s∈PortWindows.caps (plan c ix) h,heldLabel (holdAt c ix hm labels wires stage) (color sys A) y=
      readMark c ix hm (marker c labels wires stage s):=by
  classical
  obtain ⟨s,mem,eq⟩:=PortWindows.adjacent (plan c ix) hm wires A ready x y h owned edge
  have member:y∈PortWindows.interpret (plan c ix) hm wires q s:=by rw [←eq];simp [bag]
  refine ⟨s,mem,?_⟩
  cases s with
  | inl z=>
    have on:zone (plan c ix) hm wires y=some z:=(Finset.mem_filter.mp member).2
    simp [heldLabel,holdAt,on,readMark,marker]
  | inr p=>
    obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp member
    have off:=offCap c ix hm wires h p u mem
    have full:=VariableHistory.atEndReady c ix hm wires A ready h (VariableHistory.isEnabled c ix hm wires x h owned) p mem
    have inside:u.val<A.take p:=u.isLt.trans_le full
    cases owner:portCell c labels wires p <;> simp [marker,VariableHistory.markPort,readMark,holdAt,heldLabel,off,frozen,owner,BankNetwork.color,inside]

theorem nearOnly (x:V c ix hm d q) (h:C c n d) (free:zone (plan c ix) hm wires x=none) (own:frozen c ix hm labels wires x=some h):
    (∃y,h=.hub y) ∨ (∃a,h=.entry a):=by
  cases x with
  | bank f j w=>cases f with
    | ordinary k g=>by_cases on:enabled wires k=true <;> simp [zone,frozen,bankCell,on] at free own
    | raw x b g=>by_cases mem:(x,b)∈labels <;> simp [frozen,bankCell,mem] at own;exact .inl ⟨x,own.symm⟩
  | port p u=>cases p with
    | coordinate|spare=>contradiction
    | signal s=>cases s with
      | relay e j i=>by_cases mem:e∈wires <;> simp [zone,frozen,portCell,mem] at free own
      | pin=>contradiction
      | guard x b=>by_cases mem:(x,b)∈labels <;> simp [frozen,portCell,endpoint,mem] at own;exact .inl ⟨x,own.symm⟩
      | full s i=>cases s with
        | raw a=>by_cases mem:a∈labels <;> simp [frozen,portCell,endpoint,mem] at own;exact .inl ⟨a.1,own.symm⟩
        | entry a=>by_cases mem:a∈labels <;> simp [frozen,portCell,endpoint,mem] at own;exact .inr ⟨a,own.symm⟩
        | copy|expr|output|collect|send=>contradiction

theorem physicalSpine (room:2*l≤2*d+2) (ready:Needs (plan c ix) hm wires q A) (seen:Finset (Wire c n)) (now:Option (Wire c n)) (k:ℕ)
    (v:X) (i:ℕ) :
    ∃N:Finset (C c n d ⊕ Base c ix hm d q),N.card≤m+4 ∧ ∀x y:V c ix hm d q,
      paint c ix hm labels wires A seen now k x=.inl (.spine v i) → (BankNetwork.graph sys q).Adj x y →
      paint c ix hm labels wires A seen now k y∈N:=by
  classical
  obtain ⟨S,cap,any⟩:=spineContacts (d:=d) c ix hm labels wires room seen now k v i
  refine ⟨S.image (readMark c ix hm),Finset.card_image_le.trans cap,?_⟩
  intro x y painted edge
  let stage:=assigned (d:=d) c labels seen now k
  have owned:holdAt c ix hm labels wires stage x=some (.spine v i):=by
    cases e:holdAt c ix hm labels wires stage x with
    | none=>change heldLabel _ _ _=_ at painted;simp [paint,heldLabel,stage] at e; simp [paint,heldLabel,e] at painted
    | some h=>change heldLabel (holdAt c ix hm labels wires stage) _ x=_ at painted
              have same:h=.spine v i:=by simpa [heldLabel,e] using painted
              exact congrArg some same
  cases z:zone (plan c ix) hm wires x with
  | none=>
    have old:frozen c ix hm labels wires x=some (.spine v i):=by simpa [holdAt,z] using owned
    rcases nearOnly c ix hm labels wires x _ z old with ⟨w,bad⟩|⟨w,bad⟩ <;> contradiction
  | some h=>
    have whereAt:stage h=.spine v i:=by simpa [holdAt,z] using owned
    obtain ⟨s,mem,same⟩:=adjacentMark c ix hm labels wires A ready stage x y h z edge
    exact Finset.mem_image.mpr ⟨marker c labels wires stage s,any h whereAt s mem,same.symm⟩

end Lax552819Proofs.VariableSpine
