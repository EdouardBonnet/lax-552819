import Lax552819Proofs.VariableSpine.Contacts
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.VariableSpine
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.RoutedPaths Lax552819.LabelSteps
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (labels:Finset (Atom X l)) (wires:Finset (Wire c n))
local notation "sys" => system (net (plan c ix) hm d) q

variable (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)

theorem choice (seen:Finset (Wire c n)) (now:Option (Wire c n)) (k:ℕ) (h:H c n d):
    assigned c labels seen now k h=.wire h ∨ ∃x j,assigned c labels seen now k h=.spine x j:=by
  cases pos:info c h with
  | none=>simp [assigned,pos]
  | some z=>
    obtain ⟨w,j⟩:=z
    by_cases yes:w∈seen ∨ now=some w ∧ j<k
    · simpa only [assigned,pos,if_pos yes] using VariableDelivery.routeKind c labels h
    · simp [assigned,pos,yes]

theorem wireNeighbors (ready:Needs (plan c ix) hm wires q A) (seen:Finset (Wire c n)) (now:Option (Wire c n)) (k:ℕ) (h:H c n d):
    ∃N:Finset (C c n d ⊕ Base c ix hm d q),N.card≤m+1 ∧ ∀x y:V c ix hm d q,
      paint c ix hm labels wires A seen now k x=.inl (.wire h) → (BankNetwork.graph sys q).Adj x y →
      paint c ix hm labels wires A seen now k y∈N:=by
  classical
  let stage:=assigned (d:=d) c labels seen now k
  let names:=readMark (q:=q) c ix hm ∘ marker c labels wires stage
  refine ⟨(PortWindows.caps (plan c ix) h).image names,Finset.card_image_le.trans (PortWindows.cap _ hm _),?_⟩
  intro x y painted edge
  have fixed:holdAt c ix hm labels wires stage x=some (.wire h):=by
    change heldLabel (holdAt c ix hm labels wires stage) _ x=_ at painted
    cases o:holdAt c ix hm labels wires stage x <;> simp [heldLabel,o] at painted ⊢ <;> assumption
  cases z:zone (plan c ix) hm wires x with
  | none=>
    have old:frozen c ix hm labels wires x=some (.wire h):=by simpa [holdAt,z] using fixed
    rcases nearOnly c ix hm labels wires x _ z old with ⟨w,bad⟩|⟨w,bad⟩ <;> contradiction
  | some p=>
    have orig:stage p=.wire h:=by simpa [holdAt,z] using fixed
    obtain eq|⟨u,i,eq⟩:=choice c labels seen now k p
    · obtain rfl:=Cell.wire.inj (eq.symm.trans orig)
      obtain ⟨s,mem,same⟩:=adjacentMark c ix hm labels wires A ready stage x y p z edge
      exact Finset.mem_image.mpr ⟨s,mem,same.symm⟩
    · have bad:=eq.symm.trans orig;cases bad

def Previously (pick:X→Fin l) (seen:Finset (Wire c n)) :=
  ∀a∈labels,a.2≠pick a.1 → Routes.raw a∈seen ∧ Routes.guard a∈seen

theorem rootEnd (room:2*l≤2*d+2) (pick:X→Fin l) (seen:Finset (Wire c n)) (old:Previously c labels pick seen)
    (now:Option (Wire c n)) (k:ℕ) (a:Atom X l) (mem:a∈labels) (h:H c n d)
    (endAt:h=.inr (.enter (.raw a)) ∨ h=.inr (.leave (.guard a))):
    assigned c labels seen now k h=.spine a.1 0 ∨
    assigned c labels seen now k h=.wire (.inr (.enter (.raw (a.1,pick a.1)))) ∨
    assigned c labels seen now k h=.wire (.inr (.leave (.guard (a.1,pick a.1)))):=by
  have far:position a true (2*d+2)=0:=by have n:=a.2.isLt;simp [position,VariableHistory.far];omega
  have rawR:route (d:=d) (n:=n) c labels (.inr (.enter (.raw a)))=.spine a.1 0:=by simp [route,info,mem,position]
  have guardR:route (d:=d) (n:=n) c labels (.inr (.leave (.guard a)))=.spine a.1 0:=by simp only [route,info,if_pos mem,far]
  by_cases chosen:a.2=pick a.1
  · have atom:a=(a.1,pick a.1):=Prod.ext rfl chosen
    rcases endAt with rfl|rfl
    · simp only [assigned,info]
      split
      · exact .inl rawR
      · exact .inr (.inl (congrArg (fun z:Atom X l=>(Cell.wire (Sum.inr (.enter (.raw z)):H c n d):C c n d)) atom))
    · simp only [assigned,info]
      split
      · exact .inl guardR
      · exact .inr (.inr (congrArg (fun z:Atom X l=>(Cell.wire (Sum.inr (.leave (.guard z)):H c n d):C c n d)) atom))
  · obtain ⟨raw,guard⟩:=old a mem chosen
    rcases endAt with rfl|rfl
    · exact .inl (by simpa [assigned,info,raw] using rawR)
    · exact .inl (by simpa [assigned,info,guard] using guardR)

noncomputable def nearContacts (pick:X→Fin l) (stage:H c n d→C c n d) : C c n d→Finset (C c n d ⊕ Base c ix hm d q)
  | .hub x=>insert (.inl (.hub x)) (insert (.inl (.spine x 0)) (insert (.inl (.wire (.inr (.enter (.raw (x,pick x))))))
    (insert (.inl (.wire (.inr (.leave (.guard (x,pick x)))))) (Finset.univ.image (fun i:Fin m=>.inr (.port (.coordinate x i) none))))))
  | .entry a=>{.inl (stage (.inr (.enter (.guard a)))),.inl (stage (.inr (.leave (.entry a))))}
  | _=>∅

theorem nearSize (pick:X→Fin l) (stage:H c n d→C c n d) (v:C c n d):(nearContacts (q:=q) c ix hm pick stage v).card≤m+4:=by
  classical
  cases v with
  | hub x=>
    unfold nearContacts
    apply (Finset.card_insert_le ..).trans
    apply (Nat.add_le_add_right (Finset.card_insert_le ..) _).trans
    apply (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le ..) _) _).trans
    apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le ..) _) _) _).trans
    have cap:=@Finset.card_image_le _ _ _ (f:=fun i:Fin m=> (Sum.inr (Key.port (.coordinate x i) none) : C c n d ⊕ Base c ix hm d q)) (s:=Finset.univ)
    simpa only [Finset.card_univ,Fintype.card_fin] using Nat.add_le_add_right cap 4
  | entry a=>exact (Finset.card_insert_le ..).trans (by simp <;> omega)
  | spine|wire=>exact Nat.zero_le _

theorem physicalNear (room:2*l≤2*d+2) (done:Prepared c labels wires) (coords:∀x i,1≤A.take (.coordinate x i))
    (pick:X→Fin l) (seen:Finset (Wire c n)) (old:Previously c labels pick seen) (now:Option (Wire c n)) (k:ℕ)
    (x y:V c ix hm d q) (v:C c n d) (off:zone (plan c ix) hm wires x=none) (fixed:frozen c ix hm labels wires x=some v)
    (edge:(BankNetwork.graph sys q).Adj x y):
    paint c ix hm labels wires A seen now k y∈nearContacts c ix hm pick (assigned c labels seen now k) v:=by
  classical
  let stage:=assigned (d:=d) c labels seen now k
  have endBank (a:Atom X l) (mem:a∈labels) (k':K c n d) (en:enabled wires k'=true) (endAt:k'=.enter (.raw a) ∨ k'=.leave (.guard a))
      (g:Fin (groups m)) (b:Fin q) (w:Bits m):
      paint c ix hm labels wires A seen now k (.bank (.ordinary k' g) b w)∈nearContacts c ix hm pick stage (.hub a.1):=by
    have ends:(Sum.inr k':H c n d)=.inr (.enter (.raw a)) ∨ (Sum.inr k':H c n d)=.inr (.leave (.guard a)):=endAt.imp (congrArg _) (congrArg _)
    have eq:paint c ix hm labels wires A seen now k (.bank (.ordinary k' g) b w)=.inl (stage (.inr k')):=by simp [paint,holdAt,heldLabel,zone,en,stage]
    rw [eq]
    rcases rootEnd c labels room pick seen old now k a mem (.inr k') ends with t|t|t <;> simp [nearContacts,stage,t]
  rcases VariableHistory.origins c ix hm labels wires x v fixed with ⟨h,someH,_⟩|⟨a,mem,actual⟩
  · have bad:=off.symm.trans someH;cases bad
  have ready:=done a mem
  rcases actual with ⟨rfl,⟨g,j,w,rfl⟩|⟨i,u,rfl⟩|⟨u,rfl⟩⟩|⟨rfl,i,u,rfl⟩
  · cases y with
    | bank=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at edge
    | port p z=>
      rcases VariableEnds.rawEnds c ix hm edge.symm with ⟨i,rfl⟩|⟨i,rfl⟩|rfl
      · have below:z.val<A.take (.coordinate a.1 i):=z.isLt.trans_le (coords _ _)
        simp [paint,holdAt,zone,heldLabel,frozen,portCell,endpoint,BankNetwork.color,below,nearContacts]
      · simp [paint,holdAt,zone,heldLabel,frozen,portCell,endpoint,mem,nearContacts]
      · simp [paint,holdAt,zone,heldLabel,frozen,portCell,endpoint,mem,nearContacts]
  · cases y with
    | port=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at edge
    | bank f j w=>
      have hit:=VariableEnds.hits c ix hm (.full (.raw a) i) u f j w (a,false) rfl edge
      cases f with
      | raw x b g=>
        have eq:(x,b)=a:=congrArg Prod.fst (Option.some.inj hit)
        subst a
        simp [paint,holdAt,zone,heldLabel,frozen,bankCell,mem,nearContacts]
      | ordinary l' g=>
        obtain rfl:l'=.enter (.raw a):=by rcases VariableEnds.which c hit with ⟨_,t⟩|⟨t,_⟩;exact t;contradiction
        exact endBank a mem _ (by simpa [enabled] using ready.1) (.inl rfl) g j w
  · cases y with
    | port=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at edge
    | bank f j w=>cases f with
      | raw y b g=>
        rcases VariableEnds.rawEnds c ix hm edge with ⟨i,eq⟩|⟨i,eq⟩|eq
        · contradiction
        · cases Place.signal.inj eq
        · obtain ⟨ex,eb⟩:=Name.guard.inj (Place.signal.inj eq)
          have atom:a=(y,b):=Prod.ext ex eb
          subst a
          simp [paint,holdAt,zone,heldLabel,frozen,bankCell,mem,nearContacts]
      | ordinary l' g=>
        obtain ⟨n,eq,ends⟩:=WireBanks.fromPort (plan c ix) hm edge
        obtain rfl:=Place.signal.inj eq
        obtain rfl:l'=.leave (.guard a):=VariableHubs.guardAt c ix hm a.1 a.2 l' ends
        exact endBank a mem _ (by simpa [enabled] using ready.2.1) (.inr rfl) g j w
  · cases y with
    | port=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at edge
    | bank f j w=>
      have hit:=VariableEnds.hits c ix hm (.full (.entry a) i) u f j w (a,true) rfl edge
      cases f with
      | raw x b g=>simp [VariableEnds.family] at hit
      | ordinary l' g=>
        obtain ⟨_,e⟩:=(VariableEnds.which c hit).resolve_left (by simp)
        rcases e with rfl|rfl
        · have en:enabled wires (Link.enter (.guard a):K c n d)=true:=by simpa [enabled] using ready.2.1
          simp [paint,holdAt,heldLabel,zone,en,nearContacts]
        · have en:enabled wires (Link.leave (.entry a):K c n d)=true:=by simpa [enabled] using ready.2.2
          simp [paint,holdAt,heldLabel,zone,en,nearContacts]

end Lax552819Proofs.VariableSpine
