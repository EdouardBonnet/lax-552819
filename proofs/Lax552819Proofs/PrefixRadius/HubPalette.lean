import Lax552819Proofs.PrefixRadius.RouteStage
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.HubPalette
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.SweepTrace Lax552819.VariableSpine
open SweepGroups (Group Site cellGroup)
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n)) (pick:X→Fin l) (A:CutOf c n d)
local notation "W" => system (net (plan c ix) hm d) q
local notation "V₀" => VariableHistory.V c ix hm d q
local notation "F₀" => ReadyShape.Fine c ix hm d q
local notation "near" => nextLabels past pick
local notation "old" => key (q:=q) c ix hm past wires A
local notation "pending" => pendingKey (q:=q) c ix hm past wires pick A
local notation "atStage" => RoutePaint.tag (q:=q) c ix hm near wires (VariableSpine.previous c past) none 0

def merged:C c n d→Prop
  | .hub _ | .entry _=>True
  | _=>False
noncomputable def hubPorts (x:X):Finset F₀:=Finset.univ.image (fun i:Fin m=>.inr (.port (.signal (.full (.raw (x,pick x)) i)) none))
noncomputable def hubBanks (x:X):Finset F₀:=Finset.univ.image (fun i:Fin (groups m)×Bool=>.inr (.bank (.raw x (pick x) i.1) (.inl i.2)))
noncomputable def pool:Group c n d→Finset F₀
  | .inl (.hub x)=>insert (.inl (.hub x)) (insert (.inr (.port (.signal (.guard x (pick x))) none)) (hubPorts c ix hm pick x∪hubBanks c ix hm pick x))
  | .inl (.signal (.entry a))=>insert (.inl (.entry a)) (Finset.univ.image (fun i:Fin m=>.inr (.port (.signal (.full (.entry a) i)) none)))
  | _=>∅
theorem cap (i:Group c n d):(pool (q:=q) c ix hm pick i).card≤5*m:=by
  cases i with
  | inl v=>cases v with
    | hub x=>
      have p:(hubPorts (d:=d) (q:=q) c ix hm pick x).card≤m:=Finset.card_image_le.trans_eq (Finset.card_fin _)
      have b:(hubBanks (d:=d) (q:=q) c ix hm pick x).card≤2*m:=by
        apply Finset.card_image_le.trans;simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool];unfold groups;omega
      exact (Finset.card_insert_le ..).trans ((Nat.add_le_add_right ((Finset.card_insert_le ..).trans (Nat.add_le_add_right ((Finset.card_union_le ..).trans (Nat.add_le_add p b)) 1)) 1).trans (by omega))
    | signal s=>cases s with
      | entry a=>apply (Finset.card_insert_le ..).trans;apply (Nat.add_le_add_right Finset.card_image_le 1).trans;simp;omega
      | _=>simp [pool]
    | _=>simp [pool]
  | inr=>simp [pool]

theorem zoneSame (x:V₀) (h:VariableHistory.H c n d) (atH:zone (plan c ix) hm wires x=some h):
    old x=.inl (route c past h) ∧ pending x=.inl (route c past h):=by
  simp only [key,pendingKey,heldLabel,atH,VariableHistory.fromWire c ix hm past wires x h atH,true_and]

theorem mark (x:V₀) (diff:old x≠pending x):∃s:C c n d,merged c s ∧ pending x=.inl s:=by
  cases atH:zone (plan c ix) hm wires x with
  | some h=>obtain ⟨a,b⟩:=zoneSame c ix hm past wires pick A x h atH;exact (diff (a.trans b.symm)).elim
  | none=>
    have common:frozen c ix hm past wires x=frozen c ix hm near wires x→False:=fun e=>diff (by simp only [key,pendingKey,heldLabel,atH,e])
    have shape:∃s:C c n d,merged c s ∧ frozen c ix hm near wires x=some s:=by
      cases x with
      | bank f j w=>cases f with
        | ordinary l b=>
          by_cases on:enabled wires l=true
          · simp [zone,on] at atH
          · exact (common (by simp [frozen,bankCell,on])).elim
        | raw x b g=>
          by_cases member:(x,b)∈near
          · exact ⟨.hub x,trivial,by simp [frozen,bankCell,member]⟩
          · have oldLabel:(x,b)∉past:=fun h=>member (Finset.mem_union_left _ h)
            exact (common (by simp [frozen,bankCell,member,oldLabel])).elim
      | port p j=>cases p with
        | coordinate|spare=>exact (common rfl).elim
        | signal t=>cases t with
          | relay e j i=>
            by_cases on:e∈wires
            · simp [zone,on] at atH
            · exact (common (by simp [frozen,portCell,on])).elim
          | pin=>exact (common rfl).elim
          | guard x b=>
            by_cases member:(x,b)∈near
            · exact ⟨.hub x,trivial,by simp [frozen,portCell,endpoint,member]⟩
            · have was:(x,b)∉past:=fun h=>member (Finset.mem_union_left _ h)
              exact (common (by simp [frozen,portCell,endpoint,member,was])).elim
          | full n i=>cases n with
            | raw a=>
              by_cases member:a∈near
              · exact ⟨.hub a.1,trivial,by simp [frozen,portCell,endpoint,member]⟩
              · have was:a∉past:=fun h=>member (Finset.mem_union_left _ h)
                exact (common (by simp [frozen,portCell,endpoint,member,was])).elim
            | entry a=>
              by_cases member:a∈near
              · exact ⟨.entry a,trivial,by simp [frozen,portCell,endpoint,member]⟩
              · have was:a∉past:=fun h=>member (Finset.mem_union_left _ h)
                exact (common (by simp [frozen,portCell,endpoint,member,was])).elim
            | _=>exact (common rfl).elim
    obtain ⟨s,done,held⟩:=shape
    exact ⟨s,done,by simp only [pendingKey,heldLabel,atH,held]⟩

theorem atCell (x:V₀) (s:C c n d) (kind:merged c s) (val:pending x=.inl s):
    frozen c ix hm near wires x=some s:=by
  cases atH:zone (plan c ix) hm wires x with
  | none=>
    cases status:frozen c ix hm near wires x <;> simp only [pendingKey,heldLabel,atH,status] at val <;> first | contradiction | exact congrArg some (Sum.inl.inj val)
  | some h=>
    have eq:route c past h=s:=Sum.inl.inj ((zoneSame c ix hm past wires pick A x h atH).2.symm.trans val)
    rcases VariableDelivery.routeKind c past h with bare|⟨a,j,sp⟩
    · rw [←eq,bare] at kind;exact kind.elim
    · rw [←eq,sp] at kind;exact kind.elim

theorem oldMember (s:C c n d) (kind:merged c s):Sum.inl s∈pool (q:=q) c ix hm pick (cellGroup c s):=by
  cases s with
  | hub|entry=>exact Finset.mem_insert_self ..
  | _=>contradiction

theorem inputReady (done:Prepared c near wires) (ready:Needs (plan c ix) hm wires q A)
    (a:Atom X l) (present:a∈near) (i:Fin m):
    q≤A.take (.signal (.full (.raw a) i)) ∧ q≤A.take (.signal (.full (.entry a) i)):=by
  exact ⟨ready (.enter (.raw a)) (by simpa [enabled] using (done a present).1) _ (.inl ⟨i,rfl⟩),
    ready (.enter (.guard a)) (by simpa [enabled] using (done a present).2.1) _ (.inl ⟨i,rfl⟩)⟩

theorem contains (done:Prepared c near wires) (ready:Needs (plan c ix) hm wires q A)
    (banks:∀x g,q≤A.group (.raw x (pick x) g)) (guards:∀x,q≤A.take (.signal (.guard x (pick x))))
    (x:V₀) (s:C c n d) (kind:merged c s) (after:frozen c ix hm near wires x=some s):
    old x∈pool c ix hm pick (cellGroup c s):=by
  have keep (prev:frozen c ix hm past wires x=some s):old x∈pool c ix hm pick (cellGroup c s):=by
    simpa only [key,heldLabel,prev] using oldMember c ix hm pick s kind
  have noWire (h:VariableHistory.H c n d) (id:route c near h=s):False:=by
    rcases VariableDelivery.routeKind c near h with bare|⟨a,j,sp⟩
    · rw [←id,bare] at kind;exact kind
    · rw [←id,sp] at kind;exact kind
  cases x with
  | bank f j w=>cases f with
    | ordinary l b=>
      by_cases on:enabled wires l=true
      · exact (noWire (.inr l) (Option.some.inj (by simpa only [frozen,bankCell,if_pos on] using after))).elim
      · simp [frozen,bankCell,on] at after
    | raw x b g=>
      by_cases present:(x,b)∈near
      · obtain rfl:Cell.hub x=s:=Option.some.inj (by simpa only [frozen,bankCell,if_pos present] using after)
        by_cases earlier:(x,b)∈past
        · exact keep (by simp [frozen,bankCell,earlier])
        · obtain rfl:b=pick x:=SweepSlots.fresh past pick _ earlier present
          have seen:j.val<A.group (.raw x (pick x) g):=j.isLt.trans_le (banks x g)
          simp only [key,heldLabel,frozen,bankCell,if_neg earlier,BankNetwork.color,if_pos seen,cellGroup,pool]
          apply Finset.mem_insert_of_mem;apply Finset.mem_insert_of_mem;apply Finset.mem_union_right
          exact Finset.mem_image_of_mem _ (Finset.mem_univ (g,A.mask (.raw x (pick x) g) w))
      · simp [frozen,bankCell,present] at after
  | port p j=>cases p with
    | spare|coordinate=>contradiction
    | signal t=>cases t with
      | pin=>contradiction
      | relay e t i=>
        by_cases on:e∈wires
        · exact (noWire (.inl (e,t)) (Option.some.inj (by simpa only [frozen,portCell,if_pos on] using after))).elim
        · simp [frozen,portCell,on] at after
      | guard x b=>
        by_cases present:(x,b)∈near
        · obtain rfl:Cell.hub x=s:=Option.some.inj (by simpa only [frozen,portCell,endpoint,if_pos present] using after)
          by_cases earlier:(x,b)∈past
          · exact keep (by simp [frozen,portCell,endpoint,earlier])
          · obtain rfl:b=pick x:=SweepSlots.fresh past pick _ earlier present
            have seen:j.val<A.take (.signal (.guard x (pick x))):=j.isLt.trans_le (guards x)
            simp [key,heldLabel,frozen,portCell,endpoint,earlier,BankNetwork.color,seen,cellGroup,pool]
        · simp [frozen,portCell,endpoint,present] at after
      | full n i=>cases n with
        | raw a|entry a=>
          by_cases present:a∈near
          · have ends:=(inputReady c ix hm past wires pick A done ready a present i)
            obtain ⟨x,b⟩:=a
            simp only [frozen,portCell,endpoint,if_pos present,Option.some.injEq] at after;subst s
            by_cases earlier:(x,b)∈past
            · exact keep (by simp [frozen,portCell,endpoint,earlier])
            · obtain rfl:b=pick x:=SweepSlots.fresh past pick _ earlier present
              first
              | have seen:j.val<A.take (.signal (.full (.raw (x,pick x)) i)):=j.isLt.trans_le ends.1
                simp only [key,frozen,portCell,endpoint,if_neg earlier,heldLabel,BankNetwork.color,if_pos seen,cellGroup,pool]
                apply Finset.mem_insert_of_mem;apply Finset.mem_insert_of_mem;apply Finset.mem_union_left
                exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
              | have seen:j.val<A.take (.signal (.full (.entry (x,pick x)) i)):=j.isLt.trans_le ends.2
                simp only [key,frozen,portCell,endpoint,if_neg earlier,heldLabel,BankNetwork.color,if_pos seen,cellGroup,pool]
                exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          · simp [frozen,portCell,endpoint,present] at after
        | _=>contradiction

theorem covers (done:Prepared c near wires) (ready:Needs (plan c ix) hm wires q A)
    (banks:∀x g,q≤A.group (.raw x (pick x) g)) (guards:∀x,q≤A.take (.signal (.guard x (pick x))))
    (i:Group c n d) (x y:V₀) (eq:pending y=pending x) (different:old y≠old x) (group:atStage (bag pending x)=i):
    old x∈pool c ix hm pick i:=by
  have changed:∃s:C c n d,merged c s ∧ pending x=.inl s:=by
    by_cases e:old x=pending x
    · obtain ⟨s,h,pos⟩:=mark c ix hm past wires pick A y (fun same=>different (same.trans (eq.trans e.symm)))
      exact ⟨s,h,eq.symm.trans pos⟩
    · exact mark c ix hm past wires pick A x e
  obtain ⟨s,h,whereAt⟩:=changed
  let D:=bag pending x
  have first:=VariableSpine.pendingAt (q:=q) c ix hm past wires pick A
  have part:D∈parts (VariableSpine.paint c ix hm near wires A (VariableSpine.previous c past) none 0):=by rw [first];exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have loc:=RoutePaint.value c ix hm near wires (VariableSpine.previous c past) none 0 A part (show x∈D by simp [D,bag])
  have read:=RoutePaint.shows c ix hm near wires (VariableSpine.previous c past) none 0 A x
  rw [first,whereAt] at read
  have atI:i=cellGroup c s:=group.symm.trans (loc.trans read.symm)
  rw [atI]
  exact contains c ix hm past wires pick A done ready banks guards x s h (atCell c ix hm past wires pick A x s h whereAt)
end Lax552819Proofs.HubPalette
