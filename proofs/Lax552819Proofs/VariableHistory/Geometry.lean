import Lax552819Proofs.VariableHubs
import Lax552819.VariableHistory
import Lax552819.RoutedPaths
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.VariableHistory
open Lax552819.VariableHistory
open Lax552819 PortProgram PortPhysical PortPaths PortForward PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.RoutedPaths
variable {X : Type} {m l v f n d q : ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n))

def markPort (p:P c n d):Mark c n d:=
  match portCell c past wires p with
  | some a=>.inl a
  | none=>.inr p

def portMark (s:PortWindows.Marker (SignalName X l v f n) X (Gate c) (Wire c n) m l d):Mark c n d:=
  match s with
  | .inl k=>.inl (route c past k)
  | .inr p=>markPort c past wires p

private theorem nearPort (done:Prepared c past wires) (s:P c n d) (a:C c n d) (own:portCell c past wires s=some a)
    (k:K c n d) (n':VariableEnds.NName c n d) (atEnd:s=.signal n')
    (ends:(∃i,(net (plan c ix) hm d).input k i=n') ∨ ∃i,(net (plan c ix) hm d).target k i=n') :
    enabled wires k=true:=by
  subst s
  rcases ends with ⟨i,rfl⟩|⟨i,rfl⟩
  · cases k with
    | enter e=>cases e <;> simp [net,plan,start,portCell,endpoint] at own <;>
        first | simpa [enabled] using (done _ own.1).1 | simpa [enabled] using (done _ own.1).2.1
    | next e j | leave e=>
      simp [net,portCell] at own
      exact by simpa [enabled] using own.1
    | formula j=>contradiction
  · cases k with
    | enter e | next e j=>
      simp [net,portCell] at own
      exact by simpa [enabled] using own.1
    | formula j=>contradiction
    | leave e=>
      cases e <;> simp [net,plan,terminal,portCell,endpoint] at own <;>
        first | simpa [enabled] using (done _ own.1).2.1 | simpa [enabled] using (done _ own.1).2.2

open RelayCompression
variable (bd:Bounded (plan c ix))
noncomputable def possible (z:VariableEnds.BaseKey c ix hm d q):Finset (C c n d):=
  match z with
  | .port (.coordinate x _) _=>{.hub x}
  | .port (.signal s) _=>(WireBanks.incidence (plan c ix) hm bd s).image (fun k=>route c past (.inr k))
  | _=>∅

theorem possibleBound (z:VariableEnds.BaseKey c ix hm d q) : (possible c ix hm past bd z).card≤5:=by
  cases z with
  | bank=>exact Nat.zero_le _
  | port p u=>cases p with
    | coordinate=>simp [possible]
    | spare=>exact Nat.zero_le _
    | signal s=>exact Finset.card_image_le.trans (Lax552819.PortIncidence.neighbors _ bd hm s).choose_spec.1


theorem boundary (done:Prepared c past wires)
    (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)
    (x y:V c ix hm d q) (a:C c n d) (hx:frozen c ix hm past wires x=none) (hy:frozen c ix hm past wires y=some a)
    (edge:(BankNetwork.graph (system (net (plan c ix) hm d) q) q).Adj x y):
    a∈possible c ix hm past bd (color (system (net (plan c ix) hm d) q) A x):=by
  cases x with
  | port p u=>cases y with
    | port n v=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at edge
    | bank f j w=>cases f with
      | ordinary k g=>
        change (if enabled wires k then some (route c past (.inr k)) else none)=some a at hy
        split at hy
        · obtain rfl:=Option.some.inj hy
          obtain ⟨n,rfl,hit⟩:=WireBanks.fromPort (plan c ix) hm edge
          apply Finset.mem_image.mpr
          have near:=(Lax552819.PortIncidence.neighbors (plan c ix) bd hm n).choose_spec
          rcases hit with ⟨i,h⟩|⟨i,h⟩
          · exact ⟨k,near.2.1 k i h,rfl⟩
          · exact ⟨k,near.2.2 k i h,rfl⟩
        · contradiction
      | raw x b g=>
        change (if (x,b)∈past then some (.hub x) else none)=some a at hy
        split at hy
        · next mem=>
          obtain rfl:=Option.some.inj hy
          rcases VariableEnds.rawEnds c ix hm edge with ⟨i,rfl⟩|⟨i,rfl⟩|rfl
          · exact Finset.mem_singleton_self _
          · simp [frozen,portCell,endpoint,mem] at hx
          · simp [frozen,portCell,endpoint,mem] at hx
        · contradiction
  | bank f j w=>cases y with
    | bank f j w=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at edge
    | port p u=>cases f with
      | ordinary k g=>
        obtain ⟨n,eq,atEnd⟩:=WireBanks.fromPort (plan c ix) hm edge.symm
        have on:=nearPort c ix hm past wires done p a hy k n eq atEnd
        simp [frozen,bankCell,on] at hx
      | raw x b g=>
        rcases VariableEnds.rawEnds c ix hm edge.symm with ⟨i,rfl⟩|⟨i,rfl⟩|rfl
        · contradiction
        · by_cases mem:(x,b)∈past <;> simp [frozen,bankCell,portCell,endpoint,mem] at hx hy
        · by_cases mem:(x,b)∈past <;> simp [frozen,bankCell,portCell,endpoint,mem] at hx hy


def pointTo (a:Mark c n d) (y:V c ix hm d q):Prop:=
  match a with
  | .inl h=>frozen c ix hm past wires y=some h
  | .inr n=>∃u,y=.port n u ∧ portCell c past wires n=none

def isReady (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d) : Mark c n d→Prop
  | .inl _=>True
  | .inr n=>(system (net (plan c ix) hm d) q).size n≤A.take n

def coreSite (p:P c n d) (u:Fin ((system (net (plan c ix) hm d) q).size p)) :
    pointTo c ix hm past wires (markPort c past wires p) (.port p u):=by
  cases eq:portCell c past wires p with
  | none=>simpa only [markPort,eq] using (show pointTo c ix hm past wires (.inr p) (.port p u) from ⟨u,rfl,eq⟩)
  | some b=>simpa [markPort,eq,pointTo,frozen] using eq

private theorem markerReady (p:P c n d) (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)
    (r:(system (net (plan c ix) hm d) q).size p≤A.take p) :
    isReady (q:=q) c ix hm A (markPort c past wires p):=by
  cases eq:portCell c past wires p <;> simp [markPort,eq,isReady,r]

theorem fromWire (x:V c ix hm d q) (h:H c n d) (on:zone (plan c ix) hm wires x=some h):
    frozen c ix hm past wires x=some (route c past h):=by
  cases x with
  | bank f j w=>cases f with
    | raw=>contradiction
    | ordinary k g=>by_cases e:enabled wires k=true <;> simp [zone,e,frozen,bankCell] at on ⊢ <;> subst h <;> rfl
  | port p u=>cases p with
    | spare|coordinate=>contradiction
    | signal s=>cases s with
      | full|pin|guard=>contradiction
      | relay e j i=>by_cases yes:e∈wires <;> simp [zone,yes,frozen,portCell] at on ⊢ <;> subst h <;> rfl

def enabledCell (h:H c n d) : Prop:=
  match h with
  | .inl (e,_)=>e∈wires
  | .inr k=>enabled wires k=true

theorem isEnabled (x:V c ix hm d q) (h:H c n d) (on:zone (plan c ix) hm wires x=some h):enabledCell c wires h:=by
  cases x with
  | bank f j w=>cases f with
    | raw=>contradiction
    | ordinary k g=>by_cases e:enabled wires k=true <;> simp [zone,e] at on <;> subst h <;> exact e
  | port p u=>cases p with
    | spare|coordinate=>contradiction
    | signal s=>cases s with
      | full|pin|guard=>contradiction
      | relay e j i=>by_cases yes:e∈wires <;> simp [zone,yes] at on <;> subst h <;> exact yes

variable (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)
private theorem atEndReady (needs:Needs (plan c ix) hm wires q A) (h:H c n d) (on:enabledCell c wires h)
    (p:P c n d) (cap:Sum.inr p∈PortWindows.caps (plan c ix) h): (system (net (plan c ix) hm d) q).size p≤A.take p:=by
  classical
  cases h with
  | inl z=>simp [PortWindows.caps] at cap
  | inr k=>cases k with
    | formula|next=>simp [PortWindows.caps] at cap
    | enter e=>
      simp [PortWindows.caps] at cap
      obtain ⟨i,rfl⟩:=cap
      exact needs (.enter e) on _ (.inl ⟨i,rfl⟩)
    | leave e=>
      simp [PortWindows.caps] at cap
      obtain ⟨i,rfl⟩:=cap
      exact needs (.leave e) on _ (.inr ⟨i,rfl⟩)

theorem faces (needs:Needs (plan c ix) hm wires q A) (x y:V c ix hm d q) (h:H c n d) (on:zone (plan c ix) hm wires x=some h)
    (edge:(BankNetwork.graph (system (net (plan c ix) hm d) q) q).Adj x y) :
    ∃s∈PortWindows.caps (plan c ix) h,pointTo c ix hm past wires (portMark c past wires s) y ∧
      isReady (q:=q) c ix hm A (portMark c past wires s):=by
  classical
  obtain ⟨s,mem,eq⟩:=PortWindows.adjacent (plan c ix) hm wires A needs x y h on edge
  have yes:y∈PortWindows.interpret (plan c ix) hm wires q s:=by rw [←eq];simp [bag]
  refine ⟨s,mem,?_⟩
  cases s with
  | inl k=>exact ⟨fromWire c ix hm past wires y k (Finset.mem_filter.mp yes).2,trivial⟩
  | inr p=>
    obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp yes
    exact ⟨coreSite c ix hm past wires p u,markerReady c ix hm past wires p A
      (atEndReady c ix hm wires A needs h (isEnabled c ix hm wires x h on) p mem)⟩


def localWire (e:Wire c n) : Option (Atom X l×Bool):=
  match e with
  | .raw a=>if a∈past then some (a,false) else none
  | .guard a=>if a∈past then some (a,true) else none
  | _=>none

private theorem atWire (h:H c n d) (e:Wire c n) (j:ℕ) (eq:info c h=some (e,j)) :
    route c past h=(match localWire c past e with | some (a,b)=>.spine a.1 (position a b j) | none=>.wire h):=by
  unfold route;rw [eq];cases e <;> simp [localWire] <;> split <;> rfl

noncomputable def tips (x:X) (k:ℕ):Finset (Mark c n d):=by
  classical
  if k=0 then exact {.inl (.hub x)}
  else if good:(k-1)/2<l then
    let a:Atom X l:=(x,⟨(k-1)/2,good⟩)
    if k%2=1 then exact Finset.univ.image (fun i:Fin m=>.inr (.signal (.full (.copy a 0) i)))
    else exact {.inl (.entry a)}
  else exact ∅

open scoped Classical in
noncomputable def contacts : C c n d→Finset (Mark c n d)
  | .wire h=>(PortWindows.caps (plan c ix) h).image (portMark c past wires)
  | .hub x=>insert (.inl (.hub x)) (insert (.inl (.spine x 0)) (Finset.univ.image (fun i:Fin m=>.inr (.coordinate x i))))
  | .entry a=>{.inl (.wire (.inr (.leave (.entry a)))),.inl (.spine a.1 (far a true))}
  | .spine x k=>(Finset.Icc (k-1) (k+1)).image (fun j=>.inl (.spine x j)) ∪ tips c x k

include hm in
theorem tipCap (x:X) (k:ℕ) : (tips (d:=d) c (n:=n) x k).card≤m:=by
  classical
  unfold tips
  split
  · simp only [Finset.card_singleton];omega
  split
  · split
    · exact Finset.card_image_le.trans (by simp)
    · simp only [Finset.card_singleton];omega
  · exact Nat.zero_le _

include hm in
theorem contactBound (a:C c n d) : (contacts c ix past wires a).card≤m+3:=by
  classical
  cases a with
  | wire h=>exact (Finset.card_image_le.trans (PortWindows.cap (plan c ix) hm h)).trans (by omega)
  | hub x=>
    unfold contacts
    have low:((Finset.univ:Finset (Fin m)).image (fun i=>(Sum.inr (.coordinate x i):Mark c n d))).card≤m:=Finset.card_image_le.trans (by simp)
    apply (Finset.card_insert_le ..).trans
    apply (Nat.add_le_add_right (Finset.card_insert_le ..) _).trans
    omega
  | entry a=>exact (Finset.card_insert_le ..).trans (by simp)
  | spine x k=>
    unfold contacts
    have nearCap: (Finset.Icc (k-1) (k+1)).card≤3:=by rw [Nat.card_Icc];omega
    exact (Finset.card_union_le ..).trans ((Nat.add_le_add (Finset.card_image_le.trans nearCap) (tipCap c hm x k)).trans (by omega))

theorem rootTip (x:X) : (Sum.inl (.hub x):Mark c n d)∈tips c x 0:=by simp [tips]
theorem rawTip (a:Atom X l) (i:Fin m) : (Sum.inr (.signal (.full (.copy a 0) i)):Mark c n d)∈tips c a.1 (far a false):=by
  classical
  obtain ⟨x,b⟩:=a
  have val:=b.isLt
  have index:(2*b.val+1-1)/2=b.val:=by omega
  simp [tips,far,index,val,show (2*b.val+1)%2=1 by omega]
theorem entryTip (a:Atom X l) : (Sum.inl (.entry a):Mark c n d)∈tips c a.1 (far a true):=by
  obtain ⟨x,b⟩:=a
  have val:=b.isLt
  have index:(2*b.val+2-1)/2=b.val:=by omega
  simp [tips,far,index,val,show (2*b.val+1)/2=b.val by omega,show (2*b.val+2)%2≠1 by omega]

private theorem nearSpine (x:X) (a:Atom X l) (guard:Bool) (j k:ℕ) (step:near j k) :
    (Sum.inl (.spine x (position a guard k)):Mark c n d)∈contacts c ix past wires (.spine x (position a guard j)):=by
  classical
  simp only [contacts,Finset.mem_union]
  left
  apply Finset.mem_image_of_mem
  apply Finset.mem_Icc.mpr
  unfold near at step
  cases guard <;> simp [position] <;> omega

private theorem tipMem (x:X) (k:ℕ) (s:Mark c n d) (yes:s∈tips c x k) :
    s∈contacts c ix past wires (.spine x k):=by
  classical
  exact Finset.mem_union.mpr (.inr yes)

private theorem atFirst (a:Atom X l) (b:Bool) : position a b 0=(if b then far a true else 0):=by cases b <;> simp [position]
private theorem atLast (room:2*l≤2*d+2) (a:Atom X l) (b:Bool) :
    position a b (2*d+2)=(if b then 0 else far a false):=by
  have bound:=a.2.isLt
  cases b <;> simp [position,far] <;> omega

private theorem inInfo (e:Wire c n) (j:Fin (d+1)) :
    info c (.inr (RelayCompression.incoming (e,j)))=some (e,2*j.val):=by
  induction j using Fin.cases with
  | zero=>rfl
  | succ t=>simp [info,RelayCompression.incoming];omega
private theorem outInfo (e:Wire c n) (j:Fin (d+1)) :
    info c (.inr (RelayCompression.outgoing (e,j)))=some (e,2*j.val+2):=by
  induction j using Fin.lastCases with
  | last=>simp [info,RelayCompression.outgoing]
  | cast t=>simp [info,RelayCompression.outgoing]

private theorem wireStep (h:H c n d) (e:Wire c n) (j:ℕ) (tag:info c h=some (e,j))
    (s:PortWindows.Marker (SignalName X l v f n) X (Gate c) (Wire c n) m l d) (yes:s∈PortWindows.caps (plan c ix) h) :
    (∃h' k,s=.inl h' ∧ info c h'=some (e,k) ∧ near j k) ∨
    (j=0 ∧ ∃i,s=.inr (.signal (.full ((plan c ix).start e) i))) ∨
    (j=2*d+2 ∧ ∃i,s=.inr (.signal (terminal d ((plan c ix).stop e) i))) :=by
  cases h with
  | inl row=>
    obtain ⟨w,t⟩:=row
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj tag)
    rcases Finset.mem_insert.mp yes with rfl|yes
    · exact .inl ⟨_,_,rfl,inInfo c w t,by unfold near;omega⟩
    · obtain rfl:=Finset.mem_singleton.mp yes
      exact .inl ⟨_,_,rfl,outInfo c w t,by unfold near;omega⟩
  | inr k=>cases k with
    | formula=>contradiction
    | enter w=>
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj tag)
      rcases Finset.mem_insert.mp yes with rfl|yes
      · exact .inl ⟨_,_,rfl,rfl,by change near 0 1;unfold near;omega⟩
      · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp yes;exact .inr (.inl ⟨rfl,i,rfl⟩)
    | next w t=>
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj tag)
      rcases Finset.mem_insert.mp yes with rfl|yes
      · exact .inl ⟨_,_,rfl,rfl,by change near (2*t.val+2) (2*t.val+1);unfold near;omega⟩
      · obtain rfl:=Finset.mem_singleton.mp yes
        exact .inl ⟨_,_,rfl,rfl,by change near (2*t.val+2) (2*(t.val+1)+1);unfold near;omega⟩
    | leave w=>
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj tag)
      rcases Finset.mem_insert.mp yes with rfl|yes
      · exact .inl ⟨_,_,rfl,rfl,by change near (2*d+2) (2*d+1);unfold near;omega⟩
      · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp yes;exact .inr (.inr ⟨rfl,i,rfl⟩)


private theorem localCases (e:Wire c n) (a:Atom X l) (b:Bool) (eq:localWire c past e=some (a,b)) :
    a∈past ∧ ((e=.raw a ∧ b=false) ∨ (e=.guard a ∧ b=true)):=by
  cases e <;> simp [localWire] at eq
  all_goals obtain ⟨mem,rfl,rfl⟩:=eq <;> simp [mem]

theorem trace (room:2*l≤2*d+2) (h:H c n d)
    (s:PortWindows.Marker (SignalName X l v f n) X (Gate c) (Wire c n) m l d) (inCap:s∈PortWindows.caps (plan c ix) h) :
    portMark c past wires s∈contacts c ix past wires (route c past h):=by
  classical
  cases hit:info c h with
  | none=>
    have plain:route c past h=.wire h:=by simp [route,hit]
    rw [plain];exact Finset.mem_image_of_mem _ inCap
  | some pair=>
    obtain ⟨e,j⟩:=pair
    cases known:localWire c past e with
    | none=>
      rw [atWire c past h e j hit,known]
      exact Finset.mem_image_of_mem _ inCap
    | some own=>
      obtain ⟨a,b⟩:=own
      rw [atWire c past h e j hit,known]
      rcases wireStep c ix h e j hit s inCap with ⟨k,t,rfl,same,close⟩|⟨rfl,i,rfl⟩|⟨rfl,i,rfl⟩
      · change Sum.inl (route c past k)∈_
        rw [atWire c past k e t same,known]
        exact nearSpine c ix past wires a.1 a b j t close
      · obtain ⟨mem,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩:=localCases c past e a b known
        · simpa only [atFirst,Bool.false_eq_true,if_false,portMark,markPort,portCell,endpoint,plan,start,if_pos mem]
            using tipMem c ix past wires _ _ _ (rootTip (c:=c) (n:=n) (d:=d) a.1)
        · simpa only [atFirst,if_true,portMark,markPort,portCell,endpoint,plan,start,if_pos mem]
            using tipMem c ix past wires _ _ _ (entryTip (c:=c) (n:=n) (d:=d) a)
      · obtain ⟨mem,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩:=localCases c past e a b known
        · simpa only [atLast room,Bool.false_eq_true,if_false,portMark,markPort,portCell,endpoint,terminal,plan]
            using tipMem c ix past wires _ _ _ (rawTip (c:=c) (n:=n) (d:=d) a i)
        · simpa only [atLast room,if_true,portMark,markPort,portCell,endpoint,terminal,plan,Prod.mk.eta,if_pos mem]
            using tipMem c ix past wires _ _ _ (rootTip (c:=c) (n:=n) (d:=d) a.1)


private def Near (i:C c n d) (u:V c ix hm d q) : Prop:=
  ∃a∈past, (i=.hub a.1 ∧ ((∃g j w,u=.bank (.raw a.1 a.2 g) j w) ∨
    (∃i j,u=.port (.signal (.full (.raw a) i)) j) ∨ ∃j,u=.port (.signal (.guard a.1 a.2)) j)) ∨
    i=.entry a ∧ ∃i j,u=.port (.signal (.full (.entry a) i)) j

private theorem origins (x:V c ix hm d q) (i:C c n d) (own:frozen c ix hm past wires x=some i) :
    (∃h,zone (plan c ix) hm wires x=some h ∧ i=route c past h) ∨ Near c ix hm past i x:=by
  cases x with
  | bank f j w=>cases f with
    | ordinary k g=>
      by_cases on:enabled wires k=true
      · have eq:route c past (.inr k)=i:=by simpa [frozen,bankCell,on] using own
        exact .inl ⟨.inr k,by simp [zone,on],eq.symm⟩
      · simp [frozen,bankCell,on] at own
    | raw x b g=>
      by_cases mem:(x,b)∈past
      · obtain rfl:(Cell.hub x:C c n d)=i:=by simpa [frozen,bankCell,mem] using own
        exact .inr ⟨(x,b),mem,.inl ⟨rfl,.inl ⟨g,j,w,rfl⟩⟩⟩
      · simp [frozen,bankCell,mem] at own
  | port p u=>cases p with
    | coordinate|spare=>contradiction
    | signal s=>cases s with
      | pin=>contradiction
      | relay e j t=>
        by_cases mem:e∈wires
        · have eq:route c past (.inl (e,j))=i:=by simpa [frozen,portCell,mem] using own
          exact .inl ⟨.inl (e,j),by simp [zone,mem],eq.symm⟩
        · simp [frozen,portCell,mem] at own
      | guard x b=>
        by_cases mem:(x,b)∈past
        · obtain rfl:(Cell.hub x:C c n d)=i:=by simpa [frozen,portCell,endpoint,mem] using own
          exact .inr ⟨(x,b),mem,.inl ⟨rfl,.inr (.inr ⟨u,rfl⟩)⟩⟩
        · simp [frozen,portCell,endpoint,mem] at own
      | full s t=>cases s with
        | raw a=>
          by_cases mem:a∈past
          · obtain rfl:(Cell.hub a.1:C c n d)=i:=by simpa [frozen,portCell,endpoint,mem] using own
            exact .inr ⟨a,mem,.inl ⟨rfl,.inr (.inl ⟨t,u,rfl⟩)⟩⟩
          · simp [frozen,portCell,endpoint,mem] at own
        | entry a=>
          by_cases mem:a∈past
          · obtain rfl:(Cell.entry a:C c n d)=i:=by simpa [frozen,portCell,endpoint,mem] using own
            exact .inr ⟨a,mem,.inr ⟨rfl,t,u,rfl⟩⟩
          · simp [frozen,portCell,endpoint,mem] at own
        | copy|expr|collect|output|send=>contradiction

private def Reaches (h:C c n d) (y:V c ix hm d q):Prop:=
  ∃z∈contacts c ix past wires h,pointTo c ix hm past wires z y ∧ isReady (q:=q) c ix hm A z

private theorem reachesHeld (h z:C c n d) (y:V c ix hm d q) (allow:Sum.inl z∈contacts c ix past wires h)
    (hold:frozen c ix hm past wires y=some z):Reaches c ix hm past wires A h y:=
  ⟨.inl z,allow,hold,trivial⟩

theorem coverage (room:2*l≤2*d+2) (done:Prepared c past wires) (ready:Needs (plan c ix) hm wires q A)
    (coords:∀x i,1≤A.take (.coordinate x i)) (x y:V c ix hm d q) (h:C c n d)
    (own:frozen c ix hm past wires x=some h) (adj:(BankNetwork.graph (system (net (plan c ix) hm d) q) q).Adj x y) :
    Reaches c ix hm past wires A h y:=by
  classical
  rcases origins c ix hm past wires x h own with ⟨k,on,rfl⟩|⟨a,mem,atX⟩
  · obtain ⟨s,ins,pt,full⟩:=faces c ix hm past wires A ready x y k on adj
    exact ⟨_,trace c ix past wires room k s ins,pt,full⟩
  have wd:=done a mem
  have lastRaw:route (n:=n) (d:=d) c past (.inr (.enter (.raw a)))=.spine a.1 0:=by simp [route,info,mem,position]
  have lastGuard:route (n:=n) (d:=d) c past (.inr (.leave (.guard a)))=.spine a.1 0:=by simp [route,info,mem,atLast room]
  have firstGuard:route (n:=n) (d:=d) c past (.inr (.enter (.guard a)))=.spine a.1 (far a true):=by simp [route,info,mem,position]
  rcases atX with ⟨rfl,⟨g,j,w,rfl⟩|⟨i,u,rfl⟩|⟨u,rfl⟩⟩|⟨rfl,i,u,rfl⟩
  · cases y with
    | bank=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at adj
    | port p z=>
      rcases VariableEnds.rawEnds c ix hm adj.symm with ⟨i,rfl⟩|⟨i,rfl⟩|rfl
      · exact ⟨.inr (.coordinate a.1 i),by simp [contacts],⟨z,rfl,rfl⟩,coords a.1 i⟩
      · apply reachesHeld c ix hm past wires A _ (.hub a.1) _ (by simp [contacts])
        simp [frozen,portCell,endpoint,mem]
      · apply reachesHeld c ix hm past wires A _ (.hub a.1) _ (by simp [contacts])
        simp [frozen,portCell,endpoint,mem]
  · cases y with
    | port=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at adj
    | bank f j w=>
      have hit:=VariableEnds.hits c ix hm (.full (.raw a) i) u f j w (a,false) rfl adj
      cases f with
      | raw x b g=>
        have eq:(x,b)=a:=congrArg Prod.fst (Option.some.inj hit)
        subst a
        apply reachesHeld c ix hm past wires A _ (.hub x) _ (by simp [contacts])
        simp [frozen,bankCell,mem]
      | ordinary k g=>
        obtain rfl:k=.enter (.raw a):=by rcases VariableEnds.which c hit with ⟨_,t⟩|⟨t,_⟩;exact t;contradiction
        apply reachesHeld c ix hm past wires A _ (.spine a.1 0) _ (by simp [contacts])
        simp [frozen,bankCell,enabled,wd.1,lastRaw]
  · cases y with
    | port=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at adj
    | bank f j w=>cases f with
      | raw y b g=>
        rcases VariableEnds.rawEnds c ix hm adj with ⟨i,eq⟩|⟨i,eq⟩|eq
        · contradiction
        · cases Place.signal.inj eq
        · obtain ⟨ex,eb⟩:=Name.guard.inj (Place.signal.inj eq)
          have atom:a=(y,b):=Prod.ext ex eb
          subst a
          apply reachesHeld c ix hm past wires A _ (.hub y) _ (by simp [contacts])
          simp [frozen,bankCell,mem]
      | ordinary k g=>
        obtain ⟨n,eq,ends⟩:=WireBanks.fromPort (plan c ix) hm adj
        obtain rfl:=Place.signal.inj eq
        obtain rfl:k=.leave (.guard a):=VariableHubs.guardAt c ix hm a.1 a.2 k ends
        apply reachesHeld c ix hm past wires A _ (.spine a.1 0) _ (by simp [contacts])
        simp [frozen,bankCell,enabled,wd.2.1,lastGuard]
  · cases y with
    | port=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at adj
    | bank f j w=>
      have hit:=VariableEnds.hits c ix hm (.full (.entry a) i) u f j w (a,true) rfl adj
      cases f with
      | raw x b g=>simp [VariableEnds.family] at hit
      | ordinary k g=>
        obtain ⟨_,e⟩:=(VariableEnds.which c hit).resolve_left (by simp)
        rcases e with rfl|rfl
        · apply reachesHeld c ix hm past wires A _ (.spine a.1 (far a true)) _ (by simp [contacts])
          simp [frozen,bankCell,enabled,wd.2.1,firstGuard]
        · apply reachesHeld c ix hm past wires A _ (.wire (.inr (.leave (.entry a)))) _ (by simp [contacts])
          simp [frozen,bankCell,enabled,wd.2.2,route,info]

end Lax552819Proofs.VariableHistory
