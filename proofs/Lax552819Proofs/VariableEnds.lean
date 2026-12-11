import Lax552819Proofs.InterleavedDelivery
import Lax552819.VariableEnds
import Lax552819Proofs.RawRoutes
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.VariableEnds
open Lax552819 PortProgram PortPhysical PortPaths PortForward PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips
open Lax552819.PortWindows Lax552819.WireBanks Lax228581.TwinWidth
open Lax552819.VariableEnds Lax552819.InterleavedDelivery
section Network
variable {X : Type} {m l v f n d q N:ℕ}
variable [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
def names : Link (Wire c n) (Gate c) d→Option (Atom X l×Bool)
  | .enter (.raw a)=>some (a,false)
  | .enter (.guard a) | .leave (.entry a)=>some (a,true)
  | _=>none

theorem endpoints (k:Link (Wire c n) (Gate c) d) (s:NName c n d) (a:Atom X l×Bool) (own:portOwner c s=some a)
    (atEnd:(∃i,(net (plan c ix) hm d).input k i=s) ∨ ∃i,(net (plan c ix) hm d).target k i=s) : names c k=some a:=by
  rcases atEnd with ⟨i,rfl⟩|⟨i,rfl⟩
  · cases k with
    | enter w=>cases w <;> simpa [net,plan,start,portOwner,names] using own
    | next|leave|formula=>contradiction
  · cases k with
    | leave w=>
      cases w <;> simp [net,plan,terminal,portOwner] at own <;> simp_all [names]
    | next|enter|formula=>contradiction

abbrev FName (c:Program X m l v f) (n d:ℕ):=Family (Link (Wire c n) (Gate c) d) X l m
def family : FName c n d→Option (Atom X l×Bool)
  | .raw x b _=>some ((x,b),false)
  | .ordinary k _=>names c k

theorem hits (s:NName c n d) (u:Fin q) (f:FName c n d) (j:Fin q) (w:Bits m) (a:Atom X l×Bool)
    (own:portOwner c s=some a)
    (adj:(BankNetwork.graph (system (net (plan c ix) hm d) q) q).Adj (.port (.signal s) u) (.bank f j w)) :
    family c f=some a:=by
  let p:=plan c ix
  cases f with
  | ordinary k g=>
    obtain ⟨s',eq,atEnd⟩:=WireBanks.fromPort p hm adj
    obtain rfl:=Place.signal.inj eq
    exact endpoints c ix hm k s _ own atEnd
  | raw x b g=>
    have h:=(BankNetwork.incidence _ _ _ _ _ _).mp adj
    change reads (role (net p hm d) (.raw x b g) (.signal s)) _ _ _ at h
    dsimp only [role] at h
    split_ifs at h with guard target
    · rw [guard] at own;contradiction
    · obtain ⟨i,eq,_⟩:=target
      subst s
      exact own
    · contradiction

def witness : Palette c ix hm d q→Finset (Atom X l×Bool)
  | .inl (.inr k)=>(names c k).toFinset
  | .inr (.bank f _)=>(family c f).toFinset
  | _=>∅

noncomputable def neighbors (a:Atom X l×Bool) : Finset (Palette c ix hm d q) :=by
  classical
  exact if a.2 then {.inl (.inr (.enter (.guard a.1))),.inl (.inr (.leave (.entry a.1)))}
  else insert (.inl (.inr (.enter (.raw a.1)))) ((Finset.univ:Finset (Fin (groups m)×Bool)).image
    (fun g=>.inr (.bank (.raw a.1.1 a.1.2 g.1) (.inl g.2))))

theorem nearCap (a:Atom X l×Bool) : (neighbors (d:=d) (q:=q) c ix hm a).card ≤ 2*groups m+2:=by
  classical
  unfold neighbors
  split
  · exact (Finset.card_insert_le ..).trans (by simp)
  · apply (Finset.card_insert_le ..).trans
    have b:=Finset.card_image_le (s:=Finset.univ (α:=Fin (groups m)×Bool))
      (f:=fun g=> (Sum.inr (.bank (Family.raw a.1.1 a.1.2 g.1) (.inl g.2)) : Palette c ix hm d q))
    rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at b
    omega

variable (cut:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d) (wires:Finset (Wire c n))
local notation "W" => system (net (plan c ix) hm d) q
local notation "key" => locked (plan c ix) hm wires q cut

private theorem readOwner (pick:X→Fin l) (x:Points (net (plan c ix) hm d) q) (a:Atom X l×Bool)
    (own:localColor c ix hm pick (key x)=some a) :
    ∃s:NName c n d,∃u:Fin q,x=.port (.signal s) u ∧ portOwner c s=some a ∧ a.1.2=pick a.1.1:=by
  cases x with
  | bank f j w=>cases f with
    | raw=>contradiction
    | ordinary k g=>
      by_cases on:enabled wires k=true <;> simp [locked,heldLabel,zone,on,BankNetwork.color,localColor] at own
  | port pos u=>cases pos with
    | coordinate|spare=>contradiction
    | signal s=>
      cases s with
      | full s i=>
        change (portOwner c (.full s i)).bind _=some a at own
        cases h:portOwner c (d:=d) (.full s i) with
        | none=>rw [h] at own;contradiction
        | some b=>
          rw [h] at own;dsimp only [Option.bind] at own
          split at own
          · next yes=>obtain rfl:=Option.some.inj own;exact ⟨_,u,rfl,h,yes⟩
          · contradiction
      | pin|guard=>contradiction
      | relay e t i=>by_cases on:e∈wires <;> simp [locked,heldLabel,zone,on,BankNetwork.color,localColor,portOwner] at own


private theorem bankFree (pick:X→Fin l) (f:FName c n d) (j:Fin q) (w:Bits m) :
    localColor c ix hm pick (key (.bank f j w))=none ∧ witness c ix hm (key (.bank f j w))=(family c f).toFinset:=by
  cases f with
  | raw x b g=>exact ⟨rfl,rfl⟩
  | ordinary k g=>by_cases on:enabled wires k=true <;> simp [locked,heldLabel,zone,on,BankNetwork.color,localColor,witness,family]

theorem witnessCap (v:Palette c ix hm d q) : (witness c ix hm v).card≤1:=by
  cases v with
  | inl h=>cases h with
    | inl r=>exact Nat.zero_le _
    | inr k=>cases eq:names c k <;> simp [witness,eq]
  | inr k=>cases k with
    | port=>exact Nat.zero_le _
    | bank f a=>cases eq:family c f <;> simp [witness,eq]

private theorem which {k:Link (Wire c n) (Gate c) d} {a:Atom X l×Bool} (eq:names c k=some a) :
    (a.2=false ∧ k=.enter (.raw a.1)) ∨
      (a.2=true ∧ (k=.enter (.guard a.1) ∨ k=.leave (.entry a.1))) :=by
  cases k with
  | next|formula=>contradiction
  | enter w|leave w=>cases w <;> simp [names] at eq <;> (subst a;simp)

variable (pick:X→Fin l)
def prepared (pick:X→Fin l) (wires:Finset (Wire c n)) :=
  ∀x,Routes.raw (x,pick x)∈wires ∧ Routes.guard (x,pick x)∈wires ∧ Routes.entry (x,pick x)∈wires

theorem supported (held:prepared c pick wires) (banks:∀x g,q≤cut.group (.raw x (pick x) g))
    (x y : Points (net (plan c ix) hm d) q) (a:Atom X l×Bool)
    (own:localColor c ix hm pick (key x)=some a) (adj:(BankNetwork.graph W q).Adj x y) :
    localColor c ix hm pick (key y)=none ∧ key y∈neighbors c ix hm a:=by
  classical
  obtain ⟨s,u,rfl,atS,pickEq⟩:=readOwner c ix hm cut wires pick x a own
  cases y with
  | port n v=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at adj
  | bank f j w=>
    have selected:=hits c ix hm s u f j w a atS adj
    refine ⟨(bankFree c ix hm cut wires pick f j w).1,?_⟩
    cases f with
    | raw x b g=>
      obtain rfl:((x,b),false)=a:=Option.some.inj selected
      change b=pick x at pickEq
      subst b
      have lt:j.val<cut.group (.raw x (pick x) g):=j.isLt.trans_le (banks x g)
      apply Finset.mem_insert_of_mem
      refine Finset.mem_image.mpr ⟨(g,cut.mask (.raw x (pick x) g) w),Finset.mem_univ _,?_⟩
      simp [locked,heldLabel,zone,BankNetwork.color,lt]
    | ordinary k g=>
      rcases which c selected with ⟨raw,rfl⟩|⟨entry,guard|last⟩
      · have yes:Routes.raw a.1∈wires:=by simpa only [←pickEq,Prod.mk.eta] using (held a.1.1).1
        have on:enabled (d:=d) (J:=Gate c) wires (.enter (.raw a.1))=true:=by simpa [enabled] using yes
        simp [neighbors,raw,locked,heldLabel,zone,on]
      · subst k
        have yes:Routes.guard a.1∈wires:=by simpa only [←pickEq,Prod.mk.eta] using (held a.1.1).2.1
        have on:enabled (d:=d) (J:=Gate c) wires (.enter (.guard a.1))=true:=by simpa [enabled] using yes
        simp [neighbors,entry,locked,heldLabel,zone,on]
      · subst k
        have yes:Routes.entry a.1∈wires:=by simpa only [←pickEq,Prod.mk.eta] using (held a.1.1).2.2
        have on:enabled (d:=d) (J:=Gate c) wires (.leave (.entry a.1))=true:=by simpa [enabled] using yes
        simp [neighbors,entry,locked,heldLabel,zone,on]

theorem touching (x y: Points (net (plan c ix) hm d) q) (a:Atom X l×Bool)
    (own:localColor c ix hm pick (key y)=some a) (edge:(BankNetwork.graph W q).Adj x y) :
    a∈witness c ix hm (key x):=by
  obtain ⟨s,u,rfl,atS,_⟩:=readOwner c ix hm cut wires pick y a own
  cases x with
  | port n v=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at edge
  | bank f j w=>
    have hit:=hits c ix hm s u f j w a atS edge.symm
    rw [(bankFree c ix hm cut wires pick f j w).2,hit]
    exact Finset.mem_singleton_self _

open scoped Classical in
theorem grouped (held:prepared c pick wires) (banks:∀x g,q≤cut.group (.raw x (pick x) g))
    (degree:∀x,(mixed (BankNetwork.graph W q) (bag key x) (parts key)).ncard ≤ m+80) :
    Relation.ReflTransGen (Step (BankNetwork.graph W q) (m+82)) (parts key)
      (parts (SiteCompression.pack (localColor c ix hm pick) ∘ key)):=by
  classical
  apply SiteCompression.compress _ key (localColor c ix hm pick) (neighbors c ix hm) (witness c ix hm)
  · exact supported c ix hm cut wires pick held banks
  · intro x y i _ adj own;exact touching c ix hm cut wires pick x y i own adj
  · intro a;have cap:=nearCap (d:=d) (q:=q) c ix hm a;unfold groups at cap;omega
  · intro x _;have red:=degree x;have more:=witnessCap c ix hm (key x);omega


local notation "joined" => SiteCompression.pack (localColor c ix hm pick) ∘ key

def incident (pick:X→Fin l) : Key₂ c ix hm d q→Finset (Atom X l)
  | .inl (a,false)=>{a}
  | .inr (.inr (.port (.coordinate x _) _))=>{(x,pick x)}
  | .inr (.inr (.port (.signal (.guard x b)) _))=>{(x,b)}
  | _=>∅

noncomputable def rawSupport (a:Atom X l):Finset (Key₂ c ix hm d q):=by
  classical
  exact insert (.inl (a,false)) (insert (.inr (.inr (.port (.signal (.guard a.1 a.2)) none)))
    (Finset.univ.image (fun i:Fin m=>.inr (.inr (.port (.coordinate a.1 i) none)))))

theorem rawCap (a:Atom X l) : (rawSupport (d:=d) (q:=q) c ix hm a).card ≤ m+2:=by
  classical
  unfold rawSupport
  apply (Finset.card_insert_le ..).trans
  apply (Nat.add_le_add_right (Finset.card_insert_le ..) _).trans
  have span:=Finset.card_image_le (s:=(Finset.univ:Finset (Fin m))) (f:=fun i=>
    (Sum.inr (.inr (.port (.coordinate a.1 i) none)):Key₂ c ix hm d q))
  simpa using Nat.add_le_add_right (Nat.add_le_add_right span 1) 1

theorem oneTouch (k:Key₂ c ix hm d q): (incident c ix hm pick k).card≤1:=by
  cases k with
  | inl a=>obtain ⟨b,i⟩:=a;cases i <;> simp [incident]
  | inr k=>cases k with
    | inl h=>exact Nat.zero_le _
    | inr k=>cases k with
      | bank=>exact Nat.zero_le _
      | port p u=>cases p with
        | coordinate=>simp [incident]
        | spare=>exact Nat.zero_le _
        | signal s=>cases s <;> simp [incident]

private theorem rawKey (x:Points (net (plan c ix) hm d) q) (a:Atom X l) (own:rawOf c ix hm pick (joined x)=some a) :
    ∃g j w,x=.bank (.raw a.1 a.2 g) j w ∧ a.2=pick a.1:=by
  cases x with
  | bank f j w=>cases f with
    | raw x b g=>
      change (if b=pick x then some (x,b) else none)=some a at own
      split at own
      · next yes=>obtain rfl:=Option.some.inj own;exact ⟨g,j,w,rfl,yes⟩
      · contradiction
    | ordinary k g=>
      by_cases on:enabled wires k=true <;> simp [locked,heldLabel,zone,on,BankNetwork.color,localColor,rawOf,SiteCompression.pack] at own
  | port n u=>
    have impossible (k:Palette c ix hm d q) (h:∀f j,k≠.inr (.bank f j)) :
        rawOf c ix hm pick (SiteCompression.pack (localColor c ix hm pick) k)=none:=by
      cases k with
      | inl h=>rfl
      | inr k=>cases k with
        | bank f j=>exact (h f j rfl).elim
        | port n u=>cases e:localColor c ix hm pick (.inr (.port n u):Palette c ix hm d q) <;> simp [SiteCompression.pack,e,rawOf]
    have ok:∀f j,key (.port n u)≠.inr (.bank f j):=by
      intro f j
      unfold locked heldLabel;split <;> simp [BankNetwork.color]
    have clash:=(impossible _ ok).symm.trans own
    contradiction

private theorem rawEnds {x:X} {b:Fin l} {g:Fin (groups m)} {j:Fin q} {w:Bits m}
    {s:Position (SignalName X l v f n) X (Gate c) (Wire c n) m l d} {u:Fin ((system (net (plan c ix) hm d) q).size s)}
    (edge:(BankNetwork.graph W q).Adj (.port s u) (.bank (.raw x b g) j w)):
    (∃i,s=.coordinate x i) ∨ (∃i,s=.signal (.full (.raw (x,b)) i)) ∨ s=.signal (.guard x b):=by
  have h:=(BankNetwork.incidence _ _ _ _ _ _).mp edge
  change reads (role _ _ _) _ _ _ at h
  cases s with
  | spare=>contradiction
  | coordinate y i=>
    by_cases eq:x=y
    · subst y;exact .inl ⟨i,rfl⟩
    · simp [role,eq,reads] at h
  | signal n=>
    dsimp only [role] at h
    split_ifs at h with yes hit
    · exact .inr (.inr (congrArg Place.signal yes))
    · obtain ⟨i,eq,_⟩:=hit;exact .inr (.inl ⟨i,congrArg Place.signal eq⟩)
    · contradiction

private theorem keys {x:X} {b:Fin l} (sel:b=pick x)
    (coords:∀y i,1≤cut.take (.coordinate y i)) (guards:∀y,q≤cut.take (.signal (.guard y (pick y)))) :
    (∀i (u:Fin 1),joined (.port (.coordinate x i) u)=.inr (.inr (.port (.coordinate x i) none))) ∧
    (∀i (u:Fin q),joined (.port (.signal (.full (.raw (x,b)) i)) u)=.inl ((x,b),false)) ∧
    ∀u:Fin q,joined (.port (.signal (.guard x b)) u)=.inr (.inr (.port (.signal (.guard x b)) none)):=by
  subst b
  refine ⟨?_,?_,?_⟩
  · intro i u
    have lt:=u.isLt.trans_le (coords x i)
    simp [locked,heldLabel,zone,BankNetwork.color,localColor,SiteCompression.pack,lt] <;> omega
  · intro i u
    simp [locked,heldLabel,zone,BankNetwork.color,localColor,SiteCompression.pack,portOwner]
  · intro u
    have lt:=u.isLt.trans_le (guards x)
    simp [locked,heldLabel,zone,BankNetwork.color,localColor,SiteCompression.pack,portOwner,lt]

private theorem rawChecks (coords:∀x i,1≤cut.take (.coordinate x i)) (guards:∀x,q≤cut.take (.signal (.guard x (pick x))))
    (u v:Points (net (plan c ix) hm d) q) (a:Atom X l) (own:rawOf c ix hm pick (joined u)=some a) (edge:(BankNetwork.graph W q).Adj u v) :
    rawOf c ix hm pick (joined v)=none ∧ (joined v∈rawSupport c ix hm a ∧ a∈incident c ix hm pick (joined v)):=by
  classical
  obtain ⟨g,j,w,rfl,sel⟩:=rawKey c ix hm cut wires pick u a own
  have names:=keys c ix hm cut wires pick sel coords guards
  cases v with
  | bank f j w=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at edge
  | port s u=>
    rcases rawEnds c ix hm edge.symm with ⟨i,rfl⟩|⟨i,rfl⟩|rfl
    · rw [names.1 i u]
      refine ⟨rfl,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))),?_⟩
      simpa [incident,Prod.ext_iff] using sel
    · rw [names.2.1 i u]
      exact ⟨rfl,Finset.mem_insert_self ..,Finset.mem_singleton_self _⟩
    · rw [names.2.2 u]
      exact ⟨rfl,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),Finset.mem_singleton_self _⟩

open scoped Classical in
theorem rawBanks (coords:∀x i,1≤cut.take (.coordinate x i)) (guards:∀x,q≤cut.take (.signal (.guard x (pick x))))
    (degree:∀x,(mixed (BankNetwork.graph W q) (bag joined x) (parts joined)).ncard ≤ m+83) :
    Relation.ReflTransGen (Step (BankNetwork.graph W q) (m+85)) (parts joined)
      (parts (SiteCompression.pack (rawOf c ix hm pick) ∘ joined)):=by
  classical
  apply SiteCompression.compress _ joined (rawOf c ix hm pick) (rawSupport c ix hm) (incident c ix hm pick)
  · intro u v a own adj;have check:=rawChecks c ix hm cut wires pick coords guards u v a own adj;exact ⟨check.1,check.2.1⟩
  · intro u v a _ adj own;exact (rawChecks c ix hm cut wires pick coords guards v u a own adj.symm).2.2
  · intro a;have cap:=rawCap (d:=d) (q:=q) c ix hm a;omega
  · intro x _;have red:=degree x;have more:=oneTouch c ix hm pick (joined x);omega

open Lax552819.RawRoutes Lax552819.InterleavedDelivery
open Lax552819.SerialDelivery Lax552819.InterleavedDelivery

private theorem finishedBefore (old:X→Fin l) (z:Delivery (plan c ix) hm d q old) (w:Wire c n)
    (live:Live (d:=d) (plan c ix) old (.inl ((plan c ix).stop w))) :
    w∈delivered (plan c ix) hm d q old z z.cutoff:=by
  classical
  let b:=(plan c ix).stop w
  have avail:0<slots b:=by cases b <;> first | exact hm | exact Nat.zero_lt_one
  let i:Fin (slots b):=⟨0,avail⟩
  have fact (b':Sink (SignalName X l v f n) X (Gate c) m l) (t:Fin (slots b')) : site (E:=Wire c n) (terminal d b' t)=Sum.inl b':=by cases b' <;> rfl
  have atCore:=fact b i
  have was:=(z.liveEnd _ _ atCore).mpr live
  rw [z.atTerminal b live i] at was
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,live,was⟩

theorem readySet (old fresh:X→Fin l) (z:Delivery (plan c ix) hm d q old) (out:Live (d:=d) (plan c ix) old (Full .output)) :
    prepared c fresh (delivered (plan c ix) hm d q old z z.cutoff∪RawRoutes.freshW c fresh):=by
  intro x
  have g:=PortForward.guard (d:=d) old c ix out x (fresh x)
  have e:=PortForward.entry (d:=d) old c ix out (x,fresh x)
  exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)),
    Finset.mem_union_left _ (finishedBefore c ix hm old z (.guard (x,fresh x)) g),
    Finset.mem_union_left _ (finishedBefore c ix hm old z (.entry (x,fresh x)) e)⟩

private theorem rebound {V:Type} [DecidableEq V] {H:SimpleGraph V} {P Q:Blocks V} {b d:ℕ} (le:b≤d)
    (run:Relation.ReflTransGen (Step H b) P Q): Relation.ReflTransGen (Step H d) P Q:=
  Relation.ReflTransGen.mono (fun U V (s:Step H b U V)=>show Step H d U V from ⟨s.1,fun a ha=>(s.2 a ha).trans le⟩) _ _ run

theorem changeInstances {V K:Type} {V₁ V₂:Fintype V} {D₁ D₂:DecidableEq V} {K₁ K₂:DecidableEq K}
    (H:SimpleGraph V) (b:ℕ) (f:V→K)
    (run:Relation.ReflTransGen (@Step V D₁ H b) (@singletonPartition V V₁ D₁) (@parts V K V₁ D₁ K₁ f)):
    Relation.ReflTransGen (@Step V D₂ H b) (@singletonPartition V V₂ D₂) (@parts V K V₂ D₂ K₂ f):=by
  obtain rfl:V₁=V₂:=Subsingleton.elim _ _
  obtain rfl:D₁=D₂:=Subsingleton.elim _ _
  obtain rfl:K₁=K₂:=Subsingleton.elim _ _
  exact run

variable (num:PortProgram.V c n d q≃Fin N)
open scoped Classical in
theorem assemble (prior:RawRoutes.atCut (plan c ix) hm wires num cut) (held:prepared c pick wires)
    (banks:∀x g,q≤cut.group (.raw x (pick x) g)) (coords:∀x i,1≤cut.take (.coordinate x i))
    (guards:∀x,q≤cut.take (.signal (.guard x (pick x)))) :
    Relation.ReflTransGen (Step ((PortPhysical.graph (net (plan c ix) hm d) num).edges.comap ((equiv (net (plan c ix) hm d)).trans num)) (m+85))
      (singletonPartition _) (parts (complete c ix hm cut wires pick)):=by
  classical
  unfold RawRoutes.atCut at prior
  rw [Lax552819.BankModel.numbered] at prior ⊢
  let H:=BankNetwork.graph W q
  have first:Relation.ReflTransGen (Step H (m+79)) (singletonPartition _) (parts key):=changeInstances H _ key prior
  have base (x:Points (net (plan c ix) hm d) q):(mixed H (bag key x) (parts key)).ncard≤m+80:=by
    have rank:=WireBanks.endDegree H first _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    exact (WireBanks.mass (G:=H) (C:=bag key x) (P:=parts key)).trans (by omega)
  have stage:Relation.ReflTransGen (Step H (m+82)) (singletonPartition _) (parts joined):=
    (rebound (by omega) first).trans (grouped c ix hm cut wires pick held banks base)
  have middle (x:Points (net (plan c ix) hm d) q):(mixed H (bag joined x) (parts joined)).ncard≤m+83:=by
    have rank:=WireBanks.endDegree H stage _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    exact (WireBanks.mass (G:=H) (C:=bag joined x) (P:=parts joined)).trans (by omega)
  exact (rebound (by omega) stage).trans (rawBanks c ix hm cut wires pick coords guards middle)

theorem realize (old:X→Fin l) (seen:Reached c ix hm num old) (out:Live (d:=d) (plan c ix) old (Full .output)) : Initial c ix hm num old:=by
  classical
  obtain ⟨z,all⟩:=seen
  refine ⟨z,fun fresh=>?_⟩
  obtain ⟨A,mon,_,activated,chain⟩:=all fresh
  refine ⟨A,fun x=>(activated x).2.2.1,?_⟩
  let past:=delivered (plan c ix) hm d q old z z.cutoff∪freshW c fresh
  have guards (x:X):q≤A.take (.signal (.guard x (fresh x))):=by
    have arrived:=PortForward.guard (d:=d) old c ix out x (fresh x)
    have early:=(z.liveEnd (.guard x (fresh x)) _ rfl).mpr arrived
    exact (show q≤(atTime z.schedule q z.cutoff).take (.signal (.guard x (fresh x))) by simp only [atTime,if_pos early,le_refl]).trans (mon _)
  exact assemble c ix hm A past fresh num chain (readySet c ix hm old fresh z out) (fun x g=>((activated x).2.1 g).symm.le)
    (fun x i=>(z.coordinates x i).trans (mon _)) guards

end Network

section Forest
open PortAssembly ProjectionGames
variable {g:Game} {m L d N : ℕ} (o:Order g m L) (hm:2≤m) (num:Vertices o d (2^m)≃Fin N)

/--
---
conclusion: Lax552819.VariableEnds.perfect
---
A released raw output touches its grouped bank and the first link of its local wire. The guard entry touches only the compressed distribution and guard links. Hence their ports can be grouped. The raw bank now meets at most the $m$ singleton coordinates, its grouped output and its ready private guard. A coordinate is affected by only 1 new bank block in this phase. Apply binary interpolation to these two coarsenings and append them to the verified contraction through the occurrence-chain input.
-/
theorem perfect (yes:Perfect g) : ∃pick:Var g L→Fin (L+1),
    Initial (program o) o.atoms (by omega) num pick ∧ ∀u∈frontier o d,Live (forestPlan o) pick u :=by
  classical
  obtain ⟨old,seen,front⟩:=Lax552819.RawRoutes.perfect o hm num yes
  have out:Live (d:=d) (forestPlan o) old (Full .output):=front _ (Finset.mem_insert_self ..)
  exact ⟨old,realize (program o) o.atoms (by omega) num old seen out,front⟩
end Forest
end Lax552819Proofs.VariableEnds

