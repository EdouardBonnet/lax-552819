import Lax552819Proofs.PortWindows
import Lax552819Proofs.SerialDelivery
import Lax552819.InterleavedDelivery
import Lax552819Proofs.InterleavedDelivery.HoldChain

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.InterleavedDelivery
open Lax552819 PortPaths PortPhysical PortIncidence PortEvents BankModel BankNetwork ContractionStages GridStrips
open Lax228581.TwinWidth Lax552819.PortWindows Lax552819.WireBanks
open Lax552819Proofs.RelayCompression Lax552819Proofs.WireBanks
section Network
variable {S X J E : Type} {m l d q N : ℕ}
variable [DecidableEq E] [DecidableEq S] [DecidableEq X] [DecidableEq J]
variable [Fintype E] [Fintype J] [Fintype X] [Fintype S]
variable (p : Plan S X J E m l) (hm : 0<m)
abbrev BaseKey (p : Plan S X J E m l) (hm : 0<m) (d q : ℕ):=
  Key (Position S X J E m l d) (Family (Link E J d) X l m) m q (system (net p hm d) q).size
def owner (p : Plan S X J E m l) (hm : 0<m) : BaseKey p hm d q→Option (Held E J d)
  | .port (.signal (.relay e t _)) _=>some (.inl (e,t))
  | .bank (.ordinary k _) _=>some (.inr k)
  | _=>none
def selected (w : Finset E) : Held E J d→Bool
  | .inl z=>decide (z.1∈w)
  | .inr k=>enabled w k

def tag (w : Finset E) (k : BaseKey p hm d q) := (owner p hm k).bind fun z=>if selected w z then some z else none
variable (cut : NetworkCut S X J E m l d)
theorem colorTag (w : Finset E) (v : Points (net p hm d) q) :
    zone p hm w v=tag p hm w (BankNetwork.color (system (net p hm d) q) cut v):=by
  cases v with
  | port n u=>cases n with
    | coordinate | spare=>rfl
    | signal n=>cases n <;> first | rfl | simp [zone,tag,selected,owner,BankNetwork.color]
  | bank f j a=>cases f <;> rfl

theorem baseUniform (w : Finset E) : HoldChain.uniform (zone (q:=q) p hm w) (parts (BankNetwork.color (system (net p hm d) q) cut)):=by
  intro C hC x hx y hy
  obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hC
  rw [colorTag p hm cut w x,colorTag p hm cut w y]
  exact congrArg _ ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)

def encode (w : Finset E) (k : BaseKey p hm d q) : Link E J d ⊕ (Row E d ⊕ BaseKey p hm d q):=
  match tag p hm w k with
  | some (.inl z)=>.inr (.inl z)
  | some (.inr i)=>.inl i
  | none=>.inr (.inr k)

private theorem encoded (w : Finset E) (v:Points (net p hm d) q) :
    combined p hm cut w q v=encode p hm w (BankNetwork.color _ cut v):=by
  cases v with
  | port n u=>cases n with
    | coordinate | spare=>rfl
    | signal n=>cases n with
      | full | pin | guard=>rfl
      | relay e t i=>by_cases mem:e∈w <;> simp [combined,fine,keyAt,BankNetwork.color,SiteCompression.pack,
          SiteCompression.zoneAt,atRow,rowsFor,bankZone,encode,tag,owner,selected,mem]
  | bank f j a=>cases f with
    | raw=>rfl
    | ordinary k g=>by_cases on:enabled w k=true <;> simp [combined,fine,keyAt,BankNetwork.color,SiteCompression.pack,
        SiteCompression.zoneAt,atRow,bankZone,encode,tag,owner,selected,on]

theorem newUniform (old new : Finset E) : HoldChain.uniform (zone (q:=q) p hm old) (parts (combined p hm cut new q)):=by
  let W:=system (net p hm d) q
  let read : Link E J d ⊕ (Row E d ⊕ BaseKey p hm d q)→Option (Held E J d)
    | .inl k=>if selected old (.inr k) then some (.inr k) else none
    | .inr (.inl z)=>if selected old (Sum.inl z : Held E J d) then some (.inl z) else none
    | .inr (.inr k)=>tag p hm old k
  have factor (k:BaseKey p hm d q) : read (encode p hm new k)=tag p hm old k:=by
    cases orig:owner p hm k with
    | none=>simp [encode,tag,orig,read]
    | some z=>
      cases z with
      | inl z=>cases h:selected new (Sum.inl z : Held E J d) <;> simp [encode,tag,orig,h,read]
      | inr i=>cases h:selected new (Sum.inr i : Held E J d) <;> simp [encode,tag,orig,h,read]
  intro B hB x hx y hy
  obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hB
  have eq:=(Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  rw [encoded p hm cut new x,encoded p hm cut new y] at eq
  rw [colorTag p hm cut old x,colorTag p hm cut old y,←factor,←factor,eq]

private theorem seenUnion (a b : Finset E) (z : Held E J d) :
    selected (a∪b) z=(selected a z || selected b z):=by
  cases z with
  | inl z=>simp [selected]
  | inr k=>cases k <;> simp [selected,enabled]

def canonical (p : Plan S X J E m l) (hm : 0<m) :
    Held E J d ⊕ (Link E J d ⊕ (Row E d ⊕ BaseKey p hm d q))→ Held E J d ⊕ BaseKey p hm d q
  | .inl z=>.inl z
  | .inr (.inl k)=>.inl (.inr k)
  | .inr (.inr (.inl z))=>.inl (.inl z)
  | .inr (.inr (.inr k))=>.inr k

def priority (p : Plan S X J E m l) (hm : 0<m) (old : Finset E) :
    Held E J d ⊕ BaseKey p hm d q→Held E J d ⊕ (Link E J d ⊕ (Row E d ⊕ BaseKey p hm d q))
  | .inr k=>.inr (.inr (.inr k))
  | .inl z=>if selected old z then .inl z else match z with | .inl v=>.inr (.inr (.inl v)) | .inr k=>.inr (.inl k)

theorem after (old new : Finset E) :
    HoldChain.keep (zone (q:=q) p hm old) (parts (combined p hm cut new q))=
      parts (locked p hm (old∪new) q cut):=by
  rw [HoldChain.represents _ _ (newUniform p hm cut old new)]
  let a:=heldLabel (zone (q:=q) p hm old) (combined p hm cut new q)
  let b:=locked p hm (old∪new) q cut
  have keyMaps (k:BaseKey p hm d q) :
      canonical p hm (heldLabel (tag p hm old) (encode p hm new) k)=heldLabel (tag p hm (old∪new)) id k ∧
      priority p hm old (heldLabel (tag p hm (old∪new)) id k)=heldLabel (tag p hm old) (encode p hm new) k:=by
    cases orig:owner p hm k with
    | none=>simp [encode,tag,canonical,priority,heldLabel,orig]
    | some z=>
      cases z with
      | inl z=>cases h:selected old (Sum.inl z : Held E J d) <;> cases n:selected new (Sum.inl z : Held E J d) <;>
        simp [encode,tag,canonical,priority,heldLabel,orig,seenUnion,h,n]
      | inr i=>cases h:selected old (Sum.inr i : Held E J d) <;> cases n:selected new (Sum.inr i : Held E J d) <;>
        simp [encode,tag,canonical,priority,heldLabel,orig,seenUnion,h,n]
  have both (x:Points (net p hm d) q):canonical p hm (a x)=b x ∧ priority p hm old (b x)=a x:=by
    simp only [a,b,locked,heldLabel,encoded,colorTag p hm cut old x,colorTag p hm cut (old∪new) x]
    exact keyMaps _
  apply Finset.image_congr
  intro x _;ext y
  simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun eq=>(both y).1.symm.trans ((congrArg _ eq).trans (both x).1),
    fun eq=>(both y).2.symm.trans ((congrArg _ eq).trans (both x).2)⟩

private theorem onRow (w : Finset E) {e : E} {j : Fin (d+1)} {k : Link E J d} (h:(e,j)∈rows k) :
    enabled w k=true ↔ e∈w:=by
  rcases touching k (e,j) h with rfl|rfl
  · induction j using Fin.cases with
    | zero=>simp [RelayCompression.incoming,enabled]
    | succ i=>simp [RelayCompression.incoming,enabled]
  · induction j using Fin.lastCases with
    | last=>simp [outgoing,enabled]
    | cast i=>simp [outgoing,enabled]

private theorem classified {e : E} {j : Fin (d+1)} {i : Fin m} {u : Fin q} {f : Family (Link E J d) X l m} {b : Fin q} {a : Bits m}
    (adj:(BankNetwork.graph (system (net p hm d) q) q).Adj (.port (.signal (.relay e j i)) u) (.bank f b a)) :
    ∃k g,f=.ordinary k g ∧ (e,j)∈rows k:=by
  have h:=(BankNetwork.incidence _ _ _ _ _ _).mp adj
  apply RelayCompression.ends p hm (i:=i)
  intro eq
  change reads (role _ _ _) _ _ _ at h
  simp [eq,reads] at h

private theorem corePort {n : Position S X J E m l d} {u : Fin ((system (net p hm d) q).size n)} (old : Finset E)
    {y : Points (net p hm d) q} {z : Held E J d} (free : zone p hm old (.port n u)=none) (held : zone p hm old y=some z)
    (adj : (BankNetwork.graph (system (net p hm d) q) q).Adj (.port n u) y) (new : Finset E) :
    atRow (rowsFor d new) n=none:=by
  cases n with
  | coordinate | spare=>rfl
  | signal n=>cases n with
    | full | guard | pin=>rfl
    | relay e j i=>
      cases y with
      | port p v=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at adj
      | bank f b a=>
        obtain ⟨k,g,rfl,near⟩:=classified p hm adj
        change (if enabled old k then some (.inr k) else none)=some z at held
        split at held
        · next yes=>have mem:=(onRow old near).mp yes;simp [zone,mem] at free
        · contradiction

private theorem keptBoundary (old new : Finset E) (x y : Points (net p hm d) q) (z : Held E J d)
    (no : zone p hm old x=none) (yes : zone p hm old y=some z)
    (adj : (BankNetwork.graph (system (net p hm d) q) q).Adj x y) :
    bag (combined p hm cut new q) x=bag (BankNetwork.color (system (net p hm d) q) cut) x:=by
  cases x with
  | port n u=>
    have free:=corePort p hm old no yes adj new
    rw [show bag (combined p hm cut new q) (.port n u)=bag (fine p hm cut new q) (.port n u) from
      SiteCompression.ungrouped _ _ _ (WireBanks.portFree p hm cut new n u)]
    exact SiteCompression.ungrouped _ _ _ free
  | bank f j a=>
    cases y with
    | bank _ _ _=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at adj
    | port n u=>cases n with
      | spare | coordinate=>contradiction
      | signal n=>cases n with
        | full | pin | guard=>contradiction
        | relay e t i=>
          change (if e∈old then some (.inl (e,t)) else none)=some z at yes
          split at yes
          · next mem=>
            obtain ⟨k,g,rfl,near⟩:=classified p hm adj.symm
            have on:=(onRow old near).mpr mem
            simp [zone,on] at no
          · contradiction

theorem add (bounded : Bounded p) (old new : Finset E) (ready : Needs p hm old q cut) {b : ℕ}
    (run:Relation.ReflTransGen (Step (BankNetwork.graph (system (net p hm d) q) q) b)
      (parts (BankNetwork.color (system (net p hm d) q) cut)) (parts (combined p hm cut new q))) :
    Relation.ReflTransGen (Step (BankNetwork.graph (system (net p hm d) q) q) (max (b+5) (m+1)))
      (parts (locked p hm old q cut)) (parts (locked p hm (old∪new) q cut)):=by
  classical
  let W:=system (net p hm d) q
  let G:=BankNetwork.graph W q
  let F:=zone (q:=q) (d:=d) p hm old
  let base:=BankNetwork.color (q:=q) W cut
  let newer:=combined p hm cut new q
  have first:=HoldChain.represents F base (baseUniform p hm cut old)
  change HoldChain.keep F (parts base)=parts (locked p hm old q cut) at first
  rw [←first,←after p hm cut old new]
  apply HoldChain.protect F G b 5 (m+1) (GridStrips.partition_parts base) (GridStrips.partition_parts newer) (newUniform p hm cut old new) _ _ _ run
  · intro C hc free
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hc
    refine ⟨PortWindows.extra p hm bounded (base x),PortWindows.extraCap p hm bounded _,?_⟩
    intro u hu v i e own
    have eq:base u=base x:=(Finset.mem_filter.mp hu).2
    exact eq ▸ PortWindows.entering p hm old bounded cut u v i (free u hu) own e
  · intro i
    refine ⟨(PortWindows.caps p i).image (PortWindows.interpret p hm old q),Finset.card_image_le.trans (PortWindows.cap p hm i),?_⟩
    intro x y own adj C hc yc
    rw [first] at hc
    obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hc
    obtain ⟨a,mem,eq⟩:=PortWindows.adjacent p hm old cut ready x y i own adj
    have same:locked p hm old q cut y=locked p hm old q cut v:=(Finset.mem_filter.mp yc).2
    have bags:bag (locked p hm old q cut) y=bag (locked p hm old q cut) v:=by
      ext u;simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and,same]
    exact Finset.mem_image.mpr ⟨a,mem,eq.symm.trans bags⟩
  · intro x y i free own adj C hc mem
    obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hc
    have eq:base x=base v:=(Finset.mem_filter.mp mem).2
    have same:bag base x=bag base v:=by ext u;simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and,eq]
    exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,(keptBoundary p hm cut old new x y i free own adj).trans same⟩

theorem switch (bounded : Bounded p) (hq : 0<q)
    (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d≃Fin N)
    (t : Times (Position S X J E m l d) (Family (Link E J d) X l m) m) (k : ℕ)
    (order : Ordered (system (net p hm d) q) t q k) (pick : X→Fin l) (one : Selected (atTime t q k) pick)
    (old new : Finset E) (before : Needs p hm old q (atTime t q k)) (ready : Needs p hm new q (atTime t q k))
    (banks : ∀e:Link E J d,enabled new e=true → ∀g,t.bank (.ordinary e g)<k) :
    Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)) (m+79))
      (parts (locked p hm old q (atTime t q k))) (parts (locked p hm (old∪new) q (atTime t q k))):=by
  classical
  let D:=net p hm d
  let W:=system D q
  let cut:=atTime t q k
  have oper (z : Row E d) (hz:z∈rowsFor d new) (e : Link E J d) (inc:e=RelayCompression.incoming z ∨ e=outgoing z)
      (g:Fin (groups m)) : t.bank (.ordinary e g)<k:=by
    obtain ⟨w,j⟩:=z
    have mem:w∈new:=(Finset.mem_product.mp hz).1
    apply banks
    rcases inc with rfl|rfl
    · induction j using Fin.cases with
      | zero=>simpa [RelayCompression.incoming,enabled] using mem
      | succ i=>simpa [RelayCompression.incoming,enabled] using mem
    · induction j using Fin.lastCases with
      | last=>simpa [outgoing,enabled] using mem
      | cast i=>simpa [outgoing,enabled] using mem
  have prior:=RelayCompression.timed p hm bounded hq num t k order pick one (rowsFor d new) oper
  have rows:=RelayCompression.compress p hm bounded num cut (RelayCompression.known t q k W order) pick one
      (rowsFor d new) (fun z hz e inc g=>by simp [cut,atTime,oper z hz e inc g])
  rw [Lax552819.BankModel.numbered] at prior rows ⊢
  have links:=WireBanks.collapse p hm cut new hq bounded ready prior
  have phase:=Relation.ReflTransGen.mono (fun A B (s:Step (BankNetwork.graph W q) (m+67) A B)=>
    show Step _ (m+74) A B from ⟨s.1,fun C hC=>(s.2 C hC).trans (by omega)⟩) _ _ rows
  have total:=add p hm cut bounded old new before (phase.trans links)
  simpa only [show max (m+74+5) (m+1)=m+79 by omega] using total

open Lax552819.PortForward Lax552819.SerialDelivery Lax552819.InterleavedDelivery
theorem bankTime (pick : X→Fin l) (z : Delivery p hm d q pick) (k : ℕ)
    (e : Link E J d) (on : enabled (delivered p hm d q pick z k) e=true) (g : Fin (groups m)) :
    z.schedule.bank (.ordinary e g)<k:=by
  classical
  cases e with
  | formula _=>contradiction
  | enter e=>
    obtain ⟨yes,less⟩ : Live (d:=d) p pick (.inl (p.stop e)) ∧ z.finish (p.stop e)<k:=by simpa [enabled,delivered] using on
    rw [z.firstLink e yes g];exact (z.beforeFinish e 0).trans less
  | next e j=>
    obtain ⟨yes,less⟩ : Live (d:=d) p pick (.inl (p.stop e)) ∧ z.finish (p.stop e)<k:=by simpa [enabled,delivered] using on
    rw [z.nextLink e yes j g];exact (z.beforeFinish e j.succ).trans less
  | leave e=>
    obtain ⟨yes,less⟩ : Live (d:=d) p pick (.inl (p.stop e)) ∧ z.finish (p.stop e)<k:=by simpa [enabled,delivered] using on
    rw [z.atBank e yes g];exact less

theorem portsReady (pick : X→Fin l) (z : Delivery p hm d q pick) (k : ℕ) :
    Needs p hm (delivered p hm d q pick z k) q (atTime z.schedule q k):=by
  classical
  intro e on n endAt
  suffices early:z.schedule.port (.signal n)<k by simp [atTime,early]
  cases e with
  | formula _=>contradiction
  | enter e=>
    obtain ⟨yes,less⟩ : Live (d:=d) p pick (.inl (p.stop e)) ∧ z.finish (p.stop e)<k:=by simpa [enabled,delivered] using on
    rcases endAt with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact (z.atStart e yes i).trans ((z.beforeFinish e 0).trans less)
    · exact (z.atRelay e yes 0 i).trans_lt ((z.beforeFinish e 0).trans less)
  | next e j=>
    obtain ⟨yes,less⟩ : Live (d:=d) p pick (.inl (p.stop e)) ∧ z.finish (p.stop e)<k:=by simpa [enabled,delivered] using on
    rcases endAt with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact (z.atRelay e yes j.castSucc i).trans_lt ((z.beforeFinish e j.castSucc).trans less)
    · exact (z.atRelay e yes j.succ i).trans_lt ((z.beforeFinish e j.succ).trans less)
  | leave e=>
    obtain ⟨yes,less⟩ : Live (d:=d) p pick (.inl (p.stop e)) ∧ z.finish (p.stop e)<k:=by simpa [enabled,delivered] using on
    rcases endAt with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact (z.atRelay e yes (Fin.last d) i).trans_lt ((z.beforeFinish e _).trans less)
    · exact (z.atTerminal (p.stop e) yes i).trans_lt less

theorem increasing (pick : X→Fin l) (z : Delivery p hm d q pick) {k t : ℕ} (h:k≤t) :
    delivered p hm d q pick z k⊆delivered p hm d q pick z t:=by
  classical
  intro e mem
  obtain ⟨top,act,less⟩:=Finset.mem_filter.mp mem
  exact Finset.mem_filter.mpr ⟨top,act,less.trans_le h⟩

theorem oneRound (bounded : Bounded p) (hq : 0<q)
    (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d≃Fin N)
    (pick : X→Fin l) (z : Delivery p hm d q pick) (k : ℕ) (hk:k<z.cutoff) :
    let H:=(PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)
    let wires:=delivered p hm d q pick z
    let state (active : Finset E) (time : ℕ):=parts (locked p hm active q (atTime z.schedule q time))
    Relation.ReflTransGen (Step H (m+70)) (state (wires k) k) (state (wires k) (k+1)) ∧
      Relation.ReflTransGen (Step H (m+79)) (state (wires k) (k+1)) (state (wires (k+1)) (k+1)) :=by
  classical
  let D:=net p hm d
  let t:=z.schedule
  let H:=(PortPhysical.graph D num).edges.comap ((equiv D).trans num)
  let wires:=delivered p hm d q pick z
  have old:=portsReady p hm pick z k
  have next:=PortWindows.tick p hm (wires k) bounded t z.cutoff k (by omega) z.ordered pick z.selected old
  rw [←Lax552819.BankModel.numbered D num] at next
  have order:Ordered (system D q) t q (k+1):=⟨z.ordered.size,z.ordered.target,
    fun e n i role before=>z.ordered.source e n i role (before.trans_le hk)⟩
  have one:Selected (atTime t q (k+1)) pick:=by
    intro x b g on
    apply z.selected x b g
    by_cases early:t.bank (.raw x b g)<k+1
    · change 0<(if t.bank (.raw x b g)<z.cutoff then q else 0)
      rw [if_pos (early.trans_le hk)];exact hq
    · simp only [atTime,if_neg early,Nat.lt_irrefl] at on
  have prepared:Needs p hm (wires k) q (atTime t q (k+1)):=by
    intro e on n adj
    have orig:=old e on n adj
    change q≤(if t.port (.signal n)<k then q else 0) at orig
    change q≤(if t.port (.signal n)<k+1 then q else 0)
    split_ifs at * <;> omega
  have attach:=switch p hm bounded hq num t (k+1) order pick one (wires k) (wires (k+1))
    prepared (portsReady p hm pick z (k+1)) (bankTime p hm pick z (k+1))
  rw [Finset.union_eq_right.mpr (increasing p hm pick z (Nat.le_succ k))] at attach
  exact ⟨next,attach⟩

theorem staged (bounded : Bounded p) (hq : 0<q)
    (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d≃Fin N)
    (pick : X→Fin l) (z : Delivery p hm d q pick) (k : ℕ) (hk:k≤z.cutoff) :
    Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)) (m+79))
      (singletonPartition _) (parts (locked p hm (delivered p hm d q pick z k) q (atTime z.schedule q k))) :=by
  classical
  let D:=net p hm d
  let t:=z.schedule
  let H:=(PortPhysical.graph D num).edges.comap ((equiv D).trans num)
  let wires:=delivered p hm d q pick z
  change Relation.ReflTransGen (Step H (m+79)) (singletonPartition _) (parts (locked p hm (wires k) q (atTime t q k)))
  induction k with
  | zero=>
    have nothing:wires 0=∅:=by ext e;simp [wires,delivered]
    rw [nothing]
    have eq (v : Points D q) : locked p hm ∅ q (atTime t q 0) v =Sum.inr (BankNetwork.color (system D q) (atTime t q 0) v):=by
      change heldLabel _ _ v=_
      have none:zone p hm (∅:Finset E) v=none:=by
        cases v with
        | port n u=>cases n with
          | coordinate | spare=>rfl
          | signal n=>cases n <;> simp [zone]
        | bank f j a=>cases f with
          | raw _ _ _=>rfl
          | ordinary e g=>cases e <;> simp [zone,enabled]
      simp [heldLabel,none,D]
    have equal:parts (locked p hm ∅ q (atTime t q 0))=parts (BankNetwork.color (system D q) (atTime t q 0)):=by
      apply Finset.image_congr;intro x _;ext y;simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and,eq,Sum.inr.injEq]
    rw [equal,PortIncidence.zeroParts]
  | succ k ih=>
    have first:=ih (by omega)
    have phases:=oneRound p hm bounded hq num pick z k (by omega)
    have tick:=Relation.ReflTransGen.mono (fun A B (s:Step H (m+70) A B)=>show Step H (m+79) A B from
      ⟨s.1,fun C hC=>(s.2 C hC).trans (by omega)⟩) _ _ phases.1
    exact (first.trans tick).trans phases.2

end Network

section Forest
open Lax552819.PortForward Lax552819.SerialDelivery Lax552819.InterleavedDelivery
open PortAssembly ProjectionGames PortProgram
variable {g : Game} {m L d N : ℕ} (o : Order g m L) (hm : 2≤m) (num : Vertices o d (2^m)≃Fin N)
/--
---
conclusion: Lax552819.InterleavedDelivery.perfect
---
Use the serial timetable and freeze the interior blocks of every wire that has already reached its destination. At a deadline all endpoint ports and incident banks of a newly finished wire are ready. Its relay rows and link banks can therefore be merged in binary steps. Transport these steps through the older frozen blocks. Only core ports meet the frozen boundary, and each such port gains at most 5 contacts. The resulting partition holds exactly the union of the earlier and the newly delivered wires. Induction over the deadlines gives the stated prefixes on the same timetable.
-/
theorem perfect (yes : Perfect g) : ∃pick : Var g L→Fin (L+1),
    Run (forestPlan o) (by omega) num pick ∧
    (∀z∈frontier o d,Live (forestPlan o) pick z) ∧
    (∀x b,Lax552819.RelayCompression.Delivered (forestPlan o) d pick (.guard (x,b))) ∧
    (∀x,Lax552819.RelayCompression.Delivered (forestPlan o) d pick (.raw (x,pick x))) :=by
  classical
  obtain ⟨pick,_,facts⟩:=Lax552819.RelayCompression.perfect o (by omega) num yes
  have degree:=Lax552819.PortIncidence.program_bounded (program o) o.atoms (PortParents.forest_edges o)
  obtain ⟨z,_⟩:=SerialDelivery.execute (forestPlan o) hm (Nat.two_pow_pos _) degree num pick
  exact ⟨pick,⟨z,staged (forestPlan o) (by omega) degree (Nat.two_pow_pos _) num pick z,
    oneRound (forestPlan o) (by omega) degree (Nat.two_pow_pos _) num pick z⟩,facts⟩

end Forest
end Lax552819Proofs.InterleavedDelivery
