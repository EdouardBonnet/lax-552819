import Lax552819.WireBanks
import Lax552819Proofs.RelayCompression

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.WireBanks
open Lax552819 PortPaths PortPhysical PortIncidence PortEvents BankModel BankNetwork ContractionStages GridStrips
open Lax552819.WireBanks Lax228581.TwinWidth Lax552819.RelayCompression Lax552819Proofs.RelayCompression
variable {S X J E : Type} {m l d q N : ℕ}
variable [DecidableEq E] [DecidableEq J] [DecidableEq S] [DecidableEq X]
variable [Fintype S] [Fintype X] [Fintype E] [Fintype J]
variable (p : Plan S X J E m l) (hm : 0<m)
abbrev CutKey (p : Plan S X J E m l) (hm : 0<m) (d q : ℕ):=
  Row E d ⊕ Key (Position S X J E m l d) (Family (Link E J d) X l m) m q (system (net p hm d) q).size

def bankZone (p : Plan S X J E m l) (hm : 0<m) (q : ℕ) (wires : Finset E) : CutKey p hm d q→Option (Link E J d)
  | .inr (.bank (.ordinary k _) _)=>if enabled wires k then some k else none
  | _=>none

def rowsFor (d : ℕ) (wires : Finset E):Finset (Row E d):=wires ×ˢ Finset.univ

variable (cut : NetworkCut S X J E m l d) (wires : Finset E)
noncomputable abbrev fine (q : ℕ):=keyAt p hm q (rowsFor d wires) cut

theorem portFree (z : Position S X J E m l d) (u : Fin ((system (net p hm d) q).size z)) :
    bankZone p hm q wires (fine p hm cut wires q (.port z u))=none:=by
  simp only [fine,keyAt,Function.comp_apply,BankNetwork.color,SiteCompression.pack,SiteCompression.zoneAt]
  split <;> rfl

private theorem bankIn {f : Family (Link E J d) X l m} {j : Fin q} {w : Bits m} {k : Link E J d}
    (owned:bankZone p hm q wires (fine p hm cut wires q (.bank f j w))=some k) :
    ∃g,f=.ordinary k g ∧ enabled wires k=true:=by
  cases f with
  | raw x b g=>contradiction
  | ordinary k' g=>
    change (if enabled wires k' then some k' else none)=some k at owned
    split at owned
    · next yes => obtain rfl:=Option.some.inj owned;exact ⟨g,rfl,yes⟩
    · contradiction

theorem fromPort {z : Position S X J E m l d} {u : Fin ((system (net p hm d) q).size z)}
    {k : Link E J d} {g : Fin (groups m)} {j : Fin q} {w : Bits m}
    (adj:(BankNetwork.graph (system (net p hm d) q) q).Adj (.port z u) (.bank (.ordinary k g) j w)) :
    ∃n,z=.signal n ∧ ((∃i,(net p hm d).input k i=n) ∨ ∃i,(net p hm d).target k i=n) := by
  have h:=(BankNetwork.incidence _ _ _ _ _ _).mp adj
  cases z with
  | spare | coordinate => simp [system,role,reads] at h
  | signal n=>
    refine ⟨n,rfl,?_⟩
    dsimp only [system,role] at h
    split_ifs at h with tgt src
    · obtain ⟨i,ei,_⟩:=tgt;exact .inr ⟨i,ei.symm⟩
    · obtain ⟨i,ei⟩:=src.2;exact .inl ⟨i,ei.symm⟩
    · contradiction

theorem relayLabel {e : E} (chosen : e∈wires) (j : Fin (d+1)) (i : Fin m) (u : Fin q) :
    fine p hm cut wires q (.port (.signal (.relay e j i)) u)=.inl (e,j):=by
  simp [fine,keyAt,SiteCompression.pack,SiteCompression.zoneAt,BankNetwork.color,atRow,rowsFor,chosen]

theorem readPort (n : Name S X J E m l d) (u v : Fin q) (h : q≤cut.take (.signal n)) :
    fine p hm cut wires q (.port (.signal n) u)=fine p hm cut wires q (.port (.signal n) v):=by
  apply congrArg (SiteCompression.pack (SiteCompression.zoneAt (q:=q) (system (net p hm d) q) (atRow (rowsFor d wires))))
  simp only [BankNetwork.color,if_pos (u.isLt.trans_le h),if_pos (v.isLt.trans_le h)]

variable (hq : 0<q)
noncomputable def contacts : Link E J d→Finset (CutKey p hm d q)
  | .enter e=>insert (.inl (e,0)) (Finset.univ.image fun i:Fin m=>fine p hm cut wires q (.port (.signal (.full (p.start e) i)) ⟨0,hq⟩))
  | .next e t=>{.inl (e,t.castSucc),.inl (e,t.succ)}
  | .leave e=>insert (.inl (e,Fin.last d)) (Finset.univ.image fun i:Fin (slots (p.stop e))=>
      fine p hm cut wires q (.port (.signal (terminal d (p.stop e) i)) ⟨0,hq⟩))
  | .formula _=>∅

private theorem cost (k : Link E J d) : (contacts p hm cut wires hq k).card≤m+1:=by
  cases k with
  | formula _=>exact Nat.zero_le _
  | next e t=>exact (Finset.card_insert_le ..).trans (by simp;omega)
  | enter e=>exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1)
  | leave e=>exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_image_le.trans (by simpa using slots_le hm (p.stop e))) 1)

private theorem hit (k : Link E J d) (on : enabled wires k=true) (n : Name S X J E m l d) (u : Fin q)
    (valid : q≤cut.take (.signal n)) (endAt : (∃i,(net p hm d).input k i=n) ∨ ∃i,(net p hm d).target k i=n) :
    fine p hm cut wires q (.port (.signal n) u)∈contacts p hm cut wires hq k:=by
  cases k with
  | formula _=>contradiction
  | enter e=>
    have chosen:e∈wires:=by simpa [enabled] using on
    rcases endAt with ⟨i,rfl⟩|⟨i,rfl⟩
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,readPort p hm cut wires _ _ _ valid⟩
    · apply Finset.mem_insert.mpr;left;exact relayLabel p hm cut wires chosen _ _ _
  | next e t=>
    have chosen:e∈wires:=by simpa [enabled] using on
    rcases endAt with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact Finset.mem_insert.mpr (.inl (relayLabel p hm cut wires chosen _ _ _))
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (relayLabel p hm cut wires chosen _ _ _))
  | leave e=>
    have chosen:e∈wires:=by simpa [enabled] using on
    rcases endAt with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact Finset.mem_insert.mpr (.inl (relayLabel p hm cut wires chosen _ _ _))
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,readPort p hm cut wires _ _ _ valid⟩

theorem endDegree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {b : ℕ} {P : Blocks V}
    (run : Relation.ReflTransGen (Step G b) (singletonPartition V) P) : ∀C∈P,redDegree G P C≤b:=by
  cases run with
  | tail prev step=>exact step.2
  | refl=>
    rintro A hA
    obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hA
    have uniform {B : Finset V} (hb:B∈singletonPartition V) : Homogeneous G {v} B:=by
      obtain ⟨w,_,rfl⟩:=Finset.mem_image.mp hb
      by_cases e:G.Adj v w
      · exact .inl (by simpa using e)
      · exact .inr (by simpa using e)
    have empty:{B | B∈singletonPartition V ∧ B≠{v} ∧ ¬Homogeneous G {v} B}=(∅:Set (Finset V)):=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h=>h.2.2 (uniform h.1)
    simp [redDegree,empty]

theorem mass {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {P : Blocks V} {C : Finset V} :
    (mixed G C P).ncard≤redDegree G P C+1:=by
  have sub:mixed G C P⊆insert C {B | B∈P ∧ B≠C ∧ ¬Homogeneous G C B}:=by
    intro B h;by_cases eq:B=C
    · exact .inl eq
    · exact .inr ⟨h.1,eq,h.2⟩
  exact (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le ..)

variable (bounded : Bounded p)
noncomputable def incidence (n : Name S X J E m l d) := (Lax552819.PortIncidence.neighbors p bounded hm n).choose
noncomputable def affected : CutKey p hm d q→Finset (Link E J d)
  | .inl z=>{incoming z,outgoing z}
  | .inr (.port (.signal n) _)=>incidence p hm bounded n
  | _=>∅

private theorem few (k : CutKey p hm d q) : (affected p hm bounded k).card≤5:=by
  cases k with
  | inl z=>exact (Finset.card_insert_le ..).trans (by simp)
  | inr k=>
    cases k with
    | bank _ _=>exact Nat.zero_le _
    | port z u=>cases z with
      | signal n=>exact (Lax552819.PortIncidence.neighbors p bounded hm n).choose_spec.1
      | coordinate | spare=>exact Nat.zero_le _

private theorem present (n : Name S X J E m l d) (u : Fin q) (k : Link E J d) (g : Fin (groups m)) (j : Fin q) (w : Bits m)
    (adj:(BankNetwork.graph (system (net p hm d) q) q).Adj (.port (.signal n) u) (.bank (.ordinary k g) j w))
    (atEnd : (∃i,(net p hm d).input k i=n) ∨ ∃i,(net p hm d).target k i=n) :
    k∈affected p hm bounded (fine p hm cut wires q (.port (.signal n) u)):=by
  change k∈affected p hm bounded (SiteCompression.pack _ (BankNetwork.color _ cut (.port (.signal n) u)))
  cases pos:atRow (rowsFor d wires) (.signal n) with
  | none=>
    have eq:SiteCompression.pack (SiteCompression.zoneAt (q:=q) (system (net p hm d) q) (atRow (rowsFor d wires)))
        (BankNetwork.color _ cut (.port (.signal n) u))=.inr (BankNetwork.color _ cut (.port (.signal n) u)):=by
      simp only [SiteCompression.pack,SiteCompression.zoneAt,BankNetwork.color,pos]
    rw [eq]
    have known:=(Lax552819.PortIncidence.neighbors p bounded hm n).choose_spec
    rcases atEnd with ⟨i,h⟩|⟨i,h⟩
    · exact known.2.1 k i h
    · exact known.2.2 k i h
  | some z=>
    have eq:SiteCompression.pack (SiteCompression.zoneAt (q:=q) (system (net p hm d) q) (atRow (rowsFor d wires)))
        (BankNetwork.color _ cut (.port (.signal n) u))=.inl z:=by
      simp only [SiteCompression.pack,SiteCompression.zoneAt,BankNetwork.color,pos]
    rw [eq]
    obtain ⟨i,rfl⟩ : ∃i:Fin m,n=.relay z.1 z.2 i:=by
      cases n with
      | full | pin | guard=>contradiction
      | relay e j a=>
        change (if (e,j)∈rowsFor d wires then some (e,j) else none)=some z at pos
        split at pos
        · obtain rfl:=Option.some.inj pos;exact ⟨a,rfl⟩
        · contradiction
    have side {k : Link E J d} (h : (∃u,(net p hm d).input k u=.relay z.1 z.2 i) ∨ ∃u,(net p hm d).target k u=.relay z.1 z.2 i) : z∈rows k:=by
      rcases h with ⟨u,e⟩|⟨u,e⟩
      · cases k with
        | enter | formula=>contradiction
        | next v t=>obtain ⟨left,right,_⟩:=Name.relay.inj e;simpa [rows,left,right]
        | leave v=>obtain ⟨left,right,_⟩:=Name.relay.inj e;simpa [rows,left,right]
      · cases k with
        | enter v=>obtain ⟨left,right,_⟩:=Name.relay.inj e;simpa [rows,left,right]
        | next v t=>obtain ⟨left,right,_⟩:=Name.relay.inj e;simpa [rows,left,right]
        | formula=>contradiction
        | leave v=>
          have outside (w : Sink S X J m l) (a : Fin (slots w)) : terminal d w a≠Name.relay z.1 z.2 i:=by cases w <;> intro eq <;> contradiction
          exact (outside _ u e).elim
    rcases touching k z (side atEnd) with rfl|rfl <;> simp [affected]

noncomputable def combined (q : ℕ) := SiteCompression.pack (bankZone p hm q wires) ∘ fine p hm cut wires q

include bounded hq in
theorem collapseIn (G:SimpleGraph (Points (net p hm d) q))
    (contained:G≤(BankNetwork.graph (system (net p hm d) q) q)) (ready : ∀k,enabled wires k=true → ∀n,
      ((∃i,(net p hm d).input k i=n) ∨ ∃i,(net p hm d).target k i=n) → q≤cut.take (.signal n))
    (priorRun : Relation.ReflTransGen (Step G (m+67))
      (singletonPartition _) (parts (fine p hm cut wires q))) :
    Relation.ReflTransGen (Step G (m+74))
      (parts (fine p hm cut wires q)) (parts (combined p hm cut wires q)):=by
  classical
  apply SiteCompression.compress _ (fine p hm cut wires q) (bankZone p hm q wires)
    (contacts p hm cut wires hq) (affected p hm bounded)
  · intro x y k own adj
    have adj:=contained adj
    cases x with
    | port z u=>rw [portFree p hm cut wires z u] at own;contradiction
    | bank f j w=>
      obtain ⟨g,rfl,on⟩:=bankIn p hm cut wires own
      cases y with
      | bank _ _ _=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at adj
      | port z u=>
        obtain ⟨n,rfl,whereAt⟩:=fromPort p hm adj.symm
        exact ⟨portFree p hm cut wires _ _,hit p hm cut wires hq k on n u (ready k on n whereAt) whereAt⟩
  · intro x y k _ adj own
    have adj:=contained adj
    cases y with
    | port z u=>rw [portFree p hm cut wires z u] at own;contradiction
    | bank f j w=>
      obtain ⟨g,rfl,on⟩:=bankIn p hm cut wires own
      cases x with
      | bank _ _ _=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at adj
      | port z u=>
        obtain ⟨n,rfl,whereAt⟩:=fromPort p hm adj
        exact present p hm cut wires bounded n u k g j w adj whereAt
  · intro k;have:=cost p hm cut wires hq k;omega
  · intro x _
    have low:=endDegree _ priorRun (bag (fine p hm cut wires q) x) (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    have base:=mass (G:=G) (C:=bag (fine p hm cut wires q) x) (P:=parts (fine p hm cut wires q))
    have extra:=few p hm bounded (fine p hm cut wires q x)
    omega

include bounded hq in
theorem collapse (ready : ∀k,enabled wires k=true → ∀n,
      ((∃i,(net p hm d).input k i=n) ∨ ∃i,(net p hm d).target k i=n) → q≤cut.take (.signal n))
    (priorRun : Relation.ReflTransGen (Step (BankNetwork.graph (system (net p hm d) q) q) (m+67))
      (singletonPartition _) (parts (fine p hm cut wires q))) :
    Relation.ReflTransGen (Step (BankNetwork.graph (system (net p hm d) q) q) (m+74))
      (parts (fine p hm cut wires q)) (parts (combined p hm cut wires q)):=
  collapseIn p hm cut wires hq bounded _ (fun _ _ h=>h) ready priorRun

open Lax552819.PortForward
private theorem projected (p : Plan S X J E m l) (hm : 0<m) (k : Link E J d)
    (n : Name S X J E m l d) (touch : (∃i,(net p hm d).input k i=n) ∨ ∃i,(net p hm d).target k i=n) :
    (∃i,site n=source p k i) ∨ site n=target p k := by
  rcases touch with ⟨i,rfl⟩|⟨i,rfl⟩
  · left;refine ⟨i,?_⟩;cases k <;> rfl
  · right;cases k with
    | enter | next | formula=>rfl
    | leave e=>
      have eq (s : Sink S X J m l) (u : Fin (slots s)) : site (E:=E) (terminal d s u)=Sum.inl s:=by cases s <;> rfl
      exact eq _ i

noncomputable def deliveredWires (p : Plan S X J E m l) (d : ℕ) (pick : X→Fin l) : Finset E := by
  classical
  exact Finset.univ.filter (Delivered p d pick)

private theorem along (p : Plan S X J E m l) (pick : X→Fin l) (k : Link E J d)
    (on : enabled (deliveredWires p d pick) k=true) :
    (∀i,Live p pick (source p k i)) ∧ Live p pick (target p k) := by
  classical
  cases k with
  | formula _=>contradiction
  | enter e=>
    have use:Delivered p d pick e:=by simpa [enabled,deliveredWires] using on
    exact ⟨fun _=>use.1,PortForward.relay p pick e use.1 0⟩
  | next e t=>
    have use:Delivered p d pick e:=by simpa [enabled,deliveredWires] using on
    exact ⟨fun _=>PortForward.relay p pick e use.1 t.castSucc,PortForward.relay p pick e use.1 t.succ⟩
  | leave e=>
    have use:Delivered p d pick e:=by simpa [enabled,deliveredWires] using on
    exact ⟨fun _=>PortForward.relay p pick e use.1 (Fin.last d),use.2⟩

include bounded hq in
theorem live (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d≃Fin N) (pick : X→Fin l) :
    ∃Q,Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)) (m+74))
        (singletonPartition _) Q ∧ Grouped p hm d q pick Q ∧ GroupedBanks p hm d q pick Q:=by
  classical
  let D:=net p hm d
  let W:=system D q
  let wires:=deliveredWires p d pick
  let c:=PortForward.earliestClock (d:=d) p pick
  let t:=PortForward.times p c
  let K:=PortForward.horizon p pick d
  let cut:=atTime t q K
  have early {z : Site S X J E m l d} (h : Live p pick z) : c.time z<K:=by
    simp only [c,PortForward.earliestClock,if_pos h]
    exact Nat.lt_succ_of_le (Finset.le_sup (f:=PortForward.first p pick) (Finset.mem_univ z))
  have ok:=PortForward.clock_ok (d:=d) p pick
  have stage:=RelayCompression.timed p hm bounded hq num t K (PortForward.ordered p hm hq c K pick ok)
    pick (PortForward.selected (q:=q) p c K pick ok) (rowsFor d wires) (by
      intro z hz k near g
      obtain ⟨e,j⟩:=z
      have mem:e∈wires:=(Finset.mem_product.mp hz).1
      have on:enabled wires k=true:=by
        rcases near with rfl|rfl
        · induction j using Fin.cases with
          | zero=>simpa [RelayCompression.incoming,enabled] using mem
          | succ i=>simpa [RelayCompression.incoming,enabled] using mem
        · induction j using Fin.lastCases with
          | last=>simpa [outgoing,enabled] using mem
          | cast i=>simpa [outgoing,enabled] using mem
      exact early (along p pick k on).2)
  rw [Lax552819.BankModel.numbered] at stage
  have prepare (k : Link E J d) (on : enabled wires k=true) (n : Name S X J E m l d)
      (h : (∃i,D.input k i=n) ∨ ∃i,D.target k i=n) : q≤cut.take (.signal n):=by
    have u:=along p pick k on
    have active:Live p pick (site n):=by
      rcases projected p hm k n h with ⟨i,eq⟩|eq
      · exact eq ▸ u.1 i
      · exact eq ▸ u.2
    have before:t.port (.signal n)<K:=early active
    simp [cut,atTime,before]
  have run:=collapse p hm cut wires hq bounded prepare stage
  let key:=combined p hm cut wires q
  refine ⟨parts key,?_,⟨?_,?_⟩,?_⟩
  · rw [Lax552819.BankModel.numbered]
    exact (Relation.ReflTransGen.mono (fun A B (s:Step _ (m+67) A B)=>show Step _ (m+74) A B from
      ⟨s.1,fun C hC=>(s.2 C hC).trans (by omega)⟩) _ _ stage).trans run
  · intro n active
    let v : Points D q:=BankNetwork.V.port (.signal n) ⟨0,hq⟩
    refine ⟨bag key v,Finset.mem_image_of_mem _ (Finset.mem_univ v),?_⟩
    intro u
    apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩
    apply congrArg (SiteCompression.pack (bankZone p hm q wires))
    apply readPort
    have before:t.port (.signal n)<K:=early active
    simp [cut,atTime,before]
  · intro e active j
    have mem:e∈wires:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,active⟩
    let v : Points D q:=BankNetwork.V.port (.signal (.relay e j ⟨0,hm⟩)) ⟨0,hq⟩
    refine ⟨bag key v,Finset.mem_image_of_mem _ (Finset.mem_univ v),?_⟩
    intro i u
    apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩
    apply congrArg (SiteCompression.pack (bankZone p hm q wires))
    exact (relayLabel p hm cut wires mem j i u).trans (relayLabel p hm cut wires mem j _ _).symm
  · intro e active k own
    have mem:e∈wires:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,active⟩
    have on:enabled wires k=true:=by cases k <;> simp_all [IsBank,enabled]
    have gp:0<groups m:=by dsimp [groups];omega
    let v : Points D q:=BankNetwork.V.bank (.ordinary k ⟨0,gp⟩) ⟨0,hq⟩ (fun _=>false)
    refine ⟨bag key v,Finset.mem_image_of_mem _ (Finset.mem_univ v),?_⟩
    intro g j w
    apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩
    simp only [v,key,combined,fine,keyAt,Function.comp_apply,BankNetwork.color,SiteCompression.pack,
      SiteCompression.zoneAt,bankZone,on,if_true]

section Forest
open PortAssembly ProjectionGames PortProgram
variable {g : Game} {m L d N : ℕ} (o : Order g m L) (hm : 0<m) (num : Vertices o d (2^m)≃Fin N)
/--
---
conclusion: Lax552819.WireBanks.perfect
---
In the partition with merged relay signals, each end link has at most $m+1$ possible neighboring blocks, and a middle link has at most 2. Coalesce the banks of all delivered links. Each retained port block can see at most 5 newly combined link blocks. The same binary prefix reaches every guard path and every selected raw path at width at most $m+74$.
-/
theorem perfect (yes : Perfect g) : ∃pick : Var g L→Fin (L+1),
    Lax552819.WireBanks.Prefix (forestPlan o) hm num pick ∧
    (∀z∈frontier o d,Live (forestPlan o) pick z) ∧
    (∀x b,Delivered (forestPlan o) d pick (.guard (x,b))) ∧
    (∀x,Delivered (forestPlan o) d pick (.raw (x,pick x))) := by
  classical
  obtain ⟨pick,_,facts⟩:=Lax552819.RelayCompression.perfect o hm num yes
  have tree:=PortParents.forest_edges o
  have degree:=Lax552819.PortIncidence.program_bounded (program o) o.atoms tree
  exact ⟨pick,live (forestPlan o) hm (Nat.two_pow_pos _) degree num pick,facts⟩

end Forest
end Lax552819Proofs.WireBanks
