import Lax552819.RawRoutes
import Lax552819Proofs.LabelRelease

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.RawRoutes
open Lax552819 PortProgram PortIncidence PortPaths PortEvents BankNetwork PortForward PortPhysical BankModel ContractionStages GridStrips
open Lax552819.RawRoutes Lax552819.WireBanks
open Lax552819.SerialDelivery Lax552819.InterleavedDelivery Lax552819.PortWindows Lax228581.TwinWidth
variable {P F X : Type} {m l v f n d q N : ℕ}
def joinTime (limit old now : ℕ):=if old<limit then old else limit+now
def join (old new : Times P F m) (lim:ℕ) : Times P F m where
  port s:=joinTime lim (old.port s) (new.port s)
  bank f:=joinTime lim (old.bank f) (new.bank f)
  mask:=old.mask
private theorem oldTime {a b K:ℕ} : joinTime K a b<K ↔ a<K:=by
  unfold joinTime;split <;> omega
private theorem before {a b K T:ℕ} : joinTime K a b<K+T ↔ a<K ∨ b<T:=by
  unfold joinTime;split <;> omega
theorem atStart (q:ℕ) (old new:Times P F m) (lim:ℕ) :
    atTime (join old new lim) q lim=atTime old q lim:=by
  unfold atTime
  congr 1 <;> funext s <;> simp only [join,oldTime]

theorem ordered (W:System P F m) (old new:Times P F m) (T K:ℕ) (h:Ordered W old q T) (n:Ordered W new q K)
    (strict:∀f p i,W.role f p=.source i → new.bank f<K → new.port p<new.bank f) :
    Ordered W (join old new T) q (T+K):=by
  constructor
  · exact h.size
  · intro f p role
    simp only [join,h.target f p role,n.target f p role]
  · intro f p i role live
    change joinTime T (old.bank f) (new.bank f)<T+K at live
    change joinTime T (old.port p) (new.port p)<joinTime T (old.bank f) (new.bank f) ∨ _
    by_cases existing:old.bank f<T
    · rcases h.source f p i role existing with earlier|mask
      · exact .inl (by simp [joinTime,existing,earlier.trans existing,earlier])
      · exact .inr mask
    · have fresh:=((before (K:=T) (T:=K) (a:=old.bank f) (b:=new.bank f)).mp live).resolve_left existing
      have early:=strict f p i role fresh
      exact .inl (by unfold joinTime;split_ifs <;> omega)


section Intervals
variable {S X J E : Type}
variable [DecidableEq E] [DecidableEq S] [DecidableEq X] [DecidableEq J]
variable [Fintype E] [Fintype J] [Fintype X] [Fintype S]
variable (p:Plan S X J E m l) (hm:0<m) (wires:Finset E) (bounded:Bounded p)
variable (dis:Lax552819.RawStart.Separate (net p hm d)) (hq:0<q)
include bounded dis hq in
theorem tickTwo (old fresh:X→Fin l) (t:Times (Position S X J E m l d) (Family (Link E J d) X l m) m) (K k:ℕ)
    (lt:k<K) (order:Ordered (system (net p hm d) q) t q K) (two:LabelRelease.Two (atTime t q K) old fresh)
    (ready:Needs p hm wires q (atTime t q k)) :
    Relation.ReflTransGen (Step (BankNetwork.graph (system (net p hm d) q) q) (m+70))
      (parts (locked p hm wires q (atTime t q k))) (parts (locked p hm wires q (atTime t q (k+1)))):=by
  classical
  let A:=atTime t q k
  let batch:=due t k
  have ends:sweepCut A batch q q=atTime t q (k+1):=by
    unfold A batch;unfold sweepCut atTime due
    congr 1 <;> funext a <;> simp <;> split_ifs <;> omega
  rw [←ends]
  apply LabelRelease.batchRun p hm wires bounded A batch (PortIncidence.timeBatch order k lt) ready
  intro b hb n
  apply LabelRelease.cost p hm bounded old fresh _ _ hq dis n
  intro x v g pos
  let f:Family (Link E J d) X l m:=.raw x v g
  have before:t.bank f≤k:=by
    change 0<(if f∈batch.banks then b else if t.bank f<k then q else 0) at pos
    split at pos
    · next mem=>exact le_of_eq (by simpa [batch,due] using mem)
    · split at pos <;> omega
  apply two x v g
  change 0<(if t.bank f<K then q else 0)
  rwa [if_pos (before.trans_lt lt)]

include bounded dis hq in
theorem interval (old fresh:X→Fin l) (t:Times (Position S X J E m l d) (Family (Link E J d) X l m) m) (T K:ℕ)
    (order:Ordered (system (net p hm d) q) t q (T+K)) (two:LabelRelease.Two (atTime t q (T+K)) old fresh)
    (ready:Needs p hm wires q (atTime t q T)) :
    Relation.ReflTransGen (Step (BankNetwork.graph (system (net p hm d) q) q) (m+70))
      (parts (locked p hm wires q (atTime t q T))) (parts (locked p hm wires q (atTime t q (T+K)))):=by
  have prefixRun (s:ℕ) (hs:s≤K): Relation.ReflTransGen (Step (BankNetwork.graph (system (net p hm d) q) q) (m+70))
      (parts (locked p hm wires q (atTime t q T))) (parts (locked p hm wires q (atTime t q (T+s)))) :=by
    induction s with
    | zero=>exact .refl
    | succ s ih=>
      have stable:Needs p hm wires q (atTime t q (T+s)):=by
        intro k hk n endAt
        have early:=ready k hk n endAt
        change q ≤ (if t.port (.signal n)<T then q else 0) at early
        change q ≤ (if t.port (.signal n)<T+s then q else 0)
        split_ifs at * <;> omega
      exact (ih (by omega)).trans (tickTwo p hm wires bounded dis hq old fresh t _ _ (by omega) order two stable)
  exact prefixRun K le_rfl
include bounded dis hq in
theorem bare (old fresh : X→Fin l) (t:Times (Position S X J E m l d) (Family (Link E J d) X l m) m)
    (K:ℕ) (order:Ordered (system (net p hm d) q) t q K) (two:LabelRelease.Two (atTime t q K) old fresh) :
    Relation.ReflTransGen (Step (BankNetwork.graph (system (net p hm d) q) q) (m+65))
      (singletonPartition _) (parts (BankNetwork.color (system (net p hm d) q) (atTime t q K))):=by
  classical
  let D:=net p hm d
  let W:=system D q
  let H:=BankNetwork.graph W q
  have seq (k:ℕ) (le:k≤K) : Relation.ReflTransGen (Step H (m+65)) (singletonPartition _) (parts (BankNetwork.color W (atTime t q k))):=by
    induction k with
    | zero=>rw [PortIncidence.zeroParts]
    | succ k ih=>
      let A:=atTime t q k
      let batch:=due t k
      let B:=sweepCut A batch q q
      have cap:LabelRelease.Two B old fresh:=by
        intro x b g on
        let f:Family (Link E J d) X l m:=.raw x b g
        have early:t.bank f≤k:=by
          change 0<(if f∈batch.banks then q else if t.bank f<k then q else 0) at on
          split at on
          · next e=>exact le_of_eq (by simpa [batch,due] using e)
          · split at on <;> omega
        apply two x b g
        change 0<(if t.bank f<K then q else 0)
        rw [if_pos (by omega)];exact hq
      have banks (f:Family (Link E J d) X l m):
          (if (fun _ : Family (Link E J d) X l m=>false) f then 2*(∑n∈sources W f,W.size n) else (sources W f).card)+2*(targets W f).card+1 ≤ m+65:=by
        have src:=Lax552819.BankModel.source_size D q f
        have tgt:=Lax552819.BankModel.target_size D q f
        change (sources W f).card≤m at src;change (targets W f).card≤32 at tgt
        change (sources W f).card+2*(targets W f).card+1≤m+65;omega
      have sub:=Lax552819.BankNetwork.sweep (q:=q) W A batch (fun _=>false) (PortIncidence.timeBatch order k (by omega)) q (m+65)
        (LabelRelease.cost p hm bounded old fresh B cap hq dis) banks
      have ends:sweepCut A batch q q=atTime t q (k+1):=by
        unfold A batch;unfold sweepCut atTime due
        congr 1 <;> funext a <;> simp <;> split_ifs <;> omega
      rw [ends] at sub
      exact (ih (by omega)).trans sub
  exact seq K le_rfl

include dis hq bounded in
theorem spliceRun (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d ≃ Fin N)
    (old fresh:X→Fin l) (z:Delivery p hm d q old)
    (w:Times (Position S X J E m l d) (Family (Link E J d) X l m) m) (K:ℕ)
    (ord:Ordered (system (net p hm d) q) (join z.schedule w z.cutoff) q (z.cutoff+K))
    (two:LabelRelease.Two (atTime (join z.schedule w z.cutoff) q (z.cutoff+K)) old fresh)
    (prior:atCut p hm (delivered p hm d q old z z.cutoff) num (atTime z.schedule q z.cutoff)) :
    atCut p hm (delivered p hm d q old z z.cutoff) num (atTime (join z.schedule w z.cutoff) q (z.cutoff+K)):=by
  classical
  let t:=join z.schedule w z.cutoff
  let past:=delivered p hm d q old z z.cutoff
  let native:=BankNetwork.graph (system (net p hm d) q) q
  have beginEq:atTime t q z.cutoff=atTime z.schedule q z.cutoff:=atStart q z.schedule _ _
  have ready:Needs p hm past q (atTime t q z.cutoff):=by rw [beginEq];exact InterleavedDelivery.portsReady p hm old z z.cutoff
  have later:=interval p hm past bounded dis hq old fresh t z.cutoff K ord two ready
  rw [beginEq] at later
  unfold atCut at prior ⊢
  rw [Lax552819.BankModel.numbered] at prior ⊢
  apply prior.trans
  exact Relation.ReflTransGen.mono (fun U V (s:Step native (m+70) U V)=>
    show Step native (m+79) U V from ⟨s.1,fun C hC=>(s.2 C hC).trans (by omega)⟩) _ _ later

include bounded dis hq in
theorem attachTwo (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d≃Fin N)
    (old fresh:X→Fin l)
    (t:Times (Position S X J E m l d) (Family (Link E J d) X l m) m) (K:ℕ)
    (ord:Ordered (system (net p hm d) q) t q K) (two:LabelRelease.Two (atTime t q K) old fresh)
    (oldW newW : Finset E) (previous:Needs p hm oldW q (atTime t q K)) (newReady:Needs p hm newW q (atTime t q K))
    (banks:∀k:Link E J d,enabled newW k=true → ∀g,q≤(atTime t q K).group (.ordinary k g)) :
    atCut p hm oldW num (atTime t q K) → atCut p hm (oldW∪newW) num (atTime t q K):=by
  classical
  let D:=net p hm d
  let W:=system D q
  let H:=BankNetwork.graph W q
  let cut:=atTime t q K
  let rows:=WireBanks.rowsFor d newW
  have ready (z : E×Fin (d+1)) (hz:z∈rows) (k : Link E J d)
      (inc:k=RelayCompression.incoming z ∨ k=RelayCompression.outgoing z) (g:Fin (groups m)) : q≤cut.group (.ordinary k g):=by
    obtain ⟨w,j⟩:=z
    have mem:w∈newW:=(Finset.mem_product.mp hz).1
    apply banks
    rcases inc with rfl|rfl
    · induction j using Fin.cases with
      | zero=>simpa [RelayCompression.incoming,enabled] using mem
      | succ i=>simpa [RelayCompression.incoming,enabled] using mem
    · induction j using Fin.lastCases with
      | last=>simpa [RelayCompression.outgoing,enabled] using mem
      | cast i=>simpa [RelayCompression.outgoing,enabled] using mem
  have wires:=RelayCompression.compressCap p hm num cut (RelayCompression.known t q K _ ord)
    (LabelRelease.cost p hm bounded old fresh cut two hq dis) rows ready
  rw [Lax552819.BankModel.numbered] at wires
  have initial:=bare p hm bounded dis hq old fresh t K ord two
  have relaxed:=Relation.ReflTransGen.mono (fun A B (s:Step H (m+65) A B)=>show Step H (m+67) A B from
    ⟨s.1,fun C hC=>(s.2 C hC).trans (by omega)⟩) _ _ initial
  have links:=WireBanks.collapse p hm cut newW hq bounded newReady (relaxed.trans wires)
  have phase:=Relation.ReflTransGen.mono (fun A B (s:Step H (m+67) A B)=>show Step H (m+74) A B from
    ⟨s.1,fun C hC=>(s.2 C hC).trans (by omega)⟩) _ _ wires
  have total:=InterleavedDelivery.add p hm cut bounded oldW newW previous (phase.trans links)
  intro prior
  unfold atCut at prior ⊢
  rw [Lax552819.BankModel.numbered] at prior ⊢
  exact prior.trans (by simpa only [show max (m+74+5) (m+1)=m+79 by omega] using total)

end Intervals

section Program
variable [Fintype X] [DecidableEq X] (c:Program X m l v f) (ix:Atom X l≃Fin n) (fresh:X→Fin l)
def suffix : PortForward.Clock (plan c ix) d where
  time
    | .inl (.full (.raw a))=>if a.2=fresh a.1 then 1 else d+4
    | .inl (.full (.copy a i))=>if a.2=fresh a.1 ∧ i.val=0 then d+3 else d+4
    | .inr (.raw a,j)=>if a.2=fresh a.1 then j.val+2 else d+4
    | _=>d+4
  omitted _:=none

theorem legal : PortForward.Admissible (plan c ix) (suffix (d:=d) c ix fresh) (d+4) fresh:=by
  constructor
  · intro e early i
    right
    cases e with
    | enter wire=>cases wire <;> simp [source,target,suffix,Full,plan,start] at early ⊢ <;> split_ifs at * <;> omega
    | next wire j=>cases wire <;> simp [source,target,suffix] at early ⊢ <;> split_ifs at * <;> omega
    | leave wire=>
      cases wire <;> simp [source,target,suffix,plan,Full] at early ⊢ <;> split_ifs at * <;> omega
    | formula j=>simp [source,target,suffix,plan,Full] at early
  · intro x b h
    simp only [suffix,Full,plan] at h ⊢
    split_ifs at * <;> omega

theorem strict (hm:0<m) (hq:0<q) :
    let p:=plan c ix
    let clock:=suffix (d:=d) c ix fresh
    let t:=PortForward.times p clock
    ∀f n i,(system (net p hm d) q).role f n=.source i → t.bank f<d+4 → t.port n<t.bank f:=by
  intro p clock t f n i role ready
  have facts:=PortForward.ordered p hm hq clock (d+4) fresh (legal c ix fresh)
  rcases facts.source f n i role ready with earlier|mask
  · exact earlier
  · have bits:=mask (fun _=>false) (fun _=>true) (by cases f <;> rfl)
    contradiction


variable (old : X→Fin l) (hm:0<m) (hq:0<q)
variable (z:Delivery (plan c ix) hm d q old)
def future:=PortForward.times (plan c ix) (suffix (d:=d) c ix fresh)
def finished:=join z.schedule (future (d:=d) c ix fresh) z.cutoff

private theorem used {P F:Type} (a:Times P F m) (q k:ℕ) (f:F) (on:0<(atTime a q k).group f):a.bank f<k:=by
  by_contra late;simp [atTime,late] at on

include hq in
theorem two : LabelRelease.Two (atTime (finished c ix fresh old hm z) q (z.cutoff+(d+4))) old fresh:=by
  intro x b g act
  let f:Family (Link (Wire c n) (Gate c) d) X l m:=.raw x b g
  have live:=used (finished c ix fresh old hm z) q (z.cutoff+(d+4)) f act
  change joinTime z.cutoff (z.schedule.bank f) ((future (d:=d) c ix fresh).bank f)<z.cutoff+(d+4) at live
  rcases before.mp live with early|ready
  · exact .inl (z.selected x b g (by change 0<(if z.schedule.bank f<z.cutoff then q else 0);rw [if_pos early];exact hq))
  · change (if b=fresh x then 1 else d+4)<d+4 at ready
    by_contra h
    have off:b≠fresh x:=fun eq=>h (.inr eq)
    rw [if_neg off] at ready;omega

include hq in
theorem finishChain (bounded:Bounded (plan c ix))
    (num : PortProgram.V c n d q≃Fin N)
    (prior:atCut (plan c ix) hm (delivered (plan c ix) hm d q old z z.cutoff) num (atTime z.schedule q z.cutoff)) :
    atCut (plan c ix) hm (delivered (plan c ix) hm d q old z z.cutoff) num
      (atTime (finished c ix fresh old hm z) q (z.cutoff+(d+4))):=by
  classical
  let p:=plan c ix
  have legalFuture:=PortForward.ordered p hm hq (suffix (d:=d) c ix fresh) (d+4) fresh (legal c ix fresh)
  have ord:=ordered (system (net p hm d) q) z.schedule (future c ix fresh) z.cutoff (d+4) z.ordered legalFuture (strict c ix fresh hm hq)
  exact spliceRun p hm bounded (Lax552819.RawStart.program_separate c ix hm d) hq num old fresh z
    (future (d:=d) c ix fresh) (d+4) ord (two c ix fresh old hm hq z) prior

theorem readyAfter (prior:Times (Position (SignalName X l v f n) X (Gate c) (Wire c n) m l d) (Family (Link (Wire c n) (Gate c) d) X l m) m) (T:ℕ) (x:X) :
    let p:=plan c ix
    let w:Wire c n:=.raw (x,fresh x)
    let B:=atTime (join prior (future (d:=d) c ix fresh) T) q (T+(d+4))
    (∀i,B.take (.signal (.full (.raw (x,fresh x)) i))=q) ∧
    (∀g,B.group (.raw x (fresh x) g)=q) ∧
    (∀i,B.take (.signal (.full (.copy (x,fresh x) 0) i))=q) ∧
    (∀j i,B.take (.signal (.relay w j i))=q) ∧
    ∀k : Link (Wire c n) (Gate c) d,Lax552819.WireBanks.enabled {w} k=true → ∀g,B.group (.ordinary k g)=q:=by
  let now:=future (d:=d) c ix fresh
  have port (n:Position (SignalName X l v f n) X (Gate c) (Wire c n) m l d) (early:now.port n<d+4) :
      (atTime (join prior (future (d:=d) c ix fresh) T) q (T+(d+4))).take n=q:=if_pos (before.mpr (.inr early))
  have bank (f:Family (Link (Wire c n) (Gate c) d) X l m) (early:now.bank f<d+4) :
      (atTime (join prior (future (d:=d) c ix fresh) T) q (T+(d+4))).group f=q:=if_pos (before.mpr (.inr early))
  refine ⟨fun i=>port _ (by simp [now,future,PortForward.times,suffix,site,Full]),
    fun g=>bank _ (by simp [now,future,PortForward.times,plan,suffix,Full]),
    fun i=>port _ (by simp [now,future,PortForward.times,suffix,site,Full]),
    fun j i=>port _ (by simp [now,future,PortForward.times,suffix,site];have:=j.isLt;omega),?_⟩
  intro k on g
  cases k with
  | formula j=>contradiction
  | enter e=>
    obtain rfl:e=Routes.raw (x,fresh x):=by simpa [Lax552819.WireBanks.enabled] using on
    exact bank _ (by simp [now,future,PortForward.times,target,suffix])
  | next e i=>
    obtain rfl:e=Routes.raw (x,fresh x):=by simpa [Lax552819.WireBanks.enabled] using on
    exact bank _ (by simp [now,future,PortForward.times,target,suffix])
  | leave e=>
    obtain rfl:e=Routes.raw (x,fresh x):=by simpa [Lax552819.WireBanks.enabled] using on
    exact bank _ (by simp [now,future,PortForward.times,target,plan,suffix])


theorem fullCut (x:X) :
    let p:=plan c ix
    let w:Wire c n:=.raw (x,fresh x)
    let B:=atTime (finished c ix fresh old hm z) q (z.cutoff+(d+4))
    (∀i,B.take (.signal (.full (.raw (x,fresh x)) i))=q) ∧
    (∀g,B.group (.raw x (fresh x) g)=q) ∧
    (∀i,B.take (.signal (.full (.copy (x,fresh x) 0) i))=q) ∧
    (∀j i,B.take (.signal (.relay w j i))=q) ∧
    ∀k : Link (Wire c n) (Gate c) d,Lax552819.WireBanks.enabled {w} k=true → ∀g,B.group (.ordinary k g)=q:=
  readyAfter c ix fresh z.schedule z.cutoff x

private theorem belongs (e : Wire c n) (h:e∈freshW (n:=n) c fresh) : ∃x,e=.raw (x,fresh x):=by
  obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp h
  exact ⟨x,rfl⟩
theorem readyW : Needs (plan c ix) hm (freshW c fresh) q (atTime (finished c ix fresh old hm z) q (z.cutoff+(d+4))):=by
  intro k on v attached
  cases k with
  | formula j=>contradiction
  | enter e=>
    obtain ⟨x,rfl⟩:=belongs c fresh e (by simpa [enabled] using on)
    have state:=fullCut c ix fresh old hm z x
    rcases attached with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact (state.1 i).symm.le
    · exact (state.2.2.2.1 0 i).symm.le
  | next e j=>
    obtain ⟨x,rfl⟩:=belongs c fresh e (by simpa [enabled] using on)
    have state:=(fullCut c ix fresh old hm z x).2.2.2.1
    rcases attached with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact (state j.castSucc i).symm.le
    · exact (state j.succ i).symm.le
  | leave e=>
    obtain ⟨x,rfl⟩:=belongs c fresh e (by simpa [enabled] using on)
    have state:=fullCut c ix fresh old hm z x
    rcases attached with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact (state.2.2.2.1 (Fin.last d) i).symm.le
    · exact (state.2.2.1 i).symm.le

theorem banksW (e:Link (Wire c n) (Gate c) d) (on:enabled (freshW c fresh) e=true) (g:Fin (groups m)) :
    q≤(atTime (finished c ix fresh old hm z) q (z.cutoff+(d+4))).group (.ordinary e g):=by
  have one (x:X) k (yes:enabled ({.raw (x,fresh x)}:Finset (Wire c n)) k=true):=
    ((fullCut c ix fresh old hm z x).2.2.2.2 k yes g).symm.le
  cases e with
  | formula j=>contradiction
  | enter w|next w _|leave w=>
    obtain ⟨x,rfl⟩:=belongs c fresh w (by simpa [enabled] using on)
    exact one x _ (by simp [enabled])

include hq in
theorem packAll (bounded:Bounded (plan c ix)) (num:PortProgram.V c n d q≃Fin N)
    (prior:atCut (plan c ix) hm (delivered (plan c ix) hm d q old z z.cutoff) num (atTime z.schedule q z.cutoff)) :
    atCut (plan c ix) hm ((delivered (plan c ix) hm d q old z z.cutoff)∪freshW c fresh) num
      (atTime (finished c ix fresh old hm z) q (z.cutoff+(d+4))):=by
  classical
  let p:=plan c ix
  let past:=delivered p hm d q old z z.cutoff
  let t:=finished c ix fresh old hm z
  have legalFuture:=PortForward.ordered p hm hq (suffix (d:=d) c ix fresh) (d+4) fresh (legal c ix fresh)
  have ord:=ordered (system (net p hm d) q) z.schedule (future c ix fresh) z.cutoff (d+4) z.ordered legalFuture (strict c ix fresh hm hq)
  have prev:Needs p hm past q (atTime t q (z.cutoff+(d+4))):=by
    intro e yes s atEnd
    have o:=InterleavedDelivery.portsReady p hm old z z.cutoff e yes s atEnd
    have eq:atTime t q z.cutoff=atTime z.schedule q z.cutoff:=atStart q _ _ _
    rw [←eq] at o
    change q≤(if t.port (.signal s)<z.cutoff then q else 0) at o
    change q≤(if t.port (.signal s)<z.cutoff+(d+4) then q else 0)
    split_ifs at * <;> omega
  exact attachTwo p hm bounded (Lax552819.RawStart.program_separate c ix hm d) hq num old fresh t (z.cutoff+(d+4)) ord
    (two c ix fresh old hm hq z) past (freshW c fresh) prev (readyW c ix fresh old hm z) (banksW c ix fresh old hm z)
    (finishChain c ix fresh old hm hq z bounded num prior)


theorem programRun (hm:0<m) (hq:0<q) (old:X→Fin l) (bd:Bounded (plan c ix))
    (num:PortProgram.V c n d q≃Fin N) (run:Run (plan c ix) hm num old): Reached c ix hm num old:=by
  classical
  obtain ⟨z,stages,_⟩:=run
  refine ⟨z,fun fresh=>?_⟩
  let t:=finished c ix fresh old hm z
  let T:=z.cutoff
  let B:=atTime t q (T+(d+4))
  have atT:atTime t q T=atTime z.schedule q T:=atStart q _ _ T
  refine ⟨B,?_,?_,fullCut c ix fresh old hm z,?_⟩
  · intro n
    rw [←atT]
    change (if t.port n<T then q else 0)≤(if t.port n<T+(d+4) then q else 0)
    split_ifs <;> omega
  · intro f
    rw [←atT]
    change (if t.bank f<T then q else 0)≤(if t.bank f<T+(d+4) then q else 0)
    split_ifs <;> omega
  · exact packAll c ix fresh old hm hq z bd num (stages z.cutoff le_rfl)

end Program

section Forest
open PortAssembly ProjectionGames
variable {g:Game} {m L d N : ℕ} (o:Order g m L) (hm:2≤m) (num:Vertices o d (2^m)≃Fin N)
/--
---
conclusion: Lax552819.RawRoutes.perfect
---
Append a clock that first operates the chosen raw output, then the relay rows in order and finally the occurrence-chain input. Before the old cutoff every partition remains the same. Every new bank has all of its sources ready; throughout the combined timetable at most 2 raw labels per variable are active. The additional target groups fit the same binary sweep budget. Compress the newly delivered interior rows and links while transporting those mergers through all earlier held wires.
-/
theorem perfect (yes:Perfect g) : ∃pick:Var g L→Fin (L+1),
    Reached (program o) o.atoms (by omega) num pick ∧ ∀u∈frontier o d,Live (forestPlan o) pick u :=by
  classical
  obtain ⟨pick,run,front,_,_⟩:=Lax552819.InterleavedDelivery.perfect o hm num yes
  have degree:=Lax552819.PortIncidence.program_bounded (program o) o.atoms (PortParents.forest_edges o)
  exact ⟨pick,programRun (program o) o.atoms (by omega) (Nat.two_pow_pos m) pick degree num run,front⟩
end Forest
end Lax552819Proofs.RawRoutes
