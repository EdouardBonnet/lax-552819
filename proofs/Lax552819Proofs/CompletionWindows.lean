import Lax552819.CompletionWindows
import Lax552819Proofs.VariableJoin
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.CompletionWindows
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.ForwardCompletion
open Lax552819.CompletionWindows
open scoped Classical
section Plan
variable {S X J E:Type} {m l d q:ℕ} [DecidableEq E] [DecidableEq S] [DecidableEq X] [DecidableEq J]
variable [Fintype E] [Fintype J] [Fintype X] [Fintype S]
variable (p:Plan S X J E m l) (hm:0<m) (z:FullSchedule p hm d q)

theorem first:finished p hm z 0=∅:=by ext;simp [finished]
theorem increasing {i j:ℕ} (le:i≤j):finished p hm z i⊆finished p hm z j:=by
  intro e mem;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_lt_of_le (Finset.mem_filter.mp mem).2 le⟩
theorem full:finished p hm z z.cutoff=Finset.univ:=by
  apply Finset.eq_univ_of_forall
  intro e
  let s:=p.stop e
  have pos:0<slots s:=by cases s <;> simp [slots,hm]
  let i:Fin (slots s):=⟨0,pos⟩
  have time:=z.endTime s i
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,time ▸ z.allPorts (.signal (terminal d s i))⟩

omit [DecidableEq E] [DecidableEq S] [DecidableEq X] [DecidableEq J] [Fintype J] [Fintype X] [Fintype S] in
/--
---
conclusion: Lax552819.CompletionWindows.activeSame
---
Two unfinished wires whose relay intervals have both started must have the same destination. Otherwise the earlier destination would have finished before the later wire started.
-/
theorem activeSame (e f:E) (k:ℕ)
    (a:z.relay e 0≤k) (b:e∉finished p hm z k) (c:z.relay f 0≤k) (h:f∉finished p hm z k):
    p.stop e=p.stop f:=by
  by_contra diff
  have l:z.finish (p.stop e)≥k:=by simpa [finished] using b
  have r:z.finish (p.stop f)≥k:=by simpa [finished] using h
  rcases z.destinations e f diff with early|late <;> omega

theorem reads (times:LinkTimes p hm z) (k:ℕ) (u:Link E J d) (on:enabled (finished p hm z k) u=true):
    (∀g,z.t.bank (.ordinary u g)<k) ∧
    ∀n,((∃i,(net p hm d).input u i=n) ∨ ∃i,(net p hm d).target u i=n)→z.t.port (.signal n)<k:=by
  cases u with
  | formula=>contradiction
  | enter e=>
    have earlier:z.finish (p.stop e)<k:=by simpa [enabled,finished] using on
    have row:=(z.beforeEnd e 0).trans earlier
    refine ⟨fun g=>(times.enter e g).trans_lt row,?_⟩
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact (times.fromSource e i).trans row
    · exact (z.atRelay e 0 i).trans_lt row
  | next e j=>
    have earlier:z.finish (p.stop e)<k:=by simpa [enabled,finished] using on
    refine ⟨fun g=>(times.next e j g).trans_lt ((z.beforeEnd e j.succ).trans earlier),?_⟩
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact (z.atRelay e _ i).trans_lt ((z.beforeEnd e j.castSucc).trans earlier)
    · exact (z.atRelay e _ i).trans_lt ((z.beforeEnd e j.succ).trans earlier)
  | leave e=>
    have earlier:z.finish (p.stop e)<k:=by simpa [enabled,finished] using on
    refine ⟨fun g=>(times.leave e g).trans_lt earlier,?_⟩
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact (z.atRelay e _ i).trans_lt ((z.beforeEnd e (Fin.last d)).trans earlier)
    · exact (z.endTime _ i).trans_lt earlier

theorem unionReady (P Q:Finset E) (A:NetworkCut S X J E m l d) (a:Needs p hm P q A) (b:Needs p hm Q q A):
    Needs p hm (P∪Q) q A:=by
  intro k live n h
  have split:enabled (P∪Q) k=(enabled P k || enabled Q k):=by cases k <;> simp [enabled]
  rw [split,Bool.or_eq_true] at live
  exact live.elim (fun hp=>a k hp n h) (fun hq=>b k hq n h)

end Plan

section Program
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
local notation "p" => plan c ix
local notation "sys" => system (net (plan c ix) hm d) q
variable (z:FullSchedule (plan c ix) hm d q) (times:LinkTimes (plan c ix) hm z)
variable (old t:Times (P c n d) (F c n d) m) (T:ℕ)
variable (kept:Finset (Wire c n))
variable (ports:∀s,t.port s=if old.port s<T then old.port s else T+z.t.port s)
variable (banks:∀f,t.bank f=if old.bank f<T then old.bank f else T+z.t.bank f)

include times ports banks in
theorem usable (k:ℕ):
    Needs p hm (finished p hm z k) q (atTime t q (T+k)) ∧
    ∀u,enabled (finished p hm z k) u=true→∀g,q≤(atTime t q (T+k)).group (.ordinary u g):=by
  constructor
  · intro u on s ends
    have prior:=(reads p hm z times k u on).2 s ends
    have now:t.port (.signal s)<T+k:=by rw [ports];split <;> omega
    simp [atTime,now]
  · intro u on g
    have prior:=(reads p hm z times k u on).1 g
    have now:t.bank (.ordinary u g)<T+k:=by rw [banks];split <;> omega
    simp [atTime,now]

theorem later (t:Times (P c n d) (F c n d) m) {i j:ℕ} (le:i≤j) (s:P c n d):
    (atTime t q i).take s≤(atTime t q j).take s:=by dsimp [atTime];split_ifs <;> omega

/--
---
conclusion: Lax552819.CompletionWindows.sequence
---
At each tick retain every earlier wire, advance the ordered sweep, then compress the wires whose destination has just finished. The complete clock makes every endpoint and link ready by that deadline. Concatenate these binary steps to reach the fully compressed partition.
-/
theorem sequence (bd:Bounded p) (room:2*l≤2*d+2) (hq:0<q) (pick:X→Fin l)
    (ord:Ordered sys t q (T+z.cutoff)) (done:Prepared c Finset.univ kept)
    (ready:Needs p hm kept q (atTime t q T)) (coords:∀x i,1≤(atTime t q T).take (.coordinate x i))
    (times:LinkTimes p hm z) (ports:∀s,t.port s=if old.port s<T then old.port s else T+z.t.port s)
    (banks:∀f,t.bank f=if old.bank f<T then old.bank f else T+z.t.bank f):
    Staged c ix hm z t T kept:=by
  classical
  unfold Staged
  intro state
  have readyKept (k):Needs p hm kept q (atTime t q (T+k)):=fun u on s endAt=>(ready u on s endAt).trans (later c t (by omega) _)
  have readyAt (k):Needs p hm (wiresAt c ix hm z kept k) q (atTime t q (T+k)):=
    unionReady p hm _ _ _ (readyKept k) (usable c ix hm z times old t T ports banks k).1
  have prepared (k):Prepared c Finset.univ (wiresAt c ix hm z kept k):=by
    intro a mem;obtain ⟨u,v,w⟩:=done a mem;exact ⟨Finset.mem_union_left _ u,Finset.mem_union_left _ v,Finset.mem_union_left _ w⟩
  have mark (k)(x)(i):1≤(atTime t q (T+k)).take (.coordinate x i):=(coords x i).trans (later c t (by omega) _)
  have both (k:ℕ) (hk:k<z.cutoff):Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+70))
      (state (wiresAt c ix hm z kept k) k) (state (wiresAt c ix hm z kept k) (k+1)) ∧
      Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+79))
      (state (wiresAt c ix hm z kept k) (k+1)) (state (wiresAt c ix hm z kept (k+1)) (k+1)):=by
    have ordered:Ordered sys t q (T+(k+1)):=⟨ord.size,ord.target,fun f s i role before=>ord.source f s i role (by omega)⟩
    have act:Active (Finset.univ:Finset (Atom X l)) pick (atTime t q (T+(k+1))):=fun _ _ _ _=>.inl (Finset.mem_univ _)
    have sweep:=Lax552819.VariableHistory.transport c ix hm Finset.univ (wiresAt c ix hm z kept k) bd pick t (T+k) (T+(k+1))
      (by omega) ordered act (prepared k) room (readyAt k) (mark k)
    have steady:Needs p hm (wiresAt c ix hm z kept k) q (atTime t q (T+(k+1))):=fun u on s endAt=>
      (readyAt k u on s endAt).trans (later c t (by omega) _)
    have next:=usable c ix hm z times old t T ports banks (k+1)
    have add:=Lax552819.VariableDelivery.compress c ix hm Finset.univ (wiresAt c ix hm z kept k) (finished p hm z (k+1)) hq bd
      pick t (T+(k+1)) ordered act (prepared k) room steady next.1 (mark (k+1)) next.2
    have step:(wiresAt c ix hm z kept k)∪(finished p hm z (k+1))=wiresAt c ix hm z kept (k+1):=by
      unfold wiresAt;rw [Finset.union_assoc,Finset.union_eq_right.mpr (increasing p hm z (Nat.le_succ k))]
    rw [step] at add
    exact And.intro (VariableHistory.retype _ _ _ _ sweep) (VariableHistory.retype _ _ _ _ add)
  refine ⟨both,?_⟩
  have run (k:ℕ) (within:k≤z.cutoff):Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+79))
      (state kept 0) (state (wiresAt c ix hm z kept k) k):=by
    induction k with
    | zero=>rw [wiresAt,first,Finset.union_empty]
    | succ k ih=>
      obtain ⟨s,a⟩:=both k (by omega)
      exact ((ih (by omega)).trans (VariableJoin.liftCap (by omega) s)).trans a
  simpa only [wiresAt,full,Finset.union_eq_right.mpr (Finset.subset_univ _)] using run z.cutoff le_rfl
end Program
end Lax552819Proofs.CompletionWindows
