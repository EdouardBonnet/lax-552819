import Lax552819.SerialDelivery
import Lax552819Proofs.RelayCompression

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.SerialDelivery
open Lax552819 Lax552819.SerialDelivery PortPaths PortPhysical PortIncidence PortForward PortEvents BankModel BankNetwork ContractionStages GridStrips
open Lax228581.TwinWidth
open Lax552819Proofs.PortForward (Clock Admissible)
variable {S X J E : Type} {m l d ns ne : ℕ} (p : Plan S X J E m l)
variable (c : Clock p d) (T : ℕ) (pick : X→Fin l)

private theorem other (hm : 2≤m) (skip : Option (Fin m)) : ∃i:Fin m,skip≠some i:=by
  let a:Fin m:=⟨0,by omega⟩
  let b:Fin m:=⟨1,by omega⟩
  by_cases e:skip=some a
  · exact ⟨b,fun eq=>by have:=congrArg Fin.val (Option.some.inj (e.symm.trans eq));dsimp only [a,b] at this;omega⟩
  · exact ⟨a,e⟩

theorem before (hm : 2≤m) (ok : Admissible p c T pick) (e : E) (early : c.time (.inl (p.stop e))<T) :
    c.time (Full (p.start e))<c.time (.inl (p.stop e)) := by
  have prior (k : Link E J d) (before : c.time (target p k)<T) {z : Site S X J E m l d} (identical : ∀i,source p k i=z) :
      c.time z<c.time (target p k):=by
    obtain ⟨i,usable⟩:=other hm (c.omitted k)
    simpa only [identical] using (ok.ordinary k before i).resolve_left usable
  have priorRelay (i : Fin (d+1)) (ready : c.time (.inr (e,i))<T) : c.time (Full (p.start e))<c.time (.inr (e,i)):=by
    induction i using Fin.induction with
    | zero=>exact prior (.enter e) ready (fun _=>rfl)
    | succ j ih=>
      have step:c.time (.inr (e,j.castSucc))<c.time (.inr (e,j.succ)):=prior (.next e j) ready (fun _=>rfl)
      exact (ih (step.trans ready)).trans step
  have last:c.time (.inr (e,Fin.last d))<c.time (.inl (p.stop e)):=prior (.leave e) early (fun _=>rfl)
  exact (priorRelay _ (last.trans early)).trans last

def stamp (a b limit : ℕ) := a*(limit+1)+b
theorem lift {a b i j n : ℕ} (h : a<b) (cap : i≤n) : stamp a i n<stamp b j n:=by
  have e:(a+1)*(n+1)≤b*(n+1):=Nat.mul_le_mul_right _ h
  simp only [Nat.add_mul,Nat.one_mul,stamp] at *;omega
private theorem lower {a b i n : ℕ} (h:a<b) (cap:i≤n) : stamp a i n<b*(n+1):=by
  simpa [stamp] using (lift (j:=0) h cap)
private theorem inject {a b i j n : ℕ} (hi : i≤n) (hj : j≤n) (eq : stamp a i n=stamp b j n) : a=b ∧ i=j:=by
  have k:a=b:=by
    rcases lt_trichotomy a b with h|h|h
    · exact (ne_of_lt (lift h hi) eq).elim
    · exact h
    · exact (ne_of_lt (lift h hj) eq.symm).elim
  subst b
  exact ⟨rfl,Nat.add_left_cancel eq⟩

variable (sn : Sink S X J m l≃Fin ns) (en : E≃Fin ne)
def rank (s : Sink S X J m l) := stamp (c.time (.inl s)) (sn s).val ns
def slot (e : E):=stamp (rank p c sn (p.stop e)) (en e).val ne
def closeSlot (s : Sink S X J m l):=stamp (rank p c sn s) ne ne
def enterAt (e : E) (j : Fin (d+1)):=stamp (slot p c sn en e) (j.val+1) (d+1)
def finishAt (s : Sink S X J m l):=stamp (closeSlot p c sn (ne:=ne) s) 1 (d+1)
def cutoff (T ns ne d : ℕ):=T*(ns+1)*(ne+1)*(d+2)

def serial : Clock p d where
  time
    | .inl s=>if c.time (.inl s)<T then finishAt p c sn (ne:=ne) s else cutoff T ns ne d
    | .inr (e,j)=>if c.time (.inl (p.stop e))<T then enterAt p c sn en e j else cutoff T ns ne d
  omitted k:=c.omitted k

theorem rank_order {s z : Sink S X J m l} (early:c.time (.inl s)<c.time (.inl z)) :
    rank p c sn s<rank p c sn z:=lift early (sn s).isLt.le
private theorem enters (e : E) (j : Fin (d+1)) (yes:c.time (.inl (p.stop e))<T) :
    enterAt p c sn en e j<cutoff T ns ne d:=by
  have a:rank p c sn (p.stop e)<T*(ns+1):=lower yes (sn (p.stop e)).isLt.le
  have b:slot p c sn en e<T*(ns+1)*(ne+1):=lower a (en e).isLt.le
  exact lower b (by have:=j.isLt;omega)
private theorem finishes (s : Sink S X J m l) (yes:c.time (.inl s)<T) :
    finishAt p c sn (ne:=ne) s<cutoff T ns ne d:=by
  have a:rank p c sn s<T*(ns+1):=lower yes (sn s).isLt.le
  have b:closeSlot p c sn (ne:=ne) s<T*(ns+1)*(ne+1):=lower a le_rfl
  exact lower b (by omega)
theorem afterWire (e : E) (i : Fin (d+1)) : enterAt p c sn en e i<finishAt p c sn (ne:=ne) (p.stop e):=by
  have h:slot p c sn en e<closeSlot p c sn (ne:=ne) (p.stop e):=by
    dsimp only [slot,closeSlot,stamp];have:=(en e).isLt;omega
  exact lift h (by have:=i.isLt;omega)

theorem admissible (hm : 2≤m) (ok : Admissible p c T pick) :
    Admissible p (serial p c T sn en) (cutoff T ns ne d) pick:=by
  constructor
  · intro k early i
    cases k with
    | enter e=>
      change (if c.time (.inl (p.stop e))<T then enterAt p c sn en e 0 else cutoff T ns ne d)<_ at early
      split at early
      · next yes=>
        have less:=before p c T pick hm ok e yes
        have blocks:closeSlot p c sn (ne:=ne) (.full (p.start e))<slot p c sn en e:=
          lift (rank_order p c sn less) le_rfl
        right
        change (if c.time (Full (p.start e))<T then finishAt p c sn (ne:=ne) _ else _)<(if c.time (.inl (p.stop e))<T then _ else _)
        rw [if_pos (less.trans yes),if_pos yes];exact lift blocks (by omega)
      · omega
    | next e j=>
      change (if c.time (.inl (p.stop e))<T then _ else _)<_ at early
      split at early
      · next yes=>
        right
        simp only [serial,source,target,if_pos yes,enterAt,stamp,Fin.val_succ,Fin.val_castSucc]
        omega
      · omega
    | leave e=>
      change (if c.time (.inl (p.stop e))<T then _ else _)<_ at early
      split at early
      · next yes=>
        right;simpa only [serial,source,target,if_pos yes] using afterWire p c sn en e (Fin.last d)
      · omega
    | formula j=>
      change (if c.time (Full (p.formulaOut j))<T then _ else _)<_ at early
      split at early
      · next yes=>
        rcases ok.ordinary (.formula j) yes i with mask|sourceEarly
        · exact .inl mask
        · right
          change c.time (.inl (.pin j i))<c.time (Full (p.formulaOut j)) at sourceEarly
          have rr:=rank_order p c sn sourceEarly
          have blocks:closeSlot p c sn (ne:=ne) (.pin j i)<closeSlot p c sn (ne:=ne) (.full (p.formulaOut j)):=lift rr le_rfl
          change (if c.time (.inl (.pin j i))<T then _ else _) < (if c.time (Full (p.formulaOut j))<T then _ else _)
          rw [if_pos (sourceEarly.trans yes),if_pos yes]
          exact lift (n:=d+1) (i:=1) (j:=1) blocks (by omega)
      · omega
  · intro x b early
    change (if c.time (Full (p.rawOut x b))<T then _ else _)<_ at early
    split at early
    · next yes=>
      refine ⟨?_,(ok.raw x b yes).2⟩
      simp [serial,if_pos yes,finishAt,stamp]
    · omega

theorem no_overlap (e f : E) (i j : Fin (d+1)) (t : ℕ)
    (a : enterAt p c sn en e 0≤t) (b : t≤enterAt p c sn en e i)
    (u : enterAt p c sn en f 0≤t) (v : t≤enterAt p c sn en f j) : e=f:=by
  have eq:slot p c sn en e=slot p c sn en f:=by
    rcases lt_trichotomy (slot p c sn en e) (slot p c sn en f) with h|h|h
    · have x:enterAt p c sn en e i<enterAt p c sn en f 0:=lift h (by have:=i.isLt;omega)
      omega
    · exact h
    · have x:enterAt p c sn en f j<enterAt p c sn en e 0:=lift h (by have:=j.isLt;omega)
      omega
  exact en.injective (Fin.ext (inject (en e).isLt.le (en f).isLt.le eq).2)

theorem distinct_ends (e f : E) (diff : p.stop e≠p.stop f) :
    finishAt p c sn (ne:=ne) (p.stop e)<enterAt p c sn en f 0 ∨
      finishAt p c sn (ne:=ne) (p.stop f)<enterAt p c sn en e 0:=by
  have neq:rank p c sn (p.stop e)≠rank p c sn (p.stop f):=by
    intro eq
    exact diff (sn.injective (Fin.ext (inject (sn (p.stop e)).isLt.le (sn (p.stop f)).isLt.le eq).2))
  rcases lt_or_gt_of_ne neq with h|h
  · exact .inl (lift (lift h le_rfl) (by omega))
  · exact .inr (lift (lift h le_rfl) (by omega))

variable {q N : ℕ}
variable [DecidableEq E] [DecidableEq J] [DecidableEq S] [DecidableEq X]
variable [Fintype S] [Fintype X] [Fintype E] [Fintype J]
def Startup (hm:0<m) (z:Delivery p hm d q pick):Prop:=
  (∀x i,z.schedule.port (.coordinate x i)=0) ∧
  (∀s,0<z.schedule.port (.signal s)) ∧ ∀f,0<z.schedule.bank f

theorem timetable (hm:2≤m) (hq:0<q) (bounded:Bounded p) (pick:X→Fin l):
    ∃z:Delivery p (by omega) d q pick,Startup p pick (by omega) z:=by
  classical
  let sn:=Fintype.equivFin (Sink S X J m l)
  let en:=Fintype.equivFin E
  let a:=PortForward.earliestClock (d:=d) p pick
  let T:=PortForward.horizon p pick d
  let b:=serial p a T sn en
  let M:=cutoff T (Fintype.card (Sink S X J m l)) (Fintype.card E) d
  let t:=PortForward.times p b
  have active (s : Sink S X J m l) : a.time (.inl s)<T ↔ Live (d:=d) p pick (.inl s):=by
    by_cases yes:Live (d:=d) p pick (.inl s)
    · simp only [a,PortForward.earliestClock,if_pos yes,iff_true_intro yes,iff_true]
      exact Nat.lt_succ_of_le (Finset.le_sup (f:=PortForward.first p pick) (Finset.mem_univ (Sum.inl s)))
    · simp [a,T,PortForward.earliestClock,yes]
  have ok:=admissible p a T pick sn en hm (PortForward.clock_ok (d:=d) p pick)
  have ord:=PortForward.ordered p (by omega) hq b M pick ok
  have sel:=PortForward.selected (q:=q) p b M pick ok
  let z : Delivery p (by omega) d q pick:={
    schedule:=t,cutoff:=M,relay:=enterAt p a sn en,finish:=finishAt p a sn
    ordered:=ord,selected:=sel
    coordinates:=by
      intro x i
      have pos:0<M:=by dsimp only [M,cutoff,T,PortForward.horizon];positivity
      change 1 ≤ (if 0<M then q else 0)
      rw [if_pos pos];omega
    rawTime:=by intros;rfl
    liveEnd:=by
      rintro n s loc
      change b.time (site n)<M ↔ _
      rw [loc];change (if a.time (.inl s)<T then finishAt p a sn _ else M)<M ↔ _
      split
      · next yes=>exact iff_of_true (finishes p a T sn s yes) ((active s).mp yes)
      · next late=>exact iff_of_false (lt_irrefl _) (fun h=>late ((active s).mpr h))
    atRelay:=by intro e yes j i;exact if_pos ((active _).mpr yes)
    atStart:=by
      intro e yes i
      have endTime:=(active _).mpr yes
      have old:=before p a T pick hm (PortForward.clock_ok (d:=d) p pick) e endTime
      have earlier:=rank_order p a sn old
      have blocks:closeSlot p a sn (ne:=Fintype.card E) (.full (p.start e))<slot p a sn en e:=lift earlier le_rfl
      change (if a.time (Full (p.start e))<T then finishAt p a sn (ne:=Fintype.card E) _ else _) < enterAt p a sn en e 0
      rw [if_pos (old.trans endTime)]
      exact lift (n:=d+1) (i:=1) (j:=1) blocks (by omega)
    atTerminal:=by
      intro s yes i
      have eq:site (E:=E) (terminal d s i)=Sum.inl s:=by cases s <;> rfl
      change b.time (site (terminal d s i))=_
      rw [eq];exact if_pos ((active s).mpr yes)
    firstLink:=by intro e yes g;exact if_pos ((active _).mpr yes)
    nextLink:=by intro e yes j g;exact if_pos ((active _).mpr yes)
    atBank:=by intro e yes g;exact if_pos ((active _).mpr yes)
    consecutive:=by intro e j;simp [enterAt,stamp,Fin.val_succ,Nat.add_assoc]
    beforeFinish:=afterWire p a sn en
    separated:=no_overlap p a sn en
    destinations:=distinct_ends p a sn en }
  have pos:0<M:=by dsimp only [M,cutoff,T,PortForward.horizon];positivity
  have positive (s:Site S X J E m l d):0<b.time s:=by
    cases s with
    | inl dest=>change 0<(if _ then finishAt p a sn dest else M);split <;> first | exact pos | exact Nat.succ_pos _
    | inr path=>obtain ⟨e,j⟩:=path;change 0<(if _ then enterAt p a sn en e j else M);split <;> first | exact pos | exact Nat.add_pos_right _ (Nat.succ_pos _)
  refine ⟨z,fun _ _=>rfl,fun s=>positive (site s),?_⟩
  intro f
  cases f with
  | raw x b g=>exact positive (Full (p.rawOut x b))
  | ordinary l g=>exact positive (target p l)

theorem execute (hm : 2≤m) (hq : 0<q) (bounded : Bounded p)
    (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d≃Fin N) (pick : X→Fin l) :
    Execution p (by omega) num pick:=by
  obtain ⟨z,_⟩:=timetable (d:=d) p hm hq bounded pick
  exact ⟨z,Lax552819.PortIncidence.scheduled p bounded (by omega) hq num z.schedule z.cutoff z.ordered pick z.selected⟩

section Forest
open PortAssembly ProjectionGames
variable {g : Game} {m L d N : ℕ} (o : Order g m L) (hm : 2≤m) (num : Vertices o d (2^m)≃Fin N)
/--
---
conclusion: Lax552819.SerialDelivery.perfect
---
Rank destinations first by their activation time and then by a unique number. Within each destination reserve a distinct interval for each incoming wire and a later tick for the destination itself. Every ordinary connection has an unomitted source when $m$ is at least 2. Its source precedes the destination along the whole wire. Thus the new clock is legal, has the stated disjoint delivery times, and still reaches the full frontier.
-/
theorem perfect (yes : Perfect g) : ∃pick : Var g L→Fin (L+1),
    Execution (forestPlan o) (by omega) num pick ∧ (∀z∈frontier o d,Live (forestPlan o) pick z) := by
  classical
  obtain ⟨pick,_,front,_⟩:=Lax552819.RelayCompression.perfect o (by omega) num yes
  have degree:=Lax552819.PortIncidence.program_bounded (program o) o.atoms (PortParents.forest_edges o)
  exact ⟨pick,execute (forestPlan o) hm (Nat.two_pow_pos _) degree num pick,front⟩

end Forest
end Lax552819Proofs.SerialDelivery
