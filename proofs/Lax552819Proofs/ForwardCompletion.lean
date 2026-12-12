import Lax552819.CompletionWindows
import Lax552819Proofs.RawRoutes

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.ForwardCompletion
open Lax552819.ForwardCompletion
open Lax552819 PortTrees PortFormulas PortCatalog PortProgram PortPhysical PortPaths PortForward PortEvents PortIncidence BankModel BankNetwork ContractionStages
variable {A X : Type} {m l v f n d q:ℕ}

def level : (h:ℕ) → (t:Trees m A h) → Nodes h t → ℕ
  | 0,_,_ => 0
  | _+1,.inl _,_ => 0
  | h+1,.inr _,none => h+1
  | h+1,.inr t,some ⟨i,s⟩ => level h (t i) s

theorem below (h:ℕ) (t:Trees m A h) (s:Nodes h t) : level h t s≤h:=by
  induction h with
  | zero=>exact le_rfl
  | succ h ih=>
    cases t with
    | inl=>exact Nat.zero_le _
    | inr t=>cases s with
      | none=>exact le_rfl
      | some s=>obtain ⟨i,s⟩:=s;exact (ih (t i) s).trans (Nat.le_succ _)

theorem falls (h:ℕ) (t:Trees m A h) (s:Nodes h t) (children:Fin m→Nodes h t) (e:op h t s=.node children) (i:Fin m) :
    level h t (children i)<level h t s:=by
  induction h with
  | zero=>contradiction
  | succ h ih=>
    cases t with
    | inl=>contradiction
    | inr kids=>cases s with
      | none=>
        have eq:=Op.node.inj e
        subst children
        exact Nat.lt_succ_of_le (below h (kids i) (root h (kids i)))
      | some s=>
        obtain ⟨j,s⟩:=s
        change (op h (kids j) s).rename id (fun z=>some ⟨j,z⟩)=.node children at e
        cases eq:op h (kids j) s with
        | atom a=>rw [eq] at e;contradiction
        | node ch=>
          rw [eq] at e
          have aligned:=Op.node.inj e
          subst children
          exact ih _ s ch eq

open PortAssembly ProjectionGames
noncomputable def heightAt {g:Game} {L:ℕ} (o:Order g m L) (j:Fin (nsite g m L)) :=
  let s:=o.sites.symm j
  level (height s.1.1) s.1.2.val s.2

private theorem lookup {g:Game} {L:ℕ} (o:Order g m L) (t:Root g m L) (s:Nodes (height t.1) t.2.val) :
    heightAt o (o.sites ⟨t,s⟩)=level (height t.1) t.2.val s:=by
  dsimp only [heightAt];rw [Equiv.symm_apply_apply]

theorem forestFalls {g:Game} {L:ℕ} (o:Order g m L) (j:Fin (nsite g m L)) (children:Fin m→Fin (nsite g m L))
    (e:(program o).op j=.node children) (i:Fin m) : heightAt o (children i)<heightAt o j:=by
  obtain ⟨⟨t,s⟩,rfl⟩:=o.sites.surjective j
  dsimp only [program] at e
  rw [Equiv.symm_apply_apply] at e
  cases inner:op (height t.1) t.2.val s with
  | atom a=>rw [inner] at e;contradiction
  | node ch=>
    rw [inner] at e
    have eq:=Op.node.inj e
    subst children
    simpa only [Function.comp_apply,lookup] using falls (height t.1) t.2.val s ch inner i

section Program
variable [DecidableEq X] (c:Program X m l v f) (ix:Atom X l≃Fin n) (lev:Fin v→ℕ)
def limit := v+5+2*(Finset.univ.sup lev)
def core : Sink (SignalName X l v f n) X (Gate c) m l→ℕ
  | .full (.raw _)=>1
  | .full (.copy _ i)=>2+i.val
  | .full (.expr j)=>v+4+2*lev j
  | .pin j _=>v+3+2*lev j.val.1
  | .full (.collect i)=>limit lev+1+i.val
  | .full .output=>limit lev+f+3
  | .full (.send i)=>limit lev+f+4+i.val
  | .full (.entry _)=>limit lev+f+n+6
  | .guard _ _=>limit lev+f+n+7

theorem along (smaller:∀j ch,c.op j=.node ch → ∀i,lev (ch i)<lev j) (w:Wire c n) :
    core c lev (.full ((plan c ix).start w)) < core c lev ((plan c ix).stop w):=by
  cases w with
  | raw=>simp [core,plan,start]
  | copy a i=>simp [core,plan,start]
  | leaf j=>obtain ⟨⟨j,a⟩,e⟩:=j;have bound:=j.isLt;simp [core,plan,start];omega
  | child j i=>obtain ⟨⟨j,ch⟩,e⟩:=j;have lt:=smaller j ch e i;simp [core,plan,start];omega
  | term i=>
    have mx:lev (c.root i)≤Finset.univ.sup lev:=Finset.le_sup (Finset.mem_univ _)
    simp [core,plan,start,limit];omega
  | prev | last | distribute | next=>simp [core,plan,start] <;> omega
  | entry a=>have bound:=(ix a).isLt;simp [core,plan,start];omega
  | guard=>simp [core,plan,start]

def shape : PortForward.Clock (plan c ix) d where
  time | .inl s=>core c lev s | .inr _=>0
  omitted _:=none

variable [Fintype X]
noncomputable def dated : PortForward.Clock (plan c ix) d:=by
  classical
  let p:=plan c ix
  let b:=shape (d:=d) c ix lev
  let sn:=Fintype.equivFin (Sink (SignalName X l v f n) X (Gate c) m l)
  let en:=Fintype.equivFin (Wire c n)
  refine ⟨?_,fun _=>none⟩
  intro z
  exact match z with
    | .inl s=>SerialDelivery.finishAt p b sn (ne:=Fintype.card (Wire c n)) s
    | .inr (e,j)=>SerialDelivery.enterAt p b sn en e j

theorem precedes (smaller:∀j ch,c.op j=.node ch → ∀i,lev (ch i)<lev j) (k:Link (Wire c n) (Gate c) d) (i:Fin m) :
    (dated c ix lev).time (source (plan c ix) k i)<(dated c ix lev).time (target (plan c ix) k):=by
  classical
  let p:=plan c ix
  let b:=shape (d:=d) c ix lev
  let sn:=Fintype.equivFin (Sink (SignalName X l v f n) X (Gate c) m l)
  let en:=Fintype.equivFin (Wire c n)
  let ne:=Fintype.card (Wire c n)
  cases k with
  | enter e=>
    have r:=SerialDelivery.rank_order p b sn (s:=.full (p.start e)) (z:=p.stop e) (along c ix lev smaller e)
    have blocks:SerialDelivery.closeSlot p b sn (ne:=ne) (.full (p.start e))<SerialDelivery.slot p b sn en e:=
      SerialDelivery.lift r le_rfl
    exact SerialDelivery.lift (n:=d+1) (i:=1) (j:=1) blocks (by omega)
  | next e j=>
    change SerialDelivery.enterAt p b sn en e j.castSucc<SerialDelivery.enterAt p b sn en e j.succ
    simp [SerialDelivery.enterAt,SerialDelivery.stamp]
  | leave e=>exact SerialDelivery.afterWire p b sn en e (Fin.last d)
  | formula j=>
    have r:=SerialDelivery.rank_order p b sn (s:=.pin j i) (z:=.full (p.formulaOut j)) (by
      change v+3+2*lev j.val.1<v+4+2*lev j.val.1;omega)
    have blocks:SerialDelivery.closeSlot p b sn (ne:=ne) (.pin j i)<SerialDelivery.closeSlot p b sn (ne:=ne) (.full (p.formulaOut j)):=
      SerialDelivery.lift r le_rfl
    exact SerialDelivery.lift (n:=d+1) (i:=1) (j:=1) blocks (by omega)
end Program



section Program
variable [DecidableEq X] [Fintype X] (c:Program X m l v f) (ix:Atom X l≃Fin n) (lev:Fin v→ℕ)
variable (smaller:∀j ch,c.op j=.node ch → ∀i,lev (ch i)<lev j) (hm:0<m) (hq:0<q)

include smaller hq in
theorem timedSchedule : ∃z:FullSchedule (plan c ix) hm d q, Lax552819.CompletionWindows.LinkTimes (plan c ix) hm z:=by
  classical
  let p:=plan c ix
  let b:=shape (d:=d) c ix lev
  let clk:=dated (d:=d) c ix lev
  let t:=PortForward.times p clk
  let D:=net p hm d
  let cap:=max (Finset.univ.sup t.port) (Finset.univ.sup t.bank)+1
  have ports (s):t.port s<cap:=Nat.lt_succ_of_le ((Finset.le_sup (Finset.mem_univ s)).trans (le_max_left ..))
  have banks (f):t.bank f<cap:=Nat.lt_succ_of_le ((Finset.le_sup (Finset.mem_univ f)).trans (le_max_right ..))
  have ordered:Ordered (system D q) t q cap:=by
    apply PortForward.orderedWith p hm hq clk cap
    · exact fun k _ i=>.inr (precedes c ix lev smaller k i)
    · intro x b _
      change 0<SerialDelivery.stamp _ 1 (d+1)
      simp [SerialDelivery.stamp]
  have early (f s i) (role:(system D q).role f s=.source i):t.port s<t.bank f:=by
    rcases ordered.source f s i role (banks f) with prior|mask
    · exact prior
    · have eq:=mask (fun _=>false) (fun _=>true) (by cases f <;> rfl)
      contradiction
  let sn:=Fintype.equivFin (Sink (SignalName X l v f n) X (Gate c) m l)
  let en:=Fintype.equivFin (Wire c n)
  let ne:=Fintype.card (Wire c n)
  refine ⟨⟨t,cap,ordered,ports,banks,early,SerialDelivery.enterAt p b sn en,
    SerialDelivery.finishAt p b sn (ne:=ne),fun _ _ _=>rfl,?_,SerialDelivery.afterWire p b sn en,?_,
    SerialDelivery.no_overlap p b sn en,SerialDelivery.distinct_ends p b sn en⟩,?_⟩
  · intro s i;cases s <;> rfl
  · intro e j;simp [SerialDelivery.enterAt,SerialDelivery.stamp,Nat.add_assoc]
  · exact ⟨fun e i=>precedes c ix lev smaller (.enter e) i,fun _ _=>rfl,fun _ _ _=>rfl,fun _ _=>rfl⟩

include hq smaller in
theorem continueTimed : Lax552819.CompletionWindows.Timed (plan c ix) hm d q:=by
  obtain ⟨z,times⟩:=timedSchedule (d:=d) c ix lev smaller hm hq
  refine ⟨z,times,fun old H oldOrd=>?_⟩
  let next:=RawRoutes.join old z.t H
  refine ⟨next,RawRoutes.ordered _ old z.t H z.cutoff oldOrd z.ordered (fun f s i h _=>z.earlier f s i h),
    RawRoutes.atStart _ _ _ _,?_,?_,fun _=>rfl,fun _=>rfl⟩
  · intro s
    have finish:=z.allPorts s
    have earlier:next.port s<H+z.cutoff:=by change RawRoutes.joinTime H (old.port s) (z.t.port s)<_;unfold RawRoutes.joinTime;split <;> omega
    simp [atTime,earlier]
  · intro f
    have finish:=z.allBanks f
    have earlier:next.bank f<H+z.cutoff:=by change RawRoutes.joinTime H (old.bank f) (z.t.bank f)<_;unfold RawRoutes.joinTime;split <;> omega
    simp [atTime,earlier]

include hq smaller in
theorem schedule : Nonempty (FullSchedule (plan c ix) hm d q):=by
  obtain ⟨z,_⟩:=timedSchedule (d:=d) c ix lev smaller hm hq;exact ⟨z⟩

include hq smaller in
theorem continueAll : Continued (plan c ix) hm d q:=by
  obtain ⟨z,_,time⟩:=continueTimed (d:=d) c ix lev smaller hm hq;exact ⟨z,time⟩

end Program

section Forest
variable {g:Game} {m L d q:ℕ} (o:Order g m L) (hm:0<m)
/--
---
conclusion: Lax552819.CompletionWindows.clock
---
The explicit serial ranking places every source before the first relay. Each enter, successor and exit bank has the time of its target, including groups without a target slot. The append operation preserves these deadlines for the newly scheduled part.
-/
theorem clock (hq:0<q):Lax552819.CompletionWindows.Timed (forestPlan o) hm d q:=
  continueTimed (program o) o.atoms (heightAt o) (forestFalls o) hm hq

/--
---
conclusion: Lax552819.ForwardCompletion.allForward
---
Induct on the addresses of the original finite formula trees. A gate has strictly greater remaining height than each child. Enumerate the occurrence chains before the expressions, and route each child through its dedicated pin before its parent. The collector and the guard distribution follow the expressions. Refining these ranks by destination and wire gives disjoint relay intervals. The old prefix keeps its times and masks, and every previously unprocessed bank finds all its sources ready.
-/
theorem allForward (hq:0<q) : Continued (forestPlan o) hm d q :=
  continueAll (program o) o.atoms (heightAt o) (forestFalls o) hm hq
end Forest

end Lax552819Proofs.ForwardCompletion
