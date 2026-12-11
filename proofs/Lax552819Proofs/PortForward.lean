import Lax552819.PortForward
import Lax552819Proofs.PortIncidence
import Lax552819Proofs.PortActivation
import Mathlib.Tactic

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.PortForward
open Lax552819 Lax552819.PortForward
open PortPaths PortPhysical PortProgram PortEvents BankModel BankNetwork PortIncidence ContractionStages
open GridStrips (parts)
variable {S X J E : Type} {m l d q N : ℕ} (p : Plan S X J E m l)
private theorem source_eq (hm : 0<m) (e : Link E J d) (i : Fin m) :
    site ((net p hm d).input e i)=source p e i := by cases e <;> rfl

private theorem terminal_eq (s : Sink S X J m l) (i : Fin (slots s)) :
    site (E:=E) (d:=d) (terminal d s i)=Sum.inl s := by cases s <;> rfl

private theorem target_eq (hm : 0<m) (e : Link E J d) (i : Fin ((net p hm d).arity e)) :
    site ((net p hm d).target e i)=target p e := by
  cases e with
  | leave e => exact terminal_eq _ _
  | enter | next | formula => rfl

structure Clock (p : Plan S X J E m l) (d : ℕ) where
  time : Site S X J E m l d→ℕ
  omitted : Link E J d→Option (Fin m)

def times (c : Clock p d) : Times (Position S X J E m l d) (Family (Link E J d) X l m) m where
  port
    | .signal n => c.time (site n)
    | _ => 0
  bank
    | .ordinary e _ => c.time (target p e)
    | .raw x b _ => c.time (Full (p.rawOut x b))
  mask
    | .ordinary e _, w => match c.omitted e with
      | some i => w i
      | none => false
    | .raw ..,_ => false

structure Admissible (c : Clock p d) (T : ℕ) (pick : X→Fin l) : Prop where
  ordinary : ∀e,c.time (target p e)<T → ∀i, c.omitted e=some i ∨ c.time (source p e i)<c.time (target p e)
  raw : ∀x b,c.time (Full (p.rawOut x b))<T → 0<c.time (Full (p.rawOut x b)) ∧ b=pick x

theorem orderedWith (hm : 0<m) (hq : 0<q) (c : Clock p d) (T : ℕ) (ordinary : ∀e,c.time (target p e)<T → ∀i,c.omitted e=some i ∨ c.time (source p e i)<c.time (target p e))
    (raw : ∀x b,c.time (Full (p.rawOut x b))<T → 0<c.time (Full (p.rawOut x b))) :
    Ordered (system (net p hm d) q) (times p c) q T := by
  classical
  let D:=net p hm d
  refine ⟨?_,?_,?_⟩
  · intro place;cases place <;> first | exact le_rfl | exact hq
  · intro f place roleEq
    cases f with
    | ordinary e g =>
      cases place with
      | signal n =>
        by_cases hit : ∃i,n=D.target e i ∧ groupOf (D.bound e) i=g
        · obtain ⟨i,rfl,_⟩:=hit
          exact congrArg c.time (target_eq p hm e i).symm
        · change role D (.ordinary e g) (.signal n)=.target at roleEq
          dsimp only [role] at roleEq
          rw [if_neg hit] at roleEq
          split_ifs at roleEq
      | coordinate | spare => contradiction
    | raw x b g =>
      cases place with
      | signal n =>
        change role D (.raw x b g) (.signal n)=.target at roleEq
        dsimp only [role] at roleEq
        split_ifs at roleEq with guard hit
        obtain ⟨i,rfl,_⟩:=hit;rfl
      | coordinate y i =>
        change role D (.raw x b g) (.coordinate y i)=.target at roleEq
        dsimp only [role] at roleEq;split_ifs at roleEq
      | spare => contradiction
  · intro f place i roleEq early
    cases f with
    | ordinary e g =>
      cases place with
      | signal n =>
        change role D (.ordinary e g) (.signal n)=.source i at roleEq
        dsimp only [role] at roleEq
        split_ifs at roleEq with targetHit hit
        have same := Role.source.inj roleEq
        have pinEq : n=D.input e i := same ▸ hit.2.choose_spec
        subst n
        rcases ordinary e early i with omitted|before
        · exact .inr (by simp [times,omitted])
        · exact .inl (by simpa only [times,source_eq,D] using before)
      | coordinate | spare => contradiction
    | raw x b g =>
      cases place with
      | signal n =>
        change role D (.raw x b g) (.signal n)=.source i at roleEq
        dsimp only [role] at roleEq;split_ifs at roleEq
      | coordinate y j =>
        exact .inl (raw x b early)
      | spare => contradiction

theorem ordered (hm : 0<m) (hq : 0<q) (c : Clock p d) (T : ℕ) (pick : X→Fin l) (ok : Admissible p c T pick) :
    Ordered (system (net p hm d) q) (times p c) q T :=
  orderedWith p hm hq c T ok.ordinary (fun x b h => (ok.raw x b h).1)

theorem selected (c : Clock p d) (T : ℕ) (pick : X→Fin l) (ok : Admissible p c T pick) :
    Selected (atTime (times p c) q T) pick := by
  intro x b g active
  by_cases h : c.time (Full (p.rawOut x b))<T
  · exact (ok.raw _ _ h).2
  · simp [atTime,times,h] at active


variable (pick : X→Fin l)
private theorem rule_mono {u v : Site S X J E m l d→Prop} (inc : ∀z,u z→v z) {z : Site S X J E m l d}
    (proof : Rule p pick u z) : Rule p pick v z := by
  refine ⟨proof.1,?_⟩
  intro e hit
  obtain ⟨skip,all⟩:=proof.2 e hit
  exact ⟨skip,fun i=>(all i).imp_right (inc _)⟩

theorem monotone (k : ℕ) (z : Site S X J E m l d) (h : round p pick k z) : round p pick (k+1) z := by
  induction k generalizing z with
  | zero => contradiction
  | succ k ih => exact rule_mono p pick ih h

theorem advance {k n : ℕ} (kn : k≤n) (z : Site S X J E m l d) (h : round p pick k z) : round p pick n z := by
  induction n,kn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact monotone p pick n z ih

noncomputable def first (z : Site S X J E m l d) : ℕ := by
  classical
  exact if live : Live p pick z then Nat.find live else 0

private theorem first_ready {z : Site S X J E m l d} (h : Live p pick z) : round p pick (first p pick z) z := by
  classical
  simp only [first,dif_pos h]
  exact Nat.find_spec h

private theorem earliest {z : Site S X J E m l d} {k : ℕ} (h : round p pick k z) : first p pick z≤k := by
  classical
  have hz:Live p pick z:=⟨k,h⟩
  simp only [first,dif_pos hz]
  exact Nat.find_min' hz h

private theorem previous {z : Site S X J E m l d} (h : Live p pick z) :
    0<first p pick z ∧ Rule p pick (round p pick (first p pick z-1)) z := by
  have reached:=first_ready p pick h
  cases eq : first p pick z with
  | zero => rw [eq] at reached;contradiction
  | succ k =>
    rw [eq] at reached
    exact ⟨Nat.succ_pos _,by simpa only [Nat.succ_sub_one] using (show Rule p pick (round p pick k) z from reached)⟩

noncomputable def omitPin (e : Link E J d) : Option (Fin m) := by
  classical
  exact if h : Live p pick (target p e) then ((previous p pick h).2.2 e rfl).choose else none

variable [Fintype S] [Fintype X] [Fintype J] [Fintype E]
noncomputable def horizon (d : ℕ) := (Finset.univ : Finset (Site S X J E m l d)).sup (first p pick) + 1

private theorem within (z : Site S X J E m l d) : first p pick z<horizon p pick d :=
  Nat.lt_succ_of_le (Finset.le_sup (f:=first p pick) (Finset.mem_univ z))

theorem produce (z : Site S X J E m l d) (rule : Rule p pick (Live p pick) z) : Live p pick z := by
  refine ⟨horizon p pick d+1,rule_mono p pick ?_ rule⟩
  intro a h
  exact advance p pick (within p pick a).le a (first_ready p pick h)

noncomputable def earliestClock : Clock p d where
  time z := by classical exact if Live p pick z then first p pick z else horizon p pick d
  omitted := omitPin p pick

theorem clock_ok : Admissible p (earliestClock (d:=d) p pick) (horizon p pick d) pick := by
  classical
  have reached {z : Site S X J E m l d} (early : (earliestClock p pick).time z<horizon p pick d) : Live p pick z := by
    by_contra absent
    simp [earliestClock,absent] at early
  refine ⟨?_,?_⟩
  · intro e early i
    have h:=reached early
    have obligation:=((previous p pick h).2.2 e rfl).choose_spec i
    rcases obligation with skipped|before
    · exact .inl (by simpa only [earliestClock,omitPin,dif_pos h] using skipped)
    · have hs:Live p pick (source p e i):=⟨_,before⟩
      have firstLe:=earliest p pick before
      have pos:=(previous p pick h).1
      apply Or.inr
      simpa only [earliestClock,if_pos h,if_pos hs] using (show first p pick (source p e i)<first p pick (target p e) by omega)
  · intro x b early
    have h:=reached early
    obtain ⟨pos,rule⟩:=previous p pick h
    exact ⟨by simpa [earliestClock,h] using pos,rule.1 _ _ rfl⟩


theorem relay (e : E) (hs : Live (d:=d) p pick (Full (p.start e))) (t : Fin (d+1)) :
    Live p pick (.inr (e,t)) := by
  induction t using Fin.induction with
  | zero =>
    apply produce
    refine ⟨fun x b bad=>by contradiction,?_⟩
    intro u eq
    cases u with
    | enter v =>
      obtain rfl : v=e := (Prod.mk.inj (Sum.inr.inj eq)).1
      exact ⟨none,fun _=>.inr hs⟩
    | next v j =>
      have bad := (Prod.mk.inj (Sum.inr.inj eq)).2
      exact (Fin.succ_ne_zero j bad).elim
    | leave | formula => contradiction
  | succ j ih =>
    apply produce
    refine ⟨fun x b bad=>by contradiction,?_⟩
    intro u eq
    cases u with
    | enter v =>
      have bad := (Prod.mk.inj (Sum.inr.inj eq)).2
      exact (Fin.succ_ne_zero j bad.symm).elim
    | next v k =>
      obtain ⟨rfl,h⟩:=Prod.mk.inj (Sum.inr.inj eq)
      obtain rfl:=Fin.succ_injective d h
      exact ⟨none,fun _=>.inr ih⟩
    | leave | formula => contradiction

theorem sink (s : Sink S X J m l) (allow : Allowed (d:=d) p pick (.inl s))
    (external : ∀e,p.stop e=s → Live p pick (Full (p.start e) : Site S X J E m l d))
    (internal : ∀j,Sink.full (p.formulaOut j)=s → ∃skip : Option (Fin m),∀i,skip=some i ∨ Live p pick (.inl (.pin j i) : Site S X J E m l d)) :
    Live (d:=d) p pick (.inl s) := by
  apply produce
  refine ⟨allow,?_⟩
  intro u eq
  cases u with
  | enter | next => contradiction
  | leave e => exact ⟨none,fun _=>.inr (relay p pick e (external e (Sum.inl.inj eq)) (Fin.last d))⟩
  | formula j => exact internal j (Sum.inl.inj eq)

section Program
variable {v f n : ℕ} [DecidableEq X] (c : Program X m l v f) (ix : Atom X l≃Fin n)
theorem raw_live (a : Atom X l) (chosen : a.2=pick a.1) :
    Active (d:=d) c ix pick (.full (.raw a)) := by
  apply sink
  · intro x b hit
    obtain rfl : a=(x,b) := SignalName.raw.inj (Sink.full.inj (Sum.inl.inj hit))
    exact chosen
  · intro e h;cases e <;> simp [plan] at h
  · intro j h;simp [plan] at h

theorem copies (a : Atom X l) (chosen : a.2=pick a.1) (i : Fin (v+1)) :
    Active (d:=d) c ix pick (.full (.copy a i)) := by
  induction i using Fin.induction with
  | zero =>
    apply sink
    · intro x b h;simp [plan,Full] at h
    · intro e h
      cases e with
      | raw z => obtain rfl : z=a := (SignalName.copy.inj (Sink.full.inj h)).1
                 exact raw_live pick c ix _ chosen
      | copy z j => have bad:=(SignalName.copy.inj (Sink.full.inj h)).2;exact (Fin.succ_ne_zero j bad).elim
      | _ => simp [plan] at h
    · intro j h;simp [plan] at h
  | succ j ih =>
    apply sink
    · intro x b h;simp [plan,Full] at h
    · intro e h
      cases e with
      | raw z => have bad:=(SignalName.copy.inj (Sink.full.inj h)).2;exact (Fin.succ_ne_zero j bad.symm).elim
      | copy z k =>
        obtain ⟨rfl,place⟩:=SignalName.copy.inj (Sink.full.inj h)
        obtain rfl:=Fin.succ_injective v place
        exact ih
      | _ => simp [plan] at h
    · intro j h;simp [plan] at h

theorem child_pin (j : Gate c) (i : Fin m) (h : Active (d:=d) c ix pick (.full (.expr (j.val.2 i)))) :
    Active (d:=d) c ix pick (.pin j i) := by
  apply sink
  · intro x b eq;simp [plan,Full] at eq
  · intro e eq
    cases e with
    | child u k => obtain ⟨rfl,rfl⟩:=Sink.pin.inj eq;exact h
    | _ => simp [plan] at eq
  · intro j h;simp [plan] at h

private theorem skip_one (I : Finset (Fin m)) (enough : m-1≤I.card) :
    ∃skip : Option (Fin m),∀i,skip=some i ∨ i∈I := by
  classical
  by_cases missing : ∃i,i∉I
  · obtain ⟨i,hi⟩:=missing
    refine ⟨some i,?_⟩
    have count : Iᶜ.card≤1 := by rw [Finset.card_compl];simp;omega
    intro j
    by_cases h : j∈I
    · exact .inr h
    · exact .inl (congrArg some (Finset.card_le_one.mp count i (Finset.mem_compl.mpr hi) j (Finset.mem_compl.mpr h)))
  · exact ⟨none,fun i=>.inr (by by_contra h;exact missing ⟨i,h⟩)⟩

/--
---
conclusion: Lax552819.PortForward.expression
---
Induct on the activation round of the formula program. A chosen leaf receives its copy signal through its actual chain. A gate takes the unique missing pin, if any, and every other pin receives the earlier child expression through its own wire.
-/
theorem expression (k : ℕ) (j : Fin v)
    (live : PortActivation.round c (fun a=>pick a.1=a.2) k j) : Active (d:=d) c ix pick (.full (.expr j)) := by
  induction k generalizing j with
  | zero => contradiction
  | succ k ih =>
    rcases live with old|now
    · exact ih _ old
    apply sink
    · intro x b h;simp [plan,Full] at h
    · intro e h
      cases e with
      | leaf u =>
        obtain rfl : u.val.1=j := SignalName.expr.inj (Sink.full.inj h)
        have chosen : pick u.val.2.1=u.val.2.2 := by
          simpa only [PortActivation.enabled,u.property] using now
        exact copies pick c ix u.val.2 chosen.symm u.val.1.castSucc
      | _ => simp [plan] at h
    · intro g same
      obtain rfl : g.val.1=j := SignalName.expr.inj (Sink.full.inj same)
      obtain ⟨I,enough,all⟩ : ∃ I : Finset (Fin m),m-1≤I.card ∧ ∀i∈I,
          PortActivation.round c (fun a=>pick a.1=a.2) k (g.val.2 i) := by
        simpa only [PortActivation.enabled,g.property] using now
      obtain ⟨skip,cover⟩:=skip_one I enough
      exact ⟨skip,fun i=>(cover i).imp_right (fun mem=> child_pin pick c ix g i (ih _ (all i mem)))⟩

variable (roots : ∀j,Active (d:=d) c ix pick (.full (.expr (c.root j))))

include roots in
theorem collect (i : Fin (f+1)) : Active (d:=d) c ix pick (.full (.collect i)) := by
  induction i using Fin.induction with
  | zero =>
    apply sink
    · intro x b h;simp [Full,plan] at h
    · intro e h;cases e <;> simp [plan] at h
    · intro j h;simp [plan] at h
  | succ j ih =>
    apply sink
    · intro x b h;simp [Full,plan] at h
    · intro e h
      cases e with
      | prev k =>
        obtain rfl:=Fin.succ_injective f (SignalName.collect.inj (Sink.full.inj h))
        exact ih
      | term k =>
        obtain rfl:=Fin.succ_injective f (SignalName.collect.inj (Sink.full.inj h))
        exact roots _
      | _ => simp [plan] at h
    · intro u h;simp [plan] at h

include roots in
theorem output : Active (d:=d) c ix pick (.full .output) := by
  apply sink
  · intro x b h;simp [Full,plan] at h
  · intro e h
    cases e with
    | last => exact collect pick c ix roots (Fin.last f)
    | _ => simp [plan] at h
  · intro j h;simp [plan] at h

theorem send (out : Active (d:=d) c ix pick (.full .output)) (i : Fin (n+1)) :
    Active (d:=d) c ix pick (.full (.send i)) := by
  induction i using Fin.induction with
  | zero =>
    apply sink
    · intro x b h;simp [Full,plan] at h
    · intro e h
      cases e with
      | distribute => exact out
      | _ => simp [plan] at h
    · intro j h;simp [plan] at h
  | succ j ih =>
    apply sink
    · intro x b h;simp [Full,plan] at h
    · intro e h
      cases e with
      | distribute =>
        have eq := SignalName.send.inj (Sink.full.inj h)
        exact (Fin.succ_ne_zero j eq.symm).elim
      | next k =>
        obtain rfl:=Fin.succ_injective n (SignalName.send.inj (Sink.full.inj h))
        exact ih
      | _ => simp [plan] at h
    · intro j h;simp [plan] at h

theorem entry (out : Active (d:=d) c ix pick (.full .output)) (a : Atom X l) :
    Active (d:=d) c ix pick (.full (.entry a)) := by
  apply sink
  · intro x b h;simp [Full,plan] at h
  · intro e h
    cases e with
    | entry b =>
      obtain rfl : b=a := SignalName.entry.inj (Sink.full.inj h)
      exact send pick c ix out _
    | _ => simp [plan] at h
  · intro j h;simp [plan] at h

theorem guard (out : Active (d:=d) c ix pick (.full .output)) (x : X) (b : Fin l) :
    Active (d:=d) c ix pick (.guard x b) := by
  apply sink
  · intro y a h;simp [Full,plan] at h
  · intro e h
    cases e with
    | guard a =>
      obtain ⟨rfl,rfl⟩:=Sink.guard.inj h
      exact entry pick c ix out _
    | _ => simp [plan] at h
  · intro j h;simp [plan] at h

end Program

open Lax228581.TwinWidth
variable [DecidableEq S] [DecidableEq X] [DecidableEq J] [DecidableEq E]
/--
---
conclusion: Lax552819.PortForward.realize
---
Give each reachable site the first round in which its sources permit it to fire. The finite maximum of these rounds bounds the schedule. At a gate keep the omitted bit in its bank blocks. Along every other input the source time is strictly earlier. Executing these times gives the asserted binary contraction on the numbered graph.
-/
theorem realize (hm : 0<m) (hq : 0<q)
    (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d ≃ Fin N)
    (bounded : Bounded p) (places : Finset (Site S X J E m l d)) (live : ∀ z∈places,Live p pick z) :
    BeforeRelease p pick hm num places := by
  classical
  let c := earliestClock (d:=d) p pick
  let T := horizon p pick d
  let t:=times p c
  have ok := clock_ok (d:=d) p pick
  have one := selected (q:=q) p c T pick ok
  refine ⟨atTime t q T,Lax552819.PortIncidence.scheduled p bounded hm hq num t T (ordered p hm hq c T pick ok) pick one,?_,one⟩
  intro n hn
  have reached:=live _ hn
  have early : t.port (.signal n)<T := by
    simpa [t,T,c,times,earliestClock,reached] using within p pick (site n)
  simp [atTime,early]

section Forest
open PortAssembly ProjectionGames
variable {g : Game} {m L d N : ℕ} (o : Order g m L) (hm : 0<m) (num : Vertices o d (2^m)≃Fin N)

/--
---
conclusion: Lax552819.PortForward.perfect_frontier
---
One labeling activates every retained formula. The real occurrence wires deliver those roots, the collector receives its preceding signal and the new root, and the distributor delivers the output to every guard. Execute all these steps on the graph at width at most $m+65$, with only the selected raw label grouped at each variable.
-/
theorem perfect_frontier (yes : Perfect g) : ∃pick : Var g L→Fin (L+1),
    BeforeRelease (forestPlan o) pick hm num (frontier o d) := by
  classical
  obtain ⟨pick,active⟩:=PortActivation.ready o yes
  have roots (j : Fin (nroot g m L)) : Active (d:=d) (program o) o.atoms pick (.full (.expr ((program o).root j))) := by
    obtain ⟨i,rfl⟩:=o.roots.surjective j
    exact expression pick _ _ (height i.1+1) _ (active i)
  have out := output pick (program o) o.atoms roots
  refine ⟨pick,realize (forestPlan o) pick hm (Nat.two_pow_pos _) num
    (Lax552819.PortIncidence.program_bounded (program o) o.atoms (PortParents.forest_edges o)) _ ?_⟩
  intro z hz
  simp only [Lax552819.PortForward.frontier,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hz
  rcases hz with rfl|⟨j,rfl⟩|⟨a,rfl⟩
  · exact out
  · exact roots j
  · exact guard pick (program o) o.atoms out a.1 a.2

end Forest
end Lax552819Proofs.PortForward



