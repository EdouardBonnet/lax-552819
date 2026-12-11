import Lax552819Proofs.PortForward
import Lax552819.RelayCompression
import Lax552819Proofs.RelayCompression.Sites

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.RelayCompression
open Lax552819 PortPaths PortPhysical PortIncidence PortEvents BankModel BankNetwork ContractionStages GridStrips
open Lax228581.TwinWidth
variable {S X J E : Type} {m l d q N : ℕ}
abbrev Row (E : Type) (d : ℕ) := E×Fin (d+1)
def incoming (z : Row E d) : Link E J d:=Fin.cases (.enter z.1) (Link.next z.1) z.2
def outgoing (z : Row E d) : Link E J d:=Fin.lastCases (.leave z.1) (Link.next z.1) z.2
variable [DecidableEq E]
def rows : Link E J d→Finset (Row E d)
  | .enter e=>{(e,0)}
  | .next e j=>{(e,j.castSucc),(e,j.succ)}
  | .leave e=>{(e,Fin.last d)}
  | .formula _=>∅

theorem touching (k : Link E J d) (z : Row E d) (hz : z∈rows k) :
    k=incoming z ∨ k=outgoing z:=by
  cases k with
  | enter e=>obtain rfl:=Finset.mem_singleton.mp hz;exact .inl (by simp [incoming])
  | leave e=>obtain rfl:=Finset.mem_singleton.mp hz;exact .inr (by simp [outgoing])
  | next e j=>
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact .inr (by simp [outgoing])
    · obtain rfl:=Finset.mem_singleton.mp hz;exact .inl (by simp [incoming])
  | formula _=>exact False.elim (Finset.notMem_empty _ hz)

def atRow (chosen : Finset (Row E d)) : Position S X J E m l d→Option (Row E d)
  | .signal (.relay e t _)=>if (e,t)∈chosen then some (e,t) else none
  | _=>none

variable [DecidableEq J] [DecidableEq S] [DecidableEq X]
variable (p : Plan S X J E m l) (hm : 0<m)
theorem ends {f : Family (Link E J d) X l m} {e : E} {j : Fin (d+1)} {i : Fin m}
    (touch : role (net p hm d) f (.signal (.relay e j i))≠.absent) :
    ∃k g,f=.ordinary k g ∧ (e,j)∈rows k:=by
  classical
  cases f with
  | raw x b g=>simp [role,net] at touch
  | ordinary k g=>
    refine ⟨k,g,rfl,?_⟩
    have h : (∃u,(net p hm d).input k u=.relay e j i) ∨ (∃u,(net p hm d).target k u=.relay e j i):=by
      dsimp only [role] at touch
      split_ifs at touch with tgt src
      · obtain ⟨u,eq,_⟩:=tgt;exact .inr ⟨u,eq.symm⟩
      · obtain ⟨u,eq⟩:=src.2;exact .inl ⟨u,eq.symm⟩
      · contradiction
    rcases h with ⟨u,h⟩|⟨u,h⟩
    · cases k with
      | enter | formula => contradiction
      | next v t=>obtain ⟨rfl,rfl,_⟩:=Name.relay.inj h;simp [rows]
      | leave v=>obtain ⟨rfl,rfl,_⟩:=Name.relay.inj h;simp [rows]
    · cases k with
      | enter v=>obtain ⟨rfl,rfl,_⟩:=Name.relay.inj h;simp [rows]
      | next v t=>obtain ⟨rfl,rfl,_⟩:=Name.relay.inj h;simp [rows]
      | formula j=>contradiction
      | leave v=>
        change terminal d (p.stop v) u=.relay e j i at h
        have outside (w : Sink S X J m l) (a : Fin (slots w)) : terminal d w a≠Name.relay e j i:=by cases w <;> intro eq <;> contradiction
        exact (outside (p.stop v) u h).elim

theorem known {P F : Type} (t : Times P F m) (q K : ℕ) (W : System P F m) (ok : Ordered W t q K) :
    Window W (atTime t q K) (atTime t q K) (fun _=>false) where
  banks _:=le_rfl
  ports _:=le_rfl
  words _ _ _ _ h:=h
  ahead f p h:=by simp only [atTime,ok.target f p h];omega
  behind f p h:=by simp only [atTime,ok.target f p h];exact le_rfl
  inputs f p i h _:=by
    by_cases yes:t.bank f<K
    · rcases ok.source f p i h yes with early|mask
      · exact .inr (.inr (by simpa [atTime,early.trans yes] using ok.size p))
      · exact .inr (.inl mask)
    · exact .inl (by simp [atTime,yes])

variable [Fintype S] [Fintype X] [Fintype E] [Fintype J]

noncomputable def keyAt (p : Plan S X J E m l) (hm : 0<m) (q : ℕ) (chosen : Finset (Row E d))
    (cut : NetworkCut S X J E m l d) :=
  SiteCompression.pack (SiteCompression.zoneAt (q:=q) (system (net p hm d) q) (atRow chosen)) ∘
    BankNetwork.color (system (net p hm d) q) cut

theorem compactSignals (W:System (Position S X J E m l d) (Family (Link E J d) X l m) m)
    (allowed:∀f n,W.role f n≠.absent → role (net p hm d) f n≠.absent)
    (cut:NetworkCut S X J E m l d) (chosen:Finset (Row E d))
    (ready : ∀z∈chosen,∀k:Link E J d,k=incoming z ∨ k=outgoing z →
      ∀g:Fin (groups m),q≤cut.group (.ordinary k g))
    (bound:∀v,(mixed (BankNetwork.graph W q) (bag (BankNetwork.color W cut) v) (parts (BankNetwork.color W cut))).ncard+1≤m+65) :
    Relation.ReflTransGen (Step (BankNetwork.graph W q) (m+67)) (parts (BankNetwork.color W cut))
      (parts (SiteCompression.pack (SiteCompression.zoneAt (q:=q) W (atRow chosen)) ∘ BankNetwork.color W cut)):=by
  classical
  let pair (z : Row E d):Finset (Link E J d):={incoming z,outgoing z}
  let supply (z : Row E d):Finset (Family (Link E J d) X l m):=((pair z) ×ˢ (Finset.univ : Finset (Fin (groups m)))).image
    fun a=>Family.ordinary a.1 a.2
  let sites : Family (Link E J d) X l m→Finset (Row E d)
    | .ordinary k _=>rows k
    | .raw ..=>∅
  have all:=SiteCompression.signals (q:=q) W cut (atRow chosen) supply sites (2*groups m) 2 (m+65) (by
    intro place z own f nz
    obtain ⟨i,eq,hz⟩ : ∃i:Fin m,place=Place.signal (Name.relay z.1 z.2 i) ∧ z∈chosen:=by
      cases place with
      | coordinate | spare => contradiction
      | signal a=>
        cases a with
        | full | pin | guard => contradiction
        | relay e j i=>
          change (if (e,j)∈chosen then some (e,j) else none)=some z at own
          split at own
          · next yes => obtain rfl:=Option.some.inj own;exact ⟨i,rfl,yes⟩
          · contradiction
    subst place
    obtain ⟨k,g,rfl,adj⟩:=ends p hm (allowed _ _ nz)
    have which:=touching k z adj
    refine ⟨Finset.mem_image.mpr ⟨(k,g),Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩,rfl⟩,ready z hz k which g,adj⟩
    rcases which with rfl|rfl <;> simp [pair]) (by
    intro z
    have two:(pair z).card≤2:=(Finset.card_insert_le ..).trans (by simp)
    apply Finset.card_image_le.trans
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ two) (by
    intro f
    cases f with
    | raw x b g=>exact Nat.zero_le _
    | ordinary k _=>
      cases k with
      | enter | leave | formula=>simp [sites,rows]
      | next _ _=>exact (Finset.card_insert_le ..).trans (by simp)) bound
  refine Relation.ReflTransGen.mono (fun A B step=>⟨step.1,fun c hc=>(step.2 c hc).trans ?_⟩) _ _ all
  unfold groups
  omega

theorem compressCap (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d≃Fin N)
    (cut : NetworkCut S X J E m l d) (win : Window (system (net p hm d) q) cut cut (fun _=>false))
    (capacity : ∀place,4*(incident (system (net p hm d) q) cut place).card+1≤m+65) (chosen : Finset (Row E d))
    (ready : ∀z∈chosen,∀k:Link E J d,k=incoming z ∨ k=outgoing z →
      ∀g:Fin (groups m),q≤cut.group (.ordinary k g)) :
    Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)) (m+67))
      (parts (BankNetwork.color (system (net p hm d) q) cut)) (parts (keyAt p hm q chosen cut)) := by
  classical
  let D:=net p hm d
  let W:=system D q
  have bound (v : Points D q) : (mixed (BankNetwork.graph W q) (bag (BankNetwork.color W cut) v) (parts (BankNetwork.color W cut))).ncard+1≤m+65:=by
    have general:=BankNetwork.mixedBudget (q:=q) W cut cut (fun _=>false) win (m+65) capacity (fun f=>by
      have h:=Lax552819.BankModel.source_size D q f;have t:=Lax552819.BankModel.target_size D q f
      change (sources W f).card+2*(targets W f).card+1≤m+65
      change (sources W f).card≤m at h;change (targets W f).card≤32 at t;omega)
    simpa only [Set.union_self] using general (bag (BankNetwork.color W cut) v) (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  rw [Lax552819.BankModel.numbered]
  exact compactSignals p hm W (fun _ _ h=>h) cut chosen ready bound

theorem compress (bounded : Bounded p) (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d≃Fin N)
    (cut : NetworkCut S X J E m l d) (win : Window (system (net p hm d) q) cut cut (fun _=>false))
    (pick : X→Fin l) (one : Selected cut pick) (chosen : Finset (Row E d))
    (ready : ∀z∈chosen,∀k:Link E J d,k=incoming z ∨ k=outgoing z →
      ∀g:Fin (groups m),q≤cut.group (.ordinary k g)) :
    Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)) (m+67))
      (parts (BankNetwork.color (system (net p hm d) q) cut)) (parts (keyAt p hm q chosen cut)) := by
  apply compressCap p hm num cut win _ chosen ready
  intro place
  have n:=Lax552819.PortIncidence.incidence p bounded hm q cut pick one place
  change (incident (system (net p hm d) q) cut place).card≤6*((m+31)/32) at n
  omega

theorem timed (bounded : Bounded p) (hq : 0<q)
    (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d≃Fin N)
    (t : Times (Position S X J E m l d) (Family (Link E J d) X l m) m) (K : ℕ)
    (ok : Ordered (system (net p hm d) q) t q K) (pick : X→Fin l) (one : Selected (atTime t q K) pick)
    (chosen : Finset (Row E d))
    (ready : ∀z∈chosen,∀k:Link E J d,k=incoming z ∨ k=outgoing z → ∀g:Fin (groups m),t.bank (.ordinary k g)<K) :
    Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)) (m+67))
      (singletonPartition _) (parts (keyAt p hm q chosen (atTime t q K))) := by
  have fromStart:=Lax552819.PortIncidence.scheduled p bounded hm hq num t K ok pick one
  have initial:=Relation.ReflTransGen.mono (fun A B (step : Step _ (m+65) A B)=>
    show Step _ (m+67) A B from ⟨step.1,fun c hc=>(step.2 c hc).trans (by omega)⟩) _ _ fromStart
  exact initial.trans (compress p hm bounded num _ (known t q K _ ok) pick one chosen
    (fun z hz k near g=>by simp [atTime,ready z hz k near g]))

open Lax552819.PortForward Lax552819.RelayCompression
/--
---
conclusion: Lax552819.RelayCompression.live
---
Run the clock of first activation times. Each relay on a delivered wire is adjacent only to its preceding and following link, both operated by this time. Compress their relay ports simultaneously. A bank sees at most 2 new signal blocks, and a compressed signal sees at most 4 times the number of target groups. This gives a binary prefix of width at most $m+67$.
-/
theorem live (bounded : Bounded p) (hq : 0<q)
    (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d≃Fin N) (pick : X→Fin l) :
    ∃ Q,Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)) (m+67))
      (singletonPartition _) Q ∧ Grouped p hm d q pick Q := by
  classical
  let chosen:Finset (Row E d):=Finset.univ.filter fun z=>Delivered p d pick z.1
  let c:=PortForward.earliestClock (d:=d) p pick
  let t:=PortForward.times p c
  let K:=PortForward.horizon p pick d
  have good {z : Site S X J E m l d} (h : Live p pick z) : c.time z<K:=by
    simp only [c,PortForward.earliestClock,if_pos h]
    exact Nat.lt_succ_of_le (Finset.le_sup (f:=PortForward.first p pick) (Finset.mem_univ z))
  have reached {e : E} (active : Delivered p d pick e) (j : Fin (d+1)) (k : Link E J d)
      (near:k=incoming (e,j) ∨ k=outgoing (e,j)) : Live p pick (target p k):=by
    rcases near with rfl|rfl
    · induction j using Fin.cases with
      | zero=>exact PortForward.relay p pick e active.1 0
      | succ a=>exact PortForward.relay p pick e active.1 a.succ
    · induction j using Fin.lastCases with
      | last=>simpa only [outgoing,Fin.lastCases_last,target] using active.2
      | cast a=>simpa only [outgoing,Fin.lastCases_castSucc,target] using PortForward.relay p pick e active.1 a.succ
  let key:=keyAt p hm q chosen (atTime t q K)
  let ok:=PortForward.clock_ok (d:=d) p pick
  have order:=PortForward.ordered p hm hq c K pick ok
  have one:=PortForward.selected (q:=q) p c K pick ok
  have chain:=timed p hm bounded hq num t K order pick one chosen (by
    intro z hz k near g
    exact good (reached (Finset.mem_filter.mp hz).2 z.2 k near))
  refine ⟨parts key,chain,?_,?_⟩
  · intro n active
    let v : Points (net p hm d) q:=BankNetwork.V.port (.signal n) ⟨0,hq⟩
    refine ⟨bag key v,Finset.mem_image_of_mem _ (Finset.mem_univ v),?_⟩
    intro u
    apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩
    apply congrArg (SiteCompression.pack (SiteCompression.zoneAt (q:=q) (system (net p hm d) q) (atRow chosen)))
    have early:t.port (.signal n)<K:=good active
    simp only [v,BankNetwork.color,atTime,if_pos early,if_pos u.isLt,if_pos hq]
  · intro e active j
    have mem:(e,j)∈chosen:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,active⟩
    let v : Points (net p hm d) q:=BankNetwork.V.port (.signal (.relay e j ⟨0,hm⟩)) ⟨0,hq⟩
    refine ⟨bag key v,Finset.mem_image_of_mem _ (Finset.mem_univ v),?_⟩
    intro i u
    apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩
    simp only [key,keyAt,Function.comp_apply,v,BankNetwork.color,SiteCompression.pack,SiteCompression.zoneAt,atRow,if_pos mem]

section Forest
open PortAssembly ProjectionGames PortProgram
variable {g : Game} {m L d N : ℕ} (o : Order g m L) (hm : 0<m) (num : Vertices o d (2^m)≃Fin N)

/--
---
conclusion: Lax552819.RelayCompression.perfect
---
Use the atom choices of a perfectly labeled game. All roots, the collector, and the guards are reached. Each private guard wire has two active ends, and so does each selected raw wire. On all these wires every internal relay becomes a single block in the same binary contraction.
-/
theorem perfect (yes : Perfect g) : ∃pick : Var g L→Fin (L+1),
    Prefix (forestPlan o) hm num pick ∧
    (∀z∈frontier o d,Live (forestPlan o) pick z) ∧
    (∀x b,Delivered (forestPlan o) d pick (.guard (x,b))) ∧
    (∀x,Delivered (forestPlan o) d pick (.raw (x,pick x))) := by
  classical
  obtain ⟨pick,active⟩:=PortActivation.ready o yes
  have roots (j : Fin (nroot g m L)) : Active (d:=d) (program o) o.atoms pick (.full (.expr ((program o).root j))) := by
    obtain ⟨i,rfl⟩:=o.roots.surjective j
    exact PortForward.expression pick _ _ (height i.1+1) _ (active i)
  have out:=PortForward.output pick (program o) o.atoms roots
  have bounded:=Lax552819.PortIncidence.program_bounded (program o) o.atoms (PortParents.forest_edges o)
  obtain ⟨Q,chain,grouped⟩:=live (forestPlan o) hm bounded (Nat.two_pow_pos _) num pick
  refine ⟨pick,⟨Q,chain,grouped⟩,?_,?_,?_⟩
  · intro z hz
    simp only [Lax552819.PortForward.frontier,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hz
    rcases hz with rfl|⟨j,rfl⟩|⟨a,rfl⟩
    · exact out
    · exact roots j
    · exact PortForward.guard pick (program o) o.atoms out a.1 a.2
  · intro x b
    exact ⟨PortForward.entry pick (program o) o.atoms out (x,b),PortForward.guard pick (program o) o.atoms out x b⟩
  · intro x
    exact ⟨PortForward.raw_live pick (program o) o.atoms (x,pick x) rfl,PortForward.copies pick (program o) o.atoms (x,pick x) rfl 0⟩

end Forest
end Lax552819Proofs.RelayCompression
