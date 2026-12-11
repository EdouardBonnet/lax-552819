import Lax552819.LabelRelease
import Lax552819Proofs.InterleavedDelivery
import Lax552819Proofs.RawStart
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.LabelRelease
open Lax552819 PortPaths PortPhysical PortProgram PortIncidence PortEvents BankModel BankNetwork ContractionStages GridStrips
open Lax228581.TwinWidth Lax552819.PortWindows Lax552819.SerialDelivery Lax552819.PortForward Lax552819.WireBanks
open Lax552819Proofs.PortWindows Lax552819.InterleavedDelivery Lax552819.LabelRelease
section Network
variable {S X J E : Type} {m l d q N : ℕ}
variable [DecidableEq E] [DecidableEq S] [DecidableEq X] [DecidableEq J]
variable [Fintype E] [Fintype J] [Fintype X] [Fintype S]
variable (p : Plan S X J E m l) (hm : 0<m) (wires : Finset E) (bounded : Bounded p)
def trim (old : X→Fin l) (cut : NetworkCut S X J E m l d) : NetworkCut S X J E m l d :=
  {cut with group:=fun f=>match f with | .raw x b _=>if b=old x then cut.group f else 0 | _=>cut.group f}

def Two (cut : NetworkCut S X J E m l d) (a b : X→Fin l) :=
  ∀x t g,0<cut.group (.raw x t g) → t=a x ∨ t=b x

include bounded in
theorem cost (old fresh : X→Fin l) (cut : NetworkCut S X J E m l d) (two : Two cut old fresh) (hq:0<q)
    (dis : Lax552819.RawStart.Separate (net p hm d)) (n : Position S X J E m l d) :
    4*(incident (system (net p hm d) q) cut n).card+1 ≤ m+65:=by
  classical
  let D:=net p hm d
  let W:=system D q
  let src:=incident W (trim old cut) n
  let add:=incident W (sweepCut Lax552819.RawStart.initial (Lax552819.RawStart.batch D fresh) q q) n
  have one:Selected (trim old cut) old:=by intro x b g on;by_contra ne;simp [trim,ne] at on
  have a:src.card ≤ 6*groups m:=Lax552819.PortIncidence.incidence p bounded hm q _ old one n
  have b:add.card ≤ groups m:=RawStart.incidence_bound D fresh dis n
  have inc:incident W cut n⊆src∪add:=by
    intro f mem
    obtain ⟨hit,dyn⟩:=(Finset.mem_filter.mp mem).2
    cases f with
    | ordinary k g=>
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit,dyn⟩)
    | raw x v g=>
      rcases two x v g hit with eq|eq
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [trim,eq] using hit,dyn⟩)
      · have select:Family.raw x v g∈(Lax552819.RawStart.batch D fresh).banks:=by simpa [Lax552819.RawStart.batch,Lax552819.RawStart.selectedBank] using eq
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [sweepCut,select] using hq,dyn⟩)
  have together:=(Finset.card_le_card inc).trans (Finset.card_union_le ..)
  change 4*(incident W cut n).card+1 ≤ _
  unfold groups at a b;omega

include bounded in
theorem batchRun (A : NetworkCut S X J E m l d) (D : Batch (Position S X J E m l d) (Family (Link E J d) X l m))
    (can : CanSweep (system (net p hm d) q) A D (fun _=>false)) (ready : Needs p hm wires q A)
    (capacity:∀ (b:ℕ), b ≤ q → ∀ n, 4*(incident (system (net p hm d) q) (sweepCut A D b b) n).card+1 ≤ m+65) :
    Relation.ReflTransGen (Step (BankNetwork.graph (system (net p hm d) q) q) (m+70))
      (parts (locked p hm wires q A)) (parts (locked p hm wires q (sweepCut A D q q))):=by
  classical
  let W:=system (net p hm d) q
  let G:=BankNetwork.graph W q
  let B:=sweepCut A D
  have start:B 0 0=A:=by
    unfold B sweepCut
    cases A with | mk take group mask=>
      congr 1 <;> funext n <;> split <;> (first | exact (can.portZero _ (by assumption)).symm | exact (can.bankZero _ (by assumption)).symm | rfl)
  have prepared (b j : ℕ) : Needs p hm wires q (B b j):=by
    intro e he n inc
    have past:=ready e he n inc
    change q≤(if Place.signal n∈D.ports then j else A.take (.signal n))
    split
    · next mem=>have zero:=can.portZero (.signal n) mem;omega
    · exact past
  have step (a b u v:ℕ) (hu:u ≤ q) (w : Window W (B a b) (B u v) (fun _=>false)) :
      Relation.ReflTransGen (Step G (m+70)) (parts (locked p hm wires q (B a b))) (parts (locked p hm wires q (B u v))) :=by
    have proof:=advanceCap p hm wires bounded _ _ w (capacity u hu) (prepared a b) (fun _=>True) (fun _ _ _ _=>trivial)
    exact Relation.ReflTransGen.mono (fun _ _ h=>h.1) _ _ proof
  have loop (j : ℕ) (hj:j ≤ q) : Relation.ReflTransGen (Step G (m+70)) (parts (locked p hm wires q (B 0 0))) (parts (locked p hm wires q (B j j))) :=by
    induction j with
    | zero=>exact .refl
    | succ j ih=>
      have bank:=BankNetwork.sweep_window W A D _ can (b:=j) (t:=j) (b':=j+1) (t':=j) (by omega) le_rfl le_rfl le_rfl
      have port:=BankNetwork.sweep_window W A D _ can (b:=j+1) (t:=j) (b':=j+1) (t':=j+1) le_rfl (by omega) le_rfl le_rfl
      exact ((ih (by omega)).trans (step _ _ _ _ hj bank)).trans (step _ _ _ _ hj port)
  simpa only [start] using loop q le_rfl


private theorem targetOrd {P K:Type} (D:Net P X K m l) (e:K) (g:Fin (groups m)) (n:Place P X m)
    (on:role D (.ordinary e g) n=.target) : ∃i,n=.signal (D.target e i):=by
  classical
  cases n with
  | signal u=>
    dsimp only [role] at on
    split_ifs at on with yes
    obtain ⟨i,eq,_⟩:=yes
    exact ⟨i,congrArg Place.signal eq⟩
  | coordinate | spare=>contradiction

private theorem targetRaw {P K:Type} (D:Net P X K m l) (x:X) (b:Fin l) (g:Fin (groups m)) (n:Place P X m)
    (on:role D (.raw x b g) n=.target) : ∃i,n=.signal (D.source x b i):=by
  classical
  cases n with
  | signal u=>
    dsimp only [role] at on
    split_ifs at on with guard yes
    obtain ⟨i,eq,_⟩:=yes
    exact ⟨i,congrArg Place.signal eq⟩
  | coordinate y i=>dsimp only [role] at on;split_ifs at on
  | spare=>contradiction

theorem allowed_of_live (old : X→Fin l) (z:Site S X J E m l d) (live:Live p old z) : Allowed p old z:=by
  obtain ⟨k,mem⟩:=live
  cases k with
  | zero=>contradiction
  | succ k=>exact mem.1

theorem can (old fresh : X→Fin l) (z:Delivery p hm d q old) (dis:Lax552819.RawStart.Separate (net p hm d))
    (coords:∀x i,1 ≤ (atTime z.schedule q z.cutoff).take (.coordinate x i)) :
    CanSweep (system (net p hm d) q) (atTime z.schedule q z.cutoff) (additions p hm old fresh) (fun _=>false):=by
  classical
  let D:=net p hm d
  let A:=atTime z.schedule q z.cutoff
  let extra:=additions (d:=d) p hm old fresh
  have bmem (f:Family (Link E J d) X l m): f∈extra.banks ↔ addBank old fresh f:=by simp [extra,additions]
  have pmem (n:Position S X J E m l d):n∈extra.ports ↔ addPort p hm old fresh n:=by simp [extra,additions]
  have existing:=RelayCompression.known z.schedule q z.cutoff (system D q) z.ordered
  constructor
  · intro n hn
    obtain ⟨x,i,diff,rfl⟩:=(pmem n).mp hn
    change (if z.schedule.port (.signal (.full (p.rawOut x (fresh x)) i))<z.cutoff then q else 0)=0
    apply if_neg;intro early
    have live:Live (d:=d) p old (Full (p.rawOut x (fresh x))):=(z.liveEnd _ _ rfl).mp early
    exact diff (allowed_of_live p old _ live x (fresh x) rfl)
  · intro f hf
    have add:=(bmem f).mp hf
    cases f with
    | ordinary=>contradiction
    | raw x b g=>by_contra ne;exact add.2 (z.selected _ _ g (Nat.pos_of_ne_zero ne))
  · intro f n roleEq
    rw [bmem,pmem]
    cases f with
    | ordinary e g=>
      obtain ⟨i,rfl⟩:=targetOrd D e g n roleEq
      exact ⟨False.elim,fun ⟨x,j,_,eq⟩=>(dis.external e i x (fresh x) j (Place.signal.inj eq)).elim⟩
    | raw x b g=>
      obtain ⟨i,rfl⟩:=targetRaw D x b g n roleEq
      constructor
      · rintro ⟨rfl,diff⟩;exact ⟨x,i,diff,rfl⟩
      · rintro ⟨y,j,diff,eq⟩
        obtain ⟨rfl,rfl⟩:=dis.distinct x b i y (fresh y) j (Place.signal.inj eq)
        exact ⟨rfl,diff⟩
  · intro f n on;simp only [atTime,z.ordered.target f n on]
  · intro f n i on _ whereAt
    rcases whereAt with new|before
    · have use:=(bmem f).mp new
      cases f with
      | ordinary=>contradiction
      | raw x b g=>
        obtain rfl:=RawStart.bit_raw D x b g n i on
        exact .inr (coords x i)
    · exact (existing.inputs f n i on rfl).resolve_left (Nat.ne_of_gt before)

theorem releasing (old fresh : X→Fin l) (z:Delivery p hm d q old) (hq:0<q) (bounded : Bounded p)
    (dis:Lax552819.RawStart.Separate (net p hm d)) (coords:∀x i,1 ≤ (atTime z.schedule q z.cutoff).take (.coordinate x i)) :
    let A:=atTime z.schedule q z.cutoff
    let past:=delivered p hm d q old z z.cutoff
    Relation.ReflTransGen (Step (BankNetwork.graph (system (net p hm d) q) q) (m+70))
      (parts (locked p hm past q A)) (parts (locked p hm past q (sweepCut A (additions p hm old fresh) q q))):=by
  classical
  let A:=atTime z.schedule q z.cutoff
  let D:=additions (d:=d) p hm old fresh
  apply batchRun p hm _ bounded A D (can p hm old fresh z dis coords) (InterleavedDelivery.portsReady p hm old z z.cutoff)
  intro s _ n
  apply cost p hm bounded old fresh _ _ hq dis n
  intro x b g active
  by_cases on:Family.raw x b g∈D.banks
  · exact .inr ((Finset.mem_filter.mp on).2.1)
  · exact .inl (z.selected x b g (by simpa [sweepCut,D,on] using active))

theorem through (old fresh : X→Fin l) (z:Delivery p hm d q old) (hq:0<q) (bounded : Bounded p)
    (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d ≃ Fin N)
    (dis:Lax552819.RawStart.Separate (net p hm d))
    (prior: Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)) (m+79))
       (singletonPartition _) (parts (locked p hm (delivered p hm d q old z z.cutoff) q (atTime z.schedule q z.cutoff)))) :
    Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)) (m+79))
       (singletonPartition _) (parts (locked p hm (delivered p hm d q old z z.cutoff) q
         (sweepCut (atTime z.schedule q z.cutoff) (additions p hm old fresh) q q))):=by
  classical
  rw [Lax552819.BankModel.numbered] at prior ⊢
  have seg:=releasing p hm old fresh z hq bounded dis z.coordinates
  apply prior.trans
  exact Relation.ReflTransGen.mono (fun U V (s:Step (BankNetwork.graph (system (net p hm d) q) q) (m+70) U V)=>
    show Step _ (m+79) U V from ⟨s.1,fun C hC=>(s.2 C hC).trans (by omega)⟩) _ _ seg

theorem result (pick fresh : X→Fin l) (z:Delivery p hm d q pick) (hq:0<q) (bounded : Bounded p)
    (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d ≃ Fin N)
    (dis:Lax552819.RawStart.Separate (net p hm d))
    (active:∀x,Live (d:=d) p pick (Full (p.rawOut x (pick x))))
    (prior: Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)) (m+79))
       (singletonPartition _) (parts (locked p hm (delivered p hm d q pick z z.cutoff) q (atTime z.schedule q z.cutoff)))) :
    Result p hm num pick fresh z:=by
  classical
  let D:=additions (d:=d) p hm pick fresh
  have known (x : X) (i : Fin m):z.schedule.port (.signal (.full (p.rawOut x (pick x)) i))<z.cutoff:=
    (z.liveEnd _ _ rfl).mpr (active x)
  constructor
  · intro x i
    by_cases same:fresh x=pick x
    · have earlier:=known x i
      change (if _∈D.ports then q else if _<z.cutoff then q else 0)=q
      rw [same];split <;> simp [earlier]
    · have mem:Place.signal (.full (p.rawOut x (fresh x)) i)∈D.ports:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,i,same,rfl⟩
      exact if_pos mem
  constructor
  · intro x j
    by_cases same:fresh x=pick x
    · have earlier:=known x ⟨0,hm⟩
      have timing:=z.rawTime x (pick x) j ⟨0,hm⟩
      change (if _∈D.banks then q else if _<z.cutoff then q else 0)=q
      have bankEarly:z.schedule.bank (.raw x (pick x) j)<z.cutoff:=timing.trans_lt earlier
      rw [same];split <;> simp only [bankEarly,if_true]
    · have mem:Family.raw x (fresh x) j∈D.banks:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,same⟩
      exact if_pos mem
  · exact through p hm pick fresh z hq bounded num dis prior

theorem extendRun (pick : X→Fin l) (hq:0<q) (bounded : Bounded p)
    (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d ≃ Fin N)
    (dis:Lax552819.RawStart.Separate (net p hm d)) (active:∀x,Live (d:=d) p pick (Full (p.rawOut x (pick x))))
    (run : Run p hm num pick) : Extension p hm num pick:=by
  obtain ⟨z,first,_⟩:=run
  exact ⟨z,fun fresh=>result p hm pick fresh z hq bounded num dis active (first z.cutoff (Nat.le_refl _))⟩

end Network

section Forest
open Lax552819.PortAssembly Lax552819.ProjectionGames
variable {g : Game} {m L d N : ℕ} (o : Order g m L) (hm : 2≤m) (num : Vertices o d (2^m)≃Fin N)
/--
---
conclusion: Lax552819.LabelRelease.perfect
---
Start at the cutoff with every delivered wire frozen. For each variable, sweep the requested fresh label if it differs from the one already active. The prepared target condition follows from the distinct raw outputs and the absence of ordinary links into them. All coordinates are ready. The previously active labels contribute at most 6 groups per target group at a port, and the newly operated labels contribute at most 1 more. The bound on every binary merger therefore stays within $m+79$.
-/
theorem perfect (yes : Perfect g) : ∃pick : Var g L→Fin (L+1),
    Extension (forestPlan o) (by omega) num pick ∧ ∀u∈frontier o d,Live (forestPlan o) pick u:=by
  classical
  obtain ⟨pick,run,front,_,_⟩:=Lax552819.InterleavedDelivery.perfect o hm num yes
  have pos:0<m:=by omega
  have bounded:=Lax552819.PortIncidence.program_bounded (program o) o.atoms (PortParents.forest_edges o)
  exact ⟨pick,extendRun (forestPlan o) pos pick (Nat.two_pow_pos m) bounded num
    (Lax552819.RawStart.program_separate (program o) o.atoms pos d)
    (fun x=>PortForward.raw_live (d:=d) pick (program o) o.atoms (x,pick x) rfl) run,front⟩


end Forest
end Lax552819Proofs.LabelRelease
