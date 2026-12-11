import Lax552819.PortWindows
import Lax552819Proofs.WireBanks
import Lax552819Proofs.PortWindows.Frozen

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.PortWindows
open Lax552819 Lax552819.PortWindows Lax552819.WireBanks PortPaths PortPhysical PortIncidence PortEvents BankModel BankNetwork ContractionStages
open GridStrips Lax228581.TwinWidth Lax552819Proofs.RelayCompression Lax552819Proofs.WireBanks
variable {S X J E : Type} {m l d q : ℕ}
variable [DecidableEq E] [DecidableEq S] [DecidableEq X] [DecidableEq J]
variable [Fintype E] [Fintype J] [Fintype X] [Fintype S]
variable (p : Plan S X J E m l) (hm : 0<m) (wires : Finset E)

abbrev Marker (S X J E : Type) (m l d : ℕ) := Held E J d ⊕ Position S X J E m l d

def caps (p : Plan S X J E m l) : Held E J d→Finset (Marker S X J E m l d)
  | .inl z=>{.inl (.inr (incoming z)),.inl (.inr (outgoing z))}
  | .inr (.enter e)=>insert (.inl (.inl (e,0))) (Finset.univ.image (fun i:Fin m=>.inr (.signal (.full (p.start e) i))))
  | .inr (.next e j)=>{.inl (.inl (e,j.castSucc)),.inl (.inl (e,j.succ))}
  | .inr (.leave e)=>insert (.inl (.inl (e,Fin.last d))) (Finset.univ.image (fun i:Fin (slots (p.stop e))=>.inr (.signal (terminal d (p.stop e) i))))
  | .inr (.formula _)=>∅

include hm in
theorem cap (z : Held E J d) : (caps p z).card≤m+1:=by
  cases z with
  | inl z=>exact (Finset.card_insert_le ..).trans (by simp;omega)
  | inr k=>cases k with
    | enter e=>exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1)
    | next e j=>exact (Finset.card_insert_le ..).trans (by simp;omega)
    | leave e=>exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_image_le.trans (by simpa using slots_le hm (p.stop e))) 1)
    | formula _=>exact Nat.zero_le _

noncomputable def interpret (q : ℕ) : Marker S X J E m l d→Finset (Points (net p hm d) q)
  | .inl a=>FrozenSweep.cell (zone p hm wires) a
  | .inr n=>BankNetwork.full (system (net p hm d) q) n

private theorem whole {n : Position S X J E m l d} (u : Fin ((system (net p hm d) q).size n))
    (cut : NetworkCut S X J E m l d) (ready : (system (net p hm d) q).size n≤cut.take n)
    (free : ∀v,zone (q:=q) p hm wires (.port n v)=none) :
    bag (locked p hm wires q cut) (.port n u)=BankNetwork.full (system (net p hm d) q) n:=by
  rw [show bag (locked p hm wires q cut) (.port n u)=
      FrozenSweep.active (zone p hm wires) (bag (BankNetwork.color (system (net p hm d) q) cut) (.port n u)) from
      FrozenSweep.cutActive _ _ _ (free u),BankNetwork.complete _ _ _ ready u]
  ext y
  simp only [FrozenSweep.active,Finset.mem_filter,and_iff_left_iff_imp]
  intro h
  obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp h
  exact free v

private theorem relayAdj {e : E} {j : Fin (d+1)} {i : Fin m} {u : Fin q} {f : Family (Link E J d) X l m} {b : Fin q} {w : Bits m}
    (adj:(BankNetwork.graph (system (net p hm d) q) q).Adj (.port (.signal (.relay e j i)) u) (.bank f b w)) :
    ∃k g,f=.ordinary k g ∧ (e,j)∈rows k:=by
  have h:=(BankNetwork.incidence _ _ _ _ _ _).mp adj
  have nz:role (net p hm d) f (.signal (.relay e j i))≠.absent:=by
    intro eq;change reads (role _ _ _) _ _ _ at h;simp [eq,reads] at h
  exact RelayCompression.ends p hm nz

private theorem row_banks (e : E) (j : Fin (d+1)) (k : Link E J d) (near : (e,j)∈rows k) (mem : e∈wires) :
    enabled wires k=true:=by
  rcases touching k (e,j) near with rfl|rfl
  · induction j using Fin.cases with
    | zero=>simpa [RelayCompression.incoming,enabled] using mem
    | succ i=>simpa [RelayCompression.incoming,enabled] using mem
  · induction j using Fin.lastCases with
    | last=>simpa [outgoing,enabled] using mem
    | cast i=>simpa [outgoing,enabled] using mem

theorem adjacent (cut : NetworkCut S X J E m l d) (ready : Needs p hm wires q cut)
    (x y : Points (net p hm d) q) (z : Held E J d) (own : zone p hm wires x=some z)
    (adj : (BankNetwork.graph (system (net p hm d) q) q).Adj x y) :
    ∃a∈caps p z,bag (locked p hm wires q cut) y=interpret p hm wires q a:=by
  have byHeld {v : Points (net p hm d) q} {a : Held E J d} (yes : zone p hm wires v=some a) :
      bag (locked p hm wires q cut) v=interpret p hm wires q (.inl a):=
    FrozenSweep.cutHeld _ _ v yes
  cases x with
  | port n u=>
    cases n with
    | spare | coordinate=>contradiction
    | signal n=>
      cases n with
      | full | pin | guard=>contradiction
      | relay e j i=>
        change (if e∈wires then some (.inl (e,j)) else none)=some z at own
        split at own
        · next mem=>
          obtain rfl:=Option.some.inj own
          cases y with
          | port n v=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at adj
          | bank f b w=>
            obtain ⟨k,g,rfl,near⟩:=relayAdj p hm adj
            have on:=row_banks wires e j k near mem
            refine ⟨.inl (.inr k),?_,byHeld (by simp [zone,on])⟩
            rcases touching k (e,j) near with rfl|rfl <;> simp [caps]
        · contradiction
  | bank f j w=>
    cases f with
    | raw x b g=>contradiction
    | ordinary k g=>
      change (if enabled wires k then some (.inr k) else none)=some z at own
      split at own
      · next on=>
        obtain rfl:=Option.some.inj own
        cases y with
        | bank _ _ _=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at adj
        | port n u=>
          obtain ⟨n,rfl,atEnd⟩:=WireBanks.fromPort p hm adj.symm
          have complete:=ready k on n atEnd
          cases k with
          | formula _=>contradiction
          | enter e=>
            have mem:e∈wires:=by simpa [enabled] using on
            rcases atEnd with ⟨i,rfl⟩|⟨i,rfl⟩
            · refine ⟨.inr (.signal (.full (p.start e) i)),Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)),?_⟩
              exact whole p hm wires u cut complete (fun _=>rfl)
            · exact ⟨.inl (.inl (e,0)),Finset.mem_insert_self ..,byHeld (by simp [zone,net,mem])⟩
          | next e t=>
            have mem:e∈wires:=by simpa [enabled] using on
            rcases atEnd with ⟨i,rfl⟩|⟨i,rfl⟩
            · exact ⟨.inl (.inl (e,t.castSucc)),Finset.mem_insert_self ..,byHeld (by simp [zone,net,mem])⟩
            · exact ⟨.inl (.inl (e,t.succ)),Finset.mem_insert_of_mem (Finset.mem_singleton_self _),byHeld (by simp [zone,net,mem])⟩
          | leave e=>
            have mem:e∈wires:=by simpa [enabled] using on
            rcases atEnd with ⟨i,rfl⟩|⟨i,rfl⟩
            · exact ⟨.inl (.inl (e,Fin.last d)),Finset.mem_insert_self ..,byHeld (by simp [zone,net,mem])⟩
            · refine ⟨.inr (.signal (terminal d (p.stop e) i)),Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)),?_⟩
              apply whole p hm wires u cut complete
              have endFree (s : Sink S X J m l) (a : Fin (slots s)) (v : Fin q) :
                  zone p hm wires (.port (.signal (terminal d s a)) v)=none:=by cases s <;> rfl
              exact endFree _ _
      · contradiction

variable (bounded : Bounded p)
noncomputable def extra : Key (Position S X J E m l d) (Family (Link E J d) X l m) m q (system (net p hm d) q).size→Finset (Held E J d)
  | .port (.signal n) _=>(incidence p hm bounded n).image Sum.inr
  | _=>∅

theorem extraCap (z : Key (Position S X J E m l d) (Family (Link E J d) X l m) m q (system (net p hm d) q).size) :
    (extra p hm bounded z).card≤5:=by
  cases z with
  | bank _ _ => exact Nat.zero_le _
  | port n u=>cases n with
    | signal n=>exact Finset.card_image_le.trans (Lax552819.PortIncidence.neighbors p bounded hm n).choose_spec.1
    | coordinate | spare=>exact Nat.zero_le _

theorem entering (cut : NetworkCut S X J E m l d) (x y : Points (net p hm d) q) (a : Held E J d)
    (hx : zone p hm wires x=none) (hy : zone p hm wires y=some a)
    (edge:(BankNetwork.graph (system (net p hm d) q) q).Adj x y) :
    a∈extra p hm bounded (BankNetwork.color (system (net p hm d) q) cut x):=by
  cases y with
  | port n v=>
    cases n with
    | spare | coordinate=>contradiction
    | signal n=>cases n with
      | full | guard | pin=>contradiction
      | relay e j i=>
        change (if e∈wires then some (.inl (e,j)) else none)=some a at hy
        split at hy
        · next mem=>
          cases x with
          | port _ _=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at edge
          | bank f b w=>
            obtain ⟨k,g,rfl,near⟩:=relayAdj p hm edge.symm
            have on:=row_banks wires e j k near mem
            simp [zone,on] at hx
        · contradiction
  | bank f j w=>
    cases f with
    | raw _ _ _=>contradiction
    | ordinary k g=>
      change (if enabled wires k then some (.inr k) else none)=some a at hy
      split at hy
      · obtain rfl:=Option.some.inj hy
        cases x with
        | bank _ _ _=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at edge
        | port n u=>
          obtain ⟨n,rfl,atEnd⟩:=WireBanks.fromPort p hm edge
          have hp:=(Lax552819.PortIncidence.neighbors p bounded hm n).choose_spec
          refine Finset.mem_image.mpr ⟨k,?_,rfl⟩
          rcases atEnd with ⟨i,eq⟩|⟨i,eq⟩
          · exact hp.2.1 _ _ eq
          · exact hp.2.2 _ _ eq
      · contradiction

private theorem support (cut : NetworkCut S X J E m l d) (ready : Needs p hm wires q cut) (a : Held E J d) :
    mixed (BankNetwork.graph (system (net p hm d) q) q) (FrozenSweep.cell (zone p hm wires) a) (parts (locked p hm wires q cut)) ⊆
      ((caps p a).image (interpret p hm wires q):Set (Finset (Points (net p hm d) q))):=by
  rintro B ⟨mem,bad⟩
  obtain ⟨y,_,rfl⟩:=Finset.mem_image.mp mem
  obtain ⟨u,hu,v,hv,adj⟩:=ContractionStages.touches _ bad
  obtain ⟨i,hi,eq⟩:=adjacent p hm wires cut ready u v a (Finset.mem_filter.mp hu).2 adj
  have same:locked p hm wires q cut v=locked p hm wires q cut y:=(Finset.mem_filter.mp hv).2
  have sameBag:bag (locked p hm wires q cut) v=bag (locked p hm wires q cut) y:=by
    ext w;simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and,same]
  exact Finset.mem_image.mpr ⟨i,hi,eq.symm.trans sameBag⟩

include bounded in
theorem advanceCap (A B : NetworkCut S X J E m l d) (win : Window (system (net p hm d) q) A B (fun _=>false))
    (cost : ∀place,4*(incident (system (net p hm d) q) B place).card+1≤m+65) (ready : Needs p hm wires q A)
    (extraState : Blocks (Points (net p hm d) q)→Prop)
    (mark : ∀Q,Partition Q → Refines Q (parts (locked p hm wires q B)) →
      (∃e,∀u∈Q,u∈parts (locked p hm wires q A) ∨ u∈parts (locked p hm wires q B) ∨ u=e) → extraState Q) :
    Relation.ReflTransGen (fun S T=>Step (BankNetwork.graph (system (net p hm d) q) q) (m+70) S T ∧ extraState T)
      (parts (locked p hm wires q A)) (parts (locked p hm wires q B)):=by
  classical
  let W:=system (net p hm d) q
  let G:=BankNetwork.graph W q
  have original:=BankNetwork.mixedBudget (q:=q) W A B (fun _=>false) win (m+65) cost (fun f=>by
    have low:=Lax552819.BankModel.source_size (net p hm d) q f
    have tgt:=Lax552819.BankModel.target_size (net p hm d) q f
    change (sources W f).card≤m at low;change (targets W f).card≤32 at tgt
    change (sources W f).card+2*(targets W f).card+1≤m+65;omega)
  apply FrozenSweep.sweep G G (zone p hm wires) (BankNetwork.color W A) (BankNetwork.color W B) _ (fun _ _ _ _=>Iff.rfl)
    (m+70) (extra p hm bounded) (entering p hm wires bounded B) _ _ extraState mark
  · intro x y eq
    obtain ⟨C,hC,h⟩:=BankNetwork.refine_colors (q:=q) W A B (fun _=>false) win
      (bag (BankNetwork.color W A) y) (Finset.mem_image_of_mem _ (Finset.mem_univ y))
    obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp hC
    have u:=h (show x∈bag (BankNetwork.color W A) y from Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
    have v:=h (show y∈bag (BankNetwork.color W A) y from Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
    exact (Finset.mem_filter.mp u).2.trans (Finset.mem_filter.mp v).2.symm
  · intro x _
    have h:=original (bag (BankNetwork.color W B) x) (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    have k:=extraCap p hm bounded (BankNetwork.color W B x)
    change (_ : Set _).ncard+_+1≤m+70
    dsimp only [G] at *
    omega
  · intro a
    have later:Needs p hm wires q B:=fun k on n ends=>(ready k on n ends).trans (win.ports _)
    have sub:=Set.union_subset (support p hm wires A ready a) (support p hm wires B later a)
    have cost:=(Set.ncard_le_ncard sub).trans_eq (Set.ncard_coe_finset _)
    have low:=(cost.trans Finset.card_image_le).trans (cap p hm a)
    change (_ : Set _).ncard+1≤m+70
    exact (Nat.add_le_add_right low 1).trans (by omega)

include bounded in
theorem advance (A B : NetworkCut S X J E m l d) (win : Window (system (net p hm d) q) A B (fun _=>false))
    (pick : X→Fin l) (one : Selected B pick) (ready : Needs p hm wires q A)
    (extraState : Blocks (Points (net p hm d) q)→Prop)
    (mark : ∀Q,Partition Q → Refines Q (parts (locked p hm wires q B)) →
      (∃e,∀u∈Q,u∈parts (locked p hm wires q A) ∨ u∈parts (locked p hm wires q B) ∨ u=e) → extraState Q) :
    Relation.ReflTransGen (fun S T=>Step (BankNetwork.graph (system (net p hm d) q) q) (m+70) S T ∧ extraState T)
      (parts (locked p hm wires q A)) (parts (locked p hm wires q B)):=by
  apply advanceCap p hm wires bounded A B win _ ready extraState mark
  intro place
  have n:=Lax552819.PortIncidence.incidence p bounded hm q B pick one place
  change (incident (system (net p hm d) q) B place).card≤6*((m+31)/32) at n
  omega

private theorem next {P F : Type} (t : Times P F m) [DecidableEq P] [DecidableEq F] [Fintype P] [Fintype F] (q k : ℕ) :
    sweepCut (atTime t q k) (due t k) q q=atTime t q (k+1) := by
  classical
  unfold sweepCut atTime due
  congr 1 <;> funext a <;> simp <;> split_ifs <;> omega

include bounded in
/--
---
conclusion: Lax552819.PortWindows.tick
---
For each binary sweep, keep the completed relay rows and link banks fixed. A held row meets only its 2 adjacent links, and each held link meets at most $m+1$ ready ports or relay blocks. On all other vertices the original sweep applies. At most 5 held link blocks can be additional red neighbors of an active port. Subdivide the entire tick into its threshold steps to obtain width at most $m+70$.
-/
theorem tick (t : Times (Position S X J E m l d) (Family (Link E J d) X l m) m) (K k : ℕ)
    (within : k<K) (order : Ordered (system (net p hm d) q) t q K) (pick : X→Fin l)
    (one : Selected (atTime t q K) pick) (ready : Needs p hm wires q (atTime t q k)) :
    Relation.ReflTransGen (Step (BankNetwork.graph (system (net p hm d) q) q) (m+70))
      (parts (locked p hm wires q (atTime t q k))) (parts (locked p hm wires q (atTime t q (k+1)))):=by
  classical
  let W:=system (net p hm d) q
  let A:=atTime t q k
  let batch:=due t k
  let B:=sweepCut A batch
  let G:=BankNetwork.graph W q
  have ok:=PortIncidence.timeBatch order k within
  have start:B 0 0=A:=by
    change sweepCut (atTime t q k) (due t k) 0 0=atTime t q k
    unfold sweepCut atTime due
    congr 1 <;> funext z <;> simp <;> omega
  have chosen (b j : ℕ) (hb:b≤q) : Selected (B b j) pick:=by
    intro x label g early
    let f : Family (Link E J d) X l m:=.raw x label g
    have before:t.bank f≤k:=by
      change 0<(if f∈batch.banks then b else if t.bank f<k then q else 0) at early
      split at early
      · next mem=>exact le_of_eq (by simpa [batch,due] using mem)
      · split at early <;> omega
    have pos:0<q:=by
      change 0<(if f∈batch.banks then b else if t.bank f<k then q else 0) at early
      split at early <;> (first | omega | split at early <;> omega)
    exact one x label g (by change 0<(if t.bank f<K then q else 0);rw [if_pos (before.trans_lt within)];exact pos)
  have prepared (b j : ℕ) : Needs p hm wires q (B b j):=by
    intro e he n inc
    have past:=ready e he n inc
    change q≤(if Place.signal n∈batch.ports then j else A.take (.signal n))
    split
    · next mem=>have zero:=ok.portZero (.signal n) mem;change A.take (.signal n)=0 at zero;change q≤A.take (.signal n) at past;omega
    · exact past
  have transition (a b u v : ℕ) (withinQ:u≤q) (wa : Window W (B a b) (B u v) (fun _=>false)) :
      Relation.ReflTransGen (Step G (m+70)) (parts (locked p hm wires q (B a b))) (parts (locked p hm wires q (B u v))):=by
    have run:=advance p hm wires bounded (B a b) (B u v) wa pick (chosen u v withinQ) (prepared a b)
      (fun _=>True) (fun _ _ _ _=>trivial)
    exact Relation.ReflTransGen.mono (fun _ _ h=>h.1) _ _ run
  have build (j : ℕ) (hj:j≤q) : Relation.ReflTransGen (Step G (m+70))
      (parts (locked p hm wires q (B 0 0))) (parts (locked p hm wires q (B j j))):=by
    induction j with
    | zero=>exact .refl
    | succ j ih=>
      have bank:=BankNetwork.sweep_window W A batch _ ok (b:=j) (t:=j) (b':=j+1) (t':=j) (by omega) le_rfl le_rfl le_rfl
      have port:=BankNetwork.sweep_window W A batch _ ok (b:=j+1) (t:=j) (b':=j+1) (t':=j+1) le_rfl (by omega) le_rfl le_rfl
      exact ((ih (by omega)).trans (transition _ _ _ _ hj bank)).trans (transition _ _ _ _ hj port)
  have done:=build q le_rfl
  rw [start,show B q q=atTime t q (k+1) from next t q k] at done
  exact done

end Lax552819Proofs.PortWindows
