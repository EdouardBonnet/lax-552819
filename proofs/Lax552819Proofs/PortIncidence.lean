import Lax552819.PortIncidence
import Lax552819Proofs.BankModel
import Lax552819Proofs.PortParents
import Mathlib.Tactic

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.PortIncidence
open Lax552819 Lax552819.PortIncidence
open PortPaths PortPhysical PortProgram PortEvents BankModel BankNetwork ContractionStages
open GridStrips (parts)
variable {S X J E : Type} [Fintype E] [Fintype J] [DecidableEq E] [DecidableEq J] [DecidableEq S] [DecidableEq X]
variable {m l d q N : ℕ} (p : Plan S X J E m l)

private theorem singleton_fiber {U T : Type} [Fintype U] [DecidableEq T] (f : U→T) (inj : Function.Injective f) (v : T) :
    (Finset.univ.filter (fun u=>f u=v)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

omit [Fintype E] [Fintype J] [DecidableEq E] [DecidableEq J] [DecidableEq S] [DecidableEq X] in
private theorem terminal_sink (n : Name S X J E m l d) (w : Sink S X J m l) (i : Fin (slots w))
    (hit : terminal d w i=n) : match n with
    | .full s _ => w=.full s
    | .guard x b => w=.guard x b
    | .pin j a => w=.pin j a
    | .relay .. => False := by
  subst n
  cases w <;> rfl

omit [DecidableEq E] in
/--
---
conclusion: Lax552819.PortIncidence.neighbors
---
A full signal meets at most 2 entering wires, 2 leaving wires and 1 formula gate. A relay sees only its own wire at adjacent indices. The same upper bound of 5 applies to a pin and a guard.
-/
theorem neighbors (bounded : Bounded p) (hm : 0<m) (n : Name S X J E m l d) :
    ∃ Z : Finset (Link E J d), Z.card≤5 ∧
    (∀e i,(net p hm d).input e i=n → e∈Z) ∧ (∀e i,(net p hm d).target e i=n → e∈Z) := by
  classical
  let outgoing (s : S) := (Finset.univ.filter (fun e=>p.start e=s)).image (Link.enter (J:=J) (d:=d))
  let incoming (s : Sink S X J m l) := (Finset.univ.filter (fun e=>p.stop e=s)).image (Link.leave (J:=J) (d:=d))
  let formula (s : S) := (Finset.univ.filter (fun j=>p.formulaOut j=s)).image (Link.formula (E:=E) (d:=d))
  have outBound (s:S) : (outgoing s).card≤2:=Finset.card_image_le.trans (bounded.starts s)
  have inBound (s:Sink S X J m l) : (incoming s).card≤2:=Finset.card_image_le.trans (bounded.stops s)
  have formBound (s:S) : (formula s).card≤1:=Finset.card_image_le.trans (singleton_fiber _ bounded.formulas s)
  have memIn {e : E} {s : Sink S X J m l} (h : p.stop e=s) : Link.leave e∈incoming s :=
    Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  cases n with
  | full s a =>
    refine ⟨(outgoing s ∪ incoming (.full s)) ∪ formula s,?_,?_,?_⟩
    · exact (Finset.card_union_le ..).trans (Nat.add_le_add ((Finset.card_union_le ..).trans (Nat.add_le_add (outBound _) (inBound _))) (formBound _))
    · intro e i hit
      cases e with
      | enter e =>
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Name.full.inj hit).1⟩,rfl⟩))
      | next | leave | formula => contradiction
    · intro e i hit
      cases e with
      | enter | next => contradiction
      | leave e => exact Finset.mem_union_left _ (Finset.mem_union_right _ (memIn (terminal_sink _ _ i hit)))
      | formula j => exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Name.full.inj hit).1⟩,rfl⟩)
  | pin j a =>
    refine ⟨insert (.formula j) (incoming (.pin j a)),(Finset.card_insert_le ..).trans (by have:=inBound (.pin j a);omega),?_,?_⟩
    · intro e i hit
      cases e with
      | formula u => obtain rfl: u=j := (Name.pin.inj hit).1;exact Finset.mem_insert_self ..
      | enter | next | leave => contradiction
    · intro e i hit
      cases e with
      | leave e => exact Finset.mem_insert_of_mem (memIn (terminal_sink _ _ i hit))
      | enter | next | formula => contradiction
  | guard x b =>
    refine ⟨incoming (.guard x b),(inBound _).trans (by decide),?_,?_⟩
    · intro e i hit;cases e <;> contradiction
    · intro e i hit
      cases e with
      | leave e => exact memIn (terminal_sink _ _ i hit)
      | enter | next | formula => contradiction
  | relay u t a =>
    let atPos (h : Fin d→Fin (d+1)) := (Finset.univ.filter (fun i=>h i=t)).image (Link.next (J:=J) u)
    have cap (h : Fin d→Fin (d+1)) (inj : Function.Injective h) : (atPos h).card≤1 :=
      Finset.card_image_le.trans (singleton_fiber _ inj t)
    have memPos {h : Fin d→Fin (d+1)} {i : Fin d} (hit : h i=t) : Link.next u i∈atPos h :=
      Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩,rfl⟩
    let B := atPos Fin.castSucc ∪ atPos Fin.succ
    have bound : B.card≤2 := (Finset.card_union_le ..).trans (Nat.add_le_add (cap _ (Fin.castSucc_injective d)) (cap _ (Fin.succ_injective d)))
    refine ⟨insert (.enter u) (insert (.leave u) B),(Finset.card_insert_le ..).trans (by have:=Finset.card_insert_le (.leave u) B;omega),?_,?_⟩
    · intro e i hit
      cases e with
      | enter | formula => contradiction
      | next v k =>
        obtain ⟨rfl,eq,_⟩:=Name.relay.inj hit
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (memPos (h:=Fin.castSucc) eq)))
      | leave v =>
        obtain rfl : v=u := (Name.relay.inj hit).1
        simp
    · intro e i hit
      cases e with
      | enter v => obtain rfl : v=u := (Name.relay.inj hit).1;simp
      | next v k =>
        obtain ⟨rfl,eq,_⟩:=Name.relay.inj hit
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (memPos (h:=Fin.succ) eq)))
      | leave e => exact False.elim (terminal_sink _ _ i hit)
      | formula => contradiction


variable [Fintype X] [Fintype S]

omit [Fintype X] [Fintype S] [Fintype E] [Fintype J] [DecidableEq E] [DecidableEq J] [DecidableEq S] [DecidableEq X] in
private theorem ordinary_hit {P E : Type} (D : Net P X E m l) (e : E) (g : Fin (groups m)) (n : P)
    (h : dynamic (role D (.ordinary e g) (.signal n))=true) :
    (∃i,D.input e i=n) ∨ ∃i,D.target e i=n := by
  classical
  dsimp [role] at h
  split_ifs at h with target source
  · obtain ⟨i,eq,_⟩:=target;exact .inr ⟨i,eq.symm⟩
  · obtain ⟨i,eq⟩:=source.2;exact .inl ⟨i,eq.symm⟩
  · contradiction

omit [Fintype X] [Fintype S] [Fintype E] [Fintype J] [DecidableEq E] [DecidableEq J] [DecidableEq S] [DecidableEq X] in
private theorem raw_hit {P E : Type} (D : Net P X E m l) (x : X) (b : Fin l) (g : Fin (groups m)) (n : P)
    (h : dynamic (role D (.raw x b g) (.signal n))=true) : ∃i,D.source x b i=n := by
  classical
  dsimp [role] at h
  split_ifs at h with guard source
  · contradiction
  · obtain ⟨i,eq,_⟩:=source;exact ⟨i,eq.symm⟩
  · contradiction

omit [Fintype S] [DecidableEq E] in
/--
---
conclusion: Lax552819.PortIncidence.incidence
---
Each of the at most 5 ordinary links contributes at most one bank family per target group. A coordinate or raw output can also meet the groups of one selected raw label. Uniform contacts to other guards contribute no red adjacency.
-/
theorem incidence (bounded : Bounded p) (hm : 0<m) (q : ℕ) (cut : NetworkCut S X J E m l d)
    (pick : X→Fin l) (one : Selected cut pick) (place : Position S X J E m l d) :
    (incident (system (net p hm d) q) cut place).card≤6*groups m := by
  classical
  let D:=net p hm d
  let active:=incident (system D q) cut place
  have evidence {f} (hf : f∈active) : 0<cut.group f ∧ dynamic (role D f place)=true := (Finset.mem_filter.mp hf).2
  change active.card≤_
  let raw (x : X) := Finset.univ.image (Family.raw (E:=Link E J d) x (pick x) : Fin (groups m)→_)
  have rcap (x : X) : (raw x).card≤groups m := by
    simpa using (Finset.card_image_le (s:=Finset.univ) (f:=(Family.raw (E:=Link E J d) x (pick x) : Fin (groups m)→_)))
  cases place with
  | spare =>
    have emp : active=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      have h:=(evidence hf).2
      cases f <;> contradiction
    simp [emp]
  | coordinate x i =>
    have sub : active⊆raw x := by
      intro f hf
      obtain ⟨on,dyn⟩:=evidence hf
      cases f with
      | ordinary => contradiction
      | raw y b g =>
        have xy : y=x := by
          by_contra ne
          simp [role,ne,dynamic] at dyn
        subst y
        obtain rfl:=one x b g on
        exact Finset.mem_image.mpr ⟨g,Finset.mem_univ _,rfl⟩
    exact (Finset.card_le_card sub).trans ((rcap _).trans (by omega))
  | signal n =>
    obtain ⟨Z,hZ,src,dst⟩:=neighbors p bounded hm n
    let ordinary:= (Z ×ˢ (Finset.univ : Finset (Fin (groups m)))).image (fun a=>Family.ordinary (X:=X) (l:=l) a.1 a.2)
    have ocap : ordinary.card≤5*groups m := by
      apply Finset.card_image_le.trans
      simpa using Nat.mul_le_mul_right (groups m) hZ
    have omem {e g} (h : dynamic (role D (.ordinary e g) (.signal n))=true) : Family.ordinary e g∈ordinary := by
      have hit:e∈Z := by
        rcases ordinary_hit D e g n h with ⟨i,eq⟩|⟨i,eq⟩
        · exact src e i eq
        · exact dst e i eq
      exact Finset.mem_image.mpr ⟨(e,g),Finset.mem_product.mpr ⟨hit,Finset.mem_univ _⟩,rfl⟩
    by_cases activeRaw : ∃ x b i,D.source x b i=n
    · obtain ⟨x,b,i,eq⟩:=activeRaw
      have sub : active⊆ordinary∪raw x := by
        intro f hf
        obtain ⟨on,dyn⟩:=evidence hf
        cases f with
        | ordinary e g => exact Finset.mem_union_left _ (omem dyn)
        | raw y v g =>
          obtain ⟨j,ey⟩:=raw_hit D y v g n dyn
          have nameEq := (Name.full.inj (eq.trans ey.symm)).1
          obtain ⟨rfl,rfl⟩:=bounded.raws x b y v nameEq
          obtain rfl:=one x b g on
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g,Finset.mem_univ _,rfl⟩)
      exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (by have:=rcap x;omega))
    · have sub : active⊆ordinary := by
        intro f hf
        obtain ⟨_,dyn⟩:=evidence hf
        cases f with
        | ordinary e g => exact omem dyn
        | raw x b g => obtain ⟨i,eq⟩:=raw_hit D x b g n dyn;exact (activeRaw ⟨x,b,i,eq⟩).elim
      exact (Finset.card_le_card sub).trans (ocap.trans (by omega))

/--
---
conclusion: Lax552819.PortIncidence.program_bounded
---
Use the wire-fiber bounds of the numbered formula forest. A formula output determines the gate through its operation, and a raw output determines both its variable and its label.
-/
theorem program_bounded {v f n : ℕ} (c : Program X m l v f) (ix : Atom X l≃Fin n)
    (edges : PortParents.TreeEdges c) : Bounded (plan c ix) := by
  refine ⟨PortParents.starts_bound c ix edges,PortParents.stops_bound c ix,?_,?_⟩
  · intro a b eq
    have h : a.val.1=b.val.1 := SignalName.expr.inj eq
    have opA:=a.property
    rw [h] at opA
    exact Subtype.ext (Prod.ext h (PortTrees.Op.node.inj (opA.symm.trans b.property)))
  · intro x b y v eq
    exact Prod.mk.inj (SignalName.raw.inj eq)


section Ranking
variable {P F : Type} [Fintype P] [Fintype F] [DecidableEq P] [DecidableEq F]
open Lax228581.TwinWidth
private theorem nextCut (t : Times P F m) (q k : ℕ) :
    sweepCut (atTime t q k) (due t k) q q=atTime t q (k+1) := by
  classical
  unfold sweepCut atTime due
  congr 1 <;> funext a <;> simp <;> split_ifs <;> omega

theorem timeBatch {W : System P F m} {t : Times P F m} {q final : ℕ} (order : Ordered W t q final) (k : ℕ) (hk : k<final) :
    CanSweep W (atTime t q k) (due t k) (fun _=>false) := by
  classical
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp
    have eq : t.port p=k := by simpa [due] using hp
    simp [atTime,eq]
  · intro f hf
    have eq : t.bank f=k := by simpa [due] using hf
    simp [atTime,eq]
  · intro f p h
    simp [due,order.target f p h]
  · intro f p h
    simp [atTime,order.target f p h]
  · intro f p i h _ active
    have step : t.bank f≤k := by
      rcases active with now|past
      · exact le_of_eq (by simpa [due] using now)
      · by_contra! late;simp [atTime,show ¬t.bank f<k by omega] at past
    rcases order.source f p i h (by omega) with early|mask
    · exact .inr (by simpa [atTime,show t.port p<k by omega] using order.size p)
    · exact .inl mask

theorem zeroParts (W : System P F m) (t : Times P F m) (q : ℕ) :
    parts (color (q:=q) W (atTime t q 0))=singletonPartition _ := by
  classical
  have inj : Function.Injective (color (q:=q) W (atTime t q 0)) := by
    intro x y h
    cases x with
    | bank f j w => cases y with
      | port => contradiction
      | bank f' j' w' => simpa [color,atTime] using h
    | port p u => cases y with
      | bank => contradiction
      | port p' u' =>
        obtain rfl : p=p' := (Key.port.inj h).1
        simpa [color,atTime] using h
  apply Finset.image_congr
  intro x _
  ext y
  simp [GridStrips.bag,inj.eq_iff]

variable {q N : ℕ}
/--
---
conclusion: Lax552819.PortIncidence.scheduled
---
Execute all banks and ports due at each integer time by a simultaneous binary sweep. At earlier sources an entire port is available, and an omitted input bit is retained in its bank blocks. The bound on 6 sets of target groups gives red degree at most $m+65$ throughout.
-/
theorem scheduled (bounded : Bounded p) (hm : 0<m) (hq : 0<q)
    (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d ≃ Fin N)
    (t : Times (Position S X J E m l d) (Family (Link E J d) X l m) m) (T : ℕ)
    (order : Ordered (system (net p hm d) q) t q T) (pick : X→Fin l)
    (one : Selected (atTime t q T) pick) :
    Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)) (m+65))
      (singletonPartition _) (parts (color (system (net p hm d) q) (atTime t q T))) := by
  let D:=net p hm d
  let G := (PortPhysical.graph D num).edges.comap ((equiv D).trans num)
  have progress (k : ℕ) (hk : k≤T) : Relation.ReflTransGen (Step G (m+65))
      (parts (color (system D q) (atTime t q 0))) (parts (color (system D q) (atTime t q k))) := by
    induction k with
    | zero => exact .refl
    | succ k ih =>
      have before := ih (by omega)
      have chosen : Selected (atTime t q (k+1)) pick := by
        intro x b g on
        apply one x b g
        by_cases early : t.bank (.raw x b g)<k+1
        · simpa [atTime,show t.bank (.raw x b g)<T by omega] using hq
        · simp only [atTime,if_neg early,Nat.lt_irrefl] at on
      have cap : 4*(6*groups m)+1≤m+65 := by unfold groups;omega
      have width:=BankModel.physical_sweep D num hq (atTime t q k) (due t k) (fun _=>false) false
        (fun _ h=>by contradiction) (timeBatch order k (by omega)) (6*groups m)
        (nextCut t q k ▸ incidence p bounded hm q (atTime t q (k+1)) pick chosen)
      rw [nextCut] at width
      apply before.trans
      simpa only [Bool.false_eq_true,if_false,max_eq_right cap] using width
  simpa only [zeroParts] using progress T le_rfl
end Ranking

end Lax552819Proofs.PortIncidence

