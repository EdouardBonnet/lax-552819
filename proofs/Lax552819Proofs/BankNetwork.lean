import Lax552819.BankNetwork
import Lax552819Proofs.ContractionInterfaces
import Mathlib.Tactic

namespace Lax552819Proofs.BankNetwork
open Lax552819 Lax552819.BankNetwork Lax552819.PortEvents Lax552819.ContractionStages Lax228581.TwinWidth
open Lax552819.GridStrips (parts bag)
variable {P F : Type} [Fintype P] [Fintype F] [DecidableEq P] [DecidableEq F] {m q : ℕ} (W : System P F m)

noncomputable def fiber (k : Key P F m q W.size) (T : Cut P F m) : Finset (Vert W q) := by
  classical
  exact Finset.univ.filter fun v=>color W T v=k

noncomputable def full (p : P) : Finset (Vert W q) := Finset.univ.image (fun u=>V.port p u)

private theorem bag_eq (S : Cut P F m) (v : Vert W q) : bag (color W S) v=fiber W (color W S v) S := rfl

theorem port_member (T : Cut P F m) (p : P) (u : Fin (W.size p)) {v : Vert W q}
    (hv : v∈bag (color W T) (.port p u)) :
    ∃ z : Fin (W.size p), v=.port p z ∧ (z=u ∨ z.val<T.take p ∧ u.val<T.take p) := by
  obtain ⟨_,e⟩:=Finset.mem_filter.mp hv
  cases v with
  | bank f k w => simp [color] at e
  | port p' z =>
    dsimp only [color] at e
    have pp := (Key.port.inj e).1
    subst p'
    have key := eq_of_heq (Key.port.inj e).2
    refine ⟨z,rfl,?_⟩
    by_cases lo : u.val<T.take p
    · by_cases other : z.val<T.take p
      · exact .inr ⟨other,lo⟩
      · simp [lo,other] at key
    · by_cases other : z.val<T.take p
      · simp [lo,other] at key
      · exact .inl (by simpa [lo,other] using key)

theorem bank_member (T : Cut P F m) (f : F) (j : Fin q) (w : Bits m) {v : Vert W q}
    (hv : v∈bag (color W T) (.bank f j w)) :
    ∃ k z, v=.bank f k z ∧ ((k=j ∧ z=w) ∨
      k.val<T.group f ∧ j.val<T.group f ∧ T.mask f w=T.mask f z) := by
  obtain ⟨_,e⟩:=Finset.mem_filter.mp hv
  cases v with
  | port p u => simp [color] at e
  | bank f' k z =>
    dsimp only [color] at e
    obtain ⟨rfl,key⟩ := Key.bank.inj e
    refine ⟨k,z,rfl,?_⟩
    by_cases lo : j.val<T.group f'
    · by_cases other : k.val<T.group f'
      · exact .inr ⟨other,lo,by simpa [lo,other] using (congrArg id key).symm⟩
      · simp [lo,other] at key
    · by_cases other : k.val<T.group f'
      · simp [lo,other] at key
      · exact .inl (by simpa [lo,other] using key)

theorem complete (T : Cut P F m) (p : P) (h : W.size p ≤ T.take p) (u : Fin (W.size p)) :
    bag (color (q:=q) W T) (.port p u)=full W p := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨z,rfl,_⟩:=port_member W T p u hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ z)
  · intro hx
    obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp hx
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,by simp only [color,if_pos (z.isLt.trans_le h),if_pos (u.isLt.trans_le h)]⟩

omit [Fintype P] [Fintype F] [DecidableEq P] [DecidableEq F] in
theorem incidence (p : P) (u : Fin (W.size p)) (f : F) (j : Fin q) (w : Bits m) :
    (graph W q).Adj (.port p u) (.bank f j w) ↔ reads (W.role f p) j.val u.val w := by
  simp [graph,SimpleGraph.fromRel,rel]

theorem rowHomo (S T : Cut P F m) (p : P) (u : Fin (W.size p)) (f : F) (j : Fin q) (w : Bits m)
    (stable : ∀ z k a, (z=u ∨ z.val<S.take p ∧ u.val<S.take p) →
      ((k=j ∧ a=w) ∨ k.val<T.group f ∧ j.val<T.group f ∧ T.mask f w=T.mask f a) →
      (reads (W.role f p) k.val z.val a ↔ reads (W.role f p) j.val u.val w)) :
    Homogeneous (graph W q) (bag (color W S) (.port p u)) (bag (color W T) (.bank f j w)) := by
  have eq (x : Vert W q) (hx : x ∈bag (color W S) (.port p u)) (y : Vert W q) (hy : y∈bag (color W T) (.bank f j w)) : (graph W q).Adj x y ↔ reads (W.role f p) j.val u.val w := by
    obtain ⟨z,rfl,hz⟩:=port_member W S p u hx
    obtain ⟨k,a,rfl,ha⟩:=bank_member W T f j w hy
    exact (incidence W p z f k a).trans (stable z k a hz ha)
  by_cases yes : reads (W.role f p) j.val u.val w
  · exact .inl fun x hx y hy=>(eq x hx y hy).mpr yes
  · exact .inr fun x hx y hy h=>yes ((eq x hx y hy).mp h)

omit [Fintype P] [Fintype F] [DecidableEq P] [DecidableEq F] in
theorem turn {A B : Finset (Vert W q)} (h : Homogeneous (graph W q) A B) : Homogeneous (graph W q) B A := by
  rcases h with l|r
  · exact .inl fun a ha b hb=>(l b hb a ha).symm
  · exact .inr fun a ha b hb e=>r b hb a ha e.symm

theorem same_ports (S T : Cut P F m) (p p' : P) (u : Fin (W.size p)) (v : Fin (W.size p')) :
    Homogeneous (graph W q) (bag (color W S) (.port p u)) (bag (color W T) (.port p' v)) := by
  right
  intro x hx y hy
  obtain ⟨_,rfl,_⟩:=port_member W S p u hx
  obtain ⟨_,rfl,_⟩:=port_member W T p' v hy
  simp [graph,SimpleGraph.fromRel,rel]

theorem same_banks (S T : Cut P F m) (f g : F) (j k : Fin q) (w a : Bits m) :
    Homogeneous (graph W q) (bag (color W S) (.bank f j w)) (bag (color W T) (.bank g k a)) := by
  right
  intro x hx y hy
  obtain ⟨_,_,rfl,_⟩:=bank_member W S f j w hx
  obtain ⟨_,_,rfl,_⟩:=bank_member W T g k a hy
  simp [graph,SimpleGraph.fromRel,rel]


noncomputable def banksFor (S T : Cut P F m) (p : P) : Finset (Finset (Vert W q)) :=
  (incident W S p ×ˢ (Finset.univ : Finset Bool)).image fun z=>fiber W (.bank z.1 (.inl z.2)) T
noncomputable def targetParts (T : Cut P F m) (f : F) : Finset (Finset (Vert W q)) :=
  (targets W f).image fun p=>fiber W (.port p none) T
noncomputable def readyParts (f : F) : Finset (Finset (Vert W q)) :=
  (sources W f).image (full W)
noncomputable def sourceParts (T : Cut P F m) (f : F) : Finset (Finset (Vert W q)) :=
  (sources W f).biUnion fun p=>Finset.univ.image fun u=>bag (color W T) (V.port p u)

theorem banks_card (S T : Cut P F m) (p : P) :
    (banksFor (q:=q) W S T p).card ≤ 2*(incident W S p).card :=
  Finset.card_image_le.trans (by simp [Nat.mul_comm])
omit [Fintype F] in
theorem ready_card (f : F) : (readyParts (q:=q) W f).card≤(sources W f).card := Finset.card_image_le
theorem target_card (T : Cut P F m) (f : F) : (targetParts (q:=q) W T f).card≤(targets W f).card := Finset.card_image_le
theorem source_card (T : Cut P F m) (f : F) :
    (sourceParts (q:=q) W T f).card ≤ ∑ p∈sources W f,W.size p := by
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro p _
  exact Finset.card_image_le.trans (by simp)

theorem refine_colors (A B : Cut P F m) (forced : F→Bool) (h : Window W A B forced) :
    Refines (parts (color (q:=q) W A)) (parts (color W B)) := by
  apply Lax552819Proofs.GridStrips.byColor
  intro x y eq
  have hx : x∈bag (color W A) y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩
  cases y with
  | port p u =>
    obtain ⟨z,rfl,rfl|⟨lo,hi⟩⟩:=port_member W A p u hx
    · rfl
    · simp [color,lo.trans_le (h.ports p),hi.trans_le (h.ports p)]
  | bank f j w =>
    obtain ⟨k,a,rfl,⟨rfl,rfl⟩|⟨lo,hi,e⟩⟩:=bank_member W A f j w hx
    · rfl
    · simp [color,lo.trans_le (h.banks f),hi.trans_le (h.banks f),h.words f (by omega) w a e]

theorem fixed_role (S T : Cut P F m) (p : P) (f : F) (u : Fin (W.size p)) (j : Fin q) (w : Bits m)
    (fixed : dynamic (W.role f p)=false) :
    Homogeneous (graph W q) (bag (color W S) (.port p u)) (bag (color W T) (.bank f j w)) := by
  apply rowHomo
  intro z k a hz ha
  cases role : W.role f p <;> simp_all [dynamic,reads]

theorem single_word (S T : Cut P F m) (p : P) (f : F) (u : Fin (W.size p)) (j : Fin q) (w : Bits m)
    (late : T.group f≤j.val) (threshold : W.role f p=.target → S.take p≤j.val) :
    Homogeneous (graph W q) (bag (color W S) (.port p u)) (bag (color W T) (.bank f j w)) := by
  apply rowHomo
  intro z k a hz ha
  obtain ⟨rfl,rfl⟩ := ha.resolve_right (by omega)
  cases role : W.role f p <;> simp [reads]
  have l:=threshold role
  rcases hz with rfl|hz <;> omega

theorem single_target (S T : Cut P F m) (p : P) (f : F) (u : Fin (W.size p)) (j : Fin q) (w : Bits m)
    (role : W.role f p=.target) (late : S.take p≤u.val) (threshold : T.group f≤u.val+1) :
    Homogeneous (graph W q) (bag (color W S) (.port p u)) (bag (color W T) (.bank f j w)) := by
  apply rowHomo
  intro z k a hz ha
  obtain rfl:=hz.resolve_right (by omega)
  rw [role];change (k.val≤z.val ↔ j.val≤z.val)
  rcases ha with ⟨rfl,rfl⟩|ha <;> omega

theorem masked_source (S T : Cut P F m) (p : P) (f : F) (u : Fin (W.size p)) (j : Fin q) (w : Bits m)
    (i : Fin m) (role : W.role f p=.source i)
    (stable : T.group f=0 ∨ ∀w z,T.mask f w=T.mask f z → w i=z i) :
    Homogeneous (graph W q) (bag (color W S) (.port p u)) (bag (color W T) (.bank f j w)) := by
  apply rowHomo
  intro z k a _ ha
  rw [role];change (a i=true ↔ w i=true)
  rcases ha with ⟨rfl,rfl⟩|ha
  · rfl
  · rcases stable with zero|fix
    · omega
    · rw [fix _ _ ha.2.2]

theorem port_contacts (T S : Cut P F m) (p : P) (u : Fin (W.size p))
    (mono : ∀ f,T.group f≤S.group f) (low : ∀ f,W.role f p=.target → S.take p≤T.group f) :
    mixed (graph W q) (bag (color W S) (.port p u)) (parts (color W T)) ⊆
      (banksFor (q:=q) W S T p : Set _) := by
  rintro K ⟨inside,bad⟩
  obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp inside
  cases v with
  | port p' z => exact (bad (same_ports W S T p p' u z)).elim
  | bank f j w =>
    have d : dynamic (W.role f p)=true := by
      by_contra! other
      exact bad (fixed_role W S T p f u j w (by simpa using other))
    have early : j.val<T.group f := by
      by_contra! l
      exact bad (single_word W S T p f u j w l (fun role=>(low f role).trans l))
    have inc : f∈incident W S p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(show 0<S.group f by have := mono f;omega),d⟩
    exact Finset.mem_image.mpr ⟨(f,T.mask f w),Finset.mem_product.mpr ⟨inc,Finset.mem_univ _⟩,
      by simp [bag_eq,color,early]⟩

theorem bank_contacts (T S : Cut P F m) (f : F) (j : Fin q) (w : Bits m) (force : Bool)
    (ahead : ∀p,W.role f p=.target → S.group f≤T.take p+1)
    (prepared : ∀p i,W.role f p=.source i → force=false →
       S.group f=0 ∨ (∀w z,S.mask f w=S.mask f z → w i=z i) ∨ W.size p≤T.take p) :
    mixed (graph W q) (bag (color W S) (.bank f j w)) (parts (color W T)) ⊆
      (((if force then sourceParts (q:=q) W T f else readyParts W f) ∪ targetParts W T f : Finset _) : Set _) := by
  rintro K ⟨inside,bad⟩
  obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp inside
  cases v with
  | bank g k a => exact (bad (same_banks W S T f g j k w a)).elim
  | port p u =>
    cases role : W.role f p with
    | absent | uniform => exact (bad (turn W (fixed_role W T S p f u j w (by simp [role,dynamic])))).elim
    | target =>
      have early : u.val<T.take p := by
        by_contra! l
        have bound := ahead p role
        exact bad (turn W (single_target W T S p f u j w role l (by omega)))
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,role⟩,by simp [bag_eq,color,early]⟩
    | source i =>
      have inc : p∈sources W f := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [sourceRole,role]⟩
      apply Finset.mem_union_left
      cases force with
      | true =>
        exact Finset.mem_biUnion.mpr ⟨p,inc,Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
      | false =>
        rcases prepared p i role rfl with zero|fix|full
        · exact (bad (turn W (masked_source W T S p f u j w i role (.inl zero)))).elim
        · exact (bad (turn W (masked_source W T S p f u j w i role (.inr fix)))).elim
        · rw [complete W T p full u]
          exact Finset.mem_image_of_mem _ inc


theorem mixedBudget (A B : Cut P F m) (forced : F→Bool) (win : Window W A B forced) (d : ℕ)
    (ports : ∀ p,4*(incident W B p).card+1≤d)
    (banks : ∀ f,(if forced f then 2*(∑p∈sources W f,W.size p) else (sources W f).card)
      +2*(targets W f).card+1≤d) :
    ∀ C∈parts (color (q:=q) W B), (mixed (graph W q) C (parts (color W A)) ∪ mixed (graph W q) C (parts (color W B))).ncard+1≤d := by
  classical
  intro C hc
  obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hc
  cases v with
  | port p u =>
    let Za := banksFor (q:=q) W B A p
    let Zb := banksFor (q:=q) W B B p
    have h1 := port_contacts (q:=q) W A B p u win.banks (fun f=>win.behind f p)
    have h2 := port_contacts (q:=q) W B B p u (fun _=>le_rfl) (fun f role=>(win.behind f p role).trans (win.banks f))
    have sub := Set.union_subset_union h1 h2
    change _ ⊆ (Za : Set (Finset (Vert W q))) ∪ (Zb : Set (Finset (Vert W q))) at sub
    rw [←Finset.coe_union] at sub
    have count := Set.ncard_le_ncard sub
    rw [Set.ncard_coe_finset] at count
    have a : Za.card≤_ := banks_card (q:=q) W B A p
    have b : Zb.card≤_ := banks_card (q:=q) W B B p
    have k := Finset.card_union_le Za Zb
    have ok:=ports p
    omega
  | bank f j w =>
    have h1 := bank_contacts W A B f j w (forced f) (win.ahead f) (win.inputs f)
    have h2 := bank_contacts W B B f j w (forced f) (fun p role=>(win.ahead f p role).trans (by have := win.ports p;omega))
      (fun p i role flag => (win.inputs f p i role flag).imp_right (Or.imp_right (fun h=>h.trans (win.ports p))))
    let UA := if forced f then sourceParts (q:=q) W A f else readyParts W f
    let UB := if forced f then sourceParts (q:=q) W B f else readyParts W f
    let TA := targetParts (q:=q) W A f
    let TB := targetParts (q:=q) W B f
    have sub := Set.union_subset_union h1 h2
    change _ ⊆ ((UA ∪ TA : Finset _) : Set (Finset (Vert W q))) ∪ ((UB ∪ TB : Finset _) : Set (Finset (Vert W q))) at sub
    rw [←Finset.coe_union] at sub
    have small := Set.ncard_le_ncard sub
    rw [Set.ncard_coe_finset] at small
    have rearrange : (UA∪TA)∪(UB∪TB)=(UA∪UB)∪(TA∪TB) := by ac_rfl
    rw [rearrange] at small
    have cost := Finset.card_union_le (UA∪UB) (TA∪TB)
    have t := Finset.card_union_le TA TB
    have ta : TA.card≤_ := target_card (q:=q) W A f
    have tb : TB.card≤_ := target_card (q:=q) W B f
    have ok:=banks f
    cases force : forced f with
    | false =>
      have eq : UA∪UB=readyParts W f := by simp [UA,UB,force]
      rw [eq] at small cost
      simp only [force,Bool.false_eq_true,if_false] at ok
      have z:=ready_card (q:=q) W f
      omega
    | true =>
      have ab:=Finset.card_union_le UA UB
      have a : UA.card≤∑p∈sources W f,W.size p := by simpa [UA,force] using source_card (q:=q) W A f
      have b : UB.card≤∑p∈sources W f,W.size p := by simpa [UB,force] using source_card (q:=q) W B f
      simp only [force,if_true] at ok
      omega

/--
---
conclusion: Lax552819.BankNetwork.interpolate
---
A port can only see grouped words in an incident bank family. A bank block can see prepared sources and target prefixes. In a forced family count all source states. Use the shared source blocks only once across the two endpoint partitions.
-/
theorem interpolate (A B : Cut P F m) (forced : F→Bool) (win : Window W A B forced) (d : ℕ)
    (ports : ∀ p,4*(incident W B p).card+1≤d)
    (banks : ∀ f,(if forced f then 2*(∑p∈sources W f,W.size p) else (sources W f).card)
      +2*(targets W f).card+1≤d) :
    Relation.ReflTransGen (Step (graph W q) d) (parts (color W A)) (parts (color W B)) := by
  exact ContractionStages.interpolate_union _ _ _ _ (Lax552819Proofs.GridStrips.partition_parts _)
    (Lax552819Proofs.GridStrips.partition_parts _) (refine_colors W A B forced win) (mixedBudget W A B forced win d ports banks)

omit [Fintype P] [Fintype F] in
theorem sweep_window (A : Cut P F m) (D : Batch P F) (forced : F→Bool) (ok : CanSweep W A D forced)
    {b t b' t' : ℕ} (growB : b≤b') (growT : t≤t') (ahead : b'≤t+1) (behind : t'≤b) :
    Window W (sweepCut A D b t) (sweepCut A D b' t') forced := by
  have target_eq (f : F) (p : P) (r : W.role f p=.target) := ok.synchronized f p r
  refine ⟨fun f=>?_,fun p=>?_,fun _ _ _ _ h=>h,?_,?_,?_⟩
  · by_cases h : f∈D.banks <;> simp [sweepCut,h,growB]
  · by_cases h : p∈D.ports <;> simp [sweepCut,h,growT]
  · intro f p role
    by_cases h : f∈D.banks
    · simpa [sweepCut,h,(ok.closed f p role).mp h] using ahead
    · have hp := mt (ok.closed f p role).mpr h
      simp [sweepCut,h,hp,target_eq f p role]
  · intro f p role
    by_cases h : f∈D.banks
    · simpa [sweepCut,h,(ok.closed f p role).mp h] using behind
    · have hp := mt (ok.closed f p role).mpr h
      simp [sweepCut,h,hp,target_eq f p role]
  · intro f p i role flag
    by_cases zero : (sweepCut A D b' t').group f=0
    · exact .inl zero
    · have used : f∈D.banks ∨ 0<A.group f := by
        by_cases hit : f∈D.banks
        · exact .inl hit
        · right;apply Nat.pos_of_ne_zero;simpa [sweepCut,hit] using zero
      rcases ok.prepared f p i role flag used with mask|full
      · exact .inr (.inl mask)
      · right;right
        by_cases hit : p∈D.ports
        · have z := ok.portZero p hit
          simp [sweepCut,hit];omega
        · simpa [sweepCut,hit] using full

/--
---
conclusion: Lax552819.BankNetwork.sweep
---
Start the specified banks and target ports at zero and keep all other cuts fixed. At each level first extend the bank prefixes, then the port prefixes. The synchronization and prepared-input conditions certify every binary interpolation in the full graph.
-/
theorem sweep (A : Cut P F m) (D : Batch P F) (forced : F→Bool) (ok : CanSweep W A D forced)
    (h d : ℕ) (ports : ∀ p,4*(incident W (sweepCut A D h h) p).card+1≤d)
    (banks : ∀ f,(if forced f then 2*(∑p∈sources W f,W.size p) else (sources W f).card)
      +2*(targets W f).card+1≤d) :
    Relation.ReflTransGen (Step (graph W q) d) (parts (color W A)) (parts (color W (sweepCut A D h h))) := by
  have eq : sweepCut A D 0 0=A := by
    cases A with
    | mk take group mask =>
      unfold sweepCut
      congr 1 <;> funext z <;> dsimp <;> split_ifs with mem
      all_goals first | rfl | exact (ok.portZero _ mem).symm | exact (ok.bankZero _ mem).symm
  have count (b t : ℕ) (low : b≤h) (p : P) : 4*(incident W (sweepCut A D b t) p).card+1≤d := by
    apply le_trans _ (ports p)
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro f hf
    obtain ⟨_,atB,dyn⟩:=Finset.mem_filter.mp hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,dyn⟩
    by_cases hit : f∈D.banks <;> simp [sweepCut,hit] at atB ⊢ <;> omega
  have stages (j : ℕ) (hj : j≤h) : Relation.ReflTransGen (Step (graph W q) d)
      (parts (color W (sweepCut A D 0 0))) (parts (color W (sweepCut A D j j))) := by
    induction j with
    | zero => exact .refl
    | succ j ih =>
      have bank := sweep_window W A D forced ok (b:=j) (t:=j) (b':=j+1) (t':=j) (by omega) le_rfl le_rfl le_rfl
      have port := sweep_window W A D forced ok (b:=j+1) (t:=j) (b':=j+1) (t':=j+1) le_rfl (by omega) le_rfl le_rfl
      exact ((ih (by omega)).trans (interpolate W _ _ forced bank d (count _ _ hj) banks)).trans
        (interpolate W _ _ forced port d (count _ _ hj) banks)
  simpa only [eq] using stages h le_rfl

end Lax552819Proofs.BankNetwork
