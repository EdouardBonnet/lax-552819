import Lax552819.BankSweep
import Lax552819Proofs.ContractionInterfaces
import Lax552819Proofs.PortPhysical
import Mathlib.Tactic

namespace Lax552819Proofs.BankSweep
open Lax552819.BankSweep Lax552819.PortEvents Lax552819.ContractionStages Lax228581.TwinWidth
open Lax552819.GridStrips (bag parts)
variable {m q s : ℕ}

noncomputable def inputSet (i : Fin m) : Finset (V m q s) := by
  classical
  exact Finset.univ.filter fun x => match x with | .input j _ => j=i | _=>False

noncomputable def targetSet (t : ℕ) (i : Fin s) : Finset (V m q s) := by
  classical
  exact Finset.univ.filter fun x => match x with | .target c u => c=i ∧ u.val<t | _=>False

theorem inputBag (M : Mode m) (b t : ℕ) (i : Fin m) (u : Fin q) :
    bag (color (s:=s) M b t) (.input i u)=if ready M i then inputSet i else {.input i u} := by
  classical
  ext v;cases v <;> simp only [bag, color] <;> split_ifs <;> simp_all [inputSet] <;> grind
theorem targetBag (M : Mode m) (b t : ℕ) (j : Fin s) (u : Fin q) :
    bag (color M b t) (.target j u)=if u.val<t then targetSet t j else {.target j u} := by
  classical
  ext v;cases v <;> simp only [bag, color] <;> split_ifs <;> simp_all [targetSet] <;> grind
theorem bankBag (M : Mode m) (b t : ℕ) (j : Fin q) (w : Bits m) :
    bag (color (s:=s) M b t) (.bank j w)=if j.val<b then bankSet M b (bit M w) else {.bank j w} := by
  classical
  ext v;cases v <;> simp only [bag, color] <;> split_ifs <;> simp_all [bankSet] <;> grind

def recode (M : Mode m) (b t : ℕ) : Key m q s→Key m q s
  | .singleOut i u => if u.val<t then .target i else .singleOut i u
  | .word j w => if j.val<b then .bank (bit M w) else .word j w
  | z => z

theorem recolor (M : Mode m) {b t b' t' : ℕ} (hb : b≤b') (ht : t≤t') (u : V m q s) :
    recode M b' t' (color M b t u)=color M b' t' u := by
  cases u <;> simp [color] <;> split_ifs <;> first | rfl | contradiction | (simp_all [recode] <;> omega)

theorem adj_input (u : V m q s) (i : Fin m) (t : Fin q) : (G m q s).Adj u (.input i t) ↔
    match u with | .bank _ w => w i=true | _=>False := by cases u <;> simp [G,rel,SimpleGraph.fromRel]
theorem adj_target (u : V m q s) (i : Fin s) (t : Fin q) : (G m q s).Adj u (.target i t) ↔
    match u with | .bank j _ => j≤t | _=>False := by cases u <;> simp [G,rel,SimpleGraph.fromRel]
theorem adj_bank (u : V m q s) (j : Fin q) (w : Bits m) : (G m q s).Adj u (.bank j w) ↔
    match u with | .input i _ => w i=true | .target _ t=>j≤t | _=>False := by cases u <;> simp [G,rel,SimpleGraph.fromRel]

theorem single {z v : V m q s} (f : V m q s→Key m q s)
    (stable : ∀x,f x=f v → ((G m q s).Adj x z ↔ (G m q s).Adj v z)) :
    Homogeneous (G m q s) (bag f v) {z} := by
  by_cases h : (G m q s).Adj v z
  · exact .inl fun x hx y hy => Finset.mem_singleton.mp hy ▸ (stable x (Finset.mem_filter.mp hx).2).mpr h
  · exact .inr fun x hx y hy => Finset.mem_singleton.mp hy ▸ fun hit => h ((stable x (Finset.mem_filter.mp hx).2).mp hit)

theorem input_uniform (i : Fin m) (u : Fin q) (b t : ℕ) (v : V m q s) :
    Homogeneous (G m q s) (bag (color (.normal (some i)) b t) v) {.input i u} := by
  apply single
  intro x eq
  rw [adj_input,adj_input]
  cases x <;> cases v <;> simp [color] at eq ⊢ <;> (try split_ifs at eq) <;> simp_all [bit]

theorem target_uniform (M : Mode m) (i : Fin s) (u : Fin q) (b t : ℕ) (low : b≤u.val+1) (v : V m q s) :
    Homogeneous (G m q s) (bag (color M b t) v) {.target i u} := by
  apply single
  intro x eq
  rw [adj_target,adj_target]
  cases x <;> cases v <;> simp [color] at eq ⊢ <;> (try split_ifs at eq) <;> (simp_all <;> omega)

theorem bank_uniform (M : Mode m) (j : Fin q) (w : Bits m) (b t : ℕ) (low : t≤j.val) (v : V m q s) :
    Homogeneous (G m q s) (bag (color M b t) v) {.bank j w} := by
  apply single
  intro x eq
  rw [adj_bank,adj_bank]
  cases x <;> cases v <;> simp [color] at eq ⊢ <;> (try split_ifs at eq) <;> (simp_all <;> omega)

noncomputable def inputs (M : Mode m) : Finset (Finset (V m q s)) := match M with
  | .normal _ => Finset.univ.image inputSet
  | .forced => Finset.univ.image (fun a : Fin m × Fin q => {V.input a.1 a.2})

noncomputable def candidates (M : Mode m) (b t : ℕ) : Finset (Finset (V m q s)) :=
  Finset.univ.image (targetSet t) ∪ Finset.univ.image (bankSet M b)

theorem candidates_bound (M : Mode m) (b t : ℕ) : (candidates (q:=q) (s:=s) M b t).card ≤ s+2 :=
  (Finset.card_union_le ..).trans (Nat.add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))

theorem inputs_bound (M : Mode m) : (inputs (q:=q) (s:=s) M).card ≤ cost M q := by
  cases M <;> exact Finset.card_image_le.trans (by simp [cost])

theorem mixed_subset (M : Mode m) (b t b' t' : ℕ) (lo : b'≤t+1) (hi : t'≤b) (v : V m q s) :
    mixed (G m q s) (bag (color M b' t') v) (parts (color M b t)) ⊆
      ((inputs M ∪ candidates M b t : Finset (Finset (V m q s))) : Set _) := by
  rintro B ⟨inside,bad⟩
  obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp inside
  cases z with
  | input i u =>
    rw [inputBag] at bad ⊢
    cases M with
    | forced => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i,u),Finset.mem_univ _,rfl⟩)
    | normal missing =>
      by_cases yes : ready (.normal missing) i=true
      · rw [if_pos yes];exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · have eq : missing=some i := by simpa [ready] using yes
        subst missing;rw [if_neg yes] at bad
        exact (bad (input_uniform i u b' t' v)).elim
  | target i u =>
    rw [targetBag] at bad ⊢
    split_ifs with cut
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · rw [if_neg cut] at bad;exact (bad (target_uniform M i u b' t' (by omega) v)).elim
  | bank j w =>
    rw [bankBag] at bad ⊢
    split_ifs with cut
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (bit M w))))
    · rw [if_neg cut] at bad;exact (bad (bank_uniform M j w b' t' (by omega) v)).elim

theorem side_eq (M : Mode m) (b t : ℕ) {x y : V m q s} (eq : color M b t x=color M b t y) :
    portSide x=portSide y := by
  cases x <;> cases y <;> simp_all [color,portSide] <;> split_ifs at eq

theorem ports_uniform (M : Mode m) (b t b' t' : ℕ) {x y : V m q s}
    (hx : portSide x=true) (hy : portSide y=true) :
    Homogeneous (G m q s) (bag (color M b t) x) (bag (color M b' t') y) := by
  right
  intro a ha c hc
  have pa := (side_eq M b t (Finset.mem_filter.mp ha).2).trans hx
  have pc := (side_eq M b' t' (Finset.mem_filter.mp hc).2).trans hy
  cases a <;> cases c <;> simp_all [portSide,G,rel,SimpleGraph.fromRel]

/--
---
conclusion: Lax552819.BankSweep.port_contacts
---
For a port block every other port block is anticomplete. Every ungrouped word reads a constant bit on each input and is uniform on a target prefix below its threshold. Only the two bank blocks indexed by the missing bit can contribute.
-/
theorem port_contacts (M : Mode m) (b t b' t' : ℕ) (hi : t'≤b) (v : V m q s) (pv : portSide v=true) :
    mixed (G m q s) (bag (color M b' t') v) (parts (color M b t)) ⊆
      ((Finset.univ.image (bankSet M b) : Finset (Finset (V m q s))) : Set _) := by
  rintro B ⟨inside,bad⟩
  obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp inside
  cases z with
  | input i u => exact (bad (ports_uniform M b' t' b t pv rfl)).elim
  | target i u => exact (bad (ports_uniform M b' t' b t pv rfl)).elim
  | bank j w =>
    rw [bankBag] at bad ⊢
    split_ifs with cut
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ (bit M w))
    · rw [if_neg cut] at bad
      exact (bad (bank_uniform M j w b' t' (by omega) v)).elim

theorem step (M : Mode m) (b t b' t' : ℕ) (hb : b≤b') (ht : t≤t')
    (lo : b'≤t+1) (hi : t'≤b) (hi' : t'≤b') :
    Relation.ReflTransGen (Step (G m q s) (cost M q + 2*s + 5))
      (parts (color M b t)) (parts (color M b' t')) := by
  classical
  apply Lax552819.ContractionStages.interpolate_union
  · exact Lax552819Proofs.GridStrips.partition_parts _
  · exact Lax552819Proofs.GridStrips.partition_parts _
  · apply Lax552819Proofs.GridStrips.byColor
    intro x y eq
    exact (recolor M hb ht x).symm.trans ((congrArg (recode M b' t') eq).trans (recolor M hb ht y))
  · intro C hC
    obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hC
    let U := inputs (q:=q) (s:=s) M ∪ (candidates M b t ∪ candidates M b' t')
    have inc : mixed (G m q s) (bag (color M b' t') v) (parts (color M b t)) ∪
        mixed (G m q s) (bag (color M b' t') v) (parts (color M b' t')) ⊆ (U : Set _) := by
      rintro Z (h|h)
      · rcases Finset.mem_union.mp (mixed_subset M b t b' t' lo hi v h) with h|h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
      · rcases Finset.mem_union.mp (mixed_subset M b' t' b' t' (by omega) hi' v h) with h|h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
    have cap := Set.ncard_le_ncard inc
    rw [Set.ncard_coe_finset] at cap
    have a := Finset.card_union_le (inputs (q:=q) (s:=s) M) (candidates M b t ∪ candidates M b' t')
    have z := Finset.card_union_le (candidates (q:=q) (s:=s) M b t) (candidates M b' t')
    have i := inputs_bound (q:=q) (s:=s) M
    have k := candidates_bound (q:=q) (s:=s) M b t
    have j := candidates_bound (q:=q) (s:=s) M b' t'
    dsimp [U] at cap
    omega

/--
---
conclusion: Lax552819.BankSweep.sweep
---
Alternate a bank step with a target-prefix step. Count the union of mixed contacts at the two endpoints of each interpolation. Prepared input blocks occur only once in this union. The other candidates come from at most $s$ prefixes and 2 accumulated bank blocks at each endpoint.
-/
theorem sweep (M : Mode m) (height : ℕ) :
    Relation.ReflTransGen (Step (G m q s) (cost M q + 2*s + 5))
      (parts (color M 0 0)) (parts (color M height height)) := by
  induction height with
  | zero => exact .refl
  | succ j ih =>
    exact (ih.trans (step M j j (j+1) j (by omega) le_rfl le_rfl le_rfl (by omega))).trans
      (step M (j+1) j (j+1) (j+1) le_rfl (by omega) le_rfl le_rfl le_rfl)

section Physical
open Lax552819.PortPhysical
variable {P X E : Type} {l N : ℕ} (d : Net P X E m l) (num : Vertex P X E m q l ≃ Fin N)
    (e : E) (select : Fin s ↪ Fin (d.arity e)) (g : Fin (groups m))

theorem physical_inj : Function.Injective (physical d num e select g) := by
  rintro (⟨i,u⟩ | ⟨i,u⟩ | ⟨j,w⟩) (⟨k,v⟩ | ⟨k,v⟩ | ⟨k,z⟩) eq <;>
    simp only [physical, num.injective.eq_iff, Vertex.state.injEq, Vertex.bank.injEq,
      V.input.injEq, V.bank.injEq, V.target.injEq, true_and, reduceCtorEq, (d.inputInj e).eq_iff, (d.targetInj e).eq_iff, select.injective.eq_iff] at eq ⊢
  all_goals first | exact eq | contradiction | exact (d.disjoint _ _ _ eq.1).elim | exact (d.disjoint _ _ _ eq.1.symm).elim

theorem physical_graph (occupied : ∃ t, groupOf (d.bound e) t=g)
    (same : ∀i,groupOf (d.bound e) (select i)=g) :
    (graph d num).edges.comap (physical d num e select g)=G m q s := by
  obtain ⟨t,bind⟩:=occupied
  have ss (p p' : P) (u v : Fin q) : ¬(graph d num).edges.Adj (num (.state p u)) (num (.state p' v)) := by
    rw [Lax552819Proofs.PortPhysical.numbered d num]
    simp [relation]
  have bb (j j' : Fin q) (w w' : Bits m) :
      ¬(graph d num).edges.Adj (num (.bank e g j w)) (num (.bank e g j' w')) := by
    rw [Lax552819Proofs.PortPhysical.numbered d num]
    simp [relation]
  have bi (i : Fin m) (u j : Fin q) (w : Bits m) :
      (graph d num).edges.Adj (num (.bank e g j w)) (num (.state (d.input e i) u)) ↔ w i=true := by
    simpa only [bind] using Lax552819Proofs.PortPhysical.bank_input d num e t i u j w
  have ib (i : Fin m) (u j : Fin q) (w : Bits m) :
      (graph d num).edges.Adj (num (.state (d.input e i) u)) (num (.bank e g j w)) ↔ w i=true :=
    ⟨fun h => (bi i u j w).mp h.symm, fun h => ((bi i u j w).mpr h).symm⟩
  have tb (i : Fin s) (u j : Fin q) (w : Bits m) :
      (graph d num).edges.Adj (num (.state (d.target e (select i)) u)) (num (.bank e g j w)) ↔ j≤u := by
    simpa only [same] using Lax552819Proofs.PortPhysical.bank_target d num e (select i) u j w
  have bt (i : Fin s) (u j : Fin q) (w : Bits m) :
      (graph d num).edges.Adj (num (.bank e g j w)) (num (.state (d.target e (select i)) u)) ↔ j≤u :=
    ⟨fun h => (tb i u j w).mp h.symm, fun h => ((tb i u j w).mpr h).symm⟩
  ext x y
  change (graph d num).edges.Adj (physical d num e select g x) (physical d num e select g y) ↔ _
  cases x <;> cases y <;> simp [physical,G,SimpleGraph.fromRel,rel] <;>
    first | exact ss _ _ _ _ | exact bb _ _ _ _ | exact ib _ _ _ _ | exact bi _ _ _ _ | exact bt _ _ _ _ | exact tb _ _ _ _

/--
---
conclusion: Lax552819.BankSweep.operate
---
Embed all input states, the selected target states and the banks of their common group into the numbered physical graph. Their induced adjacency is exactly the bit and threshold relation. A group of at most 32 targets costs at most 69 beyond the input term.
-/
theorem operate (occupied : ∃ t, groupOf (d.bound e) t=g) (same : ∀i,groupOf (d.bound e) (select i)=g)
    (M : Mode m) (small : s≤32) :
    Function.Injective (physical d num e select g) ∧
    Relation.ReflTransGen (Step ((graph d num).edges.comap (physical d num e select g)) (cost M q + 69))
      (parts (color M 0 0)) (parts (color M q q)) := by
  refine ⟨physical_inj d num e select g,?_⟩
  rw [physical_graph d num e select g occupied same]
  refine Relation.ReflTransGen.mono ?_ _ _ (sweep (q:=q) (s:=s) M q)
  rintro A B ⟨change,red⟩
  exact ⟨change,fun C hC => (red C hC).trans (by omega)⟩

end Physical

end Lax552819Proofs.BankSweep
