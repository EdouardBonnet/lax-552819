import Lax552819.GridCircuit
import Lax552819Proofs.GridTime
import Lax228581Proofs.Main
import Mathlib.Tactic

namespace Lax552819Proofs.GridCircuit

open Lax552819.Widths Lax552819.GridTime Lax552819.GridSnapshot Lax552819.GridReadout Lax552819.GridReduction
open Lax552819.GridCircuit Lax228581.TwinWidth

private theorem propagate {G : Graph} {D q K : ℕ} {hk : 0 < K} (s : PartitionSequence G.edges D)
    (size : D+3 ≤ q/K) {src dst : Port G q} (path : Relation.TransGen (Standard hk) src dst)
    {k : ℕ} (valid : k ≤ s.stepCount) (hit : Touch s k dst) : ∃ j < k, Touch s j src := by
  have one {u v : Port G q} (edge : Standard hk u v) {i : ℕ} (hi : i ≤ s.stepCount) (h : Touch s i v) :
      ∃ t < i, Touch s t u := by
    obtain ⟨x,y,ne,eq⟩ := h
    obtain ⟨code,inj,adj⟩ := edge.table
    obtain ⟨j,diff⟩ : ∃ j, code x j ≠ code y j := not_forall.mp fun e => ne (inj (funext e))
    exact gate s u ⟨v,edge.injective⟩ hk code adj diff hi eq size
  induction path generalizing k with
  | single edge => exact one edge valid hit
  | tail path edge ih =>
    obtain ⟨i,ik,h⟩ := one edge valid hit
    obtain ⟨j,ji,jh⟩ := ih (by omega) h
    exact ⟨j,ji.trans ik,jh⟩

private theorem later {G : Graph} {D q : ℕ} (s : PartitionSequence G.edges D) {k j : ℕ}
    (le : k ≤ j) (valid : j ≤ s.stepCount) {p : Port G q} (hit : Touch s k p) : Touch s j p := by
  obtain ⟨a,b,ne,same⟩ := hit
  exact ⟨a,b,ne,Lax552819Proofs.GridTime.monotone s le valid same⟩

private theorem critical {G : Graph} {D q : ℕ} (s : PartitionSequence G.edges D) (size : 1 < q)
    (port : Fin q ↪ Fin G.n) : ∃ k, k+1 ≤ s.stepCount ∧ Touch s (k+1) port ∧ ∀ j ≤ k, ¬Touch s j port := by
  classical
  have final (u v : Fin G.n) : Common s s.stepCount u v := by
    have fam := Lax228581Proofs.Main.isPartitionFamily_partition s s.stepCount le_rfl
    obtain ⟨A,ha,hu⟩ := fam.2.2 u
    obtain ⟨B,hb,hv⟩ := fam.2.2 v
    exact ⟨A,ha,hu,(Finset.card_le_one.mp s.ends _ ha _ hb) ▸ hv⟩
  have ex : ∃ k, k ≤ s.stepCount ∧ Touch s k port :=
    ⟨s.stepCount,le_rfl,⟨0,by omega⟩,⟨1,size⟩,by simp,final _ _⟩
  obtain ⟨valid,hit⟩ := Nat.find_spec ex
  have pos : 0 < Nat.find ex := by
    by_contra! h
    have eq : Nat.find ex = 0 := by omega
    obtain ⟨a,b,ne,B,hB,ha,hb⟩ := hit
    rw [eq,s.starts] at hB
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hB
    exact ne (port.injective ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm))
  let k := Nat.find ex-1
  have prev : k+1 = Nat.find ex := by dsimp [k]; omega
  refine ⟨k,prev ▸ valid,prev ▸ hit,?_⟩
  intro j hj h
  exact Nat.find_min ex (by omega : j < Nat.find ex) ⟨by omega,h⟩

/--
---
conclusion: Lax552819.GridCircuit.negative
---
At the first output collision, every predecessor clause has already
touched. In each clause choose a coordinate on which its two triples
differ and follow that literal backwards. If both signs were never
selected, setting the positive selected variables true would satisfy
every clause. For an unsatisfiable formula there is therefore a variable
with both signs selected. Its two sets of tests have touched, while its
private leaves, downstream from the output, are still untouched.
Reading that partition gives the asserted marking.
-/
theorem negative {G : Graph} {D g h k q p n m : ℕ} {hk : 0 < k} {F : Formula n m}
    (w : Wiring G g h k q p n m hk F) (s : PartitionSequence G.edges D) (size : D+3 ≤ q/(4*k))
    (ineq : 49152*g + 524288*(D+1) + 58975*(4*k)^8 ≤ 58975*g)
    (unsat : ¬∃ a, Satisfies F a) : Nonempty (Marking (g*h) D) := by
  classical
  have big : D+1 < q := by have := Nat.div_le_self q (4*k); omega
  obtain ⟨time,valid,hit,untouched⟩ := critical s (by omega) w.output
  have ok : time ≤ s.stepCount := by omega
  let selected (v : Fin n) (b : Bool) := Touch s time (w.literal v b)
  have covered (c : Fin m) : ∃ j, selected (F.variableAt c j) (F.sign c j) := by
    obtain ⟨l,lt,a,b,ne,same⟩ := propagate s size (w.clausePath c) valid hit
    obtain ⟨j,cj⟩ : ∃ j, w.triple a j ≠ w.triple b j :=
      not_forall.mp fun e => ne (w.triple.injective (funext e))
    obtain ⟨i,ch⟩ : ∃ i, w.code (w.triple a j) i ≠ w.code (w.triple b j) i :=
      not_forall.mp fun e => cj (w.code.injective (funext e))
    obtain ⟨l',lt',sel⟩ := gate s _ (w.clause c) (Nat.mul_pos (by decide : 0 < 4) hk)
      (fun x => w.code (w.triple x j)) (w.clauseAdj c j) ch (by omega) same size
    exact ⟨j,later s (by omega) ok sel⟩
  have conflict : ∃ x, selected x true ∧ selected x false := by
    by_contra! no
    apply unsat
    refine ⟨fun x => decide (selected x true),fun c => ?_⟩
    obtain ⟨j,h⟩ := covered c
    refine ⟨j,?_⟩
    cases sign : F.sign c j with
    | true => rw [sign] at h; simpa using h
    | false =>
      rw [sign] at h
      exact decide_eq_false (fun pos => no _ pos h)
  obtain ⟨x,r,c⟩ := conflict
  obtain ⟨H,color⟩ := of_partition s time ok
  have atRow {u v : Port G q} (path : Relation.TransGen (Standard (Nat.mul_pos (by decide : 0 < 4) hk)) u v)
      (target : Touch s time v) : ∃ a b, a ≠ b ∧ H.color (u a) = H.color (u b) := by
    obtain ⟨t,lt,h⟩ := propagate s size path ok target
    obtain ⟨a,b,ne,eq⟩ := later s lt.le ok h
    exact ⟨a,b,ne,(color _ _).mpr eq⟩
  apply Lax552819.GridReadout.read H (w.grids x) big ineq _ (fun i e => atRow (w.rowPath x i e) r)
    (fun i e => atRow (w.colPath x i e) c)
  intro i a b eq
  by_contra ne
  obtain ⟨t,lt,early⟩ := propagate s size (w.markerPath x i) ok ⟨a,b,ne,(color _ _).mp eq⟩
  exact untouched t lt.le early

end Lax552819Proofs.GridCircuit
