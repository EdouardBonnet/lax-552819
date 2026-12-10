import Lax552819.GridCodes
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace Lax552819Proofs.GridCodes

open Lax552819.GridCodes

private def ball {n : ℕ} (x : Cube n) (r : ℕ) : Finset (Cube n) :=
  Finset.univ.filter fun y => hammingDist x y ≤ r

private def weight {n : ℕ} (x y : Cube n) : ℕ :=
  ∏ i, if x i = y i then 3 else 1

private theorem ball_bound (t : ℕ) (x : Cube (96*t)) :
    (ball x (24*t)).card * 3^(72*t) ≤ 4^(96*t) := by
  have total : (∑ y, weight x y) = 4^(96*t) := by
    rw [show (∑ y, weight x y) = ∏ i, ∑ b : Bool, if x i = b then 3 else 1
      from (Fintype.prod_sum (fun i b => if x i = b then 3 else 1)).symm]
    have one (i : Fin (96*t)) : (∑ b : Bool, if x i = b then 3 else 1) = (4:ℕ) := by
      cases x i <;> simp
    simp only [one,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have per (y) (hy : y ∈ ball x (24*t)) : 3^(72*t) ≤ weight x y := by
    have near := (Finset.mem_filter.mp hy).2
    let matching := Finset.univ.filter (fun i => x i = y i)
    have cnt : matching.card + hammingDist x y = 96*t := by
      simpa [matching,hammingDist] using
        (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x i = y i))
    have form : weight x y = 3^matching.card := by simp [weight,matching,Finset.prod_ite]
    rw [form]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    (ball x (24*t)).card * 3^(72*t) = ∑ _y ∈ ball x (24*t), 3^(72*t) := by simp
    _ ≤ ∑ y ∈ ball x (24*t), weight x y := Finset.sum_le_sum per
    _ ≤ ∑ y, weight x y := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = _ := total

@[simp] private theorem scan_length (n r k : ℕ) : (scan n r k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [scan,ih]

private def on (n r k i : ℕ) : Prop := (scan n r k)[i]? = some true

private theorem old {n r k i : ℕ} (hi : i < k) : on n r (k+1) i ↔ on n r k i := by
  simp [on,scan,List.getElem?_append_left,hi]

private theorem fresh {n r k : ℕ} :
    on n r (k+1) k ↔ ∀ i < k, on n r k i → r < hammingDist (bits n i) (bits n k) := by
  simp only [on,scan,List.getElem?_append,scan_length,lt_self_iff_false,if_false,
    Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq,accept,decide_eq_true_eq]
  constructor
  · intro h i hi he
    exact h ⟨i,by simpa using hi⟩ (by simpa [List.getElem?_eq_getElem,hi] using he)
  · intro h i he
    exact h i.val (by simpa using i.isLt) (by rw [List.getElem?_eq_getElem i.isLt]; exact congrArg some he)

private theorem separated {n r k i j : ℕ} (hi : i < j) (hj : j < k)
    (a : on n r k i) (b : on n r k j) : r < hammingDist (bits n i) (bits n j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have ik : i < k := by omega
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with jk | rfl
    · exact ih jk ((old ik).mp a) ((old jk).mp b)
    · exact fresh.mp b i ik ((old ik).mp a)

private theorem covers (n r k : ℕ) : ∀ i < k, ∃ j < k, on n r k j ∧
    hammingDist (bits n j) (bits n i) ≤ r := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with prev | eq
    · obtain ⟨j,hj,h,near⟩ := ih i prev
      exact ⟨j,by omega,(old hj).mpr h,near⟩
    · subst i
      by_cases accepted : on n r (k+1) k
      · exact ⟨k,by omega,accepted,by simp⟩
      · rw [fresh] at accepted
        push Not at accepted
        obtain ⟨j,hj,h,near⟩ := accepted
        exact ⟨j,by omega,(old hj).mpr h,near⟩

private theorem indices_mem {n r i : ℕ} : i ∈ indices n r ↔ i < 2^n ∧ on n r (2^n) i := by
  simp only [indices,List.mem_filter,List.mem_range,on]
  cases e : (scan n r (2^n))[i]? with
  | none => simp
  | some b => cases b <;> simp

private theorem bits_surj {n : ℕ} (w : Cube n) : ∃ i < 2^n, bits n i = w := by
  let v := BitVec.ofBoolListLE (List.ofFn w)
  refine ⟨v.toNat,by simpa [v] using v.isLt,?_⟩
  funext j
  change v.getLsbD j.val = w j
  rw [show v.getLsbD j.val = (List.ofFn w).getD j.val false from BitVec.getLsbD_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD,j.isLt]

private theorem many (t : ℕ) (ht : 0 < t) : 64^t ≤ (indices (96*t) (24*t)).length := by
  classical
  let J := indices (96*t) (24*t)
  let S := J.toFinset.image (bits (96*t))
  have covered (w : Cube (96*t)) : w ∈ S.biUnion (fun x => ball x (24*t)) := by
    obtain ⟨i,hi,rfl⟩ := bits_surj w
    obtain ⟨j,hj,a,near⟩ := covers (96*t) (24*t) _ i hi
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (indices_mem.mpr ⟨hj,a⟩)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,near⟩⟩
  have cv := Finset.card_le_card (show Finset.univ ⊆ S.biUnion (fun x => ball x (24*t)) from fun w _ => covered w)
  have sz : 2^(96*t) ≤ ∑ x ∈ S, (ball x (24*t)).card := by
    simpa [Cube] using cv.trans Finset.card_biUnion_le
  have sc : S.card ≤ J.length := Finset.card_image_le.trans (List.toFinset_card_le _)
  have bound : 2^(96*t)*3^(72*t) ≤ J.length * 4^(96*t) := by
    calc
      _ ≤ (∑ x ∈ S, (ball x (24*t)).card) * 3^(72*t) := Nat.mul_le_mul_right _ sz
      _ = ∑ x ∈ S, (ball x (24*t)).card * 3^(72*t) := Finset.sum_mul ..
      _ ≤ ∑ _x ∈ S, 4^(96*t) := Finset.sum_le_sum fun x _ => ball_bound t x
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (4^(96*t)) sc
  have base : 64*4^96 < 2^96*3^72 := by decide
  have strict := Nat.pow_lt_pow_left base (Nat.ne_of_gt ht)
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul] at strict
  by_contra! few
  exact (Nat.not_lt_of_ge bound) ((Nat.mul_le_mul_right (4^(96*t)) (show J.length ≤ 64^t from few.le)).trans_lt strict)

/--
---
conclusion: Lax552819.GridCodes.distance
---
The greedy scan retains a word exactly when it lies outside the earlier
balls. The resulting balls cover the cube. Weight a word by $3$ to the
power of its number of matches with the center. The total weight is
$4^{96t}$, and every word in a ball has weight at least $3^{72t}$.
This forces at least $64^t$ retained words.
-/
theorem distance (t : ℕ) (ht : 0 < t) : (words t).length = 64^t ∧
    (words t).Pairwise (fun a b => 24*t < hammingDist a b) := by
  constructor
  · simp [words,min_eq_left (many t ht)]
  · rw [words,List.pairwise_map]
    apply List.Pairwise.take
    have sorted : (indices (96*t) (24*t)).Pairwise (· < ·) := List.pairwise_lt_range.filter _
    apply sorted.imp_of_mem
    intro i j hi hj ij
    obtain ⟨_,si⟩ := indices_mem.mp hi
    obtain ⟨lt,sj⟩ := indices_mem.mp hj
    exact separated ij lt si sj

end Lax552819Proofs.GridCodes
