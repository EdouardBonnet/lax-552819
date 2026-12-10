import Lax552819.TheoremC
import Lax552819.OrderConstruction
import Lax552819Proofs.Complexity
import Mathlib.Analysis.SpecificLimits.Normed

namespace Lax552819Proofs.GraphOrder

open Lax552819 Lax552819.Widths Lax552819.Algorithms
open Lax434930.PolynomialTime Lax434930.NondeterministicPolynomialTime Lax429075.Satisfiability
open Filter

private theorem choose_scale {α : ℝ} (hα : 0 < α) (h : α < 1/36) :
    ∃ A : ℕ, 0 < A ∧ (36 + 1/(A:ℝ))*α < 1 := by
  have pos : 0 < 1-36*α := by linarith
  obtain ⟨A, hA⟩ := exists_nat_gt (α/(1-36*α))
  have hA' : (0:ℝ) < A := (div_pos hα pos).trans hA
  refine ⟨A, by exact_mod_cast hA', ?_⟩
  have small := (div_lt_iff₀ pos).mp hA
  have frac : α/(A:ℝ) < 1-36*α := (div_lt_iff₀ hA').2 (by linarith)
  linarith only [show (36+1/(A:ℝ))*α = 36*α + α/A by ring, frac]

/--
---
conclusion: Lax552819.TheoremC.order_gap
---
Choose a fixed $A$ so that $(36+1/A)\alpha<1$. At dyadic scale $2^t$ the
ratio of the allowed YES output to the lower estimate for $D$ is at most
a constant times $t^9(2^{(36+1/A)\alpha}/2)^t$. Its limit is zero.
Comparing the returned width with the integer $D$ decides SAT.
-/
theorem order_gap (α : ℝ) (hα : 0 < α) (h : α < 1/36) : TheoremC.Approximation α → P = NP := by
  rintro ⟨s, hs, approx⟩
  obtain ⟨A, hA, slack⟩ := choose_scale hα h
  obtain ⟨C, hC, grid⟩ := OrderConstruction.grid_bounds
  let B : ℝ := (2:ℝ)^(36+1/(A:ℝ))
  let u : ℝ := B^α
  have hB : 0 < B := by dsimp [B]; positivity
  have hu : 0 < u := Real.rpow_pos_of_pos hB _
  have hu2 : u < 2 := by
    dsimp [u,B]
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) slack
  let F : ℝ := (C:ℝ)^α * C^2
  have hF : 0 < F := by dsimp [F]; positivity
  have lim := tendsto_pow_const_mul_const_pow_of_lt_one 9 (show 0 ≤ 32*u/64 by positivity)
    (show 32*u/64 < 1 by linarith)
  obtain ⟨t₀, enough⟩ := eventually_atTop.1 (lim.eventually_lt_const (one_div_pos.mpr hF))
  obtain ⟨graph, t, D, write, bounds⟩ := grid A hA (max 1 t₀)
  apply Complexity.collapse
  apply Complexity.decide_reduction s graph D write
    (Complexity.polynomial_run hs (fun x => ⟨graph x, some (D x)⟩))
  intro x
  obtain ⟨ht, pos, size, threshold, yes, no⟩ := bounds x
  by_cases hx : x ∈ SAT
  · apply iff_of_true _ hx
    have ht' : (0:ℝ) < t x := by exact_mod_cast ((le_max_left 1 t₀).trans ht : 1 ≤ t x)
    have small := enough (t x) ((le_max_right 1 t₀).trans ht)
    change (t x:ℝ)^9 * (32*u/64)^(t x) < 1/F at small
    rw [div_pow, mul_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) hF, one_mul] at small
    have pow_eq : (B ^ (t x)) ^ α = u ^ (t x) := by
      rw [← Real.rpow_natCast_mul hB.le, mul_comm, Real.rpow_mul_natCast hB.le]
    have size' := Real.rpow_le_rpow (by positivity) size hα.le
    change ((graph x).n:ℝ)^α ≤ ((C:ℝ) * B^(t x))^α at size'
    rw [Real.mul_rpow (by positivity) (by positivity), pow_eq] at size'
    have estimate := (approx _ pos).trans (mul_le_mul size' (yes hx) (by positivity) (by positivity))
    have factor_pos : 0 < (C:ℝ) * t x := mul_pos (by positivity) ht'
    have final : ((C:ℝ)^α * u^(t x)) * (C*(t x:ℝ)^8*32^(t x)) ≤ (D x : ℝ) := by
      apply le_of_mul_le_mul_left _ factor_pos
      calc (C*t x : ℝ) * ((C:ℝ)^α * u^(t x) * (C*(t x:ℝ)^8*32^(t x))) =
              (t x:ℝ)^9 * (32^(t x)*u^(t x)) * F := by dsimp [F]; ring
           _ ≤ _ := small.le.trans threshold
    exact_mod_cast estimate.trans final
  · exact iff_of_false (not_le.mpr ((no hx).trans_le (Widths.optimum_le_width _ _ _))) hx

/--
---
conclusion: Lax552819.TheoremC.exponent_300
---
The exponent $1/300$ lies strictly between $0$ and $1/36$.
-/
theorem exponent_300 : TheoremC.Approximation (1/300) → P = NP :=
  TheoremC.order_gap _ (by norm_num) (by norm_num)

/--
---
conclusion: Lax552819.TheoremC.exponent_supremum
---
The allowable exponents form the open interval from $0$ to $1/36$.
-/
theorem exponent_supremum : sSup TheoremC.obtainable = 1/36 ∧ (1/36:ℝ) ∉ TheoremC.obtainable := by
  have eq : TheoremC.obtainable = Set.Ioo 0 (1/36 : ℝ) := by
    ext α
    constructor
    · rintro ⟨ha, A, hA, hb⟩
      have extra := mul_pos (one_div_pos.mpr (by exact_mod_cast hA : (0:ℝ) < A)) ha
      exact ⟨ha, by linarith⟩
    · rintro ⟨ha, hb⟩
      exact ⟨ha, choose_scale ha hb⟩
  rw [eq, csSup_Ioo (by norm_num : (0:ℝ) < 1/36)]
  simp

end Lax552819Proofs.GraphOrder
