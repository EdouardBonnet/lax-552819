import Lax552819.TheoremB
import Lax552819.GateReduction
import Lax552819Proofs.Complexity
import Mathlib.Analysis.SpecificLimits.Normed

namespace Lax552819Proofs.FiniteRadius

open Lax552819 Lax552819.Widths Lax552819.Algorithms
open Lax434930.PolynomialTime Lax434930.NondeterministicPolynomialTime Lax429075.Satisfiability
open Filter

/--
---
conclusion: Lax552819.TheoremB.radius_gap
---
For a YES bound $am$ take $m=\lfloor k/a\rfloor$. Once $m\ge5$, the
radius-one threshold $2^{m-2}$ is at least $2^{k/(2a)}$. Increasing the
radius can only increase the minimum width.
-/
theorem radius_gap (r : ℕ) (hr : 0 < r) :
    ∃ (c : ℝ) (b k₀ : ℕ), 0 < c ∧ 0 < b ∧ ∀ k ≥ k₀,
      Hard (.merge r) (2^(b*k)) (fun G => optimum (.merge r) G ≤ k)
        (fun G => (2:ℝ)^(c*k) < optimum (.merge 1) G ∧ (2:ℝ)^(c*k) < optimum (.merge r) G) := by
  obtain ⟨a, b, m₀, ha, hb, raw⟩ := GateReduction.finite_radius r hr
  refine ⟨1/(2*a), b, (m₀+5)*a, by positivity, hb, ?_⟩
  intro k hk
  let m := k / a
  have hm : m₀+5 ≤ m := (Nat.le_div_iff_mul_le ha).2 hk
  have low : a*m ≤ k := Nat.mul_div_le k a
  have high : k < (m+1)*a := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self m)
  have hdiv : (k:ℝ)/a ≤ (m:ℝ)+1 := by
    apply (div_le_iff₀ (by positivity)).2
    exact_mod_cast high.le
  have exp : 1/(2*(a:ℝ))*k ≤ ((m-2:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ m)]
    have eq : 1/(2*(a:ℝ))*k = ((k:ℝ)/a)/2 := by ring
    rw [eq]; push_cast
    have hm5 : (5:ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
    linarith
  have scale : (2:ℝ)^(1/(2*(a:ℝ))*k) ≤ (2:ℝ)^(m-2) := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) exp
  obtain ⟨f, hf⟩ := raw m (by omega)
  apply Complexity.hard_of_SAT
  refine ⟨f, fun x => ⟨(hf x).1.trans ?_, fun hx => ((hf x).2.1 hx).trans low, fun hx => ?_⟩⟩
  · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.div_le_self ..))
  · have h := scale.trans_lt (by exact_mod_cast (hf x).2.2 hx : (2:ℝ)^(m-2) < optimum (.merge 1) (f.graph x))
    exact ⟨h, h.trans_le (by exact_mod_cast Widths.merge_radius_mono (f.graph x) hr)⟩

private theorem envelope {ratio : ℕ → ℝ} (sub : Subexponential ratio) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ d ≤ k, (d:ℝ) * ratio d ≤ (2:ℝ)^(c*k) := by
  let b : ℝ := (2:ℝ)^(c/2)
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) (by linarith)
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hb₂ : 1 < b*b := one_lt_mul_of_lt_of_le hb hb.le
  have hpow : (2:ℝ)^c = b*b := by
    dsimp [b]
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1; ring
  obtain ⟨N, hN⟩ := eventually_atTop.1 (sub b hb)
  let M := ∑ i ∈ Finset.range N, |(i:ℝ)*ratio i|
  have cover := (tendsto_pow_atTop_atTop_of_one_lt hb₂).eventually_ge_atTop M
  have small := (tendsto_pow_const_div_const_pow_of_one_lt 1 hb).eventually_lt_const zero_lt_one
  filter_upwards [cover, small] with k hM hk
  intro d hdk
  rw [Real.rpow_mul_natCast (by norm_num), hpow]
  by_cases hd : d < N
  · exact (le_abs_self _).trans ((Finset.single_le_sum
      (f := fun i : ℕ => |(i:ℝ)*ratio i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hd)).trans hM)
  · have hkb : (k:ℝ) ≤ b^k := by
      simpa [pow_one, div_le_iff₀ (pow_pos hb0 k)] using hk.le
    calc (d:ℝ)*ratio d ≤ d*b^d := mul_le_mul_of_nonneg_left (hN d (by omega)) (by positivity)
         _ ≤ (k:ℝ)*b^k := mul_le_mul (by exact_mod_cast hdk) (pow_le_pow_right₀ hb.le hdk) (by positivity) (by positivity)
         _ ≤ b^k*b^k := mul_le_mul_of_nonneg_right hkb (by positivity)
         _ = _ := (mul_pow ..).symm

/--
---
conclusion: Lax552819.TheoremB.subexponential_ratio
---
A subexponential guarantee bounds all outputs with optimum at most $k$ by
$2^{c k}$ for sufficiently large $k$. Bound the finitely many small optima
separately. The floor of this threshold gives a polynomial-time separator.
-/
theorem subexponential_ratio (r : ℕ) (hr : 0 < r) (ratio : ℕ → ℝ) (h : Subexponential ratio)
    (s : Solver (.merge r)) (hs : XPSolver s)
    (bound : ∀ G : Graph, 0 < optimum (.merge r) G →
      (width (.merge r) (s G) : ℝ) / optimum (.merge r) G ≤ ratio (optimum (.merge r) G)) :
    P = NP := by
  obtain ⟨c, b, k₀, hc, _, gaps⟩ := TheoremB.radius_gap r hr
  obtain ⟨k, hk, env⟩ := ((eventually_ge_atTop k₀).and (envelope h hc)).exists
  apply Set.Subset.antisymm Lax434930.BasicProperties.P_subset_NP
  intro L hL
  obtain ⟨f, hf⟩ := gaps k hk L hL
  let t := ⌊(2:ℝ)^(c*k)⌋₊
  have cap x := (Widths.optimum_le_width _ _ (f.sequence x)).trans (hf x).1
  apply Complexity.decide_reduction s f.graph (fun _ => t) (f.writeQuery t)
    (Algorithms.on_bounded_optimum s hs (fun x => ⟨f.graph x, some t⟩) _ cap)
  intro x
  by_cases hx : x ∈ L
  · apply iff_of_true _ hx
    have pos := Widths.merge_positive (f.graph x) r (s (f.graph x))
    have hb := (div_le_iff₀ (by exact_mod_cast pos : (0:ℝ) < optimum (.merge r) (f.graph x))).mp (bound _ pos)
    apply Nat.le_floor
    exact hb.trans (by simpa [mul_comm] using env _ ((hf x).2.1 hx))
  · apply iff_of_false _ hx
    apply not_le.mpr
    apply ((Nat.floor_lt (by positivity : 0 ≤ (2:ℝ)^(c*k))).2 ((hf x).2.2 hx).2).trans_le
    exact Widths.optimum_le_width _ _ _

end Lax552819Proofs.FiniteRadius
