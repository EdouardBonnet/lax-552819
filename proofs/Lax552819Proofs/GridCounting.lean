import Lax552819.GridCounting
import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

namespace Lax552819Proofs.GridCounting

/--
---
conclusion: Lax552819.GridCounting.cell_bound
---
Multiplication of the two bounds on a block gives $z^2\le(D+1)rc$.
Use $4rc\le(r+c)^2$, sum over blocks, and cancel the side length before squaring.
-/
theorem cell_bound {I : Type} [Fintype I] (s D : ℕ) (z r c : I → ℕ)
    (both : s^2 ≤ 2 * ∑ i, z i)
    (capacity : ∀ i, z i ≤ D+1) (rectangle : ∀ i, z i ≤ r i*c i)
    (rows : ∑ i, r i ≤ 8*s*(D+1)^2) (columns : ∑ i, c i ≤ 8*s*(D+1)^2) :
    s^2 ≤ 256*(D+1)^5 := by
  let d : ℝ := D+1
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hsq := Real.sq_sqrt hd
  have term (i : I) : 2*(z i : ℝ) ≤ Real.sqrt d * ((r i : ℝ)+c i) := by
    have h₁ : (z i : ℝ) ≤ d := by dsimp [d]; exact_mod_cast capacity i
    have h₂ : (z i : ℝ) ≤ (r i : ℝ) * c i := by exact_mod_cast rectangle i
    have hz := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) hd
    have hdiff := mul_nonneg hd (sq_nonneg ((r i : ℝ)-c i))
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow, hsq]
    nlinarith
  have ht := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset I)) => term i
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at ht
  have hb : (s : ℝ)^2 ≤ 2 * ∑ i, (z i : ℝ) := by exact_mod_cast both
  have hr : ∑ i, (r i : ℝ) ≤ 8*s*d^2 := by dsimp [d]; exact_mod_cast rows
  have hc : ∑ i, (c i : ℝ) ≤ 8*s*d^2 := by dsimp [d]; exact_mod_cast columns
  have htotal := (hb.trans ht).trans (mul_le_mul_of_nonneg_left (add_le_add hr hc) (Real.sqrt_nonneg d))
  by_cases hs : s = 0
  · simp [hs]
  have sp : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hside : (s : ℝ) ≤ 16 * Real.sqrt d * d^2 := by
    apply le_of_mul_le_mul_left _ sp
    nlinarith only [htotal]
  have hlast := pow_le_pow_left₀ sp.le hside 2
  ring_nf at hlast
  rw [hsq] at hlast
  dsimp [d] at hlast
  exact_mod_cast (by nlinarith only [hlast] : (s:ℝ)^2 ≤ 256*((D:ℝ)+1)^5)

end Lax552819Proofs.GridCounting
