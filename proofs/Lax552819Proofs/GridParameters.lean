import Lax552819.GridReduction
import Lax552819.OrderConstruction
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace Lax552819Proofs.GridParameters

open Lax552819 Lax552819.Widths Lax552819.Algorithms Lax552819.GridReduction
open Lax434930.PolynomialTime Lax429075.Satisfiability Filter

private theorem dominates (j : ℕ) {b : ℕ} (hb : 1 < b) (C : ℕ) :
    ∀ᶠ t : ℕ in atTop, C*t^j ≤ b^t := by
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  have lim := tendsto_pow_const_div_const_pow_of_one_lt j hb'
  have bound := lim.eventually_lt_const (by positivity : (0:ℝ) < 1/((C:ℝ)+1))
  filter_upwards [bound] with t h
  change (t:ℝ)^j / (b:ℝ)^t < 1/((C:ℝ)+1) at h
  have h' := (div_lt_div_iff₀ (by positivity) (by positivity)).mp h
  exact_mod_cast (by nlinarith [show 0 ≤ (t:ℝ)^j by positivity] : (C:ℝ)*(t:ℝ)^j ≤ (b:ℝ)^t)

private theorem admissible : ∀ᶠ t : ℕ in atTop,
    threshold t + 3 ≤ 64^t / codeLength t ∧ covered t ∧
    256*(threshold t + 1)^5 < (32768^t)^2 ∧ 64^t ≤ 1536*t*threshold t := by
  filter_upwards [eventually_ge_atTop 1, dominates 1 (b := 64) (by decide) 1536,
    dominates 8 (b := 1024) (by decide) (16*96^8)] with t ht hq hg
  simp only [pow_one] at hq
  let K := codeLength t
  let D := threshold t
  have kp : 0 < K := by dsimp [K, codeLength]; omega
  have dh : 2 ≤ D := (Nat.le_div_iff_mul_le (by dsimp [K,codeLength]; positivity : 0 < 8*codeLength t)).2
    (by simp only [codeLength]; omega)
  have down : D*(8*K) ≤ 64^t := Nat.div_mul_le_self ..
  have up : 64^t < (D+1)*(8*K) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self D)
  have enough : D*8 ≤ 64^t/K := (Nat.le_div_iff_mul_le kp).2 (by simpa [Nat.mul_assoc] using down)
  have lower : 64^t ≤ 1536*t*D := by
    calc 64^t ≤ (D+1)*(8*K) := up.le
         _ ≤ (2*D)*(8*K) := Nat.mul_le_mul_right _ (by omega)
         _ = _ := by dsimp [K,codeLength]; ring
  have frac : 4*(D+1) ≤ 64^t := by
    calc 4*(D+1) ≤ 8*D := by omega
         _ ≤ D*(8*K) := by nlinarith only [Nat.mul_le_mul_left (8*D) (show 1 ≤ K from kp)]
         _ ≤ _ := down
  have glarge : 256*(D+1) ≤ 1024^t := by
    have kg : 256 ≤ 8*K := by dsimp [K,codeLength]; omega
    have a : 256*D ≤ 64^t := (Nat.mul_le_mul_right D kg).trans (by simpa [Nat.mul_comm] using down)
    have extra : 256 ≤ 64^t := by omega
    have grow : 2*64^t ≤ 1024^t := by
      calc 2*64^t ≤ 16^t*64^t := Nat.mul_le_mul_right _ (by
             have h := Nat.pow_le_pow_right (n := 16) (by decide) ht
             norm_num at h; omega)
           _ = 1024^t := by rw [← mul_pow]; norm_num
    omega
  have logsmall : 16*K^8 ≤ 1024^t := by
    dsimp [K, codeLength]; rw [mul_pow, ← Nat.mul_assoc]; exact hg
  have side : (32768^t)^2 = (64^t)^5 := by
    rw [← pow_mul, Nat.mul_comm t 2, pow_mul, ← pow_mul 64, Nat.mul_comm t 5, pow_mul]
    norm_num
  refine ⟨by change D+3 ≤ 64^t/K; omega, ?_, ?_, lower⟩
  · change 49152*1024^t + 524288*(D+1) + 58975*K^8 ≤ 58975*1024^t
    omega
  · rw [side]
    have h := Nat.pow_le_pow_left frac 5
    rw [mul_pow] at h
    change 256*(D+1)^5 < _
    nlinarith [show 0 < (D+1)^5 by positivity]

private theorem size_root (A t₀ : ℕ) (hA : 0 < A) (x : Word) :
    (size x : ℝ) ≤ ((2:ℝ)^(1/(A:ℝ)))^(scale A t₀ x) := by
  let l := Nat.clog 2 (size x)
  have h := Nat.le_pow_clog (by decide : 1 < 2) (size x)
  have bound : A*l ≤ scale A t₀ x := le_max_right ..
  have hdiv : (l:ℝ) ≤ 1/(A:ℝ)*scale A t₀ x := by
    have hr : (l:ℝ)*(A:ℝ) ≤ scale A t₀ x := by exact_mod_cast ((Nat.mul_comm l A) ▸ bound : l*A ≤ _)
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm (A:ℝ)⁻¹] using (le_div_iff₀ (by positivity : (0:ℝ) < A)).2 hr
  rw [← Real.rpow_mul_natCast (by norm_num)]
  apply (show (size x : ℝ) ≤ (2:ℝ)^l by exact_mod_cast h).trans
  simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hdiv

private theorem order_nat (t M c n : ℕ) (hM : M ≤ 2^t)
    (hn : n ≤ c*M*64^t*((32768^t)^2 + Nat.clog 2 (2*M))) :
    n ≤ (2*c)*M*(2^36)^t := by
  have q₁ : Nat.clog 2 (2*M) ≤ t+1 := Nat.clog_le_of_le_pow (by rw [pow_succ]; omega)
  have q₂ : t+1 ≤ 2^t := Nat.lt_two_pow_self (n := t)
  have log_small := q₁.trans (q₂.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 32768) t).trans
    (show 32768^t ≤ (32768^t)^2 from Nat.le_self_pow (by decide) _)))
  have h := hn.trans (Nat.mul_le_mul_left (c*M*64^t) (Nat.add_le_add_left log_small ((32768^t)^2)))
  have eq : (64:ℕ)^t * (32768^t)^2 = (2^36)^t := by
    rw [← pow_mul, Nat.mul_comm t 2, pow_mul, ← mul_pow]; norm_num
  calc n ≤ _ := h
       _ = (2*c)*M*(64^t * (32768^t)^2) := by ring
       _ = _ := by rw [eq]

private theorem yes_nat (t c C : ℕ) (ht : 1 ≤ t) (hc : c*(1+96^8+96) ≤ C) :
    c*(32^t + 32^t*(codeLength t)^8 + (4^t)^2*codeLength t) ≤ C*t^8*32^t := by
  have htt : t ≤ t^8 := Nat.le_self_pow (by decide) _
  have hp : (4^t)^2 ≤ 32^t := by
    rw [← pow_mul, Nat.mul_comm t 2, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have h₁ : 32^t ≤ 32^t*t^8 := by
    simpa using Nat.mul_le_mul_left (32^t) (show 1 ≤ t^8 from ht.trans htt)
  have h₂ := Nat.mul_le_mul hp (Nat.mul_le_mul_left 96 htt)
  simp only [codeLength, mul_pow]
  calc _ ≤ c*(32^t*t^8 + 32^t*(96^8*t^8) + 32^t*(96*t^8)) :=
             Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add h₁ le_rfl) h₂)
       _ = (c*(1+96^8+96))*t^8*32^t := by ring
       _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)

/--
---
conclusion: Lax552819.OrderConstruction.grid_bounds
---
Use $x=2^t$ so that $K=96t$. Exponential growth absorbs $K^8$ in (3).
The inequality $4(D+1)\le64^t$ gives (4) since $s^2=(64^t)^5$.
Collect the factors in the order, threshold and YES bound.
-/
theorem grid_bounds : ∃ C : ℕ, 0 < C ∧ ∀ A : ℕ, 0 < A → ∀ t₀ : ℕ,
    ∃ (graph : Word → Graph) (t D : Word → ℕ),
      (Poly id Request.bits fun x => ⟨graph x, some (D x)⟩) ∧ ∀ x,
        t₀ ≤ t x ∧ 0 < optimum .twin (graph x) ∧
        ((graph x).n : ℝ) ≤ C * ((2:ℝ)^(36 + 1/(A:ℝ)))^(t x) ∧
        (64:ℝ)^(t x) ≤ C * (t x : ℝ) * D x ∧
        (x ∈ SAT → (optimum .twin (graph x) : ℝ) ≤ C * (t x : ℝ)^8 * 32^(t x)) ∧
        (x ∉ SAT → D x < optimum .twin (graph x)) := by
  obtain ⟨c, hc, build⟩ := GridReduction.construct
  let C := max 1536 (c*(1+96^8+96))
  have cOrder : 2*c ≤ C := (show 2*c ≤ c*(1+96^8+96) by omega).trans (le_max_right ..)
  have cYes : c*(1+96^8+96) ≤ C := le_max_right ..
  have cLower : 1536 ≤ C := le_max_left ..
  refine ⟨C, by omega, ?_⟩
  intro A hA t₀
  obtain ⟨N, hN⟩ := eventually_atTop.1 admissible
  let n₀ := max 1 (max N t₀)
  obtain ⟨G, write, spec⟩ := build A hA n₀ (show 1 ≤ max 1 (max N t₀) from le_max_left ..)
  let t := scale A n₀
  refine ⟨G, t, fun x => threshold (t x), write, ?_⟩
  intro x
  have ht0 : n₀ ≤ t x := le_max_left ..
  have ht : 1 ≤ t x := (le_max_left 1 (max N t₀)).trans ht0
  obtain ⟨code, cover, square, lower⟩ := hN (t x) ((le_max_of_le_right (le_max_left N t₀)).trans ht0)
  obtain ⟨pos, sizeBound, yes, no⟩ := spec x
  refine ⟨(le_max_of_le_right (le_max_right N t₀)).trans ht0, pos, ?_, ?_, ?_, ?_⟩
  · have log_bound : Nat.clog 2 (size x) ≤ t x :=
      (Nat.le_mul_of_pos_left _ hA).trans (le_max_right ..)
    have M := (Nat.le_pow_clog (by decide : 1 < 2) (size x)).trans
      (Nat.pow_le_pow_right (by decide) log_bound)
    have total := order_nat (t x) (size x) c (G x).n M sizeBound
    have mroot := size_root A n₀ hA x
    calc ((G x).n:ℝ) ≤ (2*c : ℝ)*size x*((2:ℝ)^36)^(t x) := by exact_mod_cast total
         _ ≤ (C:ℝ)*(((2:ℝ)^(1/(A:ℝ)))^(t x))*((2:ℝ)^36)^(t x) :=
           mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast cOrder) mroot (by positivity)
             (by positivity)) (by positivity)
         _ = _ := by
           rw [Real.rpow_add (by norm_num), mul_pow]
           norm_num only [Real.rpow_natCast]
           ring
  · have h := lower.trans (Nat.mul_le_mul_right (threshold (t x)) (Nat.mul_le_mul_right (t x) cLower))
    exact_mod_cast h
  · intro hx
    have h := (yes hx).trans (yes_nat (t x) c C ht cYes)
    exact_mod_cast h
  · intro hx
    by_contra! width
    obtain ⟨mark⟩ := no hx code cover width
    exact (Nat.not_le_of_lt square) (GridCounting.cell_bound _ _ mark.cells mark.rows mark.cols
      mark.both mark.capacity mark.rectangle mark.rowBound mark.colBound)

end Lax552819Proofs.GridParameters
