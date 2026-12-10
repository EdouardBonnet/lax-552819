import Lax552819.TheoremA
import Lax552819.GateReduction
import Lax552819.Padding
import Lax552819Proofs.Complexity
import Mathlib.Analysis.SpecificLimits.Normed

namespace Lax552819Proofs.ExactGap

open Lax552819 Lax552819.Widths Lax552819.Algorithms
open Lax434930.PolynomialTime Lax434930.NondeterministicPolynomialTime Lax429075.Satisfiability
open Filter

/--
---
conclusion: Lax552819.TheoremA.exact_gap
---
Set $m=k-c$, pad to width exactly $k$, and use the integer cutoff $2^{m-3}$.
The factor $2$ between this cutoff and $2^{m-2}$ absorbs the additive loss
in passing to twin-width. On this promise the optimum on both sides is
bounded by the supplied certificate, so the XP clock is polynomial.
-/
theorem exact_gap : ∃ (a : ℝ) (b k₀ : ℕ), 0 < a ∧ 0 < b ∧ 0 < k₀ ∧
    ∀ k ≥ k₀, ∀ q : Base, TheoremA.Gap q a b k ∧
      (P ≠ NP → ∀ s : Solver q.parameter, XPSolver s → ∃ G : Graph,
        optimum q.parameter G = k ∧ a * 2^k / k < (width q.parameter (s G) : ℝ) / k) := by
  obtain ⟨c, m₀, hc, raw⟩ := GateReduction.base
  let a : ℝ := 1 / 2^(c+3)
  refine ⟨a, c+1, m₀+c+5, by dsimp [a]; positivity, by omega, by omega, ?_⟩
  intro k hk q
  let m := k-c
  let t := 2^(m-3)
  have hm : m₀ ≤ m := by dsimp [m]; omega
  have hm4 : 4 ≤ m := by dsimp [m]; omega
  have hmc : m+c = k := by dsimp [m]; omega
  have ht : 2 ≤ t := by
    exact (show 2^1 ≤ 2^(m-3) from Nat.pow_le_pow_right (by decide) (by omega))
  have shift : 2^(m-2) = 2*t := by
    rw [show m-2 = (m-3)+1 by omega, pow_succ]; exact Nat.mul_comm _ _
  have scale : a * 2^k = (t : ℝ) := by
    have e : k = (m-3)+(c+3) := by omega
    dsimp [a,t]
    push_cast
    rw [e, pow_add]
    field_simp
    simp only [pow_add]
    ring
  obtain ⟨f, hf⟩ := raw m hm q
  obtain ⟨g, hg⟩ := Padding.pad q k (by omega) f
  let cap := (c+1)*k*2^k
  have small : c*m*2^m ≤ cap :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
  have kcap : k ≤ cap := by
    dsimp [cap]
    calc k = 1 * k * 1 := by simp
         _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) (Nat.one_le_two_pow)
  have budget x : width q.parameter (g.sequence x) ≤ cap :=
    (hg x).2.trans (max_le kcap ((hf x).1.trans small))
  have yes x (hx : x ∈ SAT) : optimum q.parameter (g.graph x) = k := by
    rw [(hg x).1, max_eq_left ((hf x).2.1 hx |>.trans_eq hmc)]
  have no x (hx : x ∉ SAT) : t < optimum q.parameter (g.graph x) := by
    have h := (hf x).2.2 hx
    rw [shift] at h
    rw [(hg x).1]
    exact lt_of_lt_of_le (by omega : t < optimum q.parameter (f.graph x)) (le_max_right ..)
  have optCap x : optimum q.parameter (g.graph x) ≤ cap :=
    (Widths.optimum_le_width _ _ (g.sequence x)).trans (budget x)
  constructor
  · apply Complexity.hard_of_SAT
    refine ⟨g, fun x => ⟨budget x, yes x, fun hx => ⟨?_, optCap x⟩⟩⟩
    rw [scale]; exact_mod_cast no x hx
  · intro hne s hs
    by_contra! hbad
    apply hne
    apply Complexity.collapse
    apply Complexity.decide_reduction s g.graph (fun _ => t) (g.writeQuery t)
      (Algorithms.on_bounded_optimum s hs (fun x => ⟨g.graph x, some t⟩) cap optCap)
    intro x
    by_cases hx : x ∈ SAT
    · apply iff_of_true _ hx
      have h := hbad (g.graph x) (yes x hx)
      rw [scale] at h
      exact_mod_cast (div_le_div_iff_of_pos_right (by exact_mod_cast (show 0 < k by omega) : (0:ℝ) < k)).mp h
    · apply iff_of_false _ hx
      exact not_le.mpr ((no x hx).trans_le (Widths.optimum_le_width _ _ _))

/--
---
conclusion: Lax552819.TheoremA.smaller_base
---
The factor $k((2-\varepsilon)/2)^k$ tends to zero. Choose an exact slice
beyond the point where this factor is smaller than $a$.
-/
theorem smaller_base (ε : ℝ) (hε : 0 < ε) (h₁ : ε < 1) (q : Base) (hne : P ≠ NP)
    (s : Solver q.parameter) (h : XPSolver s) :
    ∃ G : Graph, 0 < optimum q.parameter G ∧
      (2-ε) ^ optimum q.parameter G < (width q.parameter (s G) : ℝ) / optimum q.parameter G := by
  obtain ⟨a, _, k₀, ha, _, hk₀, slices⟩ := TheoremA.exact_gap
  have lim := tendsto_self_mul_const_pow_of_lt_one (show 0 ≤ (2-ε)/2 by linarith)
    (show (2-ε)/2 < 1 by linarith)
  obtain ⟨k, hk, he⟩ := ((eventually_ge_atTop k₀).and (lim.eventually_lt_const ha)).exists
  obtain ⟨G, hG, hratio⟩ := (slices k hk q).2 hne s h
  refine ⟨G, hG ▸ hk₀.trans_le hk, ?_⟩
  rw [hG]
  apply lt_trans _ hratio
  apply (lt_div_iff₀ (by exact_mod_cast hk₀.trans_le hk : (0:ℝ) < k)).2
  change (k:ℝ) * ((2-ε)/2)^k < a at he
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at he
  linarith only [he]

end Lax552819Proofs.ExactGap
