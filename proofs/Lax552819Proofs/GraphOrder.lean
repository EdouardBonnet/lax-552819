import Lax552819.OrderConstruction
import Lax552819.TheoremC
import Lax552819Proofs.PowerGap
import Lax552819Proofs.Complexity
import Lax552819Proofs.Conversion

namespace Lax552819Proofs.GraphOrder
open Lax552819 Lax552819.Widths Lax552819.Algorithms Lax552819.OrderConstruction
open Lax434930.PolynomialTime Lax434930.NondeterministicPolynomialTime Lax429075.Satisfiability
open TheoremC

theorem scale {α : ℝ} (h : α < 1/8) : ∃ a : ℕ, (8 * ((a:ℝ)+11) + 63) * α < a := by
  have pos : 0 < 1-8*α := by linarith
  obtain ⟨a,ha⟩ := exists_nat_gt (151*α/(1-8*α))
  exact ⟨a,by linarith [(div_lt_iff₀ pos).mp ha]⟩

variable {r a : ℕ} {α : ℝ} {f : Word → Graph}

theorem lower (A r : ℕ) (x : Word) : 100 ≤ base A r x := by unfold base; omega

theorem reserve {M j : ℕ} (p : 100 ≤ M) :
    M^j ≤ M^(j+1)-2 := by
  rw [pow_succ]
  have positive := pow_pos (by omega : 0 < M) j
  have large := Nat.mul_le_mul_left (M^j) p
  omega

theorem arithmetic {M n : ℕ} (hm : 100 ≤ M) (hα : 0 < α)
    (s : (8 * ((a:ℝ)+11) + 63) * α < a) (b : n ≤ M^(8*(a+11)+63)) :
    (n : ℝ)^α * (↑(M^(a+11+10) : ℕ) : ℝ) < (↑(M^(2*(a+11))-2 : ℕ) : ℝ) := by
  have pos : 0 < M := by omega
  have gap := power_gap (A:=a) (n:=M) (by omega) b hα (by push_cast; exact s)
  have ht : (0:ℝ) < (↑(M^(a+11+10) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos pos _)
  have rem : M^a * M^(a+11+10) ≤ M^(2*(a+11))-2 := by
    rw [← pow_add,show 2*(a+11)=a+(a+11+10)+1 by omega]
    exact reserve hm
  apply (mul_lt_mul_of_pos_right gap ht).trans_le
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr rem

theorem slack (hα : 0 < α) (s : (8 * ((a:ℝ)+11) + 63) * α < a)
    (b : Bounds (a+11) r f) (x : Word) :
    ((f x).n : ℝ)^α * target (a+11) r x < cutoff (a+11) r x :=
  arithmetic (lower (a+11) r x) hα s (b.order x)

/--
---
conclusion: Lax552819.TheoremC.order_gap
---
Choose $A$ so that $(8A+63)\alpha < A-11$. The order bound makes
$n^\alpha k$ smaller than the integer cutoff $M^{2A}-2$. Compose the
map from SAT with the registered polynomial-time reduction from any
language in NP.
-/
theorem order_gap (r : ℕ) (hr : 0 < r) (α : ℝ) (hα : 0 < α) (h : α < 1/8) :
    Gap r α := by
  obtain ⟨a,s⟩ := scale h
  obtain ⟨f,b⟩ := OrderConstruction.state_bounds (a+11) r hr
  intro L hl
  obtain ⟨g,hg,red⟩ := Lax429075.SATHard.hardness L hl
  refine ⟨f ∘ g,target (a+11) r ∘ g,
    Lax434930Proofs.PolynomialComposition.comp hg.some b.small.some,?_⟩
  intro x
  have hm : 0 < base (a+11) r (g x) := by have := lower (a+11) r (g x); omega
  refine ⟨pow_pos hm _,fun y => b.yes _ ((red x).mp y),?_⟩
  intro no
  have far := b.no (g x) (mt (red x).mpr no)
  have big : 2 ≤ base (a+11) r (g x)^(2*(a+11)) := by
    apply le_trans ((by decide : 2 ≤ 100).trans (lower (a+11) r (g x)))
    exact Nat.le_self_pow (by omega) _
  have nt : cutoff (a+11) r (g x) + 2 < optimum (.merge 1) (f (g x)) := by
    unfold cutoff; omega
  apply lt_trans (add_lt_add_left (slack hα s b (g x)) 2)
  exact_mod_cast nt

theorem collapse {p : Parameter} (hα : 0 < α) (s : (8 * ((a:ℝ)+11) + 63) * α < a)
    (b : Bounds (a+11) r f)
    (pos : ∀ x, 0 < optimum p (f x))
    (upper : ∀ x, x ∈ SAT → optimum p (f x) ≤ target (a+11) r x)
    (lower : ∀ x, optimum (.merge 1) (f x) ≤ optimum p (f x) + 2)
    (solver : Approximation p α) : P = NP := by
  obtain ⟨alg,poly,ratio⟩ := solver
  apply Complexity.collapse
  apply Complexity.decide_reduction alg f (cutoff (a+11) r) b.large
    (Complexity.polynomial_run poly _)
  intro x
  constructor
  · intro bound
    by_contra no
    have small := (optimum_le_width _ _ (alg (f x))).trans bound
    have far := b.no x no
    have le := lower x
    unfold cutoff at small
    have big : 2 ≤ base (a+11) r x ^ (2*(a+11)) :=
      ((by decide : 2 ≤ 100).trans (GraphOrder.lower _ _ _)).trans
        (Nat.le_self_pow (by omega) _)
    omega
  · intro yes
    have le : (optimum p (f x) : ℝ) ≤ target (a+11) r x := Nat.cast_le.mpr (upper x yes)
    have estimate := (ratio (f x) (pos x)).trans (mul_le_mul_of_nonneg_left le
      (Real.rpow_nonneg (Nat.cast_nonneg _) α))
    exact Nat.cast_le.mp (estimate.trans (slack hα s b x).le)

/--
---
conclusion: Lax552819.TheoremC.approximation
---
Query the solver at the integer cutoff $M^{2A}-2$. Its output stays
below the cutoff on YES instances. On NO instances use radius monotonicity
for merge-width and the additive conversion bound for twin-width.
The comparison therefore decides SAT in polynomial time.
-/
theorem approximation (r : ℕ) (hr : 0 < r) (α : ℝ) (hα : 0 < α) (h : α < 1/8)
    (solver : Approximation .twin α ∨ Approximation (.merge r) α) : P = NP := by
  obtain ⟨a,s⟩ := scale h
  obtain ⟨f,b⟩ := OrderConstruction.state_bounds (a+11) r hr
  rcases solver with alg|alg
  · exact collapse hα s b b.pos (fun x yes => (max_le_iff.mp (b.yes x yes)).2)
      (fun x => Widths.conversion (f x)) alg
  · refine collapse hα s b ?_ (fun x yes => (max_le_iff.mp (b.yes x yes)).1)
      (fun x => (merge_radius_mono (f x) hr).trans (Nat.le_add_right _ _)) alg
    intro x
    obtain ⟨R,_⟩ := Conversion.optimal_construction (f x) r
    exact merge_positive _ _ R


end Lax552819Proofs.GraphOrder
