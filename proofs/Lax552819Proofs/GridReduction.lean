import Lax552819.SATGrid
import Mathlib.Tactic

namespace Lax552819Proofs.GridReduction

open Lax552819 Lax552819.Widths Lax552819.Algorithms Lax552819.GridReduction
open Lax429075.Satisfiability Lax434930.PolynomialTime

/--
---
conclusion: Lax552819.GridReduction.construct
---
Use the explicit dyadic graph on the normalized word, with the verified
writer, order bound and negative implication. A single uniform constant
covers both the order and the satisfying contraction bound.
-/
theorem construct : ∃ C : ℕ, 0 < C ∧ ∀ A : ℕ, 0 < A → ∀ t₀ : ℕ, 0 < t₀ →
  ∃ graph : Word → Graph,
    (Poly id Request.bits fun x => ⟨graph x, some (threshold (scale A t₀ x))⟩) ∧ ∀ x,
      let t := scale A t₀ x
      let D := threshold t
      0 < optimum .twin (graph x) ∧
      (graph x).n ≤ C * size x * 64^t * ((32768^t)^2 + Nat.clog 2 (2*size x)) ∧
      (x ∈ SAT → optimum .twin (graph x) ≤ C * (32^t + 32^t*(codeLength t)^8 + (4^t)^2*codeLength t)) ∧
      (x ∉ SAT → D+3 ≤ 64^t / codeLength t → covered t → optimum .twin (graph x) ≤ D →
        Nonempty (Marking (32768^t) D)) := by
  obtain ⟨c,yes⟩ := Lax552819.SATGrid.satisfying
  refine ⟨max 600 c,by omega,fun A hA t₀ h₀ =>
    ⟨SATGrid.output A t₀ h₀,SATGrid.write_graph A t₀ h₀,?_⟩⟩
  intro x
  obtain ⟨pos,ord⟩ := SATGrid.size_positive A t₀ h₀ x
  refine ⟨pos,ord.trans ?_,fun h => (yes A hA t₀ h₀ x h).trans ?_,SATGrid.negative A t₀ h₀ x⟩
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left ..)))
  · exact Nat.mul_le_mul_right _ (le_max_right ..)

end Lax552819Proofs.GridReduction
