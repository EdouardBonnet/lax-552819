import Lax552819.SATGrid
import Mathlib.Tactic

namespace Lax552819Proofs.SATGrid

open Lax552819.SATGrid Lax552819.GridPhysical Lax552819.GridInstance Lax552819.GridNormal Lax552819.GridReduction
open Lax552819.Widths Lax429075.Satisfiability Lax434930.PolynomialTime

private theorem time_positive {A t₀ : ℕ} (h₀ : 0<t₀) (x : Word) : 0<scale A t₀ x :=
  h₀.trans_le (Nat.le_max_left ..)

private theorem chart (t : ℕ) (ht : 0<t) : ∃ C : Codes (24*t) (4^t) (64^t), C.tables = codesAt t := by
  obtain ⟨C,hf,hp,h₃,ho⟩ := Lax552819.GridInstance.codes t ht
  have part : (C.partialCode : _ → _) = (fun a => table (smallIx a)) := funext hp
  simp only [Codes.tables,codesAt]
  exact ⟨C,by rw [hf,part,h₃,ho]; rfl⟩

/--
---
conclusion: Lax552819.SATGrid.size_positive
---
The normalized formula has $2|x|+6$ variables and $8(|x|+1)$ clauses. The order bound for the numbered graph gives the constant 600, and two cells in one row yield positive twin-width.
-/
theorem size_positive (A t₀ : ℕ) (h₀ : 0<t₀) (x : Word) :
    let t := scale A t₀ x
    0 < optimum .twin (output A t₀ h₀ x) ∧ (output A t₀ h₀ x).n ≤
      600*size x*64^t*((32768^t)^2+Nat.clog 2 (2*size x)) := by
  let t := scale A t₀ x
  have ht : 0<t := time_positive h₀ x
  have H : 1<height t := by unfold height; exact Nat.one_lt_pow (by omega) (by decide)
  have hg : side (height t) = 32768^t := by
    unfold side groups height; rw [← Nat.mul_pow,← Nat.mul_pow]
  constructor
  · obtain ⟨C,hC⟩ := chart t ht
    unfold output
    change 0 < optimum .twin (graph _ _ _ (codesAt t) _ _)
    rw [←hC]
    apply Lax552819.GridPhysical.positive H (show 0 < nvars x by unfold nvars; omega)
  · have bound := Lax552819.GridInstance.order_bound (height t) (64^t) (nvars x) (nclauses x) (by omega) (by positivity)
    rw [hg] at bound
    apply bound.trans
    have mult : 40*(nvars x+nclauses x+1) ≤ 600*size x := by unfold nvars nclauses size; omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ mult) (Nat.le_add_right _ _)

/--
---
conclusion: Lax552819.SATGrid.negative
---
If the binary word is outside SAT, no assignment passes the normalized formula. Each clause has distinct variable indices, so the dyadic grid soundness theorem extracts the marking from any proposed optimum under the threshold.
-/
theorem negative (A t₀ : ℕ) (h₀ : 0<t₀) (x : Word) (no : x ∉ SAT) :
    let t := scale A t₀ x
    threshold t+3 ≤ 64^t/codeLength t → covered t → optimum .twin (output A t₀ h₀ x) ≤ threshold t →
      Nonempty (Marking (32768^t) (threshold t)) := by
  intro t size cov
  obtain ⟨C,hC⟩ := chart t (time_positive h₀ x)
  unfold output
  change optimum .twin (graph _ _ _ (codesAt t) _ _) ≤ threshold t → _
  rw [←hC]
  apply Lax552819.GridInstance.sound (time_positive h₀ x) (normalized x) (Lax552819.GridNormal.distinct x)
    C size cov
  exact fun h => no ((Lax552819.GridNormal.correct x).mpr h)

end Lax552819Proofs.SATGrid
