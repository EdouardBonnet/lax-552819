import Lax552819.Algorithms
import Lax429075.Satisfiability

/-!
---
title: Quantitative bounds for the graph-order construction
type: lemma
---
Specialize the code-and-grid construction to $x=2^t$. Its order is at most
$C(2^{36+1/A})^t$, its YES width is at most $Ct^8 32^t$, and its integer
threshold $D$ satisfies $64^t\le CtD$. On NO instances the twin-width
exceeds $D$. For fixed $A$ and a fixed lower cutoff for $t$, the graph and
threshold have a polynomial-time writer. None of these bounds involves the
approximation exponent.
-/

namespace Lax552819.OrderConstruction

open Widths Algorithms Lax434930.PolynomialTime Lax429075.Satisfiability

axiom grid_bounds : ∃ C : ℕ, 0 < C ∧ ∀ A : ℕ, 0 < A → ∀ t₀ : ℕ,
  ∃ (graph : Word → Graph) (t D : Word → ℕ),
    (Poly id Request.bits fun x => ⟨graph x, some (D x)⟩) ∧ ∀ x,
      t₀ ≤ t x ∧ 0 < optimum .twin (graph x) ∧
      ((graph x).n : ℝ) ≤ C * ((2:ℝ)^(36 + 1/(A:ℝ)))^(t x) ∧
      (64:ℝ)^(t x) ≤ C * (t x : ℝ) * D x ∧
      (x ∈ SAT → (optimum .twin (graph x) : ℝ) ≤ C * (t x : ℝ)^8 * 32^(t x)) ∧
      (x ∉ SAT → D x < optimum .twin (graph x))

end Lax552819.OrderConstruction
