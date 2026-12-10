import Lax552819.Algorithms

/-!
---
title: Theorem C. A polynomial gap in the order of the graph
type: theorem
---
For each fixed $0<\alpha<1/36$, a polynomial-time $n^\alpha$-approximation
to twin-width implies $\mathrm P=\mathrm{NP}$. This includes exponent
$1/300$. Here $n$ is graph order and the optimum may grow with $n$.
-/

namespace Lax552819.TheoremC

open Widths Algorithms Lax434930.PolynomialTime Lax434930.NondeterministicPolynomialTime

def Approximation (α : ℝ) : Prop :=
  ∃ s : Solver .twin, PolynomialSolver s ∧ ∀ G : Graph, 0 < optimum .twin G →
    (width .twin (s G) : ℝ) ≤ (G.n : ℝ)^α * optimum .twin G

axiom order_gap (α : ℝ) (hα : 0 < α) (h : α < 1/36) : Approximation α → P = NP

axiom exponent_300 : Approximation (1/300) → P = NP

/-- The exponents allowed by the asymptotic choice of the integer input scale. -/
def obtainable : Set ℝ :=
  {α | 0 < α ∧ ∃ A : ℕ, 0 < A ∧ (36+1/(A:ℝ))*α < 1}

axiom exponent_supremum : sSup obtainable = 1/36 ∧ (1/36:ℝ) ∉ obtainable

end Lax552819.TheoremC
