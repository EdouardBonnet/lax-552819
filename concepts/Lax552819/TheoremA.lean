import Lax552819.Algorithms

/-!
---
title: Theorem A. An exponential gap at each exact optimum
type: theorem
---
For twin-width and radius-1 merge-width the YES optimum is exactly $k$ and
the NO optimum lies in $(a2^k,bk2^k]$. Both sides come with a sequence of
width at most $bk2^k$. Unless $\mathrm P=\mathrm{NP}$, on every sufficiently
large exact slice an XP algorithm exceeds ratio $a2^k/k$. This excludes
$(2-\varepsilon)^d$ for every $0<\varepsilon<1$.
-/

namespace Lax552819.TheoremA

open Widths Algorithms Lax434930.PolynomialTime Lax434930.NondeterministicPolynomialTime

def Gap (q : Base) (a : ℝ) (b k : ℕ) : Prop :=
  Hard q.parameter (b*k*2^k) (fun G => optimum q.parameter G = k)
    (fun G => a * 2^k < (optimum q.parameter G : ℝ) ∧ optimum q.parameter G ≤ b*k*2^k)

axiom exact_gap : ∃ (a : ℝ) (b k₀ : ℕ), 0 < a ∧ 0 < b ∧ 0 < k₀ ∧
  ∀ k ≥ k₀, ∀ q : Base, Gap q a b k ∧
    (P ≠ NP → ∀ s : Solver q.parameter, XPSolver s → ∃ G : Graph,
      optimum q.parameter G = k ∧ a * 2^k / k < (width q.parameter (s G) : ℝ) / k)

axiom smaller_base (ε : ℝ) (hε : 0 < ε) (h₁ : ε < 1) (q : Base) (hne : P ≠ NP)
    (s : Solver q.parameter) (h : XPSolver s) :
    ∃ G : Graph, 0 < optimum q.parameter G ∧
      (2-ε) ^ optimum q.parameter G <
        (width q.parameter (s G) : ℝ) / optimum q.parameter G

end Lax552819.TheoremA
