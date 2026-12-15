import Lax552819.MCP

/-!
---
title: Theorem D. Minimum satisfying assignments of monotone circuits
type: theorem
---
For any fixed $0<\beta<1/6$ and $0<\gamma<1/2$ it is NP-hard to
approximate the minimum number of true inputs of an AND/OR circuit
within $S^\beta$ or $N^\gamma$. Here $N$ counts input variables and
$S$ counts all gates, inputs and wires. The same instances give both
bounds. The threshold is the number of input lists written by the reduction.
-/

namespace Lax552819.TheoremD
open MCP Algorithms Lax434930.PolynomialTime Lax434930.NondeterministicPolynomialTime

def Gap (β γ : ℝ) : Prop :=
  ∀ L : Language, L ∈ NP → ∃ f : Word → Circuit, Poly id Circuit.bits f ∧
    ∀ x, (∃ X, (f x).Accepts X) ∧
      (x ∈ L → ∃ X, (f x).Accepts X ∧ (f x).cost X ≤ (f x).lists) ∧
      (x ∉ L → ∀ X, (f x).Accepts X →
        ((f x).size : ℝ)^β * (f x).lists < (f x).cost X ∧
        ((f x).inputs : ℝ)^γ * (f x).lists < (f x).cost X)

axiom circuit_gap (β γ : ℝ) (b : 0 < β) (B : β < 1/6) (c : 0 < γ) (C : γ < 1/2) :
  Gap β γ

end Lax552819.TheoremD
