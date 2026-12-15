import Lax552819.Algorithms

/-!
---
title: Theorem C. A joint polynomial gap in the order of the graph
type: theorem
---
Fix an integer $r\ge 1$ and a real $0<\alpha<1/8$. On the same
$n$-vertex graphs it is NP-hard to distinguish the case when both
radius-$r$ merge-width and twin-width are at most $k$ from the case when
radius-1 merge-width exceeds $n^\alpha k + 2$. In the latter case
twin-width also exceeds $n^\alpha k$. An $n^\alpha$-approximation in
polynomial time for either parameter implies $\mathrm P=\mathrm{NP}$.
-/

namespace Lax552819.TheoremC
open Widths Algorithms Lax434930.PolynomialTime Lax434930.NondeterministicPolynomialTime

def Gap (r : ℕ) (α : ℝ) : Prop :=
  ∀ L : Language, L ∈ NP → ∃ (f : Word → Graph) (k : Word → ℕ),
    (Poly id Request.bits fun x => ⟨f x, some (k x)⟩) ∧ ∀ x, 0 < k x ∧
      (x ∈ L → max (optimum (.merge r) (f x)) (optimum .twin (f x)) ≤ k x) ∧
      (x ∉ L → ((f x).n : ℝ)^α * k x + 2 < optimum (.merge 1) (f x))

def Approximation (p : Parameter) (α : ℝ) : Prop :=
  ∃ s : Solver p, PolynomialSolver s ∧ ∀ G : Graph, 0 < optimum p G →
    (width p (s G) : ℝ) ≤ (G.n : ℝ)^α * optimum p G

axiom order_gap (r : ℕ) (hr : 0 < r) (α : ℝ) (hα : 0 < α) (h : α < 1/8) :
  Gap r α

axiom approximation (r : ℕ) (hr : 0 < r) (α : ℝ) (hα : 0 < α) (h : α < 1/8)
    (solver : Approximation .twin α ∨ Approximation (.merge r) α) : P = NP

end Lax552819.TheoremC
