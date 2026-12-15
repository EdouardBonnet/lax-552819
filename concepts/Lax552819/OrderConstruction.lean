import Lax552819.StateModel
import Lax552819.CircuitAccess
import Lax552819.GridNormal
import Lax429075.Satisfiability

/-!
---
title: Quantitative bounds for the order of the state graph
type: lemma
---
For fixed $A$ and $r$, take $M$ to be the number of normalized variables
plus a constant. The graph has at most $M^{8A+63}$ vertices. In the YES
case both target widths are at most $M^{A+10}$. In the NO case even
radius-1 merge-width exceeds $M^{2A}$. The graph and both integer
thresholds are computable in polynomial time.
-/

namespace Lax552819.OrderConstruction
open Widths Algorithms GridNormal StateModel Lax434930.PolynomialTime Lax429075.Satisfiability

def base (A r : ℕ) (x : Word) := nvars x + A + r + coefficient r + 100
def target (A r : ℕ) (x : Word) := base A r x ^ (A+10)
def cutoff (A r : ℕ) (x : Word) := base A r x ^ (2*A) - 2

structure Bounds (A r : ℕ) (f : Word → Graph) : Prop where
  graph : Poly id Graph.bits f
  small : Poly id Request.bits (fun x => ⟨f x,some (target A r x)⟩)
  large : Poly id Request.bits (fun x => ⟨f x,some (cutoff A r x)⟩)
  pos : ∀ x, 0 < optimum .twin (f x)
  order : ∀ x, (f x).n ≤ base A r x ^ (8*A+63)
  yes : ∀ x, x ∈ SAT →
    max (optimum (.merge r) (f x)) (optimum .twin (f x)) ≤ target A r x
  no : ∀ x, x ∉ SAT → base A r x ^ (2*A) < optimum (.merge 1) (f x)

axiom state_bounds (A r : ℕ) (hr : 0 < r) : ∃ f, Bounds A r f

end Lax552819.OrderConstruction
