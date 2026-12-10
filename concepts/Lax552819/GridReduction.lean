import Lax552819.Algorithms
import Lax552819.GridCounting
import Lax429075.Satisfiability
import Mathlib.Data.Nat.Log

/-!
---
title: The code-and-grid reduction before comparing exponents
type: lemma
---
At dyadic scale $x=2^t$ use $q=x^6$, $K=96t$, $g=x^{10}$,
$s=x^{15}$ and $D=\lfloor q/(8K)\rfloor$. The order and satisfying
width satisfy (2) and (5). Under the gate and row-coverage inequalities,
a width-$D$ sequence on a negative input would select both literals of a
variable, producing a grid with at least half its cells marked in both
directions.
-/

namespace Lax552819.GridReduction

open Widths Algorithms Lax429075.Satisfiability Lax434930.PolynomialTime

def size (x : Word) := max 2 (x.length+1)
def scale (A t₀ : ℕ) (x : Word) := max t₀ (A * Nat.clog 2 (size x))
def codeLength (t : ℕ) := 96*t
def threshold (t : ℕ) := 64^t / (8*codeLength t)

/-- Clearing the denominators in the row-coverage inequality (3). -/
def covered (t : ℕ) : Prop :=
  49152 * 1024^t + 524288 * (threshold t + 1) + 58975 * (codeLength t)^8 ≤ 58975 * 1024^t

structure Marking (s D : ℕ) where
  blocks : ℕ
  cells : Fin blocks → ℕ
  rows : Fin blocks → ℕ
  cols : Fin blocks → ℕ
  both : s^2 ≤ 2 * ∑ i, cells i
  capacity : ∀ i, cells i ≤ D+1
  rectangle : ∀ i, cells i ≤ rows i * cols i
  rowBound : ∑ i, rows i ≤ 8*s*(D+1)^2
  colBound : ∑ i, cols i ≤ 8*s*(D+1)^2

axiom construct : ∃ C : ℕ, 0 < C ∧ ∀ A : ℕ, 0 < A → ∀ t₀ : ℕ, 0 < t₀ →
  ∃ graph : Word → Graph,
    (Poly id Request.bits fun x => ⟨graph x, some (threshold (scale A t₀ x))⟩) ∧ ∀ x,
      let t := scale A t₀ x
      let D := threshold t
      0 < optimum .twin (graph x) ∧
      (graph x).n ≤ C * size x * 64^t * ((32768^t)^2 + Nat.clog 2 (2*size x)) ∧
      (x ∈ SAT → optimum .twin (graph x) ≤ C * (32^t + 32^t*(codeLength t)^8 + (4^t)^2*codeLength t)) ∧
      (x ∉ SAT → D+3 ≤ 64^t / codeLength t → covered t → optimum .twin (graph x) ≤ D →
        Nonempty (Marking (32768^t) D))

end Lax552819.GridReduction
