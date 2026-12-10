import Lax552819.Algorithms

/-!
---
title: Theorem B. Hardness at every positive finite radius
type: theorem
---
For fixed $r\ge1$ it is NP-hard to distinguish $\mathrm{mw}_r(G)\le k$
from $\mathrm{mw}_1(G)>2^{c_r k}$. The latter also bounds $\mathrm{mw}_r$
from below. Both sides come with a radius-$r$ sequence of width at most
$2^{b_r k}$. A subexponential ratio in the true optimum in XP implies
$\mathrm P=\mathrm{NP}$.
-/

namespace Lax552819.TheoremB

open Widths Algorithms Lax434930.PolynomialTime Lax434930.NondeterministicPolynomialTime

axiom radius_gap (r : ℕ) (hr : 0 < r) :
  ∃ (c : ℝ) (b k₀ : ℕ), 0 < c ∧ 0 < b ∧ ∀ k ≥ k₀,
    Hard (.merge r) (2^(b*k)) (fun G => optimum (.merge r) G ≤ k)
      (fun G => (2:ℝ)^(c*k) < optimum (.merge 1) G ∧
        (2:ℝ)^(c*k) < optimum (.merge r) G)

axiom subexponential_ratio (r : ℕ) (hr : 0 < r) (ratio : ℕ → ℝ) (h : Subexponential ratio)
    (s : Solver (.merge r)) (hs : XPSolver s)
    (bound : ∀ G : Graph, 0 < optimum (.merge r) G →
      (width (.merge r) (s G) : ℝ) / optimum (.merge r) G ≤ ratio (optimum (.merge r) G)) :
    P = NP

end Lax552819.TheoremB
