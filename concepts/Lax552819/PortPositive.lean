import Lax552819.PortNumber

/-!
---
title: A sharp contraction for a perfectly labeled port graph
type: lemma
---
On a perfectly labeled game, one binary sequence must simultaneously bound the red degree by $m+c$ and every radius-$r$ red ball by $a_r m$. The graph uses the same explicit numbering as the polynomial-time coarse certificate.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.PortPositive
open Widths ProjectionGames ForestOrder Lax228581.TwinWidth

axiom perfect : ∃ c m₀ : ℕ, 0<c ∧ ∀ r : ℕ, 0<r → ∃ a : ℕ, 0<a ∧
    ∀ m ≥ m₀, ∀ hm : 3≤m, ∀ (A : ℕ) [Catalogues m A] (g : Game)
      (hl : g.leftAlphabet≤A) (hr : g.rightAlphabet≤A), Perfect g →
      ∃ d : ℕ, ∃ s : PartitionSequence (PortSchedules.output hm (PortNumber.layout hm hl hr r)).edges d,
        d≤m+c ∧ RedBallBound s r (a*m)

end Lax552819.PortPositive
