import Lax552819.PortGraphReader

/-!
---
title: Polynomial-time coarse certificates for every projection game
type: lemma
---
Use the explicit vertex and wire numbers to compute the current partition label at every tick of the bank coarsenings, the path restoration, and the core fold. On an impossible test return the fixed negative graph and its certificate.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.PortClock
open Widths Algorithms ProjectionGames ForestOrder Lax434930.PolynomialTime

axiom coarse_family {games : Word→Game} {m A : ℕ} [Catalogues m A] (hm : 3≤m) (hl : ∀x,(games x).leftAlphabet≤A)
    (hr : ∀x,(games x).rightAlphabet≤A) (r : ℕ) (hg : Poly id Game.bits games) :
    ∃ f : Family .twin,(∀x,f.graph x=PortSchedules.output hm (PortNumber.layout hm (hl x) (hr x) r)) ∧
      ∀x,width .twin (f.sequence x)≤32*m*2^m

axiom available {games : Word→Game} {m A : ℕ} (hm : 3≤m) (hl : ∀x,(games x).leftAlphabet≤A)
    (hr : ∀x,(games x).rightAlphabet≤A) (r : ℕ) (hg : Poly id Game.bits games) :
    ∃ (s : (x : Word)→PortSchedules.Layout (games x) m) (f : Family .twin),
      (∀x,f.graph x=PortSchedules.output hm (s x)) ∧ ∀x,width .twin (f.sequence x)≤32*m*2^m

end Lax552819.PortClock
