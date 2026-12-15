import Lax552819.CircuitAccess
import Lax552819.StateModel

/-!
---
title: Writing the state graph in polynomial time
type: lemma
---
Index each site, state and marker by mixed radix. The graph has
$O((s+1) S (2my)^2 + Lm)$ vertices for a circuit of size $S$ with
$L$ input lists. Its adjacency matrix and a polynomial-time threshold
can be written together.
-/

namespace Lax552819.StatePrinting
open MCP Algorithms CircuitAccess Widths StateModel Lax434930.PolynomialTime

axiom print_graph {C : Word → Circuit} {s m y : Word → ℕ} (access : Regular C)
    (hs : Time s) (hm : Time m) (hy : Time y)
    (ps : ∀ z, 0 < s z) (pm : ∀ z, 0 < m z) (py : ∀ z, 0 < y z) :
    ∃ f : Word → Graph, Poly id Graph.bits f ∧
      (∀ k : Word → ℕ, Time k → Poly id Request.bits fun z => ⟨f z,some (k z)⟩) ∧
      ∀ z, Named (C z) (s z) (m z) (y z) (f z) ∧
        (f z).n ≤ 3*(C z).size*(s z+1)*side (m z) (y z)^2 + (C z).lists*m z

end Lax552819.StatePrinting
