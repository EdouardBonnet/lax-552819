import Lax552819.StateModel

/-!
---
title: Widths of the state graph
type: lemma
---
A radius-1 construction of width at most $y^2$ yields an accepting
assignment with at most $2my$ entries per list. Conversely a solution
using at most 1 entry per list gives a small radius-$r$ construction
and a small twin-width contraction. The latter uses a routing tree
of branching factor $M$ and height $H$ after collapsing the sites.
-/

namespace Lax552819.StateWidths
open Lax552819.Widths Lax552819.MCP Lax552819.StateModel
variable {C : Circuit} {s m y r : ℕ} {G : Graph}

axiom decode (h : Named C s m y G) (hs : 2 ≤ s) (d : Scale m y)
    (narrow : optimum (.merge 1) G ≤ y^2) :
    ∃ X, C.Accepts X ∧ ∀ i, (X i).card ≤ side m y

axiom positive (h : Named C s m y G) (hs : 2 ≤ s) (d : Scale m y) :
    0 < optimum .twin G

axiom merge (h : Named C s m y G) (hr : 0 < r) (gap : 2*r ≤ s)
    (d : Scale m y) {X : C.Choice} (thin : Thin X) (sat : C.Accepts X) :
    optimum (.merge r) G ≤ radiusLimit C r m y + 1

axiom twin (h : Named C s m y G) (hr : 0 < r) (gap : 2*r ≤ s)
    {M H k : ℕ} (base : 2 ≤ M) (len : 2*H+2 ≤ s) (space : 4*C.size ≤ M^H)
    (kr : radiusLimit C r m y ≤ k) (kt : budget C m M ≤ k)
    {X : C.Choice} (thin : Thin X) (sat : C.Accepts X) :
    optimum .twin G ≤ k

end Lax552819.StateWidths
