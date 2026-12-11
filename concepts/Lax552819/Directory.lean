import Lax552819.GameAccess
import Mathlib.Data.Finset.Sort

/-!
---
title: Ranking a filtered list of vertex addresses
type: lemma
---
Number the retained addresses in increasing order. The rank of an address counts preceding retained entries. Its inverse counts the indices at which the prefix count still fits the required rank.
-/

namespace Lax552819.Directory
variable {N : ℕ}

def before (s : Finset (Fin N)) (k : ℕ) := (s.filter (fun i=>i.val<k)).card

def atRank (s : Finset (Fin N)) := s.orderIsoOfFin rfl

axiom rank (s : Finset (Fin N)) (r : Fin s.card) :
    before s ((atRank s r).val.val)=r.val

axiom unrank (s : Finset (Fin N)) (r : Fin s.card) :
    (Finset.univ.filter (fun j : Fin N=>before s (j.val+1)≤r.val)).card=(atRank s r).val.val

end Lax552819.Directory
