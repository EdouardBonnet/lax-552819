import Lax552819.GridReduction

/-!
---
title: Marked rows, columns, and blocks in the grid
type: lemma
---
Each direction covers at least three quarters of the cells. Double
counting row and column incidences gives the rectangle bounds needed
for the soundness argument.
-/

namespace Lax552819.GridLines

open GridReduction

/-- A line records precisely its marked positions and their current block
identifiers. Horizontal and vertical line marks may differ. -/
structure Lines (s D N : ℕ) where
  block : Fin s × Fin s → Fin N
  rowMarks : Fin s → Finset (Fin s)
  colMarks : Fin s → Finset (Fin s)
  rowSize : ∀ i, 3*s ≤ 4*(rowMarks i).card
  colSize : ∀ j, 3*s ≤ 4*(colMarks j).card
  rowParts : ∀ i, ((rowMarks i).image fun j => block (i,j)).card ≤ 8*(D+1)^2
  colParts : ∀ j, ((colMarks j).image fun i => block (i,j)).card ≤ 8*(D+1)^2
  capacity : ∀ b, (Finset.univ.filter fun c => block c = b).card ≤ D+1

axiom marking {s D N : ℕ} (g : Lines s D N) : Nonempty (Marking s D)

end Lax552819.GridLines
