import Lax552819.GridReduction

/-!
---
title: Private markers at a partition of small twin-width
type: lemma
---
A distinguisher reaches a part in the closed red neighborhood. Untouched private marker leaves bound the number of cells in each current block.
-/

namespace Lax552819.GridSnapshot

open Widths Lax228581.TwinWidth

/-- Colors name parts of a partition. A mixed incidence reaches a part
in the closed red neighborhood. -/
structure Snapshot (G : Graph) (D : ℕ) where
  count : ℕ
  color : Fin G.n → Fin count
  contacts : Fin count → Finset (Fin count)
  bound : ∀ b, (contacts b).card ≤ D+1
  mixed : ∀ {u v z}, color u = color v → ¬(G.edges.Adj u z ↔ G.edges.Adj v z) →
    color z ∈ contacts (color u)

structure Markers (G : Graph) (n q : ℕ) where
  cell : Fin n → Fin G.n
  marker : Fin n → Fin G.n
  leaf : Fin n → Fin q → Fin G.n
  cellAdj : ∀ i j, G.edges.Adj (cell i) (marker j) ↔ i = j
  leafAdj : ∀ i j v, G.edges.Adj (marker i) (leaf j v) ↔ i = j

axiom of_partition {G : Graph} {D : ℕ} (s : PartitionSequence G.edges D) (k : ℕ) (hk : k ≤ s.stepCount) :
    ∃ H : Snapshot G D, ∀ u v, H.color u = H.color v ↔
      ∃ B ∈ s.partition k, u ∈ B ∧ v ∈ B

axiom cell_capacity {G : Graph} {D n q : ℕ} (H : Snapshot G D) (v : Markers G n q)
    (large : D+1 < q) (untouched : ∀ i, Function.Injective (H.color ∘ v.leaf i))
    (c : Fin H.count) : (Finset.univ.filter fun i => H.color (v.cell i) = c).card ≤ D+1

end Lax552819.GridSnapshot
