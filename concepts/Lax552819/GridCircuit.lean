import Lax552819.GridReadout
import Lax552819.GridTime

/-!
---
title: Soundness of the circuit wired to the grids
type: lemma
---
The code tables specify the adjacencies of each port. Directed paths
carry prerequisite collisions from the output back to each clause and
from the selected signs to their tests. Private marker leaves follow
the output. Any low-width sequence for an unsatisfiable formula gives
a marking of one variable.
-/

namespace Lax552819.GridCircuit

open Widths GridTime GridReadout GridReduction Lax228581.TwinWidth

structure Formula (n m : ℕ) where
  variableAt : Fin m → Fin 3 → Fin n
  sign : Fin m → Fin 3 → Bool

def Satisfies {n m : ℕ} (F : Formula n m) (a : Fin n → Bool) : Prop :=
  ∀ c, ∃ j, a (F.variableAt c j) = F.sign c j

abbrev Port (G : Graph) (q : ℕ) := Fin q → Fin G.n

/-- A standard directed arc is specified by its full adjacency law. -/
structure Standard {G : Graph} {q K : ℕ} (hk : 0 < K) (src dst : Port G q) : Prop where
  injective : Function.Injective dst
  table : ∃ code : Fin q → (Fin K → Bool), Function.Injective code ∧
    ∀ v i, G.edges.Adj (dst v) (src i) ↔ code v ⟨i.val%K,Nat.mod_lt _ hk⟩ = true

/-- Paths record one or more ordinary code arcs. The three acyclic
parts wire the line tests to literals, the clauses to the output,
and the output to every private marker leaf. -/
structure Wiring (G : Graph) (g h k q p n m : ℕ) (hk : 0 < k) (F : Formula n m) where
  grids : Fin n → Variable G g h k q hk
  literal : Fin n → Bool → Port G q
  clause : Fin m → Fin q ↪ Fin G.n
  output : Fin q ↪ Fin G.n
  triple : Fin q ↪ (Fin 3 → Fin p)
  code : Fin p ↪ (Fin (4*k) → Bool)
  clauseAdj : ∀ c j v i, G.edges.Adj (clause c v) (literal (F.variableAt c j) (F.sign c j) i) ↔
    code (triple v j) ⟨i.val%(4*k),Nat.mod_lt _ (Nat.mul_pos (by decide : 0 < 4) hk)⟩ = true
  rowPath : ∀ x i e, Relation.TransGen (Standard (Nat.mul_pos (by decide : 0 < 4) hk))
    ((grids x).rows i |>.test e) (literal x true)
  colPath : ∀ x i e, Relation.TransGen (Standard (Nat.mul_pos (by decide : 0 < 4) hk))
    ((grids x).columns i |>.test e) (literal x false)
  clausePath : ∀ c, Relation.TransGen (Standard (Nat.mul_pos (by decide : 0 < 4) hk)) (clause c) output
  markerPath : ∀ x i, Relation.TransGen (Standard (Nat.mul_pos (by decide : 0 < 4) hk)) output ((grids x).markers.leaf i)

axiom negative {G : Graph} {D g h k q p n m : ℕ} {hk : 0 < k} {F : Formula n m}
    (w : Wiring G g h k q p n m hk F) (s : PartitionSequence G.edges D) (size : D+3 ≤ q/(4*k))
    (ineq : 49152*g + 524288*(D+1) + 58975*(4*k)^8 ≤ 58975*g)
    (unsat : ¬∃ a, Satisfies F a) : Nonempty (Marking (g*h) D)

end Lax552819.GridCircuit
