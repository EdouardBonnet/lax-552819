import Lax552819.GridPhysical
import Mathlib.Tactic

namespace Lax552819Proofs.GridPhysical

open Lax552819.Widths Lax552819.GridCircuit Lax552819.GridReadout Lax552819.GridSnapshot
open Lax552819.LineGadgets Lax552819.GridPhysical Lax552819.TupleCycles Lax552819.GridReduction

variable {H n m k p q N : ℕ} (pos : 0 < H) (hk : 0 < k) (hq : 0 < q) (C : Codes k p q)
  (F : Formula n m) (e : Vertex H q n m ≃ Fin N)

private abbrev G := graph pos hk hq C.tables F e

private theorem up_rank {a b : Gate H n m} (h : Arc pos a b) : rank a < rank b := by
  cases h <;> simp [rank,agg,markerNode]

private theorem never_clause {a : Gate H n m} {c : Fin m} : ¬Arc pos a (.clause c) := by
  intro h; cases h

private theorem rel_rank {a b : Gate H n m} {u v : Fin q} (h : gateRel pos hk C.tables F a u b v) :
    rank a < rank b := by
  rcases h with ⟨h,_⟩ | ⟨c,j,rfl,rfl,_⟩
  · exact up_rank pos h
  · norm_num [rank,root]

private theorem edges (a b : Vertex H q n m) :
    (G pos hk hq C F e).edges.Adj (e a) (e b) ↔ a ≠ b ∧
      (relation pos hk C.tables F a b ∨ relation pos hk C.tables F b a) := by
  simp only [G,graph,SimpleGraph.comap_adj,Equiv.symm_apply_apply,SimpleGraph.fromRel]

private def port (a : Gate H n m) : Fin q ↪ Fin N where
  toFun v := e (.state a v)
  inj' _ _ h := by simpa [e.injective.eq_iff] using h

private lemma state_edge {a b : Gate H n m} (ab : rank a < rank b) (u v : Fin q) :
    (G pos hk hq C F e).edges.Adj (port e b v) (port e a u) ↔ gateRel pos hk C.tables F a u b v := by
  rw [show port e b v = e (.state b v) from rfl,show port e a u = e (.state a u) from rfl,edges]
  have ba : b ≠ a := fun eq => (ne_of_lt ab) (congrArg rank eq.symm)
  have reverse : ¬gateRel pos hk C.tables F b v a u := fun h => (not_lt_of_ge ab.le) (rel_rank pos hk C F h)
  simp [relation,ba,reverse]

private theorem standard {a b : Gate H n m} (wire : Arc pos a b) :
    Standard (G := G pos hk hq C F e) (Nat.mul_pos (by decide : 0<4) hk) (port e a) (port e b) := by
  have target (c : Fin m) : b ≠ .clause c := fun eq => never_clause pos (eq ▸ wire)
  refine ⟨(port e b).injective, C.full,?_,?_⟩
  · intro u v eq; by_contra ne
    have h := C.separated u v ne
    rw [eq,hammingDist_self] at h; omega
  · intro v u
    rw [state_edge pos hk hq C F e (up_rank pos wire)]
    simp [gateRel,wire,target,Codes.tables]

private theorem paths (x : Fin n) (sign : Bool) (i : Fin (side H)) (j : Fin 8) :
    Relation.TransGen (Standard (G := G pos hk hq C F e) (Nat.mul_pos (by decide : 0 < 4) hk))
      (port e (.test x sign i j)) (port e (root pos x sign)) := by
  let st := fun {a b : Gate H n m} (wire : Arc pos a b) => standard pos hk hq C F e wire
  have beginPath := Relation.TransGen.single (st (Arc.test x sign i j))
  exact ((beginPath.tail (st (Arc.up x sign i 0))).tail (st (Arc.up x sign i 1))).tail (st (Arc.up x sign i 2))

private theorem marker_path (x : Fin n) (ij : Fin (side H) × Fin (side H)) :
    Relation.TransGen (Standard (G := G pos hk hq C F e) (Nat.mul_pos (by decide : 0 < 4) hk))
      (port e .output) (port e (markerNode x ij 6)) := by
  let st := fun {a b : Gate H n m} (wire : Arc pos a b) => standard pos hk hq C F e wire
  have start := Relation.TransGen.single (st (Arc.tree x ij))
  exact (((((start.tail (st (Arc.down x ij 0))).tail (st (Arc.down x ij 1))).tail
    (st (Arc.down x ij 2))).tail (st (Arc.down x ij 3))).tail (st (Arc.down x ij 4))).tail (st (Arc.down x ij 5))

private def line (x : Fin n) (b : Bool) (i : Fin (side H)) :
    Line (G pos hk hq C F e) (groups H) H k q hk where
  order := C.order
  word := C.full
  segment r := e (.segment x b i r)
  cell z := if b then e (.cell x i (finProdFinEquiv z)) else e (.cell x (finProdFinEquiv z) i)
  test j := port e (.test x b i j)
  separated := C.separated
  testAdj := by
    intro j u r
    change (G pos hk hq C F e).edges.Adj (e (.state (.test x b i j) u)) (e (.segment x b i r)) ↔ _
    rw [edges]; simp [relation,Codes.tables]
  cellAdj := by
    intro r r' z
    have int : intervalOf (finProdFinEquiv (r',z)) = r' :=
      congrArg Prod.fst ((finProdFinEquiv (m := groups H) (n := H)).symm_apply_apply (r',z))
    cases b with
    | false =>
      refine (edges pos hk hq C F e (.segment x false i r) (.cell x (finProdFinEquiv (r',z)) i)).trans ?_
      simp [relation,int,eq_comm]
    | true =>
      refine (edges pos hk hq C F e (.segment x true i r) (.cell x i (finProdFinEquiv (r',z)))).trans ?_
      simp [relation,int,eq_comm]

private def variableGrid (x : Fin n) : Variable (G pos hk hq C F e) (groups H) H k q hk where
  cell z := e (.cell x z.1 z.2)
  rows := line pos hk hq C F e x true
  columns := line pos hk hq C F e x false
  rowCell _ _ := rfl
  colCell _ _ := rfl
  markers := {
    cell z := let ij := (finProdFinEquiv.symm z : Fin (side H) × Fin (side H)); e (.cell x ij.1 ij.2)
    marker z := let ij := (finProdFinEquiv.symm z : Fin (side H) × Fin (side H)); e (.marker x ij.1 ij.2)
    leaf z := port e (markerNode x (finProdFinEquiv.symm z) 6)
    cellAdj := by
      intro i j; rw [edges]
      simp [relation,← Prod.ext_iff]
      exact (finProdFinEquiv (m := side H) (n := side H)).symm.injective.eq_iff
    leafAdj := by
      intro i j v
      change (G pos hk hq C F e).edges.Adj (e (.marker x _ _)) (e (.state _ v)) ↔ _
      rw [edges]
      simp [relation,markerNode,quotient,← Prod.ext_iff,eq_comm]
      exact (finProdFinEquiv (m := side H) (n := side H)).symm.injective.eq_iff
  }
  markerCell := by
    intro ij
    exact congrArg (fun z : Fin (side H) × Fin (side H) => e (.cell x z.1 z.2))
      ((finProdFinEquiv (m := side H) (n := side H)).symm_apply_apply ij)

/--
---
conclusion: Lax552819.GridPhysical.wired
---
Encode the line tests, four successive aggregation levels, clause gates
and the output. Six more levels route the output to private leaves,
alternately refining the row and column indices. Increasing gate ranks
rule out reversed incidences, and distinct variables in a clause make
each literal arc select exactly its own coordinate.
-/
theorem wired (distinct : ∀ c, Function.Injective (F.variableAt c)) :
    Nonempty (Wiring (graph pos hk hq C.tables F e) (groups H) H k q p n m hk F) := by
  refine ⟨{ grids := variableGrid pos hk hq C F e
            literal := fun x b => port e (root pos x b)
            clause := fun c => port e (.clause c)
            output := port e .output
            triple := C.triple
            code := C.partialCode
            rowPath := fun x i j => paths pos hk hq C F e x true i j
            colPath := fun x i j => paths pos hk hq C F e x false i j
            markerPath := fun x i => marker_path pos hk hq C F e x (finProdFinEquiv.symm i)
            clausePath := fun c => .single (standard pos hk hq C F e (.output c))
            clauseAdj := ?_ }⟩
  intro c j v u
  refine (state_edge pos hk hq C F e (a := root pos (F.variableAt c j) (F.sign c j))
    (b := .clause c) (by change (4:ℕ)<5; decide) u v).trans ?_
  simp only [gateRel,never_clause pos,false_and,false_or,Gate.clause.injEq]
  constructor
  · rintro ⟨c',j',eq,rfl,h⟩
    obtain rfl : j = j' := distinct c (Gate.aggregate.inj eq).1
    exact h
  · intro h; exact ⟨c,j,rfl,rfl,h⟩

end Lax552819Proofs.GridPhysical
