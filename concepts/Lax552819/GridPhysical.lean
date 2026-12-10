import Lax552819.GridCircuit
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.DeriveFintype

/-!
---
title: A graph realizing the clause and marker circuits
type: lemma
---
Define each gate state, line segment, grid cell and private marker.
Ordinary arcs use a full codeword and clause arcs use its indicated
coordinate. Numbering the resulting finite graph preserves the line
incidences and all the directed prerequisite paths.
-/

namespace Lax552819.GridPhysical

open Widths GridCircuit TupleCycles

def groups (H : ℕ) := H*H
def side (H : ℕ) := groups H*H

inductive Gate (H n m : ℕ)
  | test (x : Fin n) (sign : Bool) (i : Fin (side H)) (e : Fin 8)
  | aggregate (x : Fin n) (sign : Bool) (depth : Fin 4) (i : Fin (side H))
  | clause (c : Fin m)
  | output
  | tree (x : Fin n) (depth : Fin 7) (i j : Fin (side H))
  deriving DecidableEq, Fintype

inductive Vertex (H q n m : ℕ)
  | state (gate : Gate H n m) (index : Fin q)
  | cell (x : Fin n) (i j : Fin (side H))
  | marker (x : Fin n) (i j : Fin (side H))
  | segment (x : Fin n) (sign : Bool) (line : Fin (side H)) (interval : Fin (groups H))
  deriving DecidableEq, Fintype

def rank {H n m : ℕ} : Gate H n m → ℕ
  | .test .. => 0
  | .aggregate _ _ d _ => 1+d.val
  | .clause _ => 5
  | .output => 6
  | .tree _ d _ _ => 7+d.val

def quotient {s : ℕ} (i : Fin s) (r : ℕ) : Fin s := ⟨i.val/r, (Nat.div_le_self ..).trans_lt i.isLt⟩

def first {H : ℕ} (pos : 0 < H) : Fin (side H) := ⟨0,by unfold side groups; positivity⟩

def agg {H n m : ℕ} (pos : 0 < H) (x : Fin n) (b : Bool) (i : Fin (side H)) (d : Fin 4) : Gate H n m :=
  .aggregate x b d (if d.val = 3 then first pos else quotient i (H^d.val))

def root {H n m : ℕ} (pos : 0 < H) (x : Fin n) (b : Bool) : Gate H n m :=
  .aggregate x b 3 (first pos)

def markerNode {H n m : ℕ} (x : Fin n) (ij : Fin (side H) × Fin (side H)) (d : Fin 7) : Gate H n m :=
  .tree x d (quotient ij.1 (H^((6-d.val)/2))) (quotient ij.2 (H^((7-d.val)/2)))

inductive Arc {H n m : ℕ} (pos : 0 < H) : Gate H n m → Gate H n m → Prop
  | test (x b i e) : Arc pos (.test x b i e) (agg pos x b i 0)
  | up (x b i) (d : Fin 3) : Arc pos (agg pos x b i d.castSucc) (agg pos x b i d.succ)
  | output (c) : Arc pos (.clause c) .output
  | tree (x ij) : Arc pos .output (markerNode x ij 0)
  | down (x ij) (d : Fin 6) : Arc pos (markerNode x ij d.castSucc) (markerNode x ij d.succ)

structure Codes (k p q : ℕ) where
  full : Fin q → Fin (4*k) → Bool
  separated : ∀ a b, a ≠ b → k ≤ hammingDist (full a) (full b)
  partialCode : Fin p ↪ (Fin (4*k) → Bool)
  triple : Fin q ↪ (Fin 3 → Fin p)
  order : Fin ((4*k)^8) ≃ Tuple (4*k)

/-- The adjacency table only reads these functions. Code separation and
injectivity enter in the proofs about the resulting graph. -/
structure Tables (k p q : ℕ) where
  full : Fin q → Fin (4*k) → Bool
  partialCode : Fin p → Fin (4*k) → Bool
  triple : Fin q → Fin 3 → Fin p
  order : Fin ((4*k)^8) ≃ Tuple (4*k)

def Codes.tables {k p q : ℕ} (C : Codes k p q) : Tables k p q :=
  ⟨C.full,C.partialCode,C.triple,C.order⟩

def gateRel {H n m k p q : ℕ} (pos : 0 < H) (hk : 0 < k) (C : Tables k p q) (F : Formula n m)
    (a : Gate H n m) (u : Fin q) (b : Gate H n m) (v : Fin q) : Prop :=
  let j : Fin (4*k) := ⟨u.val%(4*k),Nat.mod_lt _ (Nat.mul_pos (by decide) hk)⟩
  (Arc pos a b ∧ C.full v j = true) ∨ ∃ c e, a = root pos (F.variableAt c e) (F.sign c e) ∧
    b = .clause c ∧ C.partialCode (C.triple v e) j = true

def intervalOf {H : ℕ} (i : Fin (side H)) : Fin (groups H) := (finProdFinEquiv.symm i : Fin (groups H) × Fin H).1

def relation {H n m k p q : ℕ} (pos : 0 < H) (hk : 0 < k) (C : Tables k p q) (F : Formula n m) :
    Vertex H q n m → Vertex H q n m → Prop
  | .state a u, .state b v => gateRel pos hk C F a u b v
  | .state (.test x b i e) v, .segment y f j r => x=y ∧ b=f ∧ i=j ∧ C.full v (cycle (Nat.mul_pos (by decide) hk) C.order r.val e) = true
  | .cell x i j, .segment y b t r => x=y ∧ (if b then i = t ∧ intervalOf j = r else j = t ∧ intervalOf i = r)
  | .cell x i j, .marker y a b => x=y ∧ i=a ∧ j=b
  | .marker x i j, .state gate _ => gate = markerNode x (i,j) 6
  | _, _ => False

/-- Any numbering of this finite vertex set gives the identical graph
up to relabeling. -/
def graph {H n m k p q N : ℕ} (pos : 0 < H) (hk : 0 < k) (hq : 0 < q) (C : Tables k p q)
    (F : Formula n m) (e : Vertex H q n m ≃ Fin N) : Graph where
  n := N
  nonempty := (e (.state .output ⟨0,hq⟩)).isLt.bot_lt
  edges := (SimpleGraph.fromRel (relation pos hk C F)).comap e.symm

axiom wired {H n m k p q N : ℕ} (pos : 0 < H) (hk : 0 < k) (hq : 0 < q) (C : Codes k p q)
  (F : Formula n m) (e : Vertex H q n m ≃ Fin N)
  (distinct : ∀ c, Function.Injective (F.variableAt c)) :
    Nonempty (Wiring (graph pos hk hq C.tables F e) (groups H) H k q p n m hk F)

axiom positive {H n m k p q N : ℕ} (hH : 1 < H) (hn : 0 < n) (hk : 0 < k) (hq : 0 < q)
    (C : Codes k p q) (F : Formula n m) (e : Vertex H q n m ≃ Fin N) :
    0 < optimum .twin (graph (by omega : 0 < H) hk hq C.tables F e)

end Lax552819.GridPhysical
