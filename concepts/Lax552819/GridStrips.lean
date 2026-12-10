import Lax552819.GridPhysical
import Lax552819.ContractionStages

/-!
---
title: The first contraction of the chosen grid lines
type: lemma
---
For each variable choose either its rows or its columns. Collapse each
chosen segment of cells, leaving all other vertices as singletons.
The explicit binary prefix has red degree at most $6H+1$.
-/

namespace Lax552819.GridStrips

open GridPhysical GridCircuit ContractionStages

abbrev V (H q n m : ℕ) := Vertex H q n m

def isCell {H q n m : ℕ} : V H q n m → Bool
  | .cell .. => true
  | _ => false

def line {H q n m : ℕ} (x : Fin n) (b : Bool) (i : Fin (side H)) (r : Fin (groups H)) : Finset (V H q n m) :=
  Finset.univ.image (fun a : Fin H => if b then .cell x i (finProdFinEquiv (r,a)) else .cell x (finProdFinEquiv (r,a)) i)

def color {H q n m : ℕ} (a : Fin n → Bool) (v : V H q n m) :
    V H q n m ⊕ (Fin n × Bool × Fin (side H) × Fin (groups H)) :=
  match v with
  | .cell x i j => .inr (x,if a x then (true,i,intervalOf j) else (false,j,intervalOf i))
  | v => .inl v

def bag {U X : Type} [Fintype U] [DecidableEq X] (c : U → X) (v : U) := Finset.univ.filter (fun w => c w=c v)
def parts {U X : Type} [Fintype U] [DecidableEq U] [DecidableEq X] (c : U → X) := Finset.univ.image (bag c)

def native {H n m k p q : ℕ} (pH : 0<H) (hk : 0<k) (C : Tables k p q) (F : Formula n m) :=
  SimpleGraph.fromRel (relation pH hk C F)

variable {H q n m k p : ℕ} (pH : 0<H) (hk : 0<k) (C : Tables k p q) (F : Formula n m)

axiom first_stage (a : Fin n → Bool) :
    Relation.ReflTransGen (Step (native pH hk C F) (6*H+1)) (Lax228581.TwinWidth.singletonPartition _) (parts (color a))

end Lax552819.GridStrips
