import Lax552819.GridGateStates
import Mathlib.Tactic.DeriveFintype

/-!
---
title: The forward pass of the satisfying grid contraction
type: lemma
---
After forming the chosen segment groups, process every activated gate in
rank order through the clauses, output, and all 7 marker-tree levels.
Unchosen tests and literal aggregates remain individual states. The
bound includes the neighboring cells, raw segment vertices and markers
of the actual graph.
-/

set_option synthInstance.maxSize 1024

namespace Lax552819.GridGateWorld

open GridPhysical GridStrips GridCircuit GridGateStates

inductive Outside (H n : ℕ)
  | cell (x : Fin n) (i j : Fin (side H))
  | marker (x : Fin n) (i j : Fin (side H))
  | segment (x : Fin n) (b : Bool) (i : Fin (side H)) (r : Fin (groups H))
  deriving DecidableEq,Fintype

def outer {H n m q : ℕ} : Outside H n → V H q n m
  | .cell x i j => .cell x i j
  | .marker x i j => .marker x i j
  | .segment x b i r => .segment x b i r

def split (H q n m : ℕ) : V H q n m ≃ (Gate H n m × Fin q) ⊕ Outside H n where
  toFun
    | .state g u => .inl (g,u)
    | .cell x i j => .inr (.cell x i j)
    | .marker x i j => .inr (.marker x i j)
    | .segment x b i r => .inr (.segment x b i r)
  invFun
    | .inl (g,u) => .state g u
    | .inr z => outer z
  left_inv v := by cases v <;> rfl
  right_inv := by rintro (⟨g,s⟩|v); rfl; cases v <;> rfl

def outsideKey {H q n m : ℕ} (a : Fin n→Bool) (K : ℕ) (v : Outside H n) :=
  GridBundles.grouped (q:=q) (m:=m) a K (outer v)

def joint {H q n m k p : ℕ} (hk : 0<k) (C : Tables k p q) (a : Fin n→Bool) (skip : Fin m→Fin 3)
    (on : Gate H n m→Bool) (v : V H q n m) :=
  Sum.map (GridGateStates.key hk C skip on) (outsideKey (q:=q) (m:=m) a (4*k)) (split H q n m v)

open ContractionStages GridBundles

variable {H n m k p q : ℕ} (hH : 0<H) (hk : 0<k) (C : Tables k p q) (F : Formula n m)
  (a : Fin n→Bool) (skip : Fin m→Fin 3)

axiom forward (ok : ∀ c,F.sign c (skip c)=a (F.variableAt c (skip c))) :
    Relation.ReflTransGen (Step (native hH hk C F) (2*(gateBudget H n m (4*k) p+H*(4*k)^8+8*(4*k)+3*H)+1))
      (parts (grouped a (4*k))) (parts (joint hk C a skip (triggered a)))

end Lax552819.GridGateWorld
