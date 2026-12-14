import Lax552819.GridGateWorld
import Lax552819.GridGeometry
import Mathlib.Tactic.DeriveFintype

/-!
---
title: Coordinate stages in the middle of the grid contraction
type: lemma
---
Separate the literal and clause gates from the spatial vertices. At each
spatial stage retain a label, the displayed base digits and the segment
tuple. Remove the lowest row and column digits of the cells, markers and
tree nodes before grouping the segments of the unused direction.
-/

set_option synthInstance.maxSize 1024

namespace Lax552819.GridSpatial

open GridPhysical GridStrips GridCircuit GridLate GridGeometry

inductive Logic (H n m : ℕ)
  | test (x : Fin n) (b : Bool) (i : Fin (side H)) (e : Fin 8)
  | aggregate (x : Fin n) (b : Bool) (d : Fin 4) (i : Fin (side H))
  | clause (c : Fin m)
  | output
  deriving DecidableEq,Fintype

def gate {H n m : ℕ} : Logic H n m → Gate H n m
  | .test x b i e => .test x b i e
  | .aggregate x b d i => .aggregate x b d i
  | .clause c => .clause c
  | .output => .output

inductive Local (H q n : ℕ)
  | tree (x : Fin n) (d : Fin 7) (i j : Fin (side H)) (s : Fin q)
  | cell (x : Fin n) (i j : Fin (side H))
  | marker (x : Fin n) (i j : Fin (side H))
  | segment (x : Fin n) (b : Bool) (i : Fin (side H)) (r : Fin (groups H))
  deriving DecidableEq,Fintype

def field {H q n m : ℕ} : Local H q n → V H q n m
  | .tree x d i j s => .state (.tree x d i j) s
  | .cell x i j => .cell x i j
  | .marker x i j => .marker x i j
  | .segment x b i r => .segment x b i r

def split (H q n m : ℕ) : V H q n m ≃ (Logic H n m × Fin q) ⊕ Local H q n where
  toFun
    | .state (.test x b i e) s => .inl (.test x b i e,s)
    | .state (.aggregate x b d i) s => .inl (.aggregate x b d i,s)
    | .state (.clause c) s => .inl (.clause c,s)
    | .state .output s => .inl (.output,s)
    | .state (.tree x d i j) s => .inr (.tree x d i j s)
    | .cell x i j => .inr (.cell x i j)
    | .marker x i j => .inr (.marker x i j)
    | .segment x b i r => .inr (.segment x b i r)
  invFun
    | .inl (g,s) => .state (gate g) s
    | .inr o => field o
  left_inv v := by
    cases v with
    | state g s => cases g <;> rfl
    | cell | marker | segment => rfl
  right_inv := by rintro (⟨g,s⟩|v); cases g <;> rfl; cases v <;> rfl

inductive Role
  | tree (d : Fin 7)
  | cell | marker
  | segment (b : Bool)
  deriving DecidableEq,Fintype

def role {H q n : ℕ} : Local H q n → Fin n × Role
  | .tree x d .. => (x,.tree d)
  | .cell x .. => (x,.cell)
  | .marker x .. => (x,.marker)
  | .segment x b .. => (x,.segment b)

def shape : Role → Shape
  | .tree d => .tree d
  | .cell => .cell
  | .marker => .marker
  | .segment b => .segment b

def initial (a : Bool) : Role → Bool → ℕ
  | .cell,b => if a=b then 3 else 2
  | .segment b,axis => if b=axis then 3 else if b=a then 1 else 2
  | s,b => span (shape s) b

def baseMask (a : Bool) (s : Role) : Finset Digit := Finset.univ.filter (fun j => j.2.val < initial a s j.1)

/-- Stages 1 to 6 remove the lowest row digit; stages 7 to 12 do the
same for columns. Bigger coordinate sets are processed first. Stage 13
groups the unused segments by the same full tuple as the chosen ones. -/
def maskAt (r : ℕ) (a : Bool) (s : Role) : Finset Digit :=
  match s with
  | .segment b => if r<13 then baseMask a s else Finset.univ.filter fun j => j.2.val<(if b=j.1 then 3 else 1)
  | _ => (baseMask a s).filter fun j => j.2.val<2 ∨
    (baseMask a s).card + (if j.1 then min r 6 else min (r-6) 6) ≤ 6

def stamp {H q n : ℕ} (K : ℕ) : Local H q n → ℕ
  | .segment _ _ _ r => r.val%(K^8)
  | _ => 0

def code {H q n : ℕ} (hH : 0<H) (a : Fin n→Bool) (K t : ℕ) (v : Local H q n) :=
  (role v,(fun j => if j∈maskAt t (a (role v).1) (role v).2 then
    digits hH (field (m:=0) v) j else ⟨0,hH⟩),stamp K v)

def logicCode {H n m q k p : ℕ} (hk : 0<k) (C : Tables k p q) (skip : Fin m→Fin 3)
    (on : Gate H n m→Bool) (s : Logic H n m × Fin q) := GridGateStates.key hk C skip on (gate s.1,s.2)

def world {H n m q k p : ℕ} (hH : 0<H) (hk : 0<k) (C : Tables k p q) (a : Fin n → Bool)
    (skip : Fin m→Fin 3) (on : Gate H n m→Bool) (t : ℕ) (v : V H q n m) :=
  Sum.map (logicCode hk C skip on) (code (q:=q) hH a (4*k) t) (split H q n m v)

def packed {H n m q : ℕ} (hH : 0<H) (a : Fin n→Bool) (K : ℕ) (v : V H q n m) :=
  Sum.map (fun s => gate s.1) (code (q:=q) hH a K 13) (split H q n m v)

def budget (H n m K p : ℕ) := GridGateStates.gateBudget H n m K p + (H+n)*K^8 + 9*K + Fintype.card Role*(K^8*H)

open ContractionStages

variable {H n m q k p : ℕ} (hH : 0<H) (hk : 0<k) (C : Tables k p q) (F : Formula n m)
  (a : Fin n→Bool) (skip : Fin m→Fin 3)

axiom tiles (ok : ∀ c,F.sign c (skip c)=a (F.variableAt c (skip c))) :
    Relation.ReflTransGen (Step (native hH hk C F) (2*budget H n m (4*k) p+1))
      (parts (GridGateWorld.joint hk C a skip (GridGateStates.triggered a)))
      (parts (world hH hk C a skip (GridGateStates.triggered a) 13))

axiom return_pass (ok : ∀ c,F.sign c (skip c)=a (F.variableAt c (skip c))) :
    Relation.ReflTransGen (Step (native hH hk C F) (2*budget H n m (4*k) p+1))
      (parts (world hH hk C a skip (GridGateStates.triggered a) 13)) (parts (packed hH a (4*k)))

axiom coarse :
    Relation.ReflTransGen (Step (native hH hk C F) (2*((4*k)^8 * GridLate.cost H n m)+1))
      (parts (packed (q:=q) (m:=m) hH a (4*k))) (parts (GridLate.color hH))

end Lax552819.GridSpatial
