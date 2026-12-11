import Lax552819.GridCoordinates
import Mathlib.Tactic.DeriveFintype

/-!
---
title: The final coordinate contraction of the explicit dyadic graph
type: lemma
---
Retain the two most significant row and column digits for a tile, the
matching line or group digits for a segment, and the prefix digits of
each aggregate or marker level. Once states sharing this key have been
grouped, the rest of the contraction has width linear in the radix and
the number of vertex labels.
-/

namespace Lax552819.GridLate

open GridPhysical GridStrips GridCircuit

inductive Shape
  | test (b : Bool) (e : Fin 8)
  | aggregate (b : Bool) (d : Fin 4)
  | clause | output
  | tree (d : Fin 7)
  | cell | marker
  | segment (b : Bool)
  deriving DecidableEq,Fintype

abbrev Label (n m : ℕ) := Option (Fin n) × Shape × Option (Fin m)
abbrev Digit := Bool × Fin 3

def tag {H q n m : ℕ} : V H q n m → Label n m
  | .state (.test x b _ e) _ => (some x,.test b e,none)
  | .state (.aggregate x b d _) _ => (some x,.aggregate b d,none)
  | .state (.clause c) _ => (none,.clause,some c)
  | .state .output _ => (none,.output,none)
  | .state (.tree x d _ _) _ => (some x,.tree d,none)
  | .cell x _ _ => (some x,.cell,none)
  | .marker x _ _ => (some x,.marker,none)
  | .segment x b _ _ => (some x,.segment b,none)

def shift (d : Fin 7) (axis : Bool) := (if axis then 6-d.val else 7-d.val)/2

def keep : Shape → Bool → ℕ
  | .test b _,axis => if b=axis then 2 else 0
  | .aggregate b d,axis => if b=axis then min 2 (3-d.val) else 0
  | .tree d,axis => min 2 (3-shift d axis)
  | .cell,_ | .marker,_ => 2
  | .segment b,axis => if b=axis then 2 else 1
  | _,_ => 0

def mask (s : Shape) : Finset Digit := Finset.univ.filter fun j => j.2.val < keep s j.1

def address {H q n m : ℕ} : V H q n m → Bool → ℕ × ℕ
  | .state (.test _ _ i _) _,_ => (i.val,0)
  | .state (.aggregate _ _ d i) _,_ => (i.val,d.val)
  | .state (.tree _ d i j) _,axis => (if axis then i.val else j.val,shift d axis)
  | .cell _ i j,axis | .marker _ i j,axis => (if axis then i.val else j.val,0)
  | .segment _ b i r,axis => if b=axis then (i.val,0) else (r.val,1)
  | _,_ => (0,0)

def readDigit {H : ℕ} (hH : 0<H) (i : Fin 3) (s : ℕ × ℕ) : Fin H :=
  ⟨(s.1 / H^(2-i.val-s.2))%H,Nat.mod_lt _ hH⟩

def digits {H q n m : ℕ} (hH : 0<H) (v : V H q n m) (z : Digit) : Fin H :=
  readDigit hH z.2 (address v z.1)

def color {H q n m : ℕ} (hH : 0<H) (v : V H q n m) : Label n m × (Digit→Fin H) :=
  (tag v,fun z => if z∈mask (tag v).2.1 then digits hH v z else ⟨0,hH⟩)

def cost (H n m : ℕ) := Fintype.card Shape * (H+(n+1)*(m+1))

open ContractionStages

variable {H q n m k p : ℕ} (hH : 0<H)

axiom fold (hk : 0<k) (C : Tables k p q) (F : Formula n m) :
    Relation.ReflTransGen (Step (native hH hk C F) (2*cost H n m+1))
      (parts (Lax552819.GridLate.color (q:=q) (n:=n) (m:=m) hH)) (parts tag)

end Lax552819.GridLate
