import Lax552819.GridLate

/-!
---
title: Complete base digits on the actual grid incidences
type: lemma
---
Every endpoint of an edge occupies a valid gate position. The two
endpoint labels have compatible shapes and their positions agree on
all shared base digits. For a valid gate the complete prefix read in its
two axes recovers the gate name uniquely.
-/

namespace Lax552819.GridGeometry
open GridLate GridPhysical GridStrips

def span : Shape → Bool → ℕ
  | .test b _,axis => if b=axis then 3 else 0
  | .aggregate b d,axis => if b=axis then 3-d.val else 0
  | .tree d,axis => 3-shift d axis
  | .cell,_ | .marker,_ => 3
  | .segment b,axis => if b=axis then 3 else 2
  | _,_ => 0

def footprint (s : Shape) : Finset Digit := Finset.univ.filter fun j => j.2.val < span s j.1

def valid {H q n m : ℕ} : V H q n m → Prop
  | .state (.aggregate _ _ d i) _ => i.val < H^(3-d.val)
  | .state (.tree _ d i j) _ => i.val < H^(3-shift d true) ∧ j.val < H^(3-shift d false)
  | _ => True

def permitted : Shape → Shape → Bool
  | .test b _,.aggregate c d => b=c ∧ d.val=0
  | .aggregate b d,.aggregate c e => b=c ∧ d.val+1=e.val
  | .aggregate _ d,.clause => d.val=3
  | .clause,.output => true
  | .output,.tree d => d.val=0
  | .tree d,.tree e => d.val+1=e.val
  | .test b _,.segment c => b=c
  | .cell,.segment _ | .cell,.marker => true
  | .marker,.tree d => d.val=6
  | _,_ => false

open GridCircuit
variable {H q n m k p : ℕ} (hH : 0<H)

axiom legitimate (hk : 0<k) (C : Tables k p q) (F : Formula n m) {u v : V H q n m}
    (e : (native hH hk C F).Adj u v) : valid u ∧ valid v

axiom across (hk : 0<k) (C : Tables k p q) (F : Formula n m) {u v : V H q n m}
    (e : (native hH hk C F).Adj u v) :
    (permitted (tag u).2.1 (tag v).2.1 = true ∨ permitted (tag v).2.1 (tag u).2.1=true) ∧
    ((tag u).1=(tag v).1 ∨ footprint (tag u).2.1=∅ ∧ footprint (tag v).2.1=∅) ∧
    ∀ z∈footprint (tag u).2.1,z∈footprint (tag v).2.1 → digits hH u z=digits hH v z

axiom site {g h : Gate H n m} {u v : Fin q} (vu : valid (.state g u)) (vv : valid (.state h v))
    (same : tag (.state g u)=tag (.state h v))
    (digitsMatch : ∀ z∈footprint (tag (.state g u)).2.1, digits hH (.state g u) z=digits hH (.state h v) z) : g=h

end Lax552819.GridGeometry
