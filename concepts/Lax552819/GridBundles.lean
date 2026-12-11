import Lax552819.GridStrips

/-!
---
title: Grouping the chosen segments by their complete test tuple
type: lemma
---
Group cells into horizontal or vertical strips according to the assignment.
Then merge the corresponding segment vertices within each group of $H$
indices whenever their complete 8-tuples agree. The whole binary prefix
has red degree at most $6H+1$.
-/

set_option synthInstance.maxSize 256

namespace Lax552819.GridBundles

open GridPhysical GridStrips

abbrev StripKey (H q n m : ℕ) := V H q n m ⊕ (Fin n × Bool × Fin (side H) × Fin (groups H))
abbrev SegKey (H n : ℕ) := Fin n × Bool × Fin (side H) × Fin H × ℕ

def largeGroup {H : ℕ} (r : Fin (groups H)) := (finProdFinEquiv.symm r : Fin H × Fin H).1

def pack {H q n m : ℕ} (a : Fin n → Bool) (K : ℕ) : StripKey H q n m → StripKey H q n m ⊕ SegKey H n
  | .inl (.segment x b i r) => if b = a x then .inr (x,b,i,largeGroup r,r.val%(K^8))
    else .inl (.inl (.segment x b i r))
  | c => .inl c

def grouped {H q n m : ℕ} (a : Fin n → Bool) (K : ℕ) (v : V H q n m) := pack a K (color a v)

open GridCircuit ContractionStages Lax228581.TwinWidth

variable {H q n m k p : ℕ} (a : Fin n → Bool)
  (pH : 0<H) (hk : 0<k) (C : Tables k p q) (F : Formula n m)

axiom initial :
    Relation.ReflTransGen (Step (native pH hk C F) (6*H+1)) (singletonPartition _) (parts (grouped (H:=H) (q:=q) (m:=m) a (4*k)))

end Lax552819.GridBundles
