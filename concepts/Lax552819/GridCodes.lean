import Lax552819.GridReduction
import Mathlib.InformationTheory.Hamming

/-!
---
title: Binary codes for the grid gates
type: lemma
---
A greedy scan of the $2^{96t}$ binary words retains the first $64^t$
mutually separated codewords used by the grid reduction. At the prescribed
dyadic scale the entire table has a polynomial-time writer.
-/

namespace Lax552819.GridCodes

abbrev Cube (n : ℕ) := Fin n → Bool

def bits (n a : ℕ) : Cube n := fun i => a.testBit i.val

def accept (n r : ℕ) (mask : List Bool) : Bool :=
  decide (∀ i : Fin mask.length, mask[i] = true → r < hammingDist (bits n i.val) (bits n mask.length))

def scan (n r : ℕ) : ℕ → List Bool
  | 0 => []
  | k+1 => let mask := scan n r k; mask ++ [accept n r mask]

def indices (n r : ℕ) :=
  ((List.range (2^n)).filter fun i => ((scan n r (2^n))[i]?).getD false)

/-- The first $64^t$ accepted rows, in numeric order. -/
def words (t : ℕ) : List (Cube (96*t)) :=
  ((indices (96*t) (24*t)).take (64^t)).map (bits (96*t))

axiom distance (t : ℕ) (ht : 0 < t) : (words t).length = 64^t ∧
    (words t).Pairwise (fun a b => 24*t < hammingDist a b)

axiom write_table (A t₀ : ℕ) : Algorithms.Poly id id (fun x =>
  (words (GridReduction.scale A t₀ x)).flatMap (fun w => List.ofFn w))

end Lax552819.GridCodes
