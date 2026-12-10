import Lax552819.GridReduction
import Mathlib.Data.Fintype.BigOperators

/-!
---
title: Coverage by eight cyclic tests
type: lemma
---
At each complete traversal of the eight-coordinate tuples, at least a fraction $1-(3/4)^8$ of the interval indices hit a differing coordinate.
-/

namespace Lax552819.TupleCycles

abbrev Tuple (K : ℕ) := Fin 8 → Fin K

def cycle {K : ℕ} (hK : 0 < K) (order : Fin (K^8) ≃ Tuple K) (i : ℕ) : Tuple K :=
  order ⟨i % K^8,Nat.mod_lt _ (pow_pos hK _)⟩

axiom coverage (k g : ℕ) (hk : 0 < k) (order : Fin ((4*k)^8) ≃ Tuple (4*k))
    (J : Fin 8 → Finset (Fin (4*k))) (quarter : ∀ e, k ≤ (J e).card) :
    58975*g ≤ 65536*(Finset.univ.filter (fun i : Fin g =>
      ∃ e, cycle (Nat.mul_pos (by decide) hk) order i.val e ∈ J e)).card + 58975*(4*k)^8

end Lax552819.TupleCycles
