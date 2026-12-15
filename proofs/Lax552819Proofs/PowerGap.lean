import Lax552819.Algorithms
import Mathlib.Tactic

namespace Lax552819Proofs

theorem power_gap {n t h A : ℕ} (hn : 2 ≤ n) (ht : t ≤ n^h) {b : ℝ}
    (hb : 0 < b) (slack : h*b < (A:ℝ)) : (t:ℝ)^b < (↑(n^A:ℕ) : ℝ) := by
  have bound : (t:ℝ) ≤ (n:ℝ)^h := by exact_mod_cast ht
  have h' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  apply lt_of_le_of_lt (Real.rpow_le_rpow (by positivity) bound hb.le)
  rw [← Real.rpow_natCast_mul (by positivity),Nat.cast_pow,← Real.rpow_natCast]
  exact Real.rpow_lt_rpow_of_exponent_lt h' slack

end Lax552819Proofs
