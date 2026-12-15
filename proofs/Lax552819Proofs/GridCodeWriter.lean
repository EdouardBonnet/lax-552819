import Lax552819Proofs.TableWriter
import Lax253009Proofs.PCPFoundation.Classes.P.BoundedQuant
import Lax253009Proofs.PCPFoundation.Classes.P.Iterate

namespace Lax552819Proofs.GridCodeWriter

open Lax552819 Lax552819Proofs.TableWriter
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity

theorem flag {a j : Bits → ℕ} (ha : UnaryFn a) (hj : UnaryFn j) :
    FPPred (fun z => (a z).testBit (j z) = true) := by
  have cap := (UnaryFn.const 2).powMin hj (ha.add (UnaryFn.const 1))
  apply (FPPred.eq ((ha.div cap).mod (UnaryFn.const 2)) (UnaryFn.const 1)).of_iff
  intro z
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  by_cases small : 2^j z ≤ a z+1
  · rw [min_eq_left small]
  · rw [min_eq_right (by omega),Nat.div_eq_of_lt (by omega : a z < a z+1),
      Nat.div_eq_of_lt (by omega : a z < 2^j z)]

theorem fixed_pow {f : Bits → ℕ} (hf : UnaryFn f) (k : ℕ) : UnaryFn (fun z => f z ^ k) := by
  induction k with
  | zero => simpa using (UnaryFn.const 1)
  | succ k ih => simpa [pow_succ] using ih.mul hf

end Lax552819Proofs.GridCodeWriter
