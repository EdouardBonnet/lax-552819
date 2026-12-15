import Lax552819.Algorithms
import Lax429075.Satisfiability

/-!
---
title: Three-literal formulas
type: definition
---
Each of the 3 positions of a clause records a variable and the truth value satisfying the literal.
-/

namespace Lax552819.GridCircuit

structure Formula (n m : ℕ) where
  variableAt : Fin m → Fin 3 → Fin n
  sign : Fin m → Fin 3 → Bool

def Satisfies {n m : ℕ} (F : Formula n m) (a : Fin n → Bool) : Prop :=
  ∀ c, ∃ j, a (F.variableAt c j) = F.sign c j

end Lax552819.GridCircuit
