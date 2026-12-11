import Lax552819.GridAdjacency
import Lax552819.GridBundles

/-!
---
title: Processing gate states in rank order
type: lemma
---
Group a standard gate by its outgoing code index. A clause retains this
index and the two coordinates other than its selected literal. The
remaining individual gate states are homogeneous to every new part
whenever the ordinary predecessors and the chosen literal were already
grouped. The count applies on each of the two passes through the gates.
-/

namespace Lax552819.GridGateStates

open GridPhysical GridCircuit GridStrips ContractionStages

inductive Bin (q K p : ℕ)
  | initial (u : Fin q)
  | plain (j : Fin K)
  | tuple (j : Fin K) (rest : Fin 2 → Fin p)
  deriving DecidableEq

def index {q k : ℕ} (hk : 0<k) (u : Fin q) : Fin (4*k) :=
  ⟨u.val%(4*k),Nat.mod_lt _ (Nat.mul_pos (by decide) hk)⟩

def paint {H n m q k p : ℕ} (hk : 0<k) (C : Tables k p q) (skip : Fin m→Fin 3)
    (lit : Gate H n m→Bool) (g : Gate H n m) (u : Fin q) : Bin q (4*k) p :=
  if lit g then
    match g with
    | .clause c => .tuple (index hk u) (fun j => C.triple u ((skip c).succAbove j))
    | _ => .plain (index hk u)
  else .initial u

def triggered {H n m : ℕ} (a : Fin n→Bool) : Gate H n m → Bool
  | .test x b .. | .aggregate x b .. => b=a x
  | _ => true

/-- On the first pass only gates activated by the assignment are reached.
On the second pass these gates are already grouped and the other gates
are processed in rank order. -/
def active {H n m : ℕ} (a : Fin n→Bool) (second : Bool) (r : ℕ) (g : Gate H n m) : Bool :=
  if second then triggered a g || decide (rank g < r) else triggered a g && decide (rank g<r)

def key {H n m q k p : ℕ} (hk : 0<k) (C : Tables k p q) (skip : Fin m→Fin 3)
    (lit : Gate H n m→Bool) (z : Gate H n m × Fin q) := (z.1,paint hk C skip lit z.1 z.2)

def induced {H n m k p q : ℕ} (hH : 0<H) (hk : 0<k) (C : Tables k p q) (F : Formula n m) :=
  (native hH hk C F).comap (fun z : Gate H n m × Fin q => Vertex.state z.1 z.2)

def gateBudget (H n m K p : ℕ) := (2*H+3*n+m+10)*K + m*K*p^2

open Lax552819.ContractionStages

variable {H n m k p q : ℕ} (hH : 0<H) (hk : 0<k) (C : Tables k p q) (F : Formula n m)
  (skip : Fin m → Fin 3)

axiom contacts {P Q : Gate H n m→Bool}
    (arcs : ∀ {a b}, Arc hH a b → Q b=true → P a=true)
    (yes : ∀ c, Q (.clause c)=true → P (root hH (F.variableAt c (skip c)) (F.sign c (skip c)))=true)
    (z : Gate H n m × Fin q) :
    (mixed (induced hH hk C F) (bag (key hk C skip Q) z) (parts (key hk C skip P))).ncard ≤ gateBudget H n m (4*k) p

axiom ranks (a : Fin n→Bool) (ok : ∀ c,F.sign c (skip c)=a (F.variableAt c (skip c))) (second : Bool) (r : ℕ) :
    Relation.ReflTransGen (Step (induced hH hk C F) (2*((2*H+3*n+m+10)*(4*k) + m*(4*k)*p^2)+1))
      (parts (key hk C skip (active a second r))) (parts (key hk C skip (active a second (r+1))))

end Lax552819.GridGateStates
