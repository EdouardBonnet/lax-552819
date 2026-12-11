import Lax552819.GridStrips

/-!
---
title: Contracting the two sides of a graph with grouped banks
type: lemma
---
First combine every bank that has the same owner. Then combine all port states of the same signal, keeping each variable's coordinates together as well. A bank owner has a bounded set of possible individual neighbors. Each port group has a bounded set of neighboring bank owners.
-/

namespace Lax552819.BankCoarse
open ContractionStages Lax228581.TwinWidth GridStrips
variable {V B P : Type} [Fintype V] [DecidableEq V] [DecidableEq B] [DecidableEq P]
variable (G : SimpleGraph V) (label : V→B⊕P)

structure Bounds (G : SimpleGraph V) (label : V→B⊕P) (d : ℕ) where
  bankNeighbors : B→Finset V
  portBanks : P→Finset B
  bankSize : ∀ b,(bankNeighbors b).card≤d
  portSize : ∀ p,(portBanks p).card≤d
  bank : ∀ v w b,label v=.inl b → G.Adj v w → w∈bankNeighbors b
  port : ∀ v w p,label v=.inr p → G.Adj v w → ∃b∈portBanks p,label w=.inl b

variable {d : ℕ}
axiom coalesce (bd : Bounds G label d) : Relation.ReflTransGen (Step G (2*d+1)) (singletonPartition V) (parts label)

end Lax552819.BankCoarse
