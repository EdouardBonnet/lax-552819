import Lax552819.GridSnapshot

/-!
---
title: Time order of collisions in code gates
type: lemma
---
All source states with a fixed residue modulo the code length see the
same bit of a target state. A differing bit forces an earlier collision
among those source states in every low-width contraction sequence.
-/

namespace Lax552819.GridTime

open Widths Lax228581.TwinWidth

def Common {G : Graph} {D : ℕ} (s : PartitionSequence G.edges D) (k : ℕ) (u v : Fin G.n) : Prop :=
  ∃ B ∈ s.partition k, u ∈ B ∧ v ∈ B

def Touch {G : Graph} {D : ℕ} (s : PartitionSequence G.edges D) (k : ℕ) {I : Type} (p : I → Fin G.n) : Prop :=
  ∃ a b, a ≠ b ∧ Common s k (p a) (p b)

axiom before {G : Graph} {D : ℕ} (s : PartitionSequence G.edges D) (k : ℕ) (valid : k ≤ s.stepCount)
    {u v : Fin G.n} (ne : u ≠ v) (same : Common s k u v) {I : Type} [Fintype I]
    (src : I → Fin G.n) (large : D+2 < Fintype.card I)
    (diff : ∀ i, ¬(G.edges.Adj u (src i) ↔ G.edges.Adj v (src i))) :
    ∃ j < k, Touch s j src

axiom gate {G : Graph} {D q K : ℕ} {T : Type} (s : PartitionSequence G.edges D)
    (src : Fin q → Fin G.n) (dst : T ↪ Fin G.n) (hk : 0 < K) (word : T → Fin K → Bool)
    (inc : ∀ v i, G.edges.Adj (dst v) (src i) ↔ word v ⟨i.val%K,Nat.mod_lt _ hk⟩ = true)
    {u v : T} {j : Fin K} (different : word u j ≠ word v j)
    {k : ℕ} (valid : k ≤ s.stepCount) (same : Common s k (dst u) (dst v))
    (size : D+3 ≤ q/K) : ∃ t < k, Touch s t src

end Lax552819.GridTime
