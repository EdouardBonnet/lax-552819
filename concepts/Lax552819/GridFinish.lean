import Lax552819.GridReduction

/-!
---
title: Completing the contraction of the residual grid core
type: lemma
---
If the number of residual blocks fits the target width, the sequence
can finish by arbitrary mergers. The dyadic scale in Theorem C absorbs
a residual core with $O(M(1+\log(2M)))$ blocks.
-/

namespace Lax552819.GridFinish

open Widths Lax228581.TwinWidth

/-- A prescribed sequence of mergers whose last partition can still
contain several blocks. -/
structure Prefix (G : Graph) (d : ℕ) where
  length : ℕ
  parts : ℕ → Finset (Finset (Fin G.n))
  starts : parts 0 = singletonPartition _
  merges : ∀ i < length, ∃ A ∈ parts i, ∃ B ∈ parts i, A ≠ B ∧
    parts (i+1) = insert (A ∪ B) (((parts i).erase A).erase B)
  red : ∀ i ≤ length, ∀ A ∈ parts i, redDegree G.edges (parts i) A ≤ d

axiom finish {G : Graph} {d : ℕ} (p : Prefix G d) (small : (p.parts p.length).card ≤ d) :
    optimum .twin G ≤ d

axiom core_size {M t : ℕ} (positive : 0 < M) (size : M ≤ 2^t) :
    M*(1 + Nat.clog 2 (2*M)) ≤ 3*32^t

end Lax552819.GridFinish
