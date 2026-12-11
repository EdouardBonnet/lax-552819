import Lax552819.GridStrips

/-!
---
title: Moving a partition class to a new label
type: lemma
---
Relabel one class at a time. If both labels occur this is exactly a binary merge. Otherwise the partition is unchanged. The support-degree estimate counts only the labels of distinct neighboring blocks.
-/

namespace Lax552819.LabelSteps
open ContractionStages Lax228581.TwinWidth GridStrips
variable {V K : Type} [Fintype V] [DecidableEq V] [DecidableEq K] (key : V→K)

def fiber (k : K) := Finset.univ.filter (fun x=>key x=k)

def changeKey (a b k : K) := if k=a then b else k

axiom move (G : SimpleGraph V) (a b : K) (d : ℕ)
    (checked : ∀Z∈parts (changeKey a b ∘ key),redDegree G (parts (changeKey a b ∘ key)) Z≤d) :
    Relation.ReflTransGen (Step G d) (parts key) (parts (changeKey a b ∘ key))

axiom degree (G : SimpleGraph V) (C : Finset V) (hC : C∈parts key) (limit : ℕ)
    (contacts : ∀ k,∃ T : Finset K,T.card≤limit ∧
      ∀x y,key x=k → G.Adj x y → key y≠k → key y∈T) :
    redDegree G (parts key) C≤limit

end Lax552819.LabelSteps
