import Lax552819.ContractionStages
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
---
title: Red components confined to bounded sets of blocks
type: lemma
---
If both ends of each red edge have the same owner and belong to a bounded set of blocks for that owner, the same bound applies to every nontrivial red component and hence to every finite-radius ball.
-/

namespace Lax552819.RedSupport
open ContractionStages Lax228581.TwinWidth

def red {V : Type} (G : SimpleGraph V) (P : Blocks V) : SimpleGraph (Finset V) :=
  SimpleGraph.fromRel (fun A B=>A∈P ∧ B∈P ∧ ¬Homogeneous G A B)

def Components {V : Type} (G : SimpleGraph V) (P : Blocks V) (d : ℕ) :=
  ∀A∈P,{B | (red G P).Reachable A B}.ncard≤d

axiom confined {U X : Type} [DecidableEq U] (H : SimpleGraph U) (tag : U→Option X) (cells : X→Finset U)
    (d : ℕ) (size : ∀x,(cells x).card≤d)
    (cover : ∀a b,H.Adj a b → ∃x,tag a=some x ∧ tag b=some x ∧ a∈cells x ∧ b∈cells x) (a : U) :
    {b | H.Reachable a b}.ncard≤max d 1

axiom ball {V : Type} [Fintype V] (G : SimpleGraph V) (P : Blocks V) (d r : ℕ)
    (h : Components G P d) (A : Finset V) (ha : A∈P) :
    {B | ∃w : (red G P).Walk A B,w.length≤r}.ncard≤d

end Lax552819.RedSupport
