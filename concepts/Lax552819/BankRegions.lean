import Lax552819.BankNetwork
import Lax552819.RedSupport

/-!
---
title: A component bound for threshold-bank sweeps
type: lemma
---
Prepared source ports and active bank groups can be assigned to common regions. An intermediate partition retains only a bounded number of bank and port blocks from each region, together with at most 1 partially assembled block.
-/

namespace Lax552819.BankRegions
open ContractionStages GridStrips Lax228581.TwinWidth BankNetwork RedSupport
variable {P F X : Type} [Fintype P] [Fintype F] [DecidableEq P] [DecidableEq F] {m q : ℕ}
variable (W : System P F m) (A B : Cut P F m) (forced : F→Bool) (w : Window W A B forced)

structure Region (W : System P F m) (A B : Cut P F m) (X : Type) (b p : ℕ) where
  bank : F→Option X
  port : P→Option X
  families : X→Finset F
  signals : X→Finset P
  bankSize : ∀x,(families x).card≤b
  portSize : ∀x,(signals x).card≤p
  same : ∀f z,0<B.group f → dynamic (W.role f z)=true →
    ∃x,bank f=some x ∧ port z=some x ∧ f∈families x ∧ z∈signals x
  ready : ∀f z i,0<B.group f → W.role f z=.source i → W.size z≤A.take z

variable {b p : ℕ}
axiom bounded (w : Window W A B forced) (R : Region W A B X b p) (S : Blocks (Vert W q)) (partition : Partition S)
    (sub : Refines S (parts (color W B)))
    (exception : ∃E,∀C∈S,C∈parts (color W A) ∨ C∈parts (color W B) ∨ C=E) :
    Components (graph W q) S (4*b+2*p+1)

end Lax552819.BankRegions
