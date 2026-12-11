import Lax552819.LabelSteps
import Lax552819.PortRead

/-!
---
title: An explicit polynomial timetable for a binary coarsening
type: lemma
---
Order each merge by the numerical labels of its destination and starting block. Exactly one fine label can move at a tick. The timetable writes the change flags and every intermediate equivalence matrix in polynomial time when the label readers run in polynomial time.
-/

namespace Lax552819.OrderedStage
open GridStrips ContractionStages Lax228581.TwinWidth
variable {V : Type} [Fintype V] [DecidableEq V] (fine coarse : V→ℕ)

def key (F t : ℕ) (v : V) : ℕ⊕ℕ :=
  if coarse v * F + fine v < t then .inr (coarse v) else .inl (fine v)

noncomputable def state (F t : ℕ) := parts (key fine coarse F t)

axiom starts (F : ℕ) : state fine coarse F 0=parts fine

axiom ends {F C : ℕ} (hf : ∀v,fine v<F) (hc : ∀v,coarse v<C) : state fine coarse F (C*F)=parts coarse

axiom one_growing (compatible : ∀v w,fine v=fine w → coarse v=coarse w) {F : ℕ} (hf : ∀v,fine v<F)
    (Fpos : 0<F) (t : ℕ) : ∃E,∀A∈state fine coarse F t,A∈parts fine ∨ A∈parts coarse ∨ A=E

axiom binary (compatible : ∀v w,fine v=fine w → coarse v=coarse w) {F : ℕ} (hf : ∀v,fine v<F)
    (Fpos : 0<F) (G : SimpleGraph V) (d : ℕ)
    (budget : ∀A∈parts coarse,(mixed G A (parts fine)∪mixed G A (parts coarse)).ncard+1≤d) (t : ℕ) :
    state fine coarse F t=state fine coarse F (t+1) ∨ Step G d (state fine coarse F t) (state fine coarse F (t+1))

axiom changed_iff (compatible : ∀v w,fine v=fine w → coarse v=coarse w) {F : ℕ} (hf : ∀v,fine v<F)
    (Fpos : 0<F) (t : ℕ) :
    (∃v w,key fine coarse F t v≠key fine coarse F t w ∧ key fine coarse F (t+1) v=key fine coarse F (t+1) w) ↔
      state fine coarse F t≠state fine coarse F (t+1)

end Lax552819.OrderedStage

namespace Lax552819.OrderedStage
open Algorithms Widths Lax429075.Encoding Lax434930.PolynomialTime
def address (x : Word) (i : ℕ) := ((x.flatMap fun b=>[b,b])++[false,true])++PortRead.unary i

def digits : ℕ⊕ℕ→ℕ
  | .inl a=>2*a
  | .inr b=>2*b+1

def tableRead {n : Word→ℕ} (f : (x : Word)→Fin (n x)→ℕ) :=
  ∃r : Word→ℕ, Poly id PortRead.unary r ∧ ∀x i,r (address x i.val)=f x i

noncomputable def switches {n F C : ℕ} (fine coarse : Fin n→ℕ) := by
  classical exact (List.ofFn (fun t : Fin (C*F)=>[decide (∃v w,key fine coarse F t.val v≠key fine coarse F t.val w ∧
    key fine coarse F (t.val+1) v=key fine coarse F (t.val+1) w)])).flatten

noncomputable def matrices {n F C : ℕ} (fine coarse : Fin n→ℕ) :=
  (List.ofFn (fun t : Fin (C*F+1)=>matrix n (fun v w=>key fine coarse F t.val v=key fine coarse F t.val w))).flatten

axiom write {n F C : Word→ℕ} (fine coarse : (x : Word)→Fin (n x)→ℕ) (hn : Poly id PortRead.unary n)
    (hF : Poly id PortRead.unary F) (hC : Poly id PortRead.unary C) (hf : tableRead fine) (hc : tableRead coarse) :
    Poly id id (fun x=>switches (F:=F x) (C:=C x) (fine x) (coarse x)) ∧
    Poly id id (fun x=>matrices (F:=F x) (C:=C x) (fine x) (coarse x))

end Lax552819.OrderedStage
