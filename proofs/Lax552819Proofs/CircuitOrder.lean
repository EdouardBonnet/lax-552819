import Lax552819Proofs.GroupProof
import Lax552819Proofs.PowerGap
import Lax552819.TheoremD

namespace Lax552819Proofs.CircuitOrder

open Lax552819 Lax552819.MCP Lax552819.Algorithms Lax552819.GridNormal
open Lax429075.Satisfiability Lax552819Proofs.ListInstance
open Lax552819Proofs.TableWriter Lax552819Proofs.ListTime
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity

theorem both {β γ : ℝ} (B : β < 1/6) (C : γ < 1/2) :
    ∃ A : ℕ, (41 + 6*(A:ℝ))*β < A ∧ (13 + 2*(A:ℝ))*γ < A := by
  have ub : 0 < 1-6*β := by linarith
  have uc : 0 < 1-2*γ := by linarith
  obtain ⟨A,ha⟩ := exists_nat_gt (max (41*β/(1-6*β)) (13*γ/(1-2*γ)))
  have b := (div_lt_iff₀ ub).mp ((le_max_left ..).trans_lt ha)
  have c := (div_lt_iff₀ uc).mp ((le_max_right ..).trans_lt ha)
  exact ⟨A,by linarith,by linarith⟩

def budget (A : ℕ) (x : Bits) := nvars x * (nvars x)^A

theorem pos (A : ℕ) (x : Bits) : 0 < budget A x := by
  have := large x
  unfold budget
  positivity

theorem short (A : ℕ) (x : Bits) {D : Circuit}
    (bounds : Lax552819.Grouped.Bounds D (nvars x) (budget A x) (x ∈ SAT)) :
    D.size ≤ nvars x^(41+6*A) ∧ D.inputs ≤ nvars x^(13+2*A) := by
  constructor
  · refine bounds.size.trans ?_
    calc
      _ ≤ (nvars x)^28 * (nvars x)^7 * (budget A x)^6 := by have := large x; gcongr
      _ = _ := by unfold budget; rw [pow_add,pow_mul,mul_pow]; ring
  · refine bounds.inputs.trans ?_
    calc
      _ ≤ (nvars x)^8 * (nvars x)^3 * (budget A x)^2 := by have := large x; gcongr
      _ = _ := by unfold budget; rw [pow_add,pow_mul,mul_pow]; ring

theorem feasible (C : Circuit) : ∃ X, C.Accepts X := by
  refine ⟨fun _ => Finset.univ,fun _ => True,?_,trivial⟩
  have every (w : C.Variable) : C.value (fun _ => Finset.univ) (fun _ => True) w := by
    cases w <;> simp [Circuit.value]
  intro g
  refine iff_of_true trivial ?_
  split
  · obtain ⟨e,h⟩ := C.incoming g
    exact ⟨e,h,every _⟩
  · exact fun _ _ => every _

theorem many (A : ℕ) (x : Bits) {D : Circuit}
    (b : Lax552819.Grouped.Bounds D (nvars x) (budget A x) (x ∈ SAT))
    (hx : x ∉ SAT) {X : D.Choice} (h : D.Accepts X) :
    ((nvars x^A:ℕ) : ℝ) * D.lists < (D.cost X : ℝ) := by
  have more := (b.unsat hx X h).2
  have eq : D.arity * budget A x = nvars x ^ A * D.lists := by
    rw [b.count]
    unfold budget
    ring
  rw [eq] at more
  exact_mod_cast more

/--
---
conclusion: Lax552819.TheoremD.circuit_gap
---
Use the list construction with $p=m t$ and $t=m^A$. The cost threshold
is $m q$. Above it, the gap $t$ dominates both powers by a fixed choice
of $A$. Polynomial composition carries the SAT reduction to every language
in NP.
-/
theorem circuit_gap (β γ : ℝ) (b : 0 < β) (B : β < 1/6) (c : 0 < γ) (C : γ < 1/2) :
    TheoremD.Gap β γ := by
  obtain ⟨A,ha,hc⟩ := both B C
  obtain ⟨D,_,poly,spec⟩ := Lax552819.Grouped.grouped (budget A) (pos A)
    (Grouped.timing.mp (ntime.mul (fixed_power ntime A)))
  intro L hL
  obtain ⟨f,hf,red⟩ := Lax429075.SATHard.hardness L hL
  refine ⟨D ∘ f, Lax434930Proofs.PolynomialComposition.comp hf.some poly.some,?_⟩
  intro x
  have bnd := spec (f x)
  refine ⟨feasible _,?_,?_⟩
  · intro h
    obtain ⟨X,pass,c⟩ := bnd.sat ((red x).mp h)
    exact ⟨X,pass,by simp [Circuit.cost,c]⟩
  intro h X pass
  have no := many A (f x) bnd (mt (red x).mpr h) pass
  have h₁ := power_gap (A:=A) (large (f x)) (short A (f x) bnd).1 b (by push_cast; exact ha)
  have h₂ := power_gap (A:=A) (large (f x)) (short A (f x) bnd).2 c (by push_cast; exact hc)
  exact ⟨(mul_le_mul_of_nonneg_right h₁.le (Nat.cast_nonneg _)).trans_lt no,
    (mul_le_mul_of_nonneg_right h₂.le (Nat.cast_nonneg _)).trans_lt no⟩

end Lax552819Proofs.CircuitOrder
