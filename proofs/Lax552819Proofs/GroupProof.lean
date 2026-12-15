import Lax552819.Grouped
import Lax552819Proofs.ListInstance

namespace Lax552819Proofs.Grouped
open Lax552819 Lax552819.MCP Lax552819.CircuitAccess Lax552819.GridNormal
open Lax552819.Algorithms Lax434930.PolynomialTime Lax429075.Satisfiability
open Lax552819Proofs.TableWriter Lax552819Proofs.ListTime Lax552819Proofs.ListInstance
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity

theorem fp_iff {x : Bits → Bits} : x ∈ FP ↔ Poly id id x :=
  ⟨fun h => Writes.poly ⟨_,h,fun _ => rfl⟩,fun h => (Writes.ofPoly h).fp⟩

theorem timing {f : Bits → ℕ} : UnaryFn f ↔ Time f := fp_iff

theorem regular {C : Bits → Circuit} : CircuitWriter.Print C ↔ Regular C := by
  constructor
  · intro h
    refine ⟨timing.mp h.lists,timing.mp h.arity,timing.mp h.gates,timing.mp h.wires,
      timing.mp h.out,?_,?_,?_⟩
    · intro x g hx hg
      exact fp_iff.mp (CircuitWriter.emitBit (h.isOr (fp_iff.mpr hx) (timing.mpr hg)))
    · intro x e hx he
      exact timing.mp (h.src (fp_iff.mpr hx) (timing.mpr he))
    · intro x e hx he
      exact timing.mp (h.dst (fp_iff.mpr hx) (timing.mpr he))
  · intro h
    refine ⟨timing.mpr h.lists,timing.mpr h.arity,timing.mpr h.gates,timing.mpr h.wires,
      timing.mpr h.out,?_,?_,?_⟩
    · intro x g hx hg
      exact FPPred.of_flag (fp_iff.mpr (h.kind (fp_iff.mp hx) (timing.mp hg)))
    · intro x e hx he
      exact timing.mpr (h.source (fp_iff.mp hx) (timing.mp he))
    · intro x e hx he
      exact timing.mpr (h.target (fp_iff.mp hx) (timing.mp he))

/--
---
conclusion: Lax552819.Grouped.grouped
---
Evaluate each prefix over 2 prime fields. A collision count bounds the
number of surviving prefixes when the lists are short. A common hash
separates every extension at every stage. At this hash the monotone table
recovers a satisfying assignment. Counting the total number of entries
gives the second bound by summing over a single prefix length.
-/
theorem grouped (p : Word → ℕ) (hp : ∀ x, 0 < p x) (time : Time p) :
    ∃ C : Word → Circuit, Regular C ∧ Poly id Circuit.bits C ∧
      ∀ x, Lax552819.Grouped.Bounds (C x) (nvars x) (p x) (x ∈ SAT) := by
  have h := timing.mpr time
  refine ⟨family p hp,regular.mp (printed p hp h),word p hp h,fun x => ?_⟩
  exact ⟨arity p hp x,lists p hp x,number p hp x,order p hp x,
    sat p hp x,fun no _ pass => unsat p hp x no pass⟩

end Lax552819Proofs.Grouped
