import Lax552819.Algorithms
import Lax429075.SATHard
import Lax434930.BasicProperties
import Lax434930Proofs.PolynomialComposition
import Mathlib.Tactic

namespace Lax552819Proofs.Complexity

open Lax552819.Widths Lax552819.Algorithms Lax434930.PolynomialTime
open Lax434930.NondeterministicPolynomialTime Lax429075.Satisfiability Turing Polynomial

private theorem comp {X Y Z : Type} {a : X → Word} {b : Y → Word} {c : Z → Word}
    {f : X → Y} {g : Y → Z} (hf : Poly a b f) (hg : Poly b c g) : Poly a c (g ∘ f) :=
  Lax434930Proofs.PolynomialComposition.comp hf.some hg.some

theorem hard_of_SAT {p : Parameter} {cap : ℕ} {yes no : Graph → Prop}
    (h : Reduces SAT p cap yes no) : Hard p cap yes no := by
  obtain ⟨f, hf⟩ := h
  intro L hL
  obtain ⟨g, hg, eq⟩ := Lax429075.SATHard.hardness L hL
  refine ⟨{ graph := f.graph ∘ g, sequence := fun x => f.sequence (g x)
            writeGraph := comp hg f.writeGraph, writeSequence := comp hg f.writeSequence
            writeQuery := fun t => comp hg (f.writeQuery t) }, ?_⟩
  intro x
  exact ⟨(hf _).1, fun hx => (hf _).2.1 ((eq x).mp hx),
    fun hx => (hf _).2.2 (fun hmem => hx ((eq x).mpr hmem))⟩

theorem collapse (hSAT : SAT ∈ P) : P = NP := by
  apply Set.Subset.antisymm Lax434930.BasicProperties.P_subset_NP
  intro L hL
  obtain ⟨f, hf, hred⟩ := Lax429075.SATHard.hardness L hL
  obtain ⟨g, hg, hm⟩ := hSAT
  exact ⟨g ∘ f, fun x => (hg _).trans (hred x).symm, comp hf hm⟩

/--
---
conclusion: Lax552819.Algorithms.on_bounded_optimum
---
Take the maxima of the coefficient and exponent of the XP clock over
$0,\ldots,B$. The original machine then works within a single polynomial
on both sides of the promise.
-/
theorem on_bounded_optimum {X : Type} {p : Parameter} (s : Solver p) (hs : XPSolver s)
    (q : X → Request) (B : ℕ) (hb : ∀ x, optimum p (q x).graph ≤ B) :
    Poly (fun x => (q x).bits) id fun x => answer s (q x) := by
  obtain ⟨u, v, _, _, M, runs⟩ := hs
  let U := (Finset.range (B+1)).sup u
  let V := (Finset.range (B+1)).sup v
  refine ⟨{ toTM2ComputableAux := M, time := C U * (Polynomial.X+1)^V, outputsFun := ?_ }⟩
  intro x
  let run := (runs (q x)).some
  refine { run with steps_le_m := run.steps_le_m.trans ?_ }
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
  have hmem : optimum p (q x).graph ∈ Finset.range (B+1) := Finset.mem_range.mpr (by have := hb x; omega)
  exact Nat.mul_le_mul (Finset.le_sup hmem) (Nat.pow_le_pow_right (by omega) (Finset.le_sup hmem))

/-- Read the comparison branch after a polynomial-time graph reduction. -/
theorem decide_reduction {L : Language} {p : Parameter} (s : Solver p)
    (graph : Word → Graph) (t : Word → ℕ)
    (write : Poly id Request.bits fun x => ⟨graph x, some (t x)⟩)
    (run : Poly (fun x => (Request.mk (graph x) (some (t x))).bits) id
      fun x => answer s ⟨graph x, some (t x)⟩)
    (correct : ∀ x, width p (s (graph x)) ≤ t x ↔ x ∈ L) : L ∈ P := by
  let key := fun x => (Request.mk (graph x) (some (t x))).bits
  let f := fun x => decide (width p (s (graph x)) ≤ t x)
  let copy : TM2ComputableInPolyTime id key id :=
    { write.some with outputsFun := write.some.outputsFun }
  let test : TM2ComputableInPolyTime key Computability.encodeBool f :=
    { run.some with outputsFun := run.some.outputsFun }
  exact ⟨f, fun x => decide_eq_true_iff.trans (correct x),
    Lax434930Proofs.PolynomialComposition.comp copy test⟩

theorem polynomial_run {p : Parameter} {s : Solver p} (hs : PolynomialSolver s)
    (q : Word → Request) : Poly (fun x => (q x).bits) id fun x => answer s (q x) :=
  ⟨{ hs.some with outputsFun := fun x => hs.some.outputsFun (q x) }⟩

end Lax552819Proofs.Complexity
