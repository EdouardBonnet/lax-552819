import Lax552819.Widths
import Lax434930.NondeterministicPolynomialTime
import Mathlib.Computability.Partrec
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
---
title: Polynomial reductions and XP width approximation
type: definition
---
A reduction writes both its graph and its coarse certificate in polynomial time.
An approximation returns a valid sequence. The same deterministic machine can
also be queried whether the width of that sequence is at most a given integer.
The XP clock is $u(d)(N+1)^{v(d)}$, where $N$ is the input length, $d$ is the
true optimum, and both clock functions are computable. No bound on the optimum
is passed to the algorithm. Threshold queries compare against its actual output.
-/

namespace Lax552819.Algorithms

open Widths Lax434930.PolynomialTime Lax434930.NondeterministicPolynomialTime Lax429075.Encoding

abbrev Poly {X Y : Type} (input : X → Word) (output : Y → Word) (f : X → Y) :=
  Nonempty (Turing.TM2ComputableInPolyTime input output f)

structure Request where
  graph : Graph
  cutoff : Option ℕ

noncomputable def Request.bits (q : Request) : Word :=
  match q.cutoff with
  | none => false :: q.graph.bits
  | some t => true :: (encodeNat t ++ q.graph.bits)

abbrev Solver (p : Parameter) := (G : Graph) → Certificate p G

noncomputable def answer {p : Parameter} (s : Solver p) (q : Request) : Word :=
  match q.cutoff with
  | none => certificateBits p (s q.graph)
  | some t => Computability.encodeBool (decide (width p (s q.graph) ≤ t))

def PolynomialSolver {p : Parameter} (s : Solver p) : Prop := Poly Request.bits id (answer s)

def XPSolver {p : Parameter} (s : Solver p) : Prop :=
  ∃ u v : ℕ → ℕ, Computable u ∧ Computable v ∧
    ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ q : Request,
      Nonempty (Turing.TM2OutputsInTime M.tm (q.bits.map M.inputAlphabet.invFun)
        (some ((answer s q).map M.outputAlphabet.invFun))
        (u (optimum p q.graph) * (q.bits.length + 1) ^ v (optimum p q.graph)))

/-- A polynomial graph writer, also usable with any fixed threshold prefix. -/
structure Family (p : Parameter) where
  graph : Word → Graph
  sequence : (x : Word) → Certificate p (graph x)
  writeGraph : Poly id Graph.bits graph
  writeSequence : Poly id id fun x => certificateBits p (sequence x)
  writeQuery : ∀ t : ℕ, Poly id Request.bits fun x => ⟨graph x, some t⟩

/-- The bound on the supplied sequence applies to every output of the reduction. -/
def Reduces (L : Language) (p : Parameter) (cap : ℕ) (yes no : Graph → Prop) : Prop :=
  ∃ f : Family p, ∀ x, width p (f.sequence x) ≤ cap ∧
    (x ∈ L → yes (f.graph x)) ∧ (x ∉ L → no (f.graph x))

def Hard (p : Parameter) (cap : ℕ) (yes no : Graph → Prop) : Prop :=
  ∀ L : Language, L ∈ NP → Reduces L p cap yes no

/-- A ratio bounded by every exponential of base greater than 1 eventually. -/
def Subexponential (ratio : ℕ → ℝ) : Prop :=
  ∀ b : ℝ, 1 < b → ∀ᶠ d : ℕ in Filter.atTop, ratio d ≤ b ^ d

/-- Restricting the same XP machine to inputs of bounded optimum gives a polynomial clock. -/
axiom on_bounded_optimum {X : Type} {p : Parameter} (s : Solver p) (hs : XPSolver s)
    (q : X → Request) (B : ℕ) (hb : ∀ x, optimum p (q x).graph ≤ B) :
    Poly (fun x => (q x).bits) id fun x => answer s (q x)

end Lax552819.Algorithms
