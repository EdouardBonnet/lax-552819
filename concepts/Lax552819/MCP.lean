import Lax552819.Algorithms
import Mathlib.Algebra.BigOperators.Fin

/-!
---
title: Monotone circuits with grouped inputs
type: definition
---
A circuit uses only AND and OR. Each input is a single Boolean variable.
The partition into lists is additional structure on the variables. The
cost of an assignment is the number of input bits set to 1. Shared gates
are counted once and each wire is counted separately.
-/

namespace Lax552819.MCP
open Lax429075.Encoding Lax434930.PolynomialTime

abbrev Input (l w : ℕ) := Fin l × Fin w

structure Circuit where
  lists : ℕ
  arity : ℕ
  gates : ℕ
  wires : ℕ
  nonempty : 0 < lists
  positive : 0 < arity
  output : Fin gates
  isOr : Fin gates → Bool
  source : Fin wires → (Input lists arity ⊕ Fin gates)
  target : Fin wires → Fin gates
  incoming : Function.Surjective target
  acyclic : ∃ rank : Fin gates → ℕ, ∀ e g, source e = .inr g → rank g < rank (target e)

namespace Circuit

abbrev I (C : Circuit) := Input C.lists C.arity
abbrev G (C : Circuit) := Fin C.gates
abbrev E (C : Circuit) := Fin C.wires
abbrev Variable (C : Circuit) := C.I ⊕ C.G
abbrev Choice (C : Circuit) := Fin C.lists → Finset (Fin C.arity)
def inputs (C : Circuit) := C.lists * C.arity
def size (C : Circuit) := C.inputs + C.gates + C.wires

variable (C : Circuit)
def value (X : C.Choice) (f : C.G → Prop) : C.Variable → Prop
  | .inl a => a.2 ∈ X a.1
  | .inr g => f g

def Evaluates (X : C.Choice) (f : C.G → Prop) := ∀ g, f g ↔
  if C.isOr g then ∃ e, C.target e = g ∧ C.value X f (C.source e)
  else ∀ e, C.target e = g → C.value X f (C.source e)

def Accepts (X : C.Choice) := ∃ f, C.Evaluates X f ∧ f C.output

def cost (X : C.Choice) := ∑ i, (X i).card

def number : C.Variable → ℕ
  | .inl a => (finProdFinEquiv a).val
  | .inr g => C.inputs + g.val

def bits : Word :=
  encodeNat C.lists ++ encodeNat C.arity ++ encodeNat C.gates ++ encodeNat C.wires ++
  encodeNat C.output.val ++ (List.ofFn fun g => [C.isOr g]).flatten ++
  (List.ofFn fun e => encodeNat (C.number (C.source e)) ++ encodeNat (C.target e).val).flatten

end Circuit
end Lax552819.MCP
