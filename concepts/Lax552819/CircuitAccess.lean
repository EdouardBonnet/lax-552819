import Lax552819.MCP

/-!
---
title: Polynomial-time access to a circuit
type: definition
---
The reduction can write a circuit and also compute its dimensions,
the type of a specified gate and both endpoints of a specified wire.
All indices use unary notation.
-/

namespace Lax552819.CircuitAccess
open Lax552819.MCP Lax552819.Algorithms Lax434930.PolynomialTime

def Time (f : Word → ℕ) := Poly id id (fun x => List.replicate (f x) true)

structure Regular (C : Word → Circuit) : Prop where
  lists : Time fun z => (C z).lists
  arity : Time fun z => (C z).arity
  gates : Time fun z => (C z).gates
  wires : Time fun z => (C z).wires
  out : Time fun z => (C z).output.val
  kind : ∀ {x : Word → Word} {g : (z : Word) → (C (x z)).G}, Poly id id x →
    Time (fun z => (g z).val) → Poly id id (fun z => [(C (x z)).isOr (g z)])
  source : ∀ {x : Word → Word} {e : (z : Word) → (C (x z)).E}, Poly id id x →
    Time (fun z => (e z).val) → Time fun z => (C (x z)).number ((C (x z)).source (e z))
  target : ∀ {x : Word → Word} {e : (z : Word) → (C (x z)).E}, Poly id id x →
    Time (fun z => (e z).val) → Time fun z => ((C (x z)).target (e z)).val

end Lax552819.CircuitAccess
