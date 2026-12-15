import Lax552819.WireOrder
import Mathlib.Tactic.DeriveFintype

/-!
---
title: The bounded-degree network of a monotone circuit
type: definition
---
Copy chains distribute a value. Join chains compute partial ANDs or ORs,
and a chain of guards leads back from the output to the raw inputs.
Every link is subdivided by $s$ private sites. At an OR gate the final
segment of each incoming link specifies which half of a state it tests.
-/

namespace Lax552819.WireNetwork
open Lax552819.MCP Lax552819.WireOrder

inductive Core (C : Circuit)
  | raw (i : C.I)
  | base (v : C.Variable)
  | fan (e : C.E)
  | join (e : C.E)
  | guard (i : C.I)
  deriving DecidableEq, Fintype

inductive Link (C : Circuit)
  | exit (i : C.I)
  | back (i : C.I)
  | watch (i : C.I)
  | copy (e : C.E)
  | pick (e : C.E)
  | carry (e : C.E)
  | result (g : C.G)
  deriving DecidableEq, Fintype

variable {C : Circuit}
open Core

def root (C : Circuit) : Core C := .base (.inr C.output)

noncomputable def copySrc (e : C.E) : Core C :=
  ((distribute C).prev e).elim (.base (C.source e)) .fan

noncomputable def carrySrc (e : C.E) : Core C :=
  ((combine C).prev e).elim (.fan e) .join

noncomputable def watchSrc (i : C.I) : Core C :=
  ((protect C).prev i).elim (root C) .guard

noncomputable def src : Link C → Core C
  | .exit i => .raw i
  | .back i => .guard i
  | .watch i => watchSrc i
  | .copy e => copySrc e
  | .pick e => .fan e
  | .carry e => carrySrc e
  | .result g => .join (finalWire C g)

def dst : Link C → Core C
  | .exit i => .base (.inl i)
  | .back i => .raw i
  | .watch i => .guard i
  | .copy e => .fan e
  | .pick e | .carry e => .join e
  | .result g => .base (.inr g)

/-- A mask fixes the half tested by this predecessor. -/
def mask : Link C → Option Bool
  | .pick e => if C.isOr (C.target e) then some false else none
  | .carry e => if C.isOr (C.target e) then some true else none
  | _ => none

variable {s : ℕ}

inductive Site (C : Circuit) (s : ℕ)
  | core (u : Core C)
  | strand (a : Link C) (j : Fin s)
  deriving DecidableEq, Fintype

open Site
abbrev Seg (C : Circuit) (s : ℕ) := Link C × Fin (s+1)

noncomputable def tail (d : Seg C s) : Site C s :=
  if h : d.2.val = 0 then .core (src d.1) else .strand d.1 ⟨d.2.val-1,by omega⟩

def head (d : Seg C s) : Site C s :=
  if h : d.2.val < s then .strand d.1 ⟨d.2.val,h⟩ else .core (dst d.1)

def face (d : Seg C s) : Option Bool := if d.2.val < s then none else mask d.1

def inputSite (s : ℕ) (i : C.I) : Site C s := .core (.raw i)

end Lax552819.WireNetwork
