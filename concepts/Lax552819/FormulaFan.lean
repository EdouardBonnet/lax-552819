import Lax552819.PortParents

/-!
---
title: Completed and exceptional wires at a formula
type: lemma
---
Each of the $m$ private input pins has a unique incoming wire. At a fixed tick there can be at most 1 unfinished incoming wire in delivery. The gate itself and its at most 2 outgoing wires give at most 4 exceptional contacts in total.
-/

namespace Lax552819.FormulaFan
open Lax552819 PortProgram PortPhysical PortPaths
open scoped Classical
variable {X:Type} {m l v f n:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n)

def children (g:Gate c):Finset (Wire c n):=Finset.univ.image (fun i=>Routes.child g i)

def outputs (g:Gate c):Finset (Wire c n):=Finset.univ.filter (fun e=>(plan c ix).start e=.expr g.val.1)

def waiting (g:Gate c) (start finish:Wire c n→ℕ) (k:ℕ):Finset (Wire c n):=
  (children c g).filter (fun e=>start e≤k ∧ k≤finish e)

inductive Contact (E:Type)
  | gate
  | first (wire:E)
  | last (wire:E)
  deriving DecidableEq

def thin (g:Gate c) (kept:Finset (Wire c n)):=children c g∩kept
noncomputable def extra (g:Gate c) (start finish:Wire c n→ℕ) (k:ℕ):Finset (Contact (Wire c n)):=
  insert .gate (((outputs c ix g).image Contact.first)∪((waiting c g start finish k).image Contact.last))


axiom counts (g:Gate c) (kept:Finset (Wire c n)) (start finish:Wire c n→ℕ) (k:ℕ) (tree:PortParents.TreeEdges c)
    (order:∀e h,(plan c ix).stop e≠(plan c ix).stop h→finish e<start h ∨ finish h<start e):
    (thin c g kept).card≤m ∧ (extra c ix g start finish k).card≤4

axiom covers (g:Gate c) (kept:Finset (Wire c n)) (start finish:Wire c n→ℕ) (k:ℕ) (z:Contact (Wire c n))
    (exposed:∀e,z=.last e→e∈kept ∨ start e≤k ∧ k≤finish e)
    (incidence:z=.gate ∨ (∃e,z=.first e ∧ (plan c ix).start e=.expr g.val.1) ∨
        ∃e,z=.last e ∧ ((plan c ix).stop e=.full (.expr g.val.1) ∨ ∃i,(plan c ix).stop e=.pin g i)):
    (∃e∈thin c g kept,z=.last e) ∨ z∈extra c ix g start finish k
end Lax552819.FormulaFan
