import Lax552819.PortCircuit
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.DeriveFintype

/-!
---
title: Numbered physical vertices of a port network
type: lemma
---
Ports, ordinary banks, coordinates and raw banks have disjoint vertex names.
A target group consists of up to 32 consecutive ports. The edge relation
uses threshold indices on these targets and the indicated word bit on
each input. An unused ordinary target group has no edges.
-/

namespace Lax552819.PortPhysical

open Widths PortEvents PortCircuit

def groups (m : ℕ) := (m+31)/32

def groupOf {m a : ℕ} (bound : a≤m) (i : Fin a) : Fin (groups m) := ⟨i.val/32, by
  have := i.isLt
  unfold groups
  omega⟩

structure Net (P X E : Type) (m l : ℕ) where
  arity : E → ℕ
  bound : ∀ e, arity e ≤ m
  input : E → Fin m → P
  target : (e : E) → Fin (arity e) → P
  inputInj : ∀ e, Function.Injective (input e)
  targetInj : ∀ e, Function.Injective (target e)
  disjoint : ∀ e i j, input e i ≠ target e j
  source : X → Fin l → Fin m → P
  guard : X → Fin l → P
  sourceInj : ∀ x b, Function.Injective (source x b)
  guardInj : ∀ x, Function.Injective (guard x)
  separate : ∀ x b i c, source x b i ≠ guard x c

inductive Vertex (P X E : Type) (m q l : ℕ)
  | state (port : P) (u : Fin q)
  | bank (e : E) (group : Fin (groups m)) (j : Fin q) (w : Bits m)
  | coordinate (x : X) (i : Fin m)
  | raw (x : X) (b : Fin l) (j : Fin (groups m*q)) (w : Bits m)
  | spare
  deriving DecidableEq, Fintype

def relation {P X E : Type} {m q l : ℕ} (d : Net P X E m l) :
    Vertex P X E m q l → Vertex P X E m q l → Prop
  | .bank e g j w, .state p u =>
    ((∃ t, groupOf (d.bound e) t=g) ∧ ∃ i,p=d.input e i ∧ w i=true) ∨
      ∃ t,p=d.target e t ∧ groupOf (d.bound e) t=g ∧ j≤u
  | .raw x b j _, .state p u =>
    p=d.guard x b ∨ ∃ i,p=d.source x b i ∧
      finProdFinEquiv.symm j = (groupOf le_rfl i,(finProdFinEquiv.symm j).2) ∧ (finProdFinEquiv.symm j).2≤u
  | .raw x _ _ w, .coordinate y i => x=y ∧ w i=true
  | _,_ => False

def graph {P X E : Type} {m q l N : ℕ} (d : Net P X E m l) (num : Vertex P X E m q l ≃ Fin N) : Graph :=
  ⟨N,(num .spare).isLt.bot_lt,(SimpleGraph.fromRel (relation d)).comap num.symm⟩

def port {P X E : Type} {m q l N : ℕ} {d : Net P X E m l} (num : Vertex P X E m q l ≃ Fin N)
    (p : P) : Port (graph d num) q := fun u => num (.state p u)

variable {P X E : Type} {m q l N : ℕ} (d : Net P X E m l) (num : Vertex P X E m q l ≃ Fin N)

axiom connection (e : E) (t : Fin (d.arity e)) : ∃ c : Connection (graph d num) m q,
    c.target = port num (d.target e t) ∧ ∀ i, c.input i = port num (d.input e i)

axiom raw (x : X) : ∃ v : RawVariable (graph d num) m q l (groups m*q),
    (∀ b, v.guard b = port num (d.guard x b)) ∧
    ∀ b, Nonempty (RawLink v b fun i => port num (d.source x b i))

end Lax552819.PortPhysical
