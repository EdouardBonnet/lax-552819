import Lax552819.WireNetwork

/-!
---
title: The state graph and its marker vertices
type: definition
---
A state consists of 2 nonzero binary words of length $m$. The first
word also assigns the state a type in $\{0,1\}\times[m]$. An arc tests
1 bit at the next site. At a raw input the guard reads the first word
and the markers of its list read the second. Each numbering preserves
all edges and nonedges.
-/

namespace Lax552819.StateModel
open Lax552819.MCP Lax552819.Widths Lax552819.WireNetwork
variable {C : Circuit} {s m y : ℕ}

abbrev J (m : ℕ) := Bool × Fin m
abbrev Label (m y : ℕ) := J m × Fin y
abbrev State (m y : ℕ) := Label m y × Label m y

def side (m y : ℕ) := 2*m*y

structure Scale (m y : ℕ) : Prop where
  types : 2 ≤ m
  rows : 0 < y
  room : side m y < 2^m

def place (a : Label m y) : Fin (side m y) :=
  finProdFinEquiv (finProdFinEquiv (finTwoEquiv.symm a.1.1, a.1.2), a.2)
def bit (a : Label m y) (j : Fin m) := ((place a).val+1).testBit j.val

def field (a : State m y) (b : Bool) := if b then a.1 else a.2

def slot (a : State m y) := a.1.1

def raw : Site C s → Option C.I
  | .core (.raw i) => some i
  | _ => none

def reads (d : Seg C s) (j : J m) (a : State m y) : Bool :=
  bit (field a (if (raw (head d)).isSome then true else (face d).getD j.1)) j.2

inductive Vertex (C : Circuit) (s m y : ℕ)
  | node (u : Site C s) (a : State m y)
  | pin (l : Fin C.lists) (j : Fin m)
  deriving DecidableEq, Fintype

open Vertex

noncomputable def relation : Vertex C s m y → Vertex C s m y → Prop
  | .node u a,.node v b => ∃ d, tail d = u ∧ head d = v ∧ reads d (slot a) b = true
  | .pin l j,.node v b => ∃ i, raw v = some i ∧ i.1 = l ∧ bit b.2 j = true
  | _,_ => False

noncomputable def graph (C : Circuit) (s m y : ℕ) : SimpleGraph (Vertex C s m y) :=
  SimpleGraph.fromRel relation


/-- The same graph after numbering the vertices. -/
def Named (C : Circuit) (s m y : ℕ) (G : Graph) :=
  ∃ f : Vertex C s m y ≃ Fin G.n, ∀ v w, G.edges.Adj (f v) (f w) ↔ (graph C s m y).Adj v w

def Thin (X : C.Choice) := ∀ i, (X i).card ≤ 1

def cap (C : Circuit) (m y : ℕ) := 2*m*side m y + C.arity + m + 1
def coefficient (r : ℕ) := 1+5 * ∑ j ∈ Finset.range (r+1), (14:ℕ)^j
def radiusLimit (C : Circuit) (r m y : ℕ) := coefficient r * cap C m y
def budget (C : Circuit) (m M : ℕ) := C.arity + m + M + 20

end Lax552819.StateModel
