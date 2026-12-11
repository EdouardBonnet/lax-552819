import Lax552819.PortPaths
import Lax552819.PortTrees

/-!
---
title: Routing literal occurrences, formula roots and private guards
type: lemma
---
A chain for each atom delivers its occurrences. The collector requires both the preceding collector and the next formula root. A separate chain distributes the output to the guard entry assigned to each label.
-/

set_option synthInstance.maxSize 1024

namespace Lax552819.PortProgram
open Widths PortCircuit PortPhysical PortPaths PortTrees

variable {X : Type} {m l v f n q N : ℕ}
abbrev Atom (X : Type) (l : ℕ) := X×Fin l
structure Program (X : Type) (m l v f : ℕ) where
  op : Fin v→Op m (Atom X l) (Fin v)
  root : Fin f→Fin v

abbrev Leaf (c : Program X m l v f) := {s : Fin v × Atom X l // c.op s.1=.atom s.2}
abbrev Gate (c : Program X m l v f) := {s : Fin v × (Fin m→Fin v) // c.op s.1=.node s.2}

inductive SignalName (X : Type) (l v f n : ℕ)
  | raw (a : Atom X l)
  | copy (a : Atom X l) (i : Fin (v+1))
  | expr (j : Fin v)
  | collect (i : Fin (f+1))
  | output
  | send (i : Fin (n+1))
  | entry (a : Atom X l)
  deriving Fintype,DecidableEq

inductive Routes (A L B : Type) (m v f n : ℕ)
  | raw (a : A)
  | copy (a : A) (i : Fin v)
  | leaf (j : L)
  | child (j : B) (i : Fin m)
  | prev (i : Fin f)
  | term (i : Fin f)
  | last | distribute
  | next (i : Fin n)
  | entry (a : A)
  | guard (a : A)
  deriving Fintype,DecidableEq

abbrev Wire (c : Program X m l v f) (n : ℕ) := Routes (Atom X l) (Leaf c) (Gate c) m v f n

def start (c : Program X m l v f) (ix : Atom X l ≃ Fin n) : Wire c n → SignalName X l v f n
  | .raw a => .raw a
  | .copy a i => .copy a i.castSucc
  | .leaf ⟨(j,a),_⟩ => .copy a j.castSucc
  | .child j i => .expr (j.val.2 i)
  | .prev i => .collect i.castSucc
  | .term i => .expr (c.root i)
  | .last => .collect (Fin.last f)
  | .distribute => .output
  | .next i => .send i.castSucc
  | .entry a => .send (ix a).castSucc
  | .guard a => .entry a

def plan (c : Program X m l v f) (ix : Atom X l ≃ Fin n) : Plan (SignalName X l v f n) X (Gate c) (Wire c n) m l where
  start := start c ix
  stop
    | .raw a => .full (.copy a 0)
    | .copy a i => .full (.copy a i.succ)
    | .leaf j => .full (.expr j.val.1)
    | .child j i => .pin j i
    | .prev i | .term i => .full (.collect i.succ)
    | .last => .full .output
    | .distribute => .full (.send 0)
    | .next i => .full (.send i.succ)
    | .entry a => .full (.entry a)
    | .guard (x,b) => .guard x b
  formulaOut j := .expr j.val.1
  rawOut x b := .raw (x,b)

variable (c : Program X m l v f) (ix : Atom X l≃Fin n) (hm : 0<m) (d : ℕ)
abbrev V (c : Program X m l v f) (n d q : ℕ) := PortPaths.V (S:=SignalName X l v f n) (X:=X) (J:=Gate c) (E:=Wire c n) (m:=m) (l:=l) (q:=q) d
variable (num : V c n d q ≃ Fin N)
def signal (s : SignalName X l v f n) := line (plan c ix) hm d num (.full s)

axiom leaf (j : Fin v) (a : Atom X l) (u : c.op j=.atom a) :
    Relation.TransGen Feeds (signal c ix hm d num (.raw a)) (signal c ix hm d num (.expr j))

axiom node (j : Fin v) (ch : Fin m→Fin v) (e : c.op j=.node ch) :
    ∃ pins : Fin m→Port (graph (net (plan c ix) hm d) num) q,
      (∀i,Relation.TransGen Feeds (signal c ix hm d num (.expr (ch i))) (fun _=>pins i)) ∧
      Feeds pins (signal c ix hm d num (.expr j))

axiom collector (j : Fin f) : Relation.TransGen Feeds (signal c ix hm d num (.expr (c.root j)))
    (signal c ix hm d num .output)

axiom guards (a : Atom X l) : Relation.TransGen Feeds (signal c ix hm d num .output)
    (line (plan c ix) hm d num (fun _=>.guard a.1 a.2))

end Lax552819.PortProgram
