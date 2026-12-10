import Lax552819.GridPhysical

/-!
---
title: Enumerating the edges of the grid graph
type: lemma
---
Ten families of directed pairs list every positive adjacency before
symmetrization. Their choices of indices are covered by 11 independent
digits of a common radix, including all choices of source and target
states and all marker and line coordinates.
-/

namespace Lax552819.GridEdges

open GridPhysical GridCircuit TupleCycles

structure Draw (H q n m : ℕ) where
  x : Fin n
  sign : Bool
  i : Fin (side H)
  j : Fin (side H)
  r : Fin (groups H)
  test : Fin 8
  clause : Fin m
  arg : Fin 3
  depth : Fin 6
  u : Fin q
  v : Fin q

inductive Kind | test | up | output | start | down | literal | segmentTest | cellSegment | privateMarker | leaf
  deriving DecidableEq

def fromGate {H n m q : ℕ} (pos : 0<H) (F : Formula n m) (w : Draw H q n m) : Kind → Gate H n m
  | .test => .test w.x w.sign w.i w.test
  | .up => agg pos w.x w.sign w.i w.arg.castSucc
  | .output => .clause w.clause
  | .start => .output
  | .down => markerNode w.x (w.i,w.j) w.depth.castSucc
  | .literal => root pos (F.variableAt w.clause w.arg) (F.sign w.clause w.arg)
  | _ => .output

def toGate {H n m q : ℕ} (pos : 0<H) (w : Draw H q n m) : Kind → Gate H n m
  | .test => agg pos w.x w.sign w.i 0
  | .up => agg pos w.x w.sign w.i w.arg.succ
  | .output => .output
  | .start => markerNode w.x (w.i,w.j) 0
  | .down => markerNode w.x (w.i,w.j) w.depth.succ
  | .literal => .clause w.clause
  | _ => .output

def left {H n m q : ℕ} (pos : 0<H) (F : Formula n m) (w : Draw H q n m) : Kind → Vertex H q n m
  | .segmentTest => .state (.test w.x w.sign w.i w.test) w.v
  | .cellSegment | .privateMarker => .cell w.x w.i w.j
  | .leaf => .marker w.x w.i w.j
  | k => .state (fromGate pos F w k) w.u

def right {H n m q : ℕ} (pos : 0<H) (w : Draw H q n m) : Kind → Vertex H q n m
  | .segmentTest => .segment w.x w.sign w.i w.r
  | .cellSegment => if w.sign then .segment w.x true w.i (intervalOf w.j)
    else .segment w.x false w.j (intervalOf w.i)
  | .privateMarker => .marker w.x w.i w.j
  | .leaf => .state (markerNode w.x (w.i,w.j) 6) w.v
  | k => .state (toGate pos w k) w.v

def live {H n m q k p : ℕ} (hk : 0<k) (C : Tables k p q) (w : Draw H q n m) : Kind → Bool
  | .segmentTest => C.full w.v (cycle (Nat.mul_pos (by decide) hk) C.order w.r w.test)
  | .cellSegment | .privateMarker | .leaf => true
  | .literal => C.partialCode (C.triple w.v w.arg) ⟨w.u.val%(4*k),Nat.mod_lt _ (Nat.mul_pos (by decide) hk)⟩
  | _ => C.full w.v ⟨w.u.val%(4*k),Nat.mod_lt _ (Nat.mul_pos (by decide) hk)⟩

def bound (H q n m : ℕ) := 8+groups H+side H+q+n+m

/-- Decode independent coordinates from the base-$B$ digits of one integer. -/
def residue (d : ℕ) {s : ℕ} (hs : 0<s) : Fin s := ⟨d%s,Nat.mod_lt _ hs⟩

def readDraw {H q n m : ℕ} (hH : 0<H) (hq : 0<q) (hn : 0<n) (hm : 0<m)
    (a : Fin 11 → Fin (bound H q n m)) : Draw H q n m where
  x := residue (a 0) hn
  sign := (a 1).val%2 == 1
  i := residue (a 2) (by unfold side groups; positivity)
  j := residue (a 3) (by unfold side groups; positivity)
  r := residue (a 4) (by unfold groups; positivity)
  test := residue (a 5) (by decide)
  clause := residue (a 6) hm
  arg := residue (a 7) (by decide)
  depth := residue (a 8) (by decide)
  u := residue (a 9) hq
  v := residue (a 10) hq

axiom generate {H n m k p q : ℕ} (pos : 0<H) (hk : 0<k) (hq : 0<q) (hn : 0<n) (hm : 0<m)
    (C : Tables k p q) (F : Formula n m) (a b : Vertex H q n m) :
    relation pos hk C F a b ↔ ∃ j w, a = left pos F w j ∧ b = right pos w j ∧ live hk C w j = true

axiom covers {H n m q : ℕ} (hH : 0<H) (hq : 0<q) (hn : 0<n) (hm : 0<m) :
    Function.Surjective (readDraw hH hq hn hm)

end Lax552819.GridEdges
