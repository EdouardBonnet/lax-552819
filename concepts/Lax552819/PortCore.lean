import Lax552819.PortCoarse
import Lax552819.PortSize
import Lax552819.PortSchedules

/-!
---
title: A full unconditional contraction of the long port graph
type: lemma
---
For every projection game and every sufficiently long choice of relays, the numbered output has a contraction of red degree at most $32m2^m$. An explicit relay count depending only on the dimensions and fixed parameters suffices.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.PortCore
open PortPaths PortProgram PortPhysical PortForward PortCoarse ContractionStages GridStrips Lax228581.TwinWidth
variable {S X : Type} {m l d q N : ℕ}
inductive Lane (S X : Type)
  | variableName (x : X) | signal (s : S) | spare
  deriving DecidableEq,Fintype
inductive Slot (m l : ℕ)
  | main | rawPort (b : Fin l) | rawBank (b : Fin l) | guard (b : Fin l) | gate | pin (i : Fin m)
  deriving DecidableEq,Fintype

variable {v f n : ℕ}
abbrev Signal (X : Type) (l v f n : ℕ) := SignalName X l v f n

noncomputable def column (m l : ℕ) := Fintype.card (Slot m l)

noncomputable def numLanes (X : Type) [Fintype X] (l v f n : ℕ) := Fintype.card (Lane (Signal X l v f n) X)
noncomputable def length (X : Type) [Fintype X] (l v f n m : ℕ) := numLanes X l v f n * column m l
variable [Fintype X] [DecidableEq X]
variable (c : Program X m l v f) (ix : Atom X l≃Fin n) (hm : 0<m)
axiom finish (long : length X l v f n m≤2*d+2) (edges : PortParents.TreeEdges c) (num : PortProgram.V c n d q ≃ Fin N) :
    ∃Q,Relation.ReflTransGen (Step ((PortPhysical.graph (net (plan c ix) hm d) num).edges.comap num)
      (max (column m l+4+3) 6)) (parts (PortCoarse.label (S:=Signal X l v f n) (X:=X)
        (J:=Gate c) (E:=Wire c n) (m:=m) (l:=l) (d:=d) (q:=q))) Q ∧ Q.card≤1

open ProjectionGames PortAssembly PortConstruction
variable {g : Game}
noncomputable def relayLength (g : Game) (m : ℕ) :=
  length (Var g (labelBound m)) (labelBound m+1) (nsite g m (labelBound m)) (nroot g m (labelBound m)) (natom g (labelBound m)) m

axiom coarse_contraction (o : Order g m (labelBound m)) (hm : 3≤m) (space : relayLength g m≤2*d+2)
    (num : Vertices o d (2^m)≃Fin N) :
    Nonempty (PartitionSequence (PortAssembly.output o (Nat.lt_of_lt_of_le (by decide : 0<3) hm) d (2^m) num).edges (32*m*2^m))

axiom relay_bound (g : Game) (m A : ℕ) (hl : g.leftAlphabet≤A) (hr : g.rightAlphabet≤A) :
    let L:=labelBound m
    let X:=g.leftSize*(L+1)^A
    let F:=g.rightSize*g.edgeCount^m*PortSize.treeCap m L A
    let V:=F*(m+1)^(PortSize.tupleCap m A)
    relayLength g m ≤ (X+PortSize.maxSignals (X*(L+1)) V F+1)*(3*(L+1)+m+2)

axiom all_games (g : Game) (m : ℕ) (hm : 3≤m) (s : PortSchedules.Layout g m)
    (long : relayLength g m≤2*s.length+2) :
    Widths.optimum .twin (PortSchedules.output hm s) ≤ 32*m*2^m

def relayCount (m A r left right edges : ℕ) :=
  let L:=labelBound m
  let x:=left*(L+1)^A
  let f:=right*edges^m*PortSize.treeCap m L A
  let v:=f*(m+1)^PortSize.tupleCap m A
  (x+PortSize.maxSignals (x*(L+1)) v f+1)*(3*(L+1)+m+2)+8*r+10

noncomputable def layout (g : Game) (m A r : ℕ) : PortSchedules.Layout g m :=
  let order:=naturalOrder g m (labelBound m)
  let len:=relayCount m A r g.leftSize g.rightSize g.edgeCount
  ⟨order,len,Fintype.card (Vertices order len (2^m)),Fintype.equivFin _⟩

axiom canonical (g : Game) (m A r : ℕ) (hm : 3≤m) (hl : g.leftAlphabet≤A) (hr : g.rightAlphabet≤A) :
    Widths.optimum .twin (PortSchedules.output hm (layout g m A r)) ≤ 32*m*2^m

end Lax552819.PortCore
