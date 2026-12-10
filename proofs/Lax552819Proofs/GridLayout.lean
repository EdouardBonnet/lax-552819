import Lax552819.GridInstance
import Lax552819Proofs.GridCodeWriter
import Mathlib.Tactic

namespace Lax552819Proofs.GridLayout
open Lax552819.GridInstance Lax552819.GridPhysical
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity
open Lax552819Proofs.TableWriter

def glen (H n m : ℕ) := (gates H n m).size
def coord (u extent x : ℕ) := u+extent*x
def bitVal (b : Bool) : ℕ := if b then 1 else 0
def tests (H n : ℕ) := n*(2*(side H*8))
def aggs (H n : ℕ) := n*(2*(4*side H))
def cells (H n : ℕ) := n*(side H*side H)

def gateNum {H n m : ℕ} (a : Gate H n m) := ((gates H n m).equiv a).val
def vertNum {H q n m : ℕ} (a : Vertex H q n m) := ((vertices H q n m).equiv a).val

variable {H n m q : ℕ}
private theorem testNum (x : Fin n) (b : Bool) (i : Fin (side H)) (j : Fin 8) :
    gateNum (.test x b i j : Gate H n m) = coord (coord (coord j 8 i) ((side H)*8) (bitVal b)) (2*((side H)*8)) x := by
  cases b <;> rfl
private theorem aggNum (x : Fin n) (b : Bool) (d : Fin 4) (i : Fin (side H)) :
    gateNum (.aggregate x b d i : Gate H n m) =
    tests H n + coord (coord (coord i (side H) d) (4*side H) (bitVal b)) (2*(4*side H)) x := by cases b <;> rfl
private theorem clauseNum (c : Fin m) :
    gateNum (.clause c : Gate H n m) = tests H n+(aggs H n+c.val) := rfl
private theorem outputNum : gateNum (.output : Gate H n m) = tests H n+(aggs H n+(m+0)) := rfl
private theorem treeNum (x : Fin n) (d : Fin 7) (i j : Fin (side H)) :
    gateNum (.tree x d i j : Gate H n m) =
      tests H n+(aggs H n+(m+(1+coord (coord (coord j (side H) i) (side H*side H) d) (7*(side H*side H)) x))) := rfl
private theorem stateNum (a : Gate H n m) (i : Fin q) : vertNum (.state a i) = coord i q (gateNum a) := rfl
private theorem cellNum (x : Fin n) (i j : Fin (side H)) :
    vertNum (.cell x i j : Vertex H q n m) = glen H n m*q + coord (coord j (side H) i) (side H*side H) x := rfl
private theorem markerNum (x : Fin n) (i j : Fin (side H)) :
    vertNum (.marker x i j : Vertex H q n m) = glen H n m*q+(cells H n+coord (coord j (side H) i) (side H*side H) x) := rfl
private theorem segmentNum (x : Fin n) (b : Bool) (i : Fin (side H)) (r : Fin (groups H)) :
    vertNum (.segment x b i r : Vertex H q n m) = glen H n m*q+(cells H n+(cells H n+
      coord (coord (coord r (groups H) i) (side H*groups H) (bitVal b)) (2*(side H*groups H)) x)) := by cases b <;> rfl

syntax "grid_time_arith" : tactic
macro_rules
  | `(tactic| grid_time_arith) => `(tactic| first
    | assumption
    | exact UnaryFn.const _
    | apply UnaryFn.add <;> grid_time_arith
    | apply UnaryFn.mul <;> grid_time_arith
    | apply UnaryFn.sub <;> grid_time_arith
    | apply UnaryFn.div <;> grid_time_arith
    | apply UnaryFn.mod <;> grid_time_arith)

theorem smallPow {f e : Bits → ℕ} (hf : UnaryFn f) (he : UnaryFn e) (k : ℕ) (hk : ∀ z,e z ≤ k)
    (pos : ∀ z,0 < f z) : UnaryFn fun z => f z ^ e z :=
  hf.pow_of_le he (Lax552819Proofs.GridCodeWriter.fixed_pow hf k) (fun z => Nat.pow_le_pow_right (pos z) (hk z))

abbrev U {N : Bits → ℕ} (i : (z : Bits) → Fin (N z)) := UnaryFn (fun z => (i z).val)
abbrev BTime (b : Bits → Bool) := FPPred (fun z => b z=true)

structure Dims (H q n m : Bits → ℕ) : Prop where
  ht : UnaryFn H
  states : UnaryFn q
  vars : UnaryFn n
  clauses : UnaryFn m
  pos : ∀ z, 0<H z

variable {H q n m : Bits → ℕ}
abbrev GateTime (g : (z : Bits) → Gate (H z) (n z) (m z)) := UnaryFn fun z => gateNum (g z)
abbrev VertexTime (v : (z : Bits) → Vertex (H z) (q z) (n z) (m z)) := UnaryFn fun z => vertNum (v z)

theorem sideT (d : Dims H q n m) : UnaryFn (fun z => side (H z)) := (d.ht.mul d.ht).mul d.ht
theorem groupsT (d : Dims H q n m) : UnaryFn (fun z => groups (H z)) := d.ht.mul d.ht

private theorem bitT {b : Bits → Bool} (hb : BTime b) : UnaryFn (fun z => bitVal (b z)) :=
  UnaryFn.ite hb (UnaryFn.const 1) (UnaryFn.const 0)

private theorem testsT (d : Dims H q n m) : UnaryFn (fun z => tests (H z) (n z)) :=
  d.vars.mul ((UnaryFn.const 2).mul ((sideT d).mul (UnaryFn.const 8)))

private theorem aggsT (d : Dims H q n m) : UnaryFn (fun z => aggs (H z) (n z)) :=
  d.vars.mul ((UnaryFn.const 2).mul ((UnaryFn.const 4).mul (sideT d)))

private theorem cellsT (d : Dims H q n m) : UnaryFn (fun z => cells (H z) (n z)) :=
  d.vars.mul ((sideT d).mul (sideT d))

private theorem countG (d : Dims H q n m) : UnaryFn (fun z => glen (H z) (n z) (m z)) := by
  have t := testsT d; have a := aggsT d; have v := d.vars; have m1 := d.clauses; have s := sideT d
  change UnaryFn (fun z => tests (H z) (n z)+(aggs (H z) (n z)+(m z+(1+n z*(7*(side (H z)*side (H z)))))))
  grid_time_arith

theorem countV (d : Dims H q n m) : UnaryFn fun z => (vertices (H z) (q z) (n z) (m z)).size := by
  have g := countG d; have q1 := d.states; have c := cellsT d; have v := d.vars
  have sg := groupsT d; have s := sideT d
  change UnaryFn (fun z => glen (H z) (n z) (m z)*q z+
    (cells (H z) (n z)+(cells (H z) (n z)+n z*(2*(side (H z)*groups (H z)))) ))
  grid_time_arith

variable {x : (z : Bits) → Fin (n z)} {b : Bits → Bool}
  {i j : (z : Bits) → Fin (side (H z))} {r : (z : Bits) → Fin (groups (H z))}
  {v : (z : Bits) → Fin (q z)}

theorem test_time (d : Dims H q n m) {e : Bits → Fin 8} (hx : U x) (hb : BTime b) (hi : U i) (he : U e) :
    GateTime (m := m) (fun z => .test (x z) (b z) (i z) (e z)) := by
  have ht := bitT hb; have s := sideT d; unfold GateTime; simp only [testNum,coord]; grid_time_arith

theorem agg_time (d : Dims H q n m) {l : Bits → Fin 4} (hx : U x) (hb : BTime b) (hl : U l) (hi : U i) :
    GateTime (m := m) (fun z => .aggregate (x z) (b z) (l z) (i z)) := by
  have t := testsT d; have s := sideT d; have f := bitT hb
  unfold GateTime; simp only [aggNum,coord]; grid_time_arith

theorem clause_time (d : Dims H q n m) {c : (z : Bits) → Fin (m z)} (hc : U c) :
    GateTime (H := H) (n := n) (fun z => Gate.clause (c z)) := by
  have t := testsT d; have a := aggsT d; unfold GateTime; simp only [clauseNum]; grid_time_arith

theorem output_time (d : Dims H q n m) : GateTime (H := H) (n := n) (m := m) (fun _ => .output) := by
  have t := testsT d; have a := aggsT d; have v := d.clauses; unfold GateTime; simp only [outputNum]; grid_time_arith

theorem tree_time (d : Dims H q n m) {l : Bits → Fin 7} (hx : U x) (hl : U l) (hi : U i) (hj : U j) :
    GateTime (m := m) (fun z => .tree (x z) (l z) (i z) (j z)) := by
  have t := testsT d; have a := aggsT d; have v := d.clauses; have s := sideT d
  unfold GateTime; simp only [treeNum,coord]; grid_time_arith

theorem state_time (d : Dims H q n m) {a : (z : Bits) → Gate (H z) (n z) (m z)} (ha : GateTime a) (hv : U v) :
    VertexTime (fun z => .state (a z) (v z)) := by
  have q1 := d.states; unfold GateTime at ha; unfold VertexTime; simp only [stateNum,coord]; grid_time_arith

theorem cell_time (d : Dims H q n m) (hx : U x) (hi : U i) (hj : U j) :
    VertexTime (q := q) (m := m) (fun z => .cell (x z) (i z) (j z)) := by
  have g := countG d; have q1 := d.states; have s := sideT d
  unfold VertexTime; simp only [cellNum,coord]; grid_time_arith

theorem marker_time (d : Dims H q n m) (hx : U x) (hi : U i) (hj : U j) :
    VertexTime (q := q) (m := m) (fun z => .marker (x z) (i z) (j z)) := by
  have g := countG d; have q1 := d.states; have s := sideT d; have c := cellsT d
  unfold VertexTime; simp only [markerNum,coord]; grid_time_arith

theorem segment_time (d : Dims H q n m) (hx : U x) (hb : BTime b) (hi : U i) (hr : U r) :
    VertexTime (q := q) (m := m) (fun z => .segment (x z) (b z) (i z) (r z)) := by
  have g := countG d; have q1 := d.states; have s := sideT d; have c := cellsT d; have f := bitT hb; have sg := groupsT d
  unfold VertexTime; simp only [segmentNum,coord]; grid_time_arith

end Lax552819Proofs.GridLayout
