import Lax552819.PortAssembly
import Mathlib.Tactic

set_option synthInstance.maxSize 1024

namespace Lax552819Proofs.PortAssembly
open Lax552819 Lax552819.PortAssembly
open Widths ProjectionGames PortFormulas PortCatalog PortCircuit PortPhysical PortTrees PortProgram
variable {g : Game} {m L : ℕ} (o : Order g m L) (hm : 0<m) (d q : ℕ) {N : ℕ} (num : Vertices o d q ≃ Fin N)

/--
---
conclusion: Lax552819.PortAssembly.wired
---
For each encoded variable choose its raw bank and guard maps in the physical graph. Each retained tree supplies its numbered instruction at every address. The occurrence paths realize the tree and the collector reaches the output. Every private guard lies after this output.
-/
theorem wired (possible : Possible g m) : Nonempty (Wiring (output o hm d q num) g m q L) := by
  classical
  let c := program o
  let ix := o.atoms
  let p := plan c ix
  let net := PortPaths.net p hm d
  let W := signal c ix hm d num
  let src (a : Global g L) := W (.raw a)
  let outputSignal := W .output
  change Nonempty (Wiring (graph net num) g m q L)
  choose raw guards link using Lax552819.PortPhysical.raw net num
  refine ⟨{banks:=groups m*q,raw:=fun x f=>raw (x,f),source:=fun x f b=>src ((x,f),b),
           rawLink:=fun x f b=>(link (x,f) b).some,output:=outputSignal,distinct:=?_,guardPath:=?_,tests:=?_}⟩
  · intro j u v eq
    exact (Vertex.state.inj (num.injective eq)).2
  · intro x f b
    rw [guards (x,f) b]
    exact PortProgram.guards c ix hm d num ((x,f),b)
  · intro y E size inc
    let t : Test g m := ⟨(y,E),size,inc⟩
    refine ⟨possible t,?_⟩
    intro B keep
    let j : Root g m L := ⟨t,B,keep⟩
    let whereNode (u : Nodes (height t) B) := o.sites ⟨j,u⟩
    have prog (u : Nodes (height t) B) :
        c.op (whereNode u)=(PortTrees.op (height t) B u).rename (atom (t:=t)) whereNode := by
      dsimp only [c,program,whereNode]
      rw [Equiv.symm_apply_apply]
    let k := o.roots j
    have rootEq : c.root k=whereNode (PortTrees.root (height t) B) := by
      dsimp only [c,program,k,whereNode];rw [Equiv.symm_apply_apply]
    refine ⟨W (.expr (c.root k)),?_,PortProgram.collector c ix hm d num k⟩
    rw [rootEq]
    exact PortTrees.tree (G:=output o hm d q num) (atom (t:=t)) (src:=src) (fun v=>W (.expr v)) c.op
      (fun v a op=> (PortProgram.leaf c ix hm d num v a op).to_reflTransGen)
      (PortProgram.node c ix hm d num) (height t) B whereNode prog

/--
---
conclusion: Lax552819.PortAssembly.sound
---
Use the first-output snapshot on the assembled graph. For $m$ at least 3, the $2^m$ port states and bank words each exceed twice the threshold plus 1. The selected coordinate budget fits the label bound.
-/
theorem sound (hm : 3≤m) (o : Order g m (PortConstruction.labelBound m)) (d : ℕ)
    (num : Vertices o d (2^m) ≃ Fin N) (possible : Possible g m) :
    optimum (.merge 1) (output o (Nat.lt_of_lt_of_le (by decide : 0<3) hm) d (2^m) num)≤2^(m-2) → LocalTests.HasLocalWitnesses g m (PortConstruction.labelBound m) := by
  intro small
  obtain ⟨w⟩ := wired o (by omega) d (2^m) num possible
  have pos : 0<2^(m-2) := by positivity
  have eq : 2^m=4*2^(m-2) := calc
    _ = 2^((m-2)+2) := by congr 1;omega
    _ = _ := by rw [pow_add];ring
  exact PortCircuit.decode w (by omega) (by omega) (by omega) (Nat.mul_le_mul_left m (Nat.le_add_right _ 1)) small

end Lax552819Proofs.PortAssembly
