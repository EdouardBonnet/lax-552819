import Lax552819.PortGraphReader
import Lax552819Proofs.PortGraphReader.Edges

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.PortGraphReader
open Lax552819 Lax552819.Widths Lax552819.PortNumber Lax434930.PolynomialTime TableWriter
open Lax552819.ForestOrder Lax552819.ProjectionGames Lax552819.PortAssembly Lax552819.Algorithms Lax429075.Encoding
open Lax552819Proofs.PortNumber Lax552819Proofs.PortRead Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity
open Lax253009Proofs.RegisteredBridge
private theorem outputOfPossible {g : Game} {m : ℕ} (hm : 3≤m) (s : PortSchedules.Layout g m) (yes : Possible g m) :
    PortSchedules.output hm s=PortAssembly.output s.order (by omega) s.length (2^m) s.numbering :=
  if_pos yes

private theorem graphOfGame {games : Word→Game} {m A L : ℕ} [Catalogues m A] (pos : 0<m)
    (hl : ∀x,(games x).leftAlphabet≤A) (hr : ∀x,(games x).rightAlphabet≤A) (d : Word→ℕ) (q : ℕ) (x : Word) :
    let D:=gameData pos hl hr (L:=L) d
    let o:=orderAt pos hl hr (L:=L) x
    PortPhysical.graph (D.model x pos) (D.num x q).equiv =
      PortAssembly.output o pos (d x) q (outputNumber o (d x) q).equiv := by
  dsimp only [Data.model,Data.num,gameData,Data.port,Data.vars,Data.atom,Data.link,Data.wire,Data.gate,Data.sig,
    outputNumber,PortAssembly.output]

private theorem chosenGraph {games : Word→Game} {m A : ℕ} [Catalogues m A] (hm : 3≤m)
    (hl : ∀x,(games x).leftAlphabet≤A) (hr : ∀x,(games x).rightAlphabet≤A) (r : ℕ) (x : Word) (yes : Possible (games x) m) :
    let pos:=Nat.lt_of_lt_of_le (by decide : 0<3) hm
    let L:=PortConstruction.labelBound m
    let d:=PortCore.relayCount m A r (games x).leftSize (games x).rightSize (games x).edgeCount
    let o:=orderAt pos hl hr (L:=L) x
    PortAssembly.output o pos d (2^m) (outputNumber o d (2^m)).equiv=PortSchedules.output hm (PortNumber.layout hm (hl x) (hr x) r) := by
  dsimp only
  have equal:=outputOfPossible hm (PortNumber.layout hm (hl x) (hr x) r) yes
  dsimp only [PortNumber.layout,orderAt] at equal ⊢
  exact equal.symm

attribute [local irreducible] Graph.bits PortAssembly.output PortPhysical.graph

/--
---
conclusion: Lax552819.PortGraphReader.graph_time
---
For each ordered pair of vertices, test every candidate link or variable. The link number determines its input ports, target ports, and arity. Fixed finite tests give each bank bit, threshold and group test. Exclude the diagonal, test both orientations, and prepend the vertex count to the resulting adjacency matrix.
-/
theorem graph_time {games : Word→Game} {m A : ℕ} [Catalogues m A] (hm : 3≤m) (hl : ∀x,(games x).leftAlphabet≤A)
    (hr : ∀x,(games x).rightAlphabet≤A) (r : ℕ) (hg : Poly id Game.bits games) :
    Poly id Graph.bits (fun x=>PortSchedules.output hm (PortNumber.layout hm (hl x) (hr x) r)) := by
  classical
  let L:=PortConstruction.labelBound m
  let d (x : Word):=PortCore.relayCount m A r (games x).leftSize (games x).rightSize (games x).edgeCount
  obtain ⟨k,kt,ke⟩:=Writes.ofPoly (PortRead.relays_time m A r hg)
  have hd : Counts id d := by
    refine ⟨_,(UnaryFn.length kt).sub (.const 1),fun x=>?_⟩
    have e:=ke x
    change k x=encodeNat (d x) at e
    change (k x).length-1=d x
    simp [e,encodeNat]
  have pos:=Nat.lt_of_lt_of_le (by decide : 0<3) hm
  have base:=Writes.ofPoly hg
  let D:=gameData pos hl hr (L:=L) d
  have h:Access id D:=access pos hl hr d hd base
  have real:=graphBits h (2^m) pos (vertexCounts pos hl hr base (L:=L) (2^m) d hd)
  obtain ⟨g,t,e⟩:=real
  obtain ⟨flag,ft,fe⟩:=possible_check m pos base
  apply Writes.poly
  refine ⟨_,ft.ite_mem_FP t (constFn_mem_FP (PortSchedules.negative m).bits),fun x=>?_⟩
  change (if flag x then g x else (PortSchedules.negative m).bits)=(PortSchedules.output hm (PortNumber.layout hm (hl x) (hr x) r)).bits
  have flagAt : flag x ↔ Possible (games x) m:=fe x
  by_cases yes:Possible (games x) m
  · rw [if_pos (flagAt.mpr yes)]
    refine (e x).trans ((congrArg Graph.bits (graphOfGame (L:=L) pos hl hr d (2^m) x)).trans ?_)
    exact congrArg Graph.bits (chosenGraph hm hl hr r x yes)
  · rw [if_neg (fun h=>yes (flagAt.mp h)),PortSchedules.output,if_neg yes]

/--
---
conclusion: Lax552819.PortGraphReader.family_graph
---
Choose a verified catalogue for the fixed alphabet and arity. Its explicit numbering supports both the graph writer and the unconditional contraction of width at most $32m2^m$.
-/
theorem family_graph {games : Word→Game} {m A : ℕ} (hm : 3≤m) (hl : ∀x,(games x).leftAlphabet≤A)
    (hr : ∀x,(games x).rightAlphabet≤A) (r : ℕ) (hg : Poly id Game.bits games) :
    ∃ layout : (x : Word)→PortSchedules.Layout (games x) m,
      Poly id Graph.bits (fun x=>PortSchedules.output hm (layout x)) ∧
      ∀x,Widths.optimum .twin (PortSchedules.output hm (layout x))≤32*m*2^m := by
  obtain ⟨cat⟩:=ForestOrder.catalogues_exist m A
  let : Catalogues m A:=cat
  exact ⟨fun x=>PortNumber.layout hm (hl x) (hr x) r,graph_time hm hl hr r hg,
    fun x=>PortNumber.coarse hm (hl x) (hr x) r⟩

end Lax552819Proofs.PortGraphReader
