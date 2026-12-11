import Lax552819.PortClock
import Lax552819Proofs.PortClock.Writer

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.PortClock
open Lax552819 Lax552819.Widths Lax552819.Algorithms Lax552819.PortProgram Lax552819.PortPaths Lax552819.PortNumber
open Lax552819.PortAssembly Lax552819.ForestOrder Lax552819.ProjectionGames Lax552819.PortConstruction
open Lax434930.PolynomialTime Lax429075.Encoding Lax552819Proofs.PortGraphReader Lax552819Proofs.PortNumber
open Lax552819Proofs.TableWriter Lax552819Proofs.CertificateConversion.Checks Lax552819Proofs.PortRead
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity Lax253009Proofs.RegisteredBridge

private theorem chooseWord {X : Type} {enc : X→Word} {P : X→Prop} [DecidablePred P] {f g : X→Word}
    (test : Check enc P) (hf : Writes enc f) (hg : Writes enc g) : Writes enc (fun x=>if P x then f x else g x) := by
  classical
  obtain ⟨w,t,e⟩:=test;obtain ⟨u,b,h⟩:=hf;obtain ⟨v,c,k⟩:=hg
  exact ⟨_,t.ite_mem_FP b c,fun x=>by simp only [e,h,k]⟩

theorem chooseFamily {P : Word→Prop} [DecidablePred P] {d : ℕ} (test : Check id P) (f g : Family .twin)
    (hf : ∀x,width .twin (f.sequence x)≤d) (hg : ∀x,width .twin (g.sequence x)≤d) :
    ∃h : Family .twin,(∀x,h.graph x=if P x then f.graph x else g.graph x) ∧ ∀x,width .twin (h.sequence x)≤d := by
  let use (x:Word):=if P x then f else g
  have select {A : Type} (val : Family .twin→Word→A) (x : Word) : val (use x) x=(if P x then val f x else val g x):=by
    dsimp [use];split <;> rfl
  let h : Family .twin:={
    graph:=fun x=>(use x).graph x
    sequence:=fun x=>(use x).sequence x
    writeGraph:=Writes.poly ((chooseWord test (Writes.ofPoly f.writeGraph) (Writes.ofPoly g.writeGraph)).congr
      (fun x=>(select (fun f y=>(f.graph y).bits) x).symm))
    writeSequence:=Writes.poly ((chooseWord test (Writes.ofPoly f.writeSequence) (Writes.ofPoly g.writeSequence)).congr
      (fun x=>(select (fun f y=>certificateBits .twin (f.sequence y)) x).symm))
    writeQuery:=fun t=>Writes.poly ((chooseWord test (Writes.ofPoly (f.writeQuery t)) (Writes.ofPoly (g.writeQuery t))).congr
      (fun x=>(select (fun f y=>Request.bits ⟨f.graph y,some t⟩) x).symm)) }
  refine ⟨h,fun x=>select Family.graph x,fun x=>?_⟩
  change width .twin ((use x).sequence x)≤d
  rw [select (fun f y=>width .twin (f.sequence y)) x]
  split
  · exact hf x
  · exact hg x

private theorem cap {m : ℕ} (hm : 3≤m) : budget m (2^m) (labelBound m+1)≤32*m*2^m := by
  have qp:=Nat.two_pow_pos m
  have qle:2^(m-2)≤2^m:=Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have hp : m*2^(m-2)≤m*2^m:=Nat.mul_le_mul_left _ qle
  have msmall : m≤m*2^m:=Nat.le_mul_of_pos_right _ qp
  have qsmall : 2^m≤m*2^m:=Nat.le_mul_of_pos_left _ (by omega)
  simp only [budget,Lax552819Proofs.PortCore.column_eq,labelBound,Nat.mul_add,Nat.mul_one,max_le_iff]
  rw [Nat.mul_assoc 2 m (2^m),Nat.mul_assoc 32 m (2^m)]
  omega

/--
---
conclusion: Lax552819.PortClock.coarse_family
---
Scan the numbered vertices to group each bank, signal, and coordinate family. Route and fold the numbered wires using their computed endpoints. The timetable writes the polynomial list of actual binary moves at width at most $32m2^m$. A failed compatibility test selects the fixed dot-product graph and its supplied sequence.
-/
theorem coarse_family {games : Word→Game} {m A : ℕ} [Catalogues m A] (hm : 3≤m) (hl : ∀x,(games x).leftAlphabet≤A)
    (hr : ∀x,(games x).rightAlphabet≤A) (r : ℕ) (hg : Poly id Game.bits games) :
    ∃ f : Family .twin,(∀x,f.graph x=PortSchedules.output hm (PortNumber.layout hm (hl x) (hr x) r)) ∧
      ∀x,width .twin (f.sequence x)≤32*m*2^m := by
  classical
  let L:=labelBound m
  let d (x : Word):=PortCore.relayCount m A r (games x).leftSize (games x).rightSize (games x).edgeCount
  obtain ⟨k,kt,ke⟩:=Writes.ofPoly (PortRead.relays_time m A r hg)
  have hd : Counts id d := by
    refine ⟨_,(UnaryFn.length kt).sub (.const 1),fun x=>?_⟩
    have e:=ke x
    change k x=encodeNat (d x) at e
    change (k x).length-1=d x
    simp [e,encodeNat]
  let pos:=Nat.lt_of_lt_of_le (by decide : 0<3) hm
  have base:=Writes.ofPoly hg
  let D:=gameData pos hl hr (L:=L) d
  have accessD:Access id D:=access pos hl hr d hd base
  have count:=vertexCounts pos hl hr base (L:=L) (2^m) d hd
  have space (x : Word) : PortCore.relayLength (games x) m≤2*d x+2:=by
    have h:=PortCore.relay_bound (games x) m A (hl x) (hr x)
    dsimp only [d,PortCore.relayCount];exact h.trans (by omega)
  have trees (x : Word) : PortParents.TreeEdges (D.c x):=PortParents.forest_edges (orderAt pos hl hr (L:=L) x)
  obtain ⟨real,realGraph,realCost⟩:=@toFamily m (L+1) (gameData pos hl hr (L:=L) d) (2^m) pos accessD count
    (fun x=>inferInstanceAs (Fintype (PortAssembly.Var (games x) L)))
    (fun x=>inferInstanceAs (DecidableEq (PortAssembly.Var (games x) L))) trees space
  obtain ⟨card,_,families⟩:=negative_spec m hm
  obtain ⟨fixed,fixedGraph,fixedCost⟩:=families .twin
  obtain ⟨F,choose,limit⟩:=chooseFamily (possible_check m pos base) real fixed (fun x=>(realCost x).trans (cap hm)) (fun x=>by
    have w:=fixedCost x;rw [card] at w;exact w.trans (Nat.mul_le_mul_right _ (by omega)))
  refine ⟨F,fun x=>?_,limit⟩
  by_cases yes:Possible (games x) m
  · rw [choose,if_pos yes,realGraph]
    exact (graphOfGame (L:=L) pos hl hr d (2^m) x).trans (chosenGraph hm hl hr r x yes)
  · rw [choose,if_neg yes,fixedGraph]
    exact (if_neg yes).symm

/--
---
conclusion: Lax552819.PortClock.available
---
Choose a verified catalogue for this alphabet and arity, and use its polynomial graph and sequence writers on every input. The family uses the same numbered graph as the decoding argument.
-/
theorem available {games : Word→Game} {m A : ℕ} (hm : 3≤m) (hl : ∀x,(games x).leftAlphabet≤A)
    (hr : ∀x,(games x).rightAlphabet≤A) (r : ℕ) (hg : Poly id Game.bits games) :
    ∃ (s : (x : Word)→PortSchedules.Layout (games x) m) (f : Family .twin),
      (∀x,f.graph x=PortSchedules.output hm (s x)) ∧ ∀x,width .twin (f.sequence x)≤32*m*2^m := by
  obtain ⟨dict⟩:=ForestOrder.catalogues_exist m A
  let : Catalogues m A:=dict
  obtain ⟨f,g,w⟩:=coarse_family hm hl hr r hg
  exact ⟨fun x=>PortNumber.layout hm (hl x) (hr x) r,f,g,w⟩
end Lax552819Proofs.PortClock
