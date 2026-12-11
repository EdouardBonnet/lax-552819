import Lax552819.PortNumber
import Lax552819Proofs.ForestOrder
import Mathlib.Tactic

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000
namespace Lax552819Proofs.PortNumber
open Lax552819 ForestOrder PortNumber PortProgram PortAssembly PortPaths PortPhysical ProjectionGames GridInstance Directory PortRead
open Lax552819Proofs.ForestOrder Lax552819Proofs.PortCatalogTime Lax552819Proofs.Directory Lax552819Proofs.PortRead
open Lax552819Proofs.TableWriter Lax552819Proofs.CertificateConversion.Checks
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity Lax253009Proofs.RegisteredBridge
open Lax434930.PolynomialTime Lax429075.Encoding Lax552819.Algorithms
variable {X : Type} {enc : X→Word} {games : X→Game} {m A L : ℕ} [Catalogues m A] (hm : 0<m)
  (hl : ∀x,(games x).leftAlphabet≤A) (hr : ∀x,(games x).rightAlphabet≤A) (hg : Writes enc (fun x=>(games x).bits))
noncomputable def orderAt (x : X):=assemblyOrder hm (hl x) (hr x) L

include hg in
theorem kindScan (k : ℕ) : Scan enc (fun x=>nsite (games x) m L) (fun x=>setOfKind (program (orderAt hm hl hr (L:=L) x)) k) := by
  have hn:=(forestCounts m A L hm hl hr hg).2
  let n x:=nsite (games x) m L
  let o x:=orderAt hm hl hr (L:=L) x
  let v (p : (x : X)×Fin (n x)):=(o p.1).sites.symm p.2
  have vr (p : (x : X)×Fin (n x)) : (o p.1).sites (v p)=p.2:=(o p.1).sites.apply_symm_apply _
  have idx : Counts (indexed enc n) (fun p=>((o p.1).sites (v p)).val):=by simpa only [vr] using (index (enc:=enc) (n:=n))
  have kc:=kindCounts (X:=(x : X)×Fin (n x)) (enc:=indexed enc n) (games:=fun p=>games p.1) (L:=L) hm (fun p=>hl p.1) (fun p=>hr p.1) hg.lift v idx
  refine ⟨hn,(Check.eq kc (Counts.const k)).of_iff ?_⟩
  intro p
  simp only [setOfKind,Finset.mem_filter,Finset.mem_univ,true_and]
  change kind (siteOp (v p))=k ↔ kind ((program (o p.1)).op p.2)=k
  have e:=(program_kind (o p.1) (v p)).symm.trans (congrArg (fun j=>kind ((program (o p.1)).op j)) (vr p))
  rw [e]

include hl hg in
theorem varCounts : Counts enc (fun x=>(variableOrder (games x) L).size) := by
  let alpha (x : X) : Fin (A+1):=⟨(games x).leftAlphabet,by have:=hl x;omega⟩
  have dim:=dimensions hg
  have alphabet (a : Fin (A+1)) : Check enc (fun x=>alpha x=a):=
    (Check.eq dim.2.2.1 (Counts.const a.val)).of_iff (fun x=>(Fin.ext_iff (a:=alpha x) (b:=a)).symm)
  exact dim.1.mul (finiteValue alpha alphabet (fun a=>(L+1)^a.val))

include hl hg in
theorem globalCounts : Counts enc (fun x=>natom (games x) L) := by
  obtain ⟨f,t,e⟩:=(varCounts (enc:=enc) (L:=L) hl hg).mul (Counts.const (L+1))
  exact ⟨f,t,fun x=>(e x).trans (by simp [variableOrder,natom,Global,PortProgram.Atom,Var])⟩

include hg in
theorem vertexCounts (q : ℕ) (d : X→ℕ) (hd : Counts enc d) :
    Counts enc (fun x=>(outputNumber (orderAt hm hl hr (L:=L) x) (d x) q).size) := by
  have hv:=(forestCounts m A L hm hl hr hg).2
  have hf:=(forestCounts m A L hm hl hr hg).1
  have ha:=globalCounts (L:=L) hl hg
  have hx:=varCounts (L:=L) hl hg
  have hgt:=(kindScan hm hl hr hg (L:=L) 1).total
  have hlt:=(kindScan hm hl hr hg (L:=L) 0).total
  have one:=Counts.const (enc:=enc) 1
  have bit:=Counts.const (enc:=enc) m
  have labels:=Counts.const (enc:=enc) (L+1)
  have sig:=ha.add ((ha.mul (hv.add one)).add (hv.add ((hf.add one).add (one.add ((ha.add one).add ha)))))
  have wire:=ha.add ((ha.mul hv).add (hlt.add ((hgt.mul bit).add (hf.add (hf.add (one.add (one.add (ha.add (ha.add ha)))))))))
  have ports:=(sig.mul bit).add ((hgt.mul bit).add ((hx.mul labels).add (wire.mul ((hd.add one).mul bit))))
  have links:=wire.add ((wire.mul hd).add (wire.add hgt))
  let words:=Fintype.card (PortEvents.Bits m)
  have states:=ports.mul (Counts.const q)
  have banks:=links.mul (Counts.const (groups m * (q * words)))
  have raw:=hx.mul (Counts.const ((L+1)*(groups m*q * words)))
  exact states.add (banks.add ((hx.mul bit).add (raw.add one)))

/--
---
conclusion: Lax552819.PortNumber.coarse
---
The chosen relay count dominates the number of positions used by the path contraction. Apply the unconditional contraction theorem to this concrete numbering.
-/
theorem coarse {g : Game} {m A : ℕ} [Catalogues m A] (hm : 3≤m) (hl : g.leftAlphabet≤A) (hr : g.rightAlphabet≤A) (r : ℕ) :
    Widths.optimum .twin (PortSchedules.output hm (layout hm hl hr r)) ≤32*m*2^m := by
  apply PortCore.all_games
  have h:=PortCore.relay_bound g m A hl hr
  dsimp only [layout,PortCore.relayCount]
  exact h.trans (by omega)

/--
---
conclusion: Lax552819.PortNumber.order_time
---
Read the gate and leaf flags of the indexed instructions and count the two filtered sets. Compute the sizes of all vertex types by adding disjoint cases and multiplying independent indices. A polynomial-time compatibility test selects this total or the constant size of the negative graph.
-/
theorem order_time {games : Word→Game} {m A : ℕ} [Catalogues m A] (hm : 3≤m) (hl : ∀x,(games x).leftAlphabet≤A)
    (hr : ∀x,(games x).rightAlphabet≤A) (r : ℕ) (hg : Poly id Game.bits games) :
    Poly id encodeNat (fun x=>(PortSchedules.output hm (layout hm (hl x) (hr x) r)).n) := by
  classical
  let L:=PortConstruction.labelBound m
  let d (x : Word):=PortCore.relayCount m A r (games x).leftSize (games x).rightSize (games x).edgeCount
  obtain ⟨u,t,e⟩:=Writes.ofPoly (PortRead.relays_time m A r hg)
  have hd : Counts id d := by
    refine ⟨_,(UnaryFn.length t).sub (.const 1),fun x=>?_⟩
    change (u x).length-1=d x
    have z:=e x
    change u x=encodeNat (d x) at z
    simp [z,encodeNat]
  have pos:=Nat.lt_of_lt_of_le (by decide : 0<3) hm
  have real:=vertexCounts pos hl hr (Writes.ofPoly hg) (L:=L) (2^m) d hd
  have flag:=possible_check m pos (Writes.ofPoly hg)
  have len:=chooseCount flag real (Counts.const (PortSchedules.negative m).n)
  apply Writes.poly
  apply len.encNat.congr
  intro x
  by_cases h:Possible (games x) m <;> simp [PortSchedules.output,h,layout,PortAssembly.output,PortPhysical.graph,orderAt,L,d]

end Lax552819Proofs.PortNumber
