import Lax552819.PortIndex
import Lax552819Proofs.Directory
import Lax552819Proofs.PortRead
import Mathlib.Tactic

namespace Lax552819Proofs.PortIndex
open Lax552819 Lax552819.PortIndex Lax552819Proofs.Directory
open Lax552819.Directory Lax552819.PortRead Lax552819.PortAssembly Lax552819.ProjectionGames
open Lax552819.Algorithms Lax434930.PolynomialTime Lax429075.Encoding
open Lax552819Proofs.TableWriter Lax552819Proofs.PortRead Lax552819Proofs.CertificateConversion.Checks

/--
---
conclusion: Lax552819.PortIndex.position
---
Count just those base-size codes smaller than the code of the ordered edge tuple. Strict increase ensures that every edge set appears once.
-/
theorem position {g : Game} {m : ℕ} (hm : 0<m) (t : Test g m) :
    (order g m hm t).val=before (slots g m) (finFunctionFinEquiv (t.val.2.orderEmbOfFin t.property.1)).val := by
  have h:=Lax552819.Directory.rank (slots g m) (order g m hm t)
  have eq : atRank _ (order g m hm t)=codes g m hm t:=(atRank _).apply_symm_apply _
  rw [eq] at h
  exact h.symm

/--
---
conclusion: Lax552819.PortIndex.coordinate
---
The inverse rank map selects the unique occupied code. Its digits recover the edges in increasing order.
-/
theorem coordinate {g : Game} {m : ℕ} (hm : 0<m) (k : Fin (slots g m).card) (i : Fin m) :
    let t:=(order g m hm).symm k
    t.val.2.orderEmbOfFin t.property.1 i=digits g m (atRank (slots g m) k).val i := by
  intro t
  have h := (order g m hm).apply_symm_apply k
  change (atRank _).symm ((codes _ _ hm) t)=k at h
  have val:=congrArg (fun k : slots g m=>k.val) (((atRank _).symm_apply_eq).mp h)
  change finFunctionFinEquiv (t.val.2.orderEmbOfFin t.property.1)=(atRank _ k).val at val
  rw [←val]
  simp [digits]

theorem slotScan {X : Type} {enc : X→Word} {games : X→Game} (m : ℕ) (hg : Writes enc (fun x=>(games x).bits)) :
    Scan enc (fun x=>(games x).edgeCount^m) (fun x=>slots (games x) m) := by
  let n:=fun x=>(games x).edgeCount
  let N:=fun x=>n x^m
  have hn : Counts enc n:=(dimensions hg).2.2.2.2
  let idx (p : Σx,Fin (N x)):=digits (games p.1) m p.2
  have atI (i : Fin m) : Counts (indexed enc N) (fun p=>(idx p i).val):=
    tupleIndex (n:=fun p : Σx,Fin (N x)=>n p.1) hn.lift m (fun p : Σx,Fin (N x)=>p.2) index i
  have yup : Check (indexed enc N) (fun p=>StrictMono (idx p)) := by
    have cond (i j : Fin m) : Check (indexed enc N) (fun p=>i<j → idx p i < idx p j) :=
      implies (Check.lt (Counts.const i.val) (Counts.const j.val)) (Check.lt (atI i) (atI j))
    exact (checksAll (fun i=>checksAll (cond i))).of_iff (fun _=>⟨fun h _ _ e=>h _ _ e,fun h _ _ e=>h e⟩)
  have ok:=eligible_check hg.lift idx atI
  refine ⟨constPower hn m,(yup.and ok).of_iff ?_⟩
  intro p
  simp only [slots,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun ⟨s,h⟩=>⟨s,h.2⟩,fun ⟨s,h⟩=>⟨s,s.injective,h⟩⟩

/--
---
conclusion: Lax552819.PortIndex.size_time
---
Enumerate base-size codes of the fixed arity, test strict increase and agreement of their right endpoints, and count the accepted codes. The explicit bijection identifies this count with the number of tests.
-/
theorem size_time {games : Word→Game} (m : ℕ) (hm : 0<m) (hg : Poly id Game.bits games) :
    Poly id encodeNat (fun x=>Fintype.card (Test (games x) m)) := by
  have number:=(slotScan m (Writes.ofPoly hg)).total.encNat
  apply Writes.poly
  apply number.congr
  intro x
  exact congrArg encodeNat ((Fintype.card_congr (order (games x) m hm)).trans (Fintype.card_fin _)).symm

/--
---
conclusion: Lax552819.PortIndex.edge_time
---
Compute successive prefix counts by a polynomial scan. They determine the retained tuple at a given rank. A quotient and remainder recover its requested coordinate.
-/
theorem edge_time {games : Word→Game} (m : ℕ) (hm : 0<m) (k : ∀x,Fin (slots (games x) m).card) (i : Fin m)
    (hg : Poly id Game.bits games) (hk : Poly id unary (fun x=>(k x).val)) :
    Poly id encodeNat (fun x=>let t:=(order (games x) m hm).symm (k x);(t.val.2.orderEmbOfFin t.property.1 i).val) := by
  have scan:=slotScan m (Writes.ofPoly hg)
  have n:=(dimensions (Writes.ofPoly hg)).2.2.2.2
  have code:=scan.indexCount k (polyCount hk)
  have digit:=tupleIndex n m (fun x=>(atRank (slots (games x) m) (k x)).val) code i
  apply Writes.poly
  exact digit.encNat.congr (fun x=>congrArg (fun z : Fin (games x).edgeCount=>encodeNat z.val) (coordinate hm (k x) i).symm)
end Lax552819Proofs.PortIndex
