import Lax552819.Directory
import Lax552819.PortRead

/-!
---
title: A polynomial-time numbering of all local tests
type: lemma
---
A test is encoded by its increasing tuple of edge indices, all incident with a common right vertex. Count qualifying tuples in base equal to the number of game edges. Both the total number of tests and each edge of a test at a given rank can be read in polynomial time.
-/

namespace Lax552819.PortIndex
open Lax552819.Directory Lax552819.PortRead Lax552819.PortAssembly Lax552819.ProjectionGames
open Lax552819.Algorithms Lax434930.PolynomialTime Lax429075.Encoding

def digits (g : Game) (m : ℕ) (k : Fin (g.edgeCount^m)) : Fin m→Fin g.edgeCount:=finFunctionFinEquiv.symm k

noncomputable def slots (g : Game) (m : ℕ) : Finset (Fin (g.edgeCount^m)) := by
  classical
  exact Finset.univ.filter fun k=>StrictMono (digits g m k) ∧ ∀i j,g.right (digits g m k i)=g.right (digits g m k j)

noncomputable def codes (g : Game) (m : ℕ) (hm : 0<m) : Test g m≃↥(slots g m) := by
  classical
  let row (t : Test g m) := t.val.2.orderEmbOfFin t.property.1
  have mem (t : Test g m) (i : Fin m):row t i∈t.val.2:=(t.val.2.orderIsoOfFin t.property.1 i).property
  let code (t : Test g m) : slots g m := ⟨finFunctionFinEquiv (row t),by
    change finFunctionFinEquiv (row t)∈slots g m
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    simp only [digits,Equiv.symm_apply_apply]
    exact ⟨(row t).strictMono,fun i j=>(t.property.2 _ (mem t i)).trans (t.property.2 _ (mem t j)).symm⟩⟩
  have sorted (k : slots g m) : StrictMono (digits g m k.val) ∧ ∀i j,g.right (digits g m k.val i)=g.right (digits g m k.val j) :=
    (Finset.mem_filter.mp k.property).2
  let z : Fin m:=⟨0,hm⟩
  let decode (k : slots g m) : Test g m:=
    ⟨(g.right (digits g m k.val z),Finset.univ.image (digits g m k.val)),by
      simp [Finset.card_image_of_injective _ (sorted k).1.injective],by
      intro e he;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp he;exact (sorted k).2 i z⟩
  refine ⟨code,decode,?_,?_⟩
  · intro t;apply Subtype.ext;apply Prod.ext
    · simpa [decode,code,digits] using t.property.2 _ (mem t z)
    · simpa [decode,code,digits,row] using Finset.image_orderEmbOfFin_univ t.val.2 t.property.1
  · intro k;apply Subtype.ext
    apply finFunctionFinEquiv.symm.injective
    change finFunctionFinEquiv.symm (finFunctionFinEquiv (row (decode k)))=digits g m k.val
    rw [Equiv.symm_apply_apply]
    exact (Finset.orderEmbOfFin_unique (decode k).property.1 (fun i=>Finset.mem_image_of_mem _ (Finset.mem_univ i)) (sorted k).1).symm

noncomputable def order (g : Game) (m : ℕ) (hm : 0<m) :=
  (codes g m hm).trans ((atRank (slots g m)).toEquiv.symm)

axiom position {g : Game} {m : ℕ} (hm : 0<m) (t : Test g m) :
    (order g m hm t).val=before (slots g m) (finFunctionFinEquiv (t.val.2.orderEmbOfFin t.property.1)).val

axiom coordinate {g : Game} {m : ℕ} (hm : 0<m) (k : Fin (slots g m).card) (i : Fin m) :
    let t:=(order g m hm).symm k
    t.val.2.orderEmbOfFin t.property.1 i=digits g m (atRank (slots g m) k).val i

axiom size_time {games : Word→Game} (m : ℕ) (hm : 0<m) (hg : Poly id Game.bits games) :
    Poly id encodeNat (fun x=>Fintype.card (Test (games x) m))

axiom edge_time {games : Word→Game} (m : ℕ) (hm : 0<m) (k : ∀x,Fin (slots (games x) m).card) (i : Fin m)
    (hg : Poly id Game.bits games) (hk : Poly id unary (fun x=>(k x).val)) :
    Poly id encodeNat (fun x=>let t:=(order (games x) m hm).symm (k x);(t.val.2.orderEmbOfFin t.property.1 i).val)

end Lax552819.PortIndex
