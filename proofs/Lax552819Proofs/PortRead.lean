import Lax552819Proofs.CertificateWriter
import Lax552819Proofs.GameAccess
import Lax552819.PortRead
import Mathlib.Tactic

namespace Lax552819Proofs.PortRead
open Lax552819 Lax552819.PortRead Lax552819.ProjectionGames Lax552819.GameAccess Lax552819.PortCore Lax552819.Algorithms
open Lax552819Proofs.GameAccess Lax552819Proofs.TableWriter Lax429075.Encoding
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity Lax253009Proofs.RegisteredBridge
variable {X : Type} {enc : X→List Bool} {games : X→Game}

theorem countField {i answer : X→ℕ} (hgame : Writes enc fun z=>(games z).bits) (hi : Counts enc i)
    (entry : ∀z,(fields (games z))[i z]?=some (answer z)) : Counts enc answer := by
  obtain ⟨f,t,ef⟩:=hgame
  obtain ⟨k,b,ek⟩:=hi
  refine ⟨_,read_time t b,fun z=>?_⟩
  rw [ef z,ek z]
  obtain ⟨bound,eq⟩:=List.getElem?_eq_some_iff.mp (entry z)
  exact (table (games z) ⟨i z,bound⟩).trans eq

theorem dimensions (hg : Writes enc fun x=>(games x).bits) :
    Counts enc (fun x=>(games x).leftSize) ∧ Counts enc (fun x=>(games x).rightSize) ∧
    Counts enc (fun x=>(games x).leftAlphabet) ∧ Counts enc (fun x=>(games x).rightAlphabet) ∧
    Counts enc (fun x=>(games x).edgeCount) := by
  have atHead (k : Fin 5) (val : X→ℕ) (eq : ∀z,(header (games z))[k.val]?=some (val z)) : Counts enc val :=
    countField hg (Counts.const k.val) (fun z=>(GameAccess.header_at (games z) k).trans (eq z))
  exact ⟨atHead 0 _ (fun _=>rfl),atHead 1 _ (fun _=>rfl),atHead 2 _ (fun _=>rfl),atHead 3 _ (fun _=>rfl),atHead 4 _ (fun _=>rfl)⟩

theorem rowField (hg : Writes enc fun x=>(games x).bits) (e : (x : X)→Fin (games x).edgeCount)
    (j : (x : X)→Fin (2+(games x).leftAlphabet)) (he : Counts enc fun x=>(e x).val)
    (hj : Counts enc fun x=>(j x).val) (f : X→ℕ) (cell : ∀x,(row (games x) (e x))[(j x).val]?=some (f x)) : Counts enc f := by
  have alphabet:=(dimensions hg).2.2.1
  exact countField hg (((Counts.const 5).add (he.mul ((Counts.const 2).add alphabet))).add hj)
    (fun x=>(GameAccess.row_at (games x) (e x) (j x)).trans (cell x))

theorem edge_counts (hg : Writes enc fun x=>(games x).bits) (e : (x : X)→Fin (games x).edgeCount)
    (a : (x : X)→Fin (games x).leftAlphabet) (he : Counts enc fun x=>(e x).val) (ha : Counts enc fun x=>(a x).val) :
    Counts enc (fun x=>((games x).left (e x)).val) ∧ Counts enc (fun x=>((games x).right (e x)).val) ∧
      Counts enc (fun x=>((games x).project (e x) (a x)).val) := by
  refine ⟨rowField hg e (fun x=>⟨0,by omega⟩) he (Counts.const 0) _ (fun _=>rfl),
    rowField hg e (fun x=>⟨1,by omega⟩) he (Counts.const 1) _ (fun _=>rfl),?_⟩
  refine rowField hg e (fun x=>⟨2+(a x).val,by have h:=(a x).isLt;omega⟩) he ((Counts.const 2).add ha) _ ?_
  intro x
  simp only [row,List.cons_append,List.nil_append,Nat.add_comm 2 (a x).val,List.getElem?_cons_succ,List.getElem?_ofFn]
  simp [(a x).isLt]

theorem polyCount {f : List Bool→ℕ} (h : Poly id unary f) : Counts id f := by
  have hw:= (Writes.ofPoly h).fp
  exact ⟨_,(UnaryFn.length hw).of_eq (fun x=>List.length_replicate),fun _=>rfl⟩

/--
---
conclusion: Lax552819.PortRead.edges_time
---
Read the row offset from the edge index and left alphabet size. Its first 2 fields are the endpoints, and its remaining fields give the edge projection. The input indices and each output have polynomial unary length.
-/
theorem edges_time {games : List Bool→Game} (e : ∀x,Fin (games x).edgeCount) (a : ∀x,Fin (games x).leftAlphabet)
    (hg : Poly id Game.bits games) (he : Poly id unary fun x=>(e x).val) (ha : Poly id unary fun x=>(a x).val) :
    Poly id encodeNat (fun x=>((games x).left (e x)).val) ∧ Poly id encodeNat (fun x=>((games x).right (e x)).val) ∧
    Poly id encodeNat (fun x=>((games x).project (e x) (a x)).val) := by
  obtain ⟨left,right,lab⟩:=edge_counts (Writes.ofPoly hg) e a (polyCount he) (polyCount ha)
  exact ⟨Writes.poly left.encNat,Writes.poly right.encNat,Writes.poly lab.encNat⟩

theorem constPower {k : X→ℕ} (hk : Counts enc k) (p : ℕ) : Counts enc fun x=>k x^p := by
  induction p with
  | zero=>simpa using (Counts.const (enc:=enc) 1)
  | succ p ih=>simpa only [pow_succ] using ih.mul hk

/--
---
conclusion: Lax552819.PortRead.relays_time
---
Compute powers with fixed exponents by a fixed number of multiplications. The number of relays in the ordered construction is a polynomial expression in 3 game dimensions with coefficients fixed by the alphabet, radius and bit count.
-/
theorem relays_time {games : List Bool→Game} (m A r : ℕ) (hg : Poly id Game.bits games) :
    Poly id encodeNat fun z=>relayCount m A r (games z).leftSize (games z).rightSize (games z).edgeCount := by
  obtain ⟨left,right,_,_,edges⟩:=dimensions (Writes.ofPoly hg)
  let L:=PortConstruction.labelBound m
  have x:=left.mul (Counts.const ((L+1)^A))
  have a:=x.mul (Counts.const (L+1))
  have f:=(right.mul (constPower edges m)).mul (Counts.const (PortSize.treeCap m L A))
  have v:=f.mul (Counts.const ((m+1)^PortSize.tupleCap m A))
  have signals:=((((((a.add (a.mul (v.add (Counts.const 1)))).add v).add (f.add (Counts.const 1))).add (Counts.const 1)).add (a.add (Counts.const 1))).add a)
  apply Writes.poly
  exact (((((x.add signals).add (Counts.const 1)).mul (Counts.const (3*(L+1)+m+2))).add (Counts.const (8*r))).add (Counts.const 10)).encNat

open PortFormulas PortAssembly PortCircuit
open Lax552819Proofs.CertificateConversion.Checks

/--
---
conclusion: Lax552819.PortRead.possible_iff
---
List the edges of a test in order. Local labels at equal left endpoints must coincide, and all projections must agree. These conditions both follow from a compatible tuple and suffice to reconstruct one on the distinct endpoints.
-/
theorem possible_iff (g : Game) (m : ℕ) (hm : 0<m) :
    Possible g m ↔ ∀ es : Fin m→Fin g.edgeCount,Eligible es → ∃ans,Succeeds es ans := by
  classical
  let z : Fin m:=⟨0,hm⟩
  constructor
  · intro good es ⟨inj,common⟩
    let E:=Finset.univ.image es
    have mem (i : Fin m):es i∈E:=Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have card : E.card=m:=by simp [E,Finset.card_image_of_injective _ inj]
    let t : Test g m:=⟨(g.right (es z),E),card,by
      intro e h
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
      exact common i z⟩
    obtain ⟨u,hu⟩:=good t
    have valid : Compatible g E u:=(Finset.mem_filter.mp hu).2
    let pt (i : Fin m) : Endpoints g E:=⟨g.left (es i),Finset.mem_image_of_mem _ (mem i)⟩
    refine ⟨fun i=>u.1 (pt i),fun i j eq=>congrArg u.1 (Subtype.ext eq),fun i j=>?_⟩
    exact (valid _ (mem i)).trans (valid _ (mem j)).symm
  · intro all t
    let es:=t.val.2.orderEmbOfFin t.property.1
    have image : Finset.univ.image es=t.val.2:=Finset.image_orderEmbOfFin_univ ..
    have mem (i : Fin m) : es i∈t.val.2:=image ▸ Finset.mem_image_of_mem es (Finset.mem_univ i)
    have existsIdx (u : Endpoints g t.val.2) : ∃i,g.left (es i)=u.val := by
      obtain ⟨e,he,eq⟩:=Finset.mem_image.mp u.property
      rw [←image] at he
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp he
      exact ⟨i,eq⟩
    choose atLeft leftEq using existsIdx
    obtain ⟨ans,consistent,proj⟩:=all es ⟨es.injective,fun i j=>(t.property.2 _ (mem i)).trans (t.property.2 _ (mem j)).symm⟩
    refine ⟨(fun x=>ans (atLeft x),g.project (es z) (ans z)),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    intro e he
    rw [←image] at he
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp he
    let x : Endpoints g t.val.2:=⟨g.left (es i),Finset.mem_image_of_mem _ (mem i)⟩
    change g.project (es i) (ans (atLeft x))=_
    rw [consistent _ i (leftEq x)]
    exact proj i z

theorem checksAll {T : Type} [Fintype T] {p : X→T→Prop} (test : ∀u,Check enc (fun x=>p x u)) :
    Check enc (fun x=>∀u,p x u) := by
  classical
  have bounded (S : Finset T) : Check enc (fun x=>∀u∈S,p x u) := by
    induction S using Finset.induction with
    | empty=>exact (Check.eq (Counts.const (enc:=enc) 0) (Counts.const 0)).of_iff (by simp)
    | insert u S _ ih=>exact ((test u).and ih).of_iff (by simp)
  exact (bounded Finset.univ).of_iff (by simp)

theorem implies {p q : X→Prop} (hp : Check enc p) (hq : Check enc q) : Check enc (fun x=>p x → q x) :=
  (hp.not.or hq).of_iff (by intro x;tauto)

theorem tupleIndex {n : X→ℕ} (hn : Counts enc n) (m : ℕ) (k : ∀x,Fin ((n x)^m))
    (hk : Counts enc (fun x=>(k x).val)) (i : Fin m) :
    Counts enc fun x=>((finFunctionFinEquiv.symm (k x)) i).val :=
  count_mod (count_div hk (constPower hn i.val)) hn

theorem eligible_check {m : ℕ} (hg : Writes enc fun x=>(games x).bits) (es : ∀x,Fin m→Fin (games x).edgeCount)
    (hc : ∀i,Counts enc (fun x=>(es x i).val)) : Check enc (fun x=>Eligible (es x)) := by
  have right (i : Fin m) := (edge_counts hg (fun x=>es x i) (fun x=>⟨0,(games x).left_pos⟩) (hc i) (Counts.const 0)).2.1
  have inj : Check enc fun x=>∀i j,es x i=es x j → i=j := by
    apply checksAll;intro i;apply checksAll;intro j
    exact implies ((Check.eq (hc i) (hc j)).of_iff (fun _=>Fin.ext_iff.symm)) (by
      simpa only [Fin.ext_iff] using (Check.eq (Counts.const (enc:=enc) i.val) (Counts.const j.val)))
  have common : Check enc (fun x=>∀i j,(games x).right (es x i)=(games x).right (es x j)) := by
    exact checksAll (fun i=>checksAll (fun j=>(Check.eq (right i) (right j)).of_iff (fun _=>Fin.ext_iff.symm)))
  exact (inj.and common).of_iff (fun _=>by simp only [Eligible,Function.Injective])

theorem success_check {m : ℕ} (hg : Writes enc fun x=>(games x).bits) (es : ∀x,Fin m→Fin (games x).edgeCount)
    (hc : ∀i,Counts enc (fun x=>(es x i).val)) (ans : ∀x,Fin m→Fin (games x).leftAlphabet)
    (ha : ∀i,Counts enc (fun x=>(ans x i).val)) : Check enc (fun x=>Succeeds (es x) (ans x)) := by
  have fieldsE (i : Fin m):=edge_counts hg (fun x=>es x i) (fun x=>ans x i) (hc i) (ha i)
  have same : Check enc (fun x=>∀i j,(games x).left (es x i)=(games x).left (es x j) → ans x i=ans x j) := by
    exact checksAll (fun i=>checksAll (fun j=>implies ((Check.eq (fieldsE i).1 (fieldsE j).1).of_iff (fun _=>Fin.ext_iff.symm))
      ((Check.eq (ha i) (ha j)).of_iff (fun _=>Fin.ext_iff.symm))))
  have common := checksAll (fun i=>checksAll (fun j=>(Check.eq (fieldsE i).2.2 (fieldsE j).2.2).of_iff (fun _=>Fin.ext_iff.symm)))
  exact same.and common

theorem hasAnswer {m : ℕ} (hg : Writes enc fun x=>(games x).bits) (es : ∀x,Fin m→Fin (games x).edgeCount)
    (hc : ∀i,Counts enc (fun x=>(es x i).val)) : Check enc (fun x=>∃ans,Succeeds (es x) ans) := by
  let n:=fun x=>(games x).leftAlphabet
  let size:=fun x=>n x^m
  have hn : Counts enc n:=(dimensions hg).2.2.1
  let answer (p : Σx,Fin (size x)) : Fin m→Fin (n p.1):=finFunctionFinEquiv.symm p.2
  have localCheck := success_check hg.lift (fun p : Σx,Fin (size x)=>es p.1) (fun i=>(hc i).lift) answer
    (fun i=>tupleIndex hn.lift m (fun p : Σx,Fin (size x)=>p.2) index i)
  refine (checked_exists (p:=fun x j=>Succeeds (es x) ((finFunctionFinEquiv.symm j) : Fin m→Fin (n x))) (constPower hn m) localCheck).of_iff ?_
  intro x
  exact ⟨fun ⟨k,h⟩=>⟨_,h⟩,fun ⟨ans,h⟩=>⟨finFunctionFinEquiv ans,by simpa⟩⟩

theorem possible_check (m : ℕ) (hm : 0<m) (hg : Writes enc fun x=>(games x).bits) : Check enc (fun x=>Possible (games x) m) := by
  let n:=fun x=>(games x).edgeCount
  let size:=fun x=>n x^m
  have hn : Counts enc n:=(dimensions hg).2.2.2.2
  let es (p : Σx,Fin (size x)) : Fin m→Fin (n p.1):=finFunctionFinEquiv.symm p.2
  have ec (i : Fin m) : Counts (indexed enc size) (fun p=>(es p i).val):=tupleIndex (n:=fun p : Σx,Fin (size x)=>n p.1) hn.lift m (fun p : Σx,Fin (size x)=>p.2) index i
  have bad := (eligible_check hg.lift es ec).and (hasAnswer hg.lift es ec).not
  have reject := checked_exists (p:=fun x k=>Eligible (es ⟨x,k⟩) ∧ ¬∃ans,Succeeds (es ⟨x,k⟩) ans) (constPower hn m) bad
  apply reject.not.of_iff
  intro x
  rw [possible_iff _ _ hm]
  constructor
  · intro no e ok
    by_contra h
    exact no ⟨finFunctionFinEquiv e,by simpa [es] using And.intro ok h⟩
  · rintro all ⟨i,ok,no⟩
    exact no (all _ ok)

/--
---
conclusion: Lax552819.PortRead.possible_time
---
Enumerate all lists of the fixed number of edges. Reject a list with distinct edges at a common right endpoint exactly when no list of consistent labels has equal projections. Both bounded searches take polynomial time on the bit encoding of the game.
-/
theorem possible_time {games : List Bool→Game} (m : ℕ) (hm : 0<m) (hg : Poly id Game.bits games) :
    Poly id id fun x=>possibleBit (games x) m := by
  classical
  exact Writes.poly (possible_check m hm (Writes.ofPoly hg)).flag

end Lax552819Proofs.PortRead
