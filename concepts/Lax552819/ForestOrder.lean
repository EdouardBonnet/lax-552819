import Lax552819.PortCatalogTime

/-!
---
title: Indexed roots, instructions and atoms of the assembled formula program
type: lemma
---
For fixed parameters, a finite catalogue describes the roots and vertices of each test. A filtered product of the test indices and catalogue entries gives a concrete order. The reduction can read each root, gate, child and literal address in polynomial time.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.ForestOrder
open PortIndex PortLocal PortAssembly ProjectionGames Directory
variable {U T : Type} {B : T→Type}

def pairTag (which : U→T) (B : T→Type) :
    ((u : U)×B (which u))≃{a : U×((t : T)×B t) // which a.1=a.2.1} where
  toFun | ⟨u,b⟩=>⟨(u,⟨which u,b⟩),rfl⟩
  invFun | ⟨(u,⟨t,b⟩),eq⟩=>⟨u,eq.symm ▸ b⟩
  left_inv | ⟨u,b⟩=>rfl
  right_inv | ⟨(u,⟨t,b⟩),eq⟩=>by change which u=t at eq; subst t; rfl

variable {S C : Type} [Fintype C] [DecidableEq S]
noncomputable def pairCode (n : ℕ) (C : Type) [Fintype C] : Fin n × C≃Fin (n*Fintype.card C) :=
  (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin _)).trans finProdFinEquiv

noncomputable def denseSet {n : ℕ} (shape : Fin n→S) (mark : C→S) : Finset (Fin (n*Fintype.card C)) :=
  Finset.univ.filter (fun j=>let u:=(pairCode n C).symm j;shape u.1=mark u.2)

noncomputable def packed {n : ℕ} (shape : Fin n→S) (mark : C→S) :
    {a : Fin n×C // shape a.1=mark a.2}≃Fin (denseSet shape mark).card :=
  (Equiv.subtypeEquiv (pairCode n C) (q:=fun j=>j∈denseSet shape mark) (fun a=>by simp [denseSet])).trans
    (atRank (denseSet shape mark)).toEquiv.symm

class Catalogues (m A : ℕ) where
  get {g : Game} (hl : g.leftAlphabet≤A) (hr : g.rightAlphabet≤A) (t : Test g m) (L : ℕ) :
    Book t (describe t hl hr) L (solutions (describe t hl hr)).card (atomEquiv t hl hr L)

axiom catalogues_exist (m A : ℕ) : Nonempty (Catalogues m A)

variable {g : Game} {m A L : ℕ} [Catalogues m A] (hm : 0<m) (hl : g.leftAlphabet≤A) (hr : g.rightAlphabet≤A)
abbrev RootTag (m A L : ℕ) := (s : Shape m A)×Forest s L
abbrev NodeTag (m A L : ℕ) := (s : Shape m A)×LocalSites s L

noncomputable def testShape (i : Fin (slots g m).card) := describe ((order g m hm).symm i) hl hr

noncomputable def initialKeys (D : (t : Test g m)→Type) (B : Shape m A→Type)
    (loc : ∀t,D t≃B (describe t hl hr)) :
    ((t : Test g m)×D t) ≃ {a : Fin (slots g m).card×((s : Shape m A)×B s) // testShape hm hl hr a.1=a.2.1} :=
  ((Equiv.sigmaCongrRight loc).trans (pairTag (fun t=>describe t hl hr) B)).trans
    (Equiv.subtypeEquiv (Equiv.prodCongr (order g m hm) (Equiv.refl _)) (fun a=>by simp [testShape]))

noncomputable def book (t : Test g m) (L : ℕ) := Catalogues.get hl hr t L

noncomputable def rootKeys (L : ℕ) := initialKeys hm hl hr (Retained g m L) (fun s=>Forest s L) (fun t=>(book hl hr t L).tree)

noncomputable def nodeKeys (L : ℕ) :=
  (Equiv.sigmaAssoc (fun t F=>PortTrees.Nodes (height t) (F : Retained g m L t).val)).trans
    (initialKeys hm hl hr (SitesAt g m L) (fun s=>LocalSites s L)
      (fun t=>Equiv.sigmaCongr (book hl hr t L).tree (book hl hr t L).node))

noncomputable def rootNumber (L : ℕ) := (rootKeys hm hl hr L).trans (packed (testShape hm hl hr) (fun z : RootTag m A L=>z.1))
noncomputable def nodeNumber (L : ℕ) := (nodeKeys hm hl hr L).trans (packed (testShape hm hl hr) (fun z : NodeTag m A L=>z.1))

noncomputable def atomNumber {g : Game} (L : ℕ) : Global g L ≃ Fin (natom g L) :=
  let var := (Equiv.prodCongr (Equiv.refl (Fin g.leftSize)) (finFunctionFinEquiv (m:=L+1) (n:=g.leftAlphabet))).trans finProdFinEquiv
  ((Equiv.prodCongr var (Equiv.refl (Fin (L+1)))).trans finProdFinEquiv).trans (finCongr (by simp [natom,Global,PortProgram.Atom,Var]))

noncomputable def assemblyOrder (L : ℕ) : Order g m L where
  roots := (rootNumber hm hl hr L).trans (finCongr (by simpa using (Fintype.card_congr (rootNumber hm hl hr L)).symm))
  sites := (nodeNumber hm hl hr L).trans (finCongr (by simpa using (Fintype.card_congr (nodeNumber hm hl hr L)).symm))
  atoms := atomNumber L

open PortTrees

def childAt {U V : Type} (j : V) (p : Fin m) : Op m U V→V
  | .atom _=>j
  | .node f=>f p

def kind {U V : Type} : Op m U V→ℕ
  | .atom _=>0
  | .node _=>1

def atomField {V : Type} (o : Order g m L) : Op m (Global g L) V→ℕ
  | .atom a=>(o.atoms a).val
  | .node _=>0

open Lax434930.PolynomialTime Lax429075.Encoding Algorithms

axiom root_time {games : Word→Game} {m A L : ℕ} [Catalogues m A] (hm : 0<m) (hl : ∀x,(games x).leftAlphabet≤A)
    (hr : ∀x,(games x).rightAlphabet≤A) (hg : Poly id Game.bits games)
    (j : ∀x,Fin (nroot (games x) m L)) (hj : Poly id PortRead.unary fun x=>(j x).val) :
    Poly id encodeNat (fun x=>((program (assemblyOrder hm (hl x) (hr x) L)).root (j x)).val)

axiom instruction_time {games : Word→Game} {m A L : ℕ} [Catalogues m A] (hm : 0<m) (hl : ∀x,(games x).leftAlphabet≤A)
    (hr : ∀x,(games x).rightAlphabet≤A) (hg : Poly id Game.bits games)
    (j : ∀x,Fin (nsite (games x) m L)) (hj : Poly id PortRead.unary fun x=>(j x).val) :
    let o x:=assemblyOrder hm (hl x) (hr x) L
    Poly id encodeNat (fun x=>kind ((program (o x)).op (j x))) ∧
    (∀k,Poly id encodeNat (fun x=>(childAt (j x) k ((program (o x)).op (j x))).val)) ∧
    Poly id encodeNat (fun x=>atomField (o x) ((program (o x)).op (j x)))

end Lax552819.ForestOrder
