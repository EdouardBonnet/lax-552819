import Lax552819.ForestOrder
import Lax552819Proofs.PortCatalogTime
import Mathlib.Tactic

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.ForestOrder
open Lax552819 Lax552819.ForestOrder PortIndex PortLocal PortAssembly ProjectionGames Directory
variable {S C : Type} [Fintype C] [DecidableEq S]
/--
---
conclusion: Lax552819.ForestOrder.catalogues_exist
---
For each game, test and label bound, take the address bijections supplied by the local catalogue theorem. These choices form a collection for the fixed test size and alphabet bound.
-/
theorem catalogues_exist (m A : ℕ) : Nonempty (Catalogues m A) :=
  ⟨⟨fun hl hr t L=>(Lax552819.PortLocal.catalogue t hl hr L).some⟩⟩

theorem packed_address {n : ℕ} (shape : Fin n→S) (mark : C→S)
    (a : {a : Fin n×C // shape a.1=mark a.2}) :
    (atRank (denseSet shape mark) ((packed shape mark) a)).val=pairCode n C a.val := by
  change ((atRank _) ((atRank _).symm _)).val=_
  rw [OrderIso.apply_symm_apply]
  rfl

theorem packed_rank {n : ℕ} (shape : Fin n→S) (mark : C→S)
    (a : {a : Fin n×C // shape a.1=mark a.2}) :
    before (denseSet shape mark) (pairCode n C a.val).val=((packed shape mark) a).val := by
  rw [←packed_address shape mark a]
  exact Directory.rank _ _

variable {g : Game} {m A L : ℕ} [Catalogues m A] (hm : 0<m) (hl : g.leftAlphabet≤A) (hr : g.rightAlphabet≤A)
noncomputable def rootSite (i : Root g m L) : Site g m L := ⟨i,PortTrees.root (height i.1) i.2.val⟩

noncomputable def localRoot (z : RootTag m A L) : NodeTag m A L :=
  ⟨z.1,⟨z.2,PortTrees.root (solutions z.1).card z.2.val⟩⟩

theorem root_tag (i : Root g m L) :
    (nodeKeys hm hl hr L (rootSite i)).val.2=localRoot (rootKeys hm hl hr L i).val.2 := by
  exact congrArg (fun v=> (⟨describe i.1 hl hr,⟨(book hl hr i.1 L).tree i.2,v⟩⟩ : NodeTag m A L))
    ((book hl hr i.1 L).rootMap i.2)

open PortTrees

theorem child_rename {U V U' V' : Type} (f : U→U') (v : V→V') (j : V) (p : Fin m) (e : Op m U V) :
    childAt (v j) p (e.rename f v)=v (childAt j p e) := by cases e <;> rfl

theorem kind_rename {U V U' V' : Type} (f : U→U') (v : V→V') (e : Op m U V) :
    kind (e.rename f v)=kind e := by cases e <;> rfl

noncomputable def siteOp (v : Site g m L) := op (height v.1.1) v.1.2.val v.2
noncomputable def localOp (z : NodeTag m A L) := op (solutions z.1).card z.2.1.val z.2.2
noncomputable def siteChild (v : Site g m L) (p : Fin m) : Site g m L :=
  ⟨v.1,childAt v.2 p (siteOp v)⟩
noncomputable def localChild (z : NodeTag m A L) (p : Fin m) : NodeTag m A L :=
  ⟨z.1,⟨z.2.1,childAt z.2.2 p (localOp z)⟩⟩

theorem child_tag (v : Site g m L) (p : Fin m) :
    (nodeKeys hm hl hr L (siteChild v p)).val.2=localChild (nodeKeys hm hl hr L v).val.2 p := by
  let b:=book hl hr v.1.1 L
  apply congrArg (fun w=>(⟨describe v.1.1 hl hr,⟨b.tree v.1.2,w⟩⟩ : NodeTag m A L))
  change b.node v.1.2 (childAt v.2 p (siteOp v))=
    childAt (b.node v.1.2 v.2) p (op _ (b.tree v.1.2).val (b.node v.1.2 v.2))
  rw [b.instruction,child_rename]
  rfl

theorem kind_tag (v : Site g m L) :
    kind (localOp (nodeKeys hm hl hr L v).val.2)=kind (siteOp v) := by
  let b:=book hl hr v.1.1 L
  change kind (op _ (b.tree v.1.2).val (b.node v.1.2 v.2))=_
  rw [b.instruction,kind_rename]
  rfl

noncomputable def arm {s : Shape m A} (hm : 0<m) (v : Fin s.vertices.val) : Fin m := by
  classical exact if h : ∃i,s.owner i=v then h.choose else ⟨0,hm⟩

theorem arm_recovers {t : Test g m} (v : ends t) :
    g.left (row t (arm (s:=describe t hl hr) hm (((ends t).orderIsoOfFin rfl).symm v)))=v.val := by
  obtain ⟨e,he,hv⟩:=Finset.mem_image.mp v.property
  let i:=((t.val.2.orderIsoOfFin t.property.1).symm ⟨e,he⟩)
  have rowI : row t i=e:=congrArg Subtype.val ((t.val.2.orderIsoOfFin t.property.1).apply_symm_apply ⟨e,he⟩)
  have atI : (describe t hl hr).owner i=((ends t).orderIsoOfFin rfl).symm v := by
    apply ((ends t).orderIsoOfFin rfl).symm.injective.eq_iff.mpr
    apply Subtype.ext
    change g.left (row t i)=v.val
    rw [rowI,hv]
  have found : ∃i,(describe t hl hr).owner i=((ends t).orderIsoOfFin rfl).symm v:=⟨i,atI⟩
  simp only [arm,dif_pos found]
  exact congrArg Subtype.val (((ends t).orderIsoOfFin rfl).symm.injective found.choose_spec)

noncomputable def localArm (hm : 0<m) (z : NodeTag m A L) : Fin m :=
  match localOp z with
  | .atom a=>arm (s:=z.1) hm a.1
  | .node _=>⟨0,hm⟩

noncomputable def offset (z : NodeTag m A L) : ℕ :=
  match localOp z with
  | .atom a=>a.2.2.val + (L+1)*(finFunctionFinEquiv a.2.1).val
  | .node _=>0

noncomputable def stride (z : NodeTag m A L) : ℕ :=
  match localOp z with
  | .atom _=>(L+1)*((L+1)^z.1.leftA.val)
  | .node _=>0

theorem atom_tag (v : Site g m L) :
    let z:=(nodeKeys hm hl hr L v).val.2
    atomField (assemblyOrder hm hl hr L) ((siteOp v).rename (atom (t:=v.1.1)) id)=
      offset z + stride z * (g.left (row v.1.1 (localArm hm z))).val := by
  intro z
  let b:=book hl hr v.1.1 L
  have inst : localOp z=(siteOp v).rename (atomEquiv v.1.1 hl hr L) (b.node v.1.2):=b.instruction _ _
  simp only [offset,stride,localArm,inst]
  cases opv : siteOp v with
  | node f=>simp [PortTrees.Op.rename,atomField]
  | atom a=>
    simp only [PortTrees.Op.rename,atomField]
    change a.2.2.val+(L+1)*((finFunctionFinEquiv a.2.1).val+(L+1)^g.leftAlphabet*a.1.val) =
      a.2.2.val+(L+1)*(finFunctionFinEquiv a.2.1).val+((L+1)*((L+1)^g.leftAlphabet))*
        (g.left (row v.1.1 (arm (s:=describe v.1.1 hl hr) hm (((ends v.1.1).orderIsoOfFin rfl).symm a.1)))).val
    rw [arm_recovers hm hl hr a.1]
    ring

theorem op_at (o : Order g m L) (j : Fin (nsite g m L)) (v : Site g m L) (h : o.sites.symm j=v) :
    (program o).op j=(siteOp v).rename (atom (t:=v.1.1)) (fun w=>o.sites ⟨v.1,w⟩) := by
  subst v
  rfl

theorem program_child (o : Order g m L) (v : Site g m L) (k : Fin m) :
    childAt (o.sites v) k ((program o).op (o.sites v))=o.sites (siteChild v k) := by
  rw [op_at o _ v (o.sites.symm_apply_apply v)]
  exact child_rename _ (fun w=>o.sites ⟨v.1,w⟩) v.2 k _

theorem program_kind (o : Order g m L) (v : Site g m L) :
    kind ((program o).op (o.sites v))=kind (siteOp v) := by
  rw [op_at o _ v (o.sites.symm_apply_apply v),kind_rename]

theorem program_atom (o : Order g m L) (v : Site g m L) :
    atomField o ((program o).op (o.sites v))=atomField o ((siteOp v).rename (atom (t:=v.1.1)) id) := by
  rw [op_at o _ v (o.sites.symm_apply_apply v)]
  cases siteOp v <;> rfl

end Lax552819Proofs.ForestOrder

namespace Lax552819Proofs.ForestOrder
open Lax552819 Lax552819.ForestOrder ProjectionGames PortLocal PortIndex PortAssembly Directory
open Lax552819Proofs.PortRead Lax552819Proofs.PortIndex Lax552819Proofs.PortCatalogTime Lax552819Proofs.Directory
open Lax552819Proofs.TableWriter Lax552819Proofs.CertificateConversion.Checks
open Lax434930.PolynomialTime Lax429075.Encoding Lax552819.Algorithms

variable {X S C : Type} {enc : X→Word} {n : X→ℕ} [Fintype C] [Fintype S] [DecidableEq S]
  (which : (x : X)→Fin (n x)→S) (mark : C→S)
theorem finiteCheck {D : Type} [Fintype D] [DecidableEq D] (f : X→D) (test : ∀v,Check enc (fun x=>f x=v)) (p : D→Prop) [DecidablePred p] :
    Check enc (fun x=>p (f x)) := by
  classical
  have any := (checksAll (fun v:D=>(test v).not.or (Check.eq (Counts.const (enc:=enc) (if p v then 1 else 0)) (Counts.const 0)))).not
  apply any.of_iff
  intro x
  by_cases h:p (f x)
  · refine iff_of_true ?_ h
    intro all
    simpa [h] using all (f x)
  · refine iff_of_false ?_ h
    intro no;apply no;intro v;by_cases eq:f x=v
    · subst v;exact .inr (by simp [h])
    · exact .inl eq

theorem scanDense (hn : Counts enc n)
    (field : ∀s,Check (indexed enc n) (fun p=>which p.1 p.2=s)) :
    Scan enc (fun x=>n x*Fintype.card C) (fun x=>denseSet (which x) mark) := by
  let N:=fun x=>n x*Fintype.card C
  let E:=(x:X)×Fin (N x)
  let src:=indexed enc N
  let dec (p : E):=(pairCode (n p.1) C).symm p.2
  have pre : Writes src (enc ∘ Sigma.fst):=base
  have a0 : Counts src (fun p:E=>(dec p).1.val):=count_div index (Counts.const (Fintype.card C))
  have a1 : Counts src (fun p:E=>(Fintype.equivFin C (dec p).2).val):=by
    obtain ⟨f,t,e⟩:=(count_mod (index (enc:=enc) (n:=N)) (Counts.const (Fintype.card C)))
    refine ⟨f,t,fun p=>(e p).trans ?_⟩
    change _= (Fintype.equivFin C ((Fintype.equivFin C).symm (finProdFinEquiv.symm p.2).2)).val
    rw [Equiv.apply_symm_apply];rfl
  let i0 (p:E) : (x:X)×Fin (n x):=⟨p.1,(dec p).1⟩
  have in0 : Writes src (indexed enc n ∘ i0):=pairWrites pre (a0.rep true)
  have is0 (s:S) : Check src (fun p:E=>which p.1 (dec p).1=s):=checkComp in0 (field s)
  have is1 (c:C) : Check src (fun p:E=>(dec p).2=c) :=
    (Check.eq a1 (Counts.const ((Fintype.equivFin C) c).val)).of_iff (fun _=>Fin.ext_iff.symm.trans (Fintype.equivFin _).injective.eq_iff)
  have same : Check src (fun p:E=>which p.1 (dec p).1=mark (dec p).2) := by
    have tests := checksAll (fun c=>implies (is1 c) (is0 (mark c)))
    exact tests.of_iff (fun p=>⟨fun all=>all _ rfl,fun h c eq=>eq ▸ h⟩)
  refine ⟨hn.mul (Counts.const _),same.of_iff ?_⟩
  intro p;simp [denseSet,dec]

theorem takeDense {games : X→Game} {m A : ℕ} (hm : 0<m)
    (hl : ∀x,(games x).leftAlphabet≤A) (hr : ∀x,(games x).rightAlphabet≤A) (hg : Writes enc (fun x=>(games x).bits))
    (mark : C→Shape m A) :
    Scan enc (fun x=>(slots (games x) m).card*Fintype.card C)
      (fun x=>denseSet (testShape hm (hl x) (hr x)) mark) := by
  let n (x : X):=(slots (games x) m).card
  let E:=(x : X)×Fin (n x)
  let ts (p : E):=(order (games p.1) m hm).symm p.2
  have scan:=slotScan m hg
  have hn : Counts enc n:=scan.total
  have ec:=(dimensions hg).2.2.2.2
  have code:= (scan.comp (f:=fun p : E=>p.1) base).indexCount (fun p=>p.2) index
  have edge (i : Fin m) : Counts (indexed enc n) (fun p=>(PortLocal.row (ts p) i).val) := by
    obtain ⟨k,t,e⟩:=tupleIndex ec.lift m (fun p : E=>(Directory.atRank (slots (games p.1) m) p.2).val) code i
    exact ⟨k,t,fun p=>(e p).trans (congrArg Fin.val (Lax552819.PortIndex.coordinate hm p.2 i).symm)⟩
  exact scanDense _ mark hn (fun s=>localCase ts (fun p=>hl p.1) (fun p=>hr p.1) hg.lift edge s)

variable {which : (x : X)→Fin (n x)→S} {mark : C→S}
  (sc : Scan enc (fun x=>n x*Fintype.card C) (fun x=>denseSet (which x) mark))
  (a : (x : X)→{a : Fin (n x)×C // which x a.1=mark a.2})

include sc

theorem decodePair (h : Counts enc fun x=>(packed (which x) mark (a x)).val) :
    Counts enc (fun x=>(a x).val.1.val) ∧
    ∀c,Check enc (fun x=>(a x).val.2=c) := by
  obtain ⟨u,t,e⟩:=sc.indexCount (fun x=>packed (which x) mark (a x)) h
  have address : Counts enc (fun x=>(pairCode (n x) C (a x).val).val):=
    ⟨u,t,fun x=>(e x).trans (congrArg Fin.val (packed_address _ _ _))⟩
  have first:=count_div address (Counts.const (Fintype.card C))
  have second:=count_mod address (Counts.const (Fintype.card C))
  have inv (x : X) : finProdFinEquiv.symm (pairCode (n x) C (a x).val)=((a x).val.1,Fintype.equivFin C (a x).val.2):=
    finProdFinEquiv.symm_apply_apply _
  have h1 : Counts enc (fun x=>(a x).val.1.val):=by
    obtain ⟨v,s,w⟩:=first
    exact ⟨v,s,fun x=>(w x).trans (congrArg (fun z=>z.1.val) (inv x))⟩
  have h2 : Counts enc (fun x=>(Fintype.equivFin C (a x).val.2).val):=by
    obtain ⟨v,s,w⟩:=second
    exact ⟨v,s,fun x=>(w x).trans (congrArg (fun z=>z.2.val) (inv x))⟩
  exact ⟨h1,fun c=>(Check.eq h2 (Counts.const ((Fintype.equivFin C) c).val)).of_iff
    (fun _=>Fin.ext_iff.symm.trans (Fintype.equivFin _).injective.eq_iff)⟩

theorem encodePair (hi : Counts enc (fun x=>(a x).val.1.val))
    (check : ∀c,Check enc (fun x=>(a x).val.2=c)) :
    Counts enc (fun x=>(packed (which x) mark (a x)).val) := by
  classical
  have hc:=finiteValue (fun x=>(a x).val.2) check (fun c=>(Fintype.equivFin C c).val)
  have code : Counts enc (fun x=>(pairCode (n x) C (a x).val).val):=hc.add ((Counts.const _).mul hi)
  obtain ⟨f,t,e⟩:=sc.rankCount code
  exact ⟨f,t,fun x=>(e x).trans (packed_rank _ _ _)⟩

omit sc

variable {X : Type} {games : X→Game} {enc : X→Word} {m A L : ℕ} [Catalogues m A] (hm : 0<m)
    (hl : ∀x,(games x).leftAlphabet≤A) (hr : ∀x,(games x).rightAlphabet≤A)
    (hg : Writes enc (fun x=>(games x).bits))

theorem chooseValue {T : Type} [Fintype T] [DecidableEq T] (p : X→T) (hp : ∀i,Check enc (fun x=>p x=i))
    (values : X→T→ℕ) (run : ∀i,Counts enc (fun x=>values x i)) : Counts enc (fun x=>values x (p x)) := by
  classical
  have sums (D : Finset T) : Counts enc (fun x=>∑i∈D,if p x=i then values x i else 0) := by
    induction D using Finset.induction with
    | empty=>simpa using (Counts.const (enc:=enc) 0)
    | insert i D off ih=>simpa only [Finset.sum_insert off] using (chooseCount (hp i) (run i) (Counts.const 0)).add ih
  simpa using sums Finset.univ

include hg

theorem rootCounts (i : ∀x,Root (games x) m L)
    (hi : Counts enc (fun x=>((assemblyOrder hm (hl x) (hr x) L).roots (i x)).val)) :
    Counts enc (fun x=>((assemblyOrder hm (hl x) (hr x) L).sites (rootSite (i x))).val) := by
  classical
  let key (x : X):=rootKeys hm (hl x) (hr x) L (i x)
  let target (x : X):=nodeKeys hm (hl x) (hr x) L (rootSite (i x))
  let rst:=fun z : RootTag m A L=>z.1
  let nst:=fun z : NodeTag m A L=>z.1
  have ⟨hi,tag⟩:=decodePair (takeDense hm hl hr hg rst) key hi
  apply encodePair (takeDense hm hl hr hg nst) target hi
  intro c
  have found:=finiteCheck (fun x=>(key x).val.2) tag (fun z=>localRoot z=c)
  exact found.of_iff (fun x=>by rw [←root_tag hm (hl x) (hr x) (i x)])

theorem nodeCounts (v : ∀x,Site (games x) m L)
    (hv : Counts enc (fun x=>((assemblyOrder hm (hl x) (hr x) L).sites (v x)).val)) :
    Counts enc (fun x=>(order (games x) m hm (v x).1.1).val) ∧
    ∀c,Check enc (fun x=>(nodeKeys hm (hl x) (hr x) L (v x)).val.2=c) :=
  decodePair (takeDense hm hl hr hg (fun z : NodeTag m A L=>z.1)) (fun x=>nodeKeys hm (hl x) (hr x) L (v x)) hv

theorem childCounts (v : ∀x,Site (games x) m L)
    (hv : Counts enc (fun x=>((assemblyOrder hm (hl x) (hr x) L).sites (v x)).val)) (k : Fin m) :
    Counts enc (fun x=>((assemblyOrder hm (hl x) (hr x) L).sites (siteChild (v x) k)).val) := by
  classical
  let tag (x : X):=(nodeKeys hm (hl x) (hr x) L (v x)).val.2
  have ⟨hi,tags⟩:=nodeCounts hm hl hr hg v hv
  apply encodePair (takeDense hm hl hr hg (fun z : NodeTag m A L=>z.1)) (fun x=>nodeKeys hm (hl x) (hr x) L (siteChild (v x) k)) hi
  intro c
  exact (finiteCheck tag tags (fun z=>localChild z k=c)).of_iff (fun x=>by rw [child_tag])

theorem kindCounts (v : ∀x,Site (games x) m L)
    (hv : Counts enc (fun x=>((assemblyOrder hm (hl x) (hr x) L).sites (v x)).val)) :
    Counts enc (fun x=>kind (siteOp (v x))) := by
  classical
  let tag (x : X):=(nodeKeys hm (hl x) (hr x) L (v x)).val.2
  obtain ⟨f,t,e⟩:=finiteValue tag (nodeCounts hm hl hr hg v hv).2 (fun z=>kind (localOp z))
  exact ⟨f,t,fun x=>(e x).trans (kind_tag _ _ _ _)⟩

theorem atomCounts (v : ∀x,Site (games x) m L)
    (hv : Counts enc (fun x=>((assemblyOrder hm (hl x) (hr x) L).sites (v x)).val)) :
    Counts enc (fun x=>atomField (assemblyOrder hm (hl x) (hr x) L) ((siteOp (v x)).rename (atom (t:=(v x).1.1)) id)) := by
  classical
  let tag (x : X):=(nodeKeys hm (hl x) (hr x) L (v x)).val.2
  let ts (x : X):=(v x).1.1
  have ⟨index,tests⟩:=nodeCounts hm hl hr hg v hv
  have code:=(slotScan m hg).indexCount (fun x=>order (games x) m hm (ts x)) index
  have ec:=(dimensions hg).2.2.2.2
  have rows (i : Fin m) : Counts enc (fun x=>(row (ts x) i).val):=by
    obtain ⟨f,t,e⟩:=tupleIndex ec m (fun x=>(atRank (slots (games x) m) (order (games x) m hm (ts x))).val) code i
    refine ⟨f,t,fun x=>(e x).trans ?_⟩
    have coord:=Lax552819.PortIndex.coordinate hm (order (games x) m hm (ts x)) i
    change row ((order (games x) m hm).symm ((order (games x) m hm) (ts x))) i=_ at coord
    rw [(order (games x) m hm).symm_apply_apply] at coord
    exact congrArg Fin.val coord.symm
  let endpoint (x : X) (i : Fin m):=((games x).left (row (ts x) i)).val
  have fields (i) : Counts enc (fun x=>endpoint x i):=(edge_counts hg (fun x=>row (ts x) i)
    (fun x=>⟨0,(games x).left_pos⟩) (rows i) (Counts.const 0)).1
  have select (i) : Check enc (fun x=>localArm hm (tag x)=i):=finiteCheck tag tests (fun z=>localArm hm z=i)
  have value:=chooseValue (fun x=>localArm hm (tag x)) select endpoint fields
  obtain ⟨f,t,e⟩:=(finiteValue tag tests offset).add ((finiteValue tag tests stride).mul value)
  exact ⟨f,t,fun x=>(e x).trans (atom_tag hm (hl x) (hr x) (v x)).symm⟩

omit hg

/--
---
conclusion: Lax552819.ForestOrder.root_time
---
Decode the root rank into a test and a member of its finite local catalogue. Replace that member with its root vertex, then count the retained vertex addresses before the resulting pair. The local catalogue bijection preserves the actual root of the numbered program.
-/
theorem root_time {games : Word→Game} {m A L : ℕ} [Catalogues m A] (hm : 0<m) (hl : ∀x,(games x).leftAlphabet≤A)
    (hr : ∀x,(games x).rightAlphabet≤A) (hg : Poly id Game.bits games)
    (j : ∀x,Fin (nroot (games x) m L)) (hj : Poly id PortRead.unary fun x=>(j x).val) :
    Poly id encodeNat (fun x=>((program (assemblyOrder hm (hl x) (hr x) L)).root (j x)).val) := by
  let o x:=assemblyOrder hm (hl x) (hr x) L
  let i x:=(o x).roots.symm (j x)
  have index : Counts id (fun x=>((o x).roots (i x)).val):=by simpa [i] using polyCount hj
  exact Writes.poly (rootCounts hm hl hr (Writes.ofPoly hg) i index).encNat

theorem programFields {games : X→Game} {enc : X→Word} {m A L : ℕ} [Catalogues m A] (hm : 0<m)
    (hl : ∀x,(games x).leftAlphabet≤A) (hr : ∀x,(games x).rightAlphabet≤A) (source : Writes enc (fun x=>(games x).bits))
    (j : ∀x,Fin (nsite (games x) m L)) (hj : Counts enc (fun x=>(j x).val)) :
    let o x:=assemblyOrder hm (hl x) (hr x) L
    Counts enc (fun x=>kind ((program (o x)).op (j x))) ∧
    (∀k,Counts enc (fun x=>(childAt (j x) k ((program (o x)).op (j x))).val)) ∧
    Counts enc (fun x=>atomField (o x) ((program (o x)).op (j x))) := by
  intro o
  let v (x : X):=(o x).sites.symm (j x)
  have eq (x) : (o x).sites (v x)=j x:=(o x).sites.apply_symm_apply _
  have idx : Counts enc (fun x=>((o x).sites (v x)).val):=by simpa only [eq] using hj
  obtain ⟨k,kt,kv⟩:=kindCounts hm hl hr source v idx
  obtain ⟨a,atime,av⟩:=atomCounts hm hl hr source v idx
  refine ⟨⟨k,kt,fun x=>(kv x).trans ?_⟩,?_,⟨a,atime,fun x=>(av x).trans ?_⟩⟩
  · change kind (siteOp (v x))=kind ((program (o x)).op (j x))
    exact (program_kind (o x) (v x)).symm.trans (congrArg (fun j=>kind ((program (o x)).op j)) (eq x))
  · intro i
    obtain ⟨c,t,e⟩:=childCounts hm hl hr source v idx i
    refine ⟨c,t,fun x=>(e x).trans ?_⟩
    exact congrArg Fin.val ((program_child (o x) (v x) i).symm.trans
      (congrArg (fun j=>childAt j i ((program (o x)).op j)) (eq x)))
  · exact (program_atom (o x) (v x)).symm.trans (congrArg (fun j=>atomField (o x) ((program (o x)).op j)) (eq x))

/--
---
conclusion: Lax552819.ForestOrder.instruction_time
---
Decode the site rank. The local catalogue gives its instruction type and each child. At a leaf, locate an incident test edge whose endpoint has the required local rank. Read its actual left endpoint, then combine its index, the finite function table and the selected value in mixed radix to obtain the global literal address.
-/
theorem instruction_time {games : Word→Game} {m A L : ℕ} [Catalogues m A] (hm : 0<m) (hl : ∀x,(games x).leftAlphabet≤A)
    (hr : ∀x,(games x).rightAlphabet≤A) (hg : Poly id Game.bits games)
    (j : ∀x,Fin (nsite (games x) m L)) (hj : Poly id PortRead.unary fun x=>(j x).val) :
    let o x:=assemblyOrder hm (hl x) (hr x) L
    Poly id encodeNat (fun x=>kind ((program (o x)).op (j x))) ∧
    (∀k,Poly id encodeNat (fun x=>(childAt (j x) k ((program (o x)).op (j x))).val)) ∧
    Poly id encodeNat (fun x=>atomField (o x) ((program (o x)).op (j x))) := by
  obtain ⟨kind,child,atom⟩:=programFields hm hl hr (Writes.ofPoly hg) j (polyCount hj)
  exact ⟨Writes.poly kind.encNat,fun k=>Writes.poly (child k).encNat,Writes.poly atom.encNat⟩

end Lax552819Proofs.ForestOrder
