import Lax552819.PortCatalogTime
import Lax552819Proofs.PortIndex
import Mathlib.Tactic

namespace Lax552819Proofs.PortCatalogTime
open Lax552819 Lax552819.PortCatalogTime
open ProjectionGames PortAssembly PortLocal PortIndex Algorithms Lax429075.Encoding Lax434930.PolynomialTime
open Lax552819Proofs.TableWriter Lax552819Proofs.PortRead Lax552819Proofs.PortIndex Lax552819Proofs.Directory
open Lax552819Proofs.CertificateConversion.Checks Lax253009Proofs.RegisteredBridge
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity

/--
---
conclusion: Lax552819.PortCatalogTime.identify
---
Read the dimension fields first, followed by every endpoint rank and every available projected label. Agreement of the fields identifies both finite maps in the test shape.
-/
theorem identify {m A : ℕ} {s t : Shape m A} : s=t ↔ ∀j,value s j=value t j := by
  constructor
  · rintro rfl;exact fun _=>rfl
  · intro h
    cases s with | mk l a b f p =>
      cases t with | mk l' a' b' f' p' =>
        have el : l=l':=Fin.ext (h .endpoints)
        have ea : a=a':=Fin.ext (h .left)
        have eb : b=b':=Fin.ext (h .right)
        subst l';subst a';subst b'
        have ef : f=f':=funext (fun i=>Fin.ext (h (.owner i)))
        have ep : p=p':=by
          funext i j
          let j' : Fin A:=⟨j.val,by have u:=a.isLt;have w:=j.isLt;omega⟩
          have hh:=h (.projection i j')
          apply Fin.ext
          simpa only [value,j',dif_pos j.isLt] using hh
        cases ef;cases ep;rfl

variable {X : Type} {enc : X→Word} {games : X→Game} {m A : ℕ}
variable (ts : (x : X)→Test (games x) m) (hl : ∀x,(games x).leftAlphabet≤A) (hr : ∀x,(games x).rightAlphabet≤A)

private theorem existsCheck {T : Type} [Fintype T] (p : X→T→Prop) (ht : ∀i,Check enc (fun x=>p x i)) :
    Check enc (fun x=>∃i,p x i) :=
  (checksAll (fun i=>(ht i).not)).not.of_iff (fun _=>by simp)

theorem chooseCount {p : X→Prop} [DecidablePred p] (test : Check enc p) {f g : X→ℕ}
    (hf : Counts enc f) (hg : Counts enc g) : Counts enc (fun x=>if p x then f x else g x) := by
  classical
  obtain ⟨b,h,e⟩:=test;obtain ⟨a,t,u⟩:=hf.rep true;obtain ⟨c,q,v⟩:=hg.rep true
  have run:=h.ite_mem_FP t q
  refine ⟨_,UnaryFn.length run,fun x=>?_⟩
  simp only [e,u,v,apply_ite List.length,List.length_replicate]

theorem localFields (hg : Writes enc (fun x=>(games x).bits))
    (he : ∀i,Counts enc (fun x=>(PortLocal.row (ts x) i).val)) (j : Field m A) :
    Counts enc fun x=>value (describe (ts x) (hl x) (hr x)) j := by
  have dim:=dimensions hg
  have left (i : Fin m) := (edge_counts hg (fun x=>PortLocal.row (ts x) i) (fun x=>⟨0,(games x).left_pos⟩) (he i) (Counts.const 0)).1
  have scan : Scan enc (fun x=>(games x).leftSize) (fun x=>ends (ts x)) := by
    refine ⟨dim.1,?_⟩
    have hit:=existsCheck (p:=fun (p : (x : X)×Fin (games x).leftSize) (i : Fin m)=>
      (games p.1).left (PortLocal.row (ts p.1) i)=p.2) (fun i=>(Check.eq (left i).lift index).of_iff (fun _=>Fin.ext_iff.symm))
    apply hit.of_iff
    rintro ⟨x,z⟩
    have image:Finset.univ.image (PortLocal.row (ts x))=(ts x).val.2:=Finset.image_orderEmbOfFin_univ ..
    change (∃i,(games x).left (PortLocal.row (ts x) i)=z) ↔ z∈(ts x).val.2.image (games x).left
    rw [←image,Finset.image_image]
    simp
  cases j with
  | endpoints=>exact scan.total
  | left=>exact dim.2.2.1
  | right=>exact dim.2.2.2.1
  | owner i=>
    obtain ⟨k,t,e⟩:=scan.rankCount (left i)
    refine ⟨k,t,fun x=>(e x).trans ?_⟩
    let S:=ends (ts x)
    let h:=here (ts x) i
    have eq:=Directory.rank S ((Directory.atRank S).symm h)
    rw [(Directory.atRank S).apply_symm_apply] at eq
    exact eq
  | projection i a=>
    let lab (x : X) : Fin (games x).leftAlphabet:=⟨a.val%(games x).leftAlphabet,Nat.mod_lt _ (games x).left_pos⟩
    have ha:Counts enc (fun x=>(lab x).val):=count_mod (Counts.const a.val) dim.2.2.1
    have pr:=(edge_counts hg (fun x=>PortLocal.row (ts x) i) lab (he i) ha).2.2
    obtain ⟨k,t,e⟩:=chooseCount (Check.lt (Counts.const a.val) dim.2.2.1) pr (Counts.const 0)
    refine ⟨k,t,fun x=>(e x).trans ?_⟩
    by_cases ok:a.val<(games x).leftAlphabet
    · simp [value,describe,ok,lab,Nat.mod_eq_of_lt ok]
    · simp [value,describe,ok]

theorem localCase (hg : Writes enc (fun x=>(games x).bits)) (he : ∀i,Counts enc (fun x=>(PortLocal.row (ts x) i).val)) (s : Shape m A) :
    Check enc (fun x=>describe (ts x) (hl x) (hr x)=s) := by
  apply (checksAll (fun j=>Check.eq (localFields ts hl hr hg he j) (Counts.const (value s j)))).of_iff
  exact fun _=>Lax552819.PortCatalogTime.identify.symm

theorem finiteValue {K : Type} [Fintype K] [DecidableEq K] (f : X→K) (test : ∀k,Check enc (fun x=>f x=k))
    (c : K→ℕ) : Counts enc (fun x=>c (f x)) := by
  classical
  have sums (D : Finset K) : Counts enc (fun x=>∑k∈D,if f x=k then c k else 0) := by
    induction D using Finset.induction with
    | empty=>simpa using (Counts.const (enc:=enc) 0)
    | insert k D off ih=>simpa only [Finset.sum_insert off] using (chooseCount (test k) (Counts.const (c k)) (Counts.const 0)).add ih
  simpa using sums Finset.univ

theorem bounded_sum {n : X→ℕ} (hn : Counts enc n) (f : (x : X)→Fin (n x)→ℕ)
    (hf : Counts (indexed enc n) (fun z=>f z.1 z.2)) :
    Counts enc (fun x=>∑i,f x i) := by
  obtain ⟨u,t,v⟩:=enumerate (row:=fun x i=>List.replicate (f x i) true) hn (hf.rep true)
  refine ⟨_,UnaryFn.length t,fun x=>?_⟩
  rw [v x,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  simp

theorem forestCounts {games : X→Game} (m A L : ℕ) (hm : 0<m)
    (hl : ∀x,(games x).leftAlphabet≤A) (hr : ∀x,(games x).rightAlphabet≤A) (hg : Writes enc (fun x=>(games x).bits)) :
    Counts enc (fun x=>nroot (games x) m L) ∧ Counts enc (fun x=>nsite (games x) m L) := by
  let n (x : X):=(slots (games x) m).card
  let E:=(x : X)×Fin (n x)
  let ts (p : E):=(order (games p.1) m hm).symm p.2
  let shape (p : E):=describe (ts p) (hl p.1) (hr p.1)
  have scan:=slotScan m hg
  have hn : Counts enc n:=scan.total
  have ec:=(dimensions hg).2.2.2.2
  have code:= (scan.comp (f:=fun p : E=>p.1) base).indexCount (fun p=>p.2) index
  have edge (i : Fin m) : Counts (indexed enc n) (fun p=>(PortLocal.row (ts p) i).val) := by
    obtain ⟨k,t,e⟩:=tupleIndex ec.lift m (fun p : E=>(Directory.atRank (slots (games p.1) m) p.2).val) code i
    exact ⟨k,t,fun p=>(e p).trans (congrArg Fin.val (PortIndex.coordinate hm p.2 i).symm)⟩
  have check (s : Shape m A) : Check (indexed enc n) (fun p=>shape p=s):=localCase ts (fun p=>hl p.1) (fun p=>hr p.1) hg.lift edge s
  let rc (s : Shape m A):=Fintype.card (Forest s L)
  let vc (s : Shape m A):=Fintype.card (LocalSites s L)
  have rootsC:=bounded_sum hn (fun x i=>rc (shape ⟨x,i⟩)) (finiteValue shape check rc)
  have sitesC:=bounded_sum hn (fun x i=>vc (shape ⟨x,i⟩)) (finiteValue shape check vc)
  obtain ⟨nr,tr,er⟩:=rootsC;obtain ⟨nv,tv,ev⟩:=sitesC
  refine ⟨⟨nr,tr,fun x=>(er x).trans ?_⟩,⟨nv,tv,fun x=>(ev x).trans ?_⟩⟩
  · change _=Fintype.card ((u : Test (games x) m)×Retained (games x) m L u)
    rw [Fintype.card_sigma]
    apply Fintype.sum_equiv (order (games x) m hm).symm
    intro i;exact (PortLocal.sizes (ts ⟨x,i⟩) (hl x) (hr x) L).1.symm
  · have eq : Fintype.card (Site (games x) m L)=Fintype.card ((u : Test (games x) m)×SitesAt (games x) m L u) :=
      Fintype.card_congr (Equiv.sigmaAssoc (fun u F=>PortTrees.Nodes (height u) (F : Retained (games x) m L u).val))
    change _=Fintype.card (Site (games x) m L)
    rw [eq,Fintype.card_sigma]
    apply Fintype.sum_equiv (order (games x) m hm).symm
    intro i;exact (PortLocal.sizes (ts ⟨x,i⟩) (hl x) (hr x) L).2.symm

/--
---
conclusion: Lax552819.PortCatalogTime.forest_time
---
At each numbered test, count the distinct left endpoints and the number below each edge endpoint. Query all projection entries. The resulting shape ranges over a finite set for fixed parameters. A finite lookup gives the numbers of local roots and vertices. Summing across the polynomial list of tests gives the two requested unary counts.
-/
theorem forest_time {games : Word→Game} (m A L : ℕ) (hm : 0<m) (hl : ∀x,(games x).leftAlphabet≤A)
    (hr : ∀x,(games x).rightAlphabet≤A) (hg : Poly id Game.bits games) :
    Poly id encodeNat (fun x=>nroot (games x) m L) ∧ Poly id encodeNat (fun x=>nsite (games x) m L) := by
  obtain ⟨roots,sites⟩:=forestCounts m A L hm hl hr (Writes.ofPoly hg)
  exact ⟨Writes.poly roots.encNat,Writes.poly sites.encNat⟩
end Lax552819Proofs.PortCatalogTime
