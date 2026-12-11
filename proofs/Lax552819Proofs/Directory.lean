import Lax552819.Directory
import Lax552819Proofs.CertificateWriter
import Mathlib.Tactic

namespace Lax552819Proofs.Directory
open Lax552819.Directory
open Lax552819.Algorithms Lax434930.PolynomialTime Lax429075.Encoding
open Lax552819Proofs.TableWriter Lax552819Proofs.CertificateConversion.Checks
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity Lax253009Proofs.RegisteredBridge
variable {N : ℕ}

/--
---
conclusion: Lax552819.Directory.rank
---
The increasing bijection carries the indices below the current rank exactly onto the retained addresses preceding its value. These indices form an interval of the given cardinality.
-/
theorem rank (s : Finset (Fin N)) (r : Fin s.card) :
    before s ((atRank s r).val.val)=r.val := by
  let idx := s.orderEmbOfFin rfl
  have image : (Finset.Iio r).image idx=s.filter (fun j=>j.val<(atRank s r).val.val) := by
    ext x
    constructor
    · intro h;obtain ⟨i,lt,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨(atRank s i).property,idx.strictMono (Finset.mem_Iio.mp lt)⟩
    · intro h;obtain ⟨hx,lt⟩:=Finset.mem_filter.mp h
      let i := (atRank s).symm ⟨x,hx⟩
      have eq : idx i=x:=congrArg Subtype.val ((atRank s).apply_symm_apply _)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_Iio.mpr (idx.lt_iff_lt.mp (by change (idx i).val<(idx r).val;rw [eq];exact lt)),eq⟩
  rw [before,←image,Finset.card_image_of_injective _ idx.injective,Fin.card_Iio]

/--
---
conclusion: Lax552819.Directory.unrank
---
The prefix count up to and including an address fits the rank precisely before the indexed position. At that position the retained address strictly increases the count. Counting the preceding indices recovers its numerical address.
-/
theorem unrank (s : Finset (Fin N)) (r : Fin s.card) :
    (Finset.univ.filter (fun j : Fin N=>before s (j.val+1)≤r.val)).card=(atRank s r).val.val := by
  let a:=(atRank s r).val
  have rk : before s a.val=r.val:=rank s r
  have filt : (Finset.univ.filter (fun j : Fin N=>before s (j.val+1)≤r.val))=Finset.Iio a := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio,Fin.lt_def]
    constructor
    · intro le
      by_contra h
      have sub : s.filter (fun i=>i.val<a.val) ⊂ s.filter (fun i=>i.val<j.val+1) := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨fun i hi=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,by have h0:=(Finset.mem_filter.mp hi).2;omega⟩,?_⟩
        intro eq
        have belongs : a∈s.filter (fun i=>i.val<j.val+1):=Finset.mem_filter.mpr ⟨(atRank s r).property,by omega⟩
        rw [←eq] at belongs
        exact (Nat.lt_irrefl _) (Finset.mem_filter.mp belongs).2
      have lt : before s a.val < before s (j.val+1):=Finset.card_lt_card sub
      omega
    · intro lt
      rw [←rk]
      exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,by have h0:=(Finset.mem_filter.mp hi).2;omega⟩)
  rw [filt,Fin.card_Iio]

variable {X Y : Type} {enc : X→Word} {other : Y→Word}

theorem pairWrites {a b : X→Word} (ha : Writes enc a) (hb : Writes enc b) : Writes enc (fun x=>pair (a x) (b x)) := by
  obtain ⟨f,h,e⟩:=ha;obtain ⟨u,t,v⟩:=hb
  exact ⟨_,Cobham.pairFn_mem_FP h t,fun x=>by rw [e,v]⟩

theorem checkComp {f : Y→X} {p : X→Prop} (input : Writes other (enc ∘ f)) (test : Check enc p) :
    Check other (fun y=>p (f y)) := by
  obtain ⟨u,t,e⟩:=input;obtain ⟨h,k,v⟩:=test
  exact ⟨_,k.comp t,fun y=>by rw [e y];exact v (f y)⟩

theorem checkedCard {n : X→ℕ} (hn : Counts enc n) (S : (x : X)→Finset (Fin (n x)))
    (test : Check (indexed enc n) (fun p=>p.2∈S p.1)) : Counts enc (fun x=>(S x).card) := by
  let data (x : X) (i : Fin (n x)) := if i∈S x then [true] else []
  obtain ⟨P,hP,eqP⟩:=test
  classical
  have entry : Writes (indexed enc n) (fun p=>data p.1 p.2) :=
    ⟨_,hP.ite_mem_FP (constFn_mem_FP [true]) (constFn_mem_FP []),fun p=>by simp [data,eqP p]⟩
  obtain ⟨u,t,e⟩:=enumerate (row:=data) hn entry
  refine ⟨_,UnaryFn.length t,fun x=>?_⟩
  rw [e x,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  simp [data,apply_ite List.length]

structure Scan (enc : X→Word) (n : X→ℕ) (cells : (x : X)→Finset (Fin (n x))) : Prop where
  size : Counts enc n
  member : Check (indexed enc n) (fun p=>p.2∈cells p.1)

variable {n : X→ℕ} {cells : (x : X)→Finset (Fin (n x))}

theorem Scan.comp {f : Y→X} (src : Scan enc n cells) (baseT : Writes other (enc ∘ f)) :
    Scan other (fun y=>n (f y)) (fun y=>cells (f y)) where
  size:=Counts.comp baseT src.size
  member:=by
    let lift (p : (y : Y)×Fin (n (f y))) : (x : X)×Fin (n x):=⟨f p.1,p.2⟩
    have wr : Writes (indexed other (fun y=>n (f y))) (indexed enc n ∘ lift) :=
      pairWrites baseT.lift (index.rep true)
    exact checkComp wr src.member

theorem Scan.total (src : Scan enc n cells) : Counts enc fun x=>(cells x).card :=
  checkedCard src.size cells src.member

theorem Scan.rankCount (src : Scan enc n cells) {k : X→ℕ} (hk : Counts enc k) :
    Counts enc fun x=>before (cells x) (k x) := by
  apply checkedCard src.size (fun x=>(cells x).filter (fun i=>i.val<k x))
  exact (src.member.and (Check.lt index hk.lift)).of_iff (by intro p;simp)

theorem Scan.indexCount (src : Scan enc n cells) (r : (x : X)→Fin (cells x).card)
    (hr : Counts enc fun x=>(r x).val) : Counts enc fun x=>((atRank (cells x) (r x)).val).val := by
  let enc' := indexed enc n
  have nested : Scan enc' (fun p=>n p.1) (fun p=>cells p.1):=src.comp (f:=Sigma.fst) base
  have pre : Counts enc' (fun p=>before (cells p.1) (p.2.val+1)):=nested.rankCount (index.add (Counts.const 1))
  let valid (x : X) := Finset.univ.filter (fun j : Fin (n x)=>before (cells x) (j.val+1)≤(r x).val)
  have flag : Check enc' (fun p=>p.2∈valid p.1):=(Check.lt hr.lift pre).not.of_iff (by simp [valid])
  obtain ⟨f,t,e⟩:=checkedCard src.size valid flag
  exact ⟨f,t,fun x=>(e x).trans (unrank _ _)⟩

end Lax552819Proofs.Directory
