import Lax552819Proofs.CertificateWriter
import Lax552819.TimedWriter
import Mathlib.Tactic

namespace Lax552819Proofs.TimedWriter
open Lax552819 Lax552819.TimedWriter
open Widths Algorithms ContractionStages Lax228581.TwinWidth Lax429075.Encoding Lax434930.PolynomialTime

private theorem initial (G : Graph) (d : ℕ) : ∀A∈singletonPartition (Fin G.n),redDegree G.edges (singletonPartition _) A≤d := by
  classical
  intro A hA
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hA
  have all (B : Finset (Fin G.n)) (hB : B∈singletonPartition _) : Homogeneous G.edges {x} B := by
    obtain ⟨y,_,rfl⟩:=Finset.mem_image.mp hB
    by_cases e:G.edges.Adj x y
    · exact .inl (by simpa using e)
    · exact .inr (by simpa using e)
  have none : {B | B∈singletonPartition (Fin G.n) ∧ B≠{x} ∧ ¬Homogeneous G.edges {x} B}=(∅:Set (Finset (Fin G.n))) :=
    Set.eq_empty_iff_forall_notMem.mpr (fun _ ⟨h,_,n⟩=>n (all _ h))
  simp [redDegree,none]

/--
---
conclusion: Lax552819.TimedWriter.extract
---
Induct on the original timetable. A skipped round preserves the partition. A flagged round appends precisely its binary merge, with its width proof, to the emitted sequence. The resulting certificate contains exactly the retained matrices.
-/
theorem extract {G : Graph} {d : ℕ} (t : Tape G d) :
    ∃s : PartitionSequence G.edges d, certificateBits .twin ⟨d,s⟩=encodeNat (count t t.ticks)++emitted t t.ticks := by
  classical
  let entry (P : Blocks (Fin G.n)) := matrix G.n (fun u v=>∃B∈P,u∈B ∧ v∈B)
  have prefixRun (k : ℕ) (hk : k≤t.ticks) : ∃ f : ℕ→Blocks (Fin G.n),
      f 0=singletonPartition _ ∧ f (count t k)=t.state k ∧
      (∀i<count t k, Step G.edges d (f i) (f (i+1))) ∧
      (List.range (count t k+1)).flatMap (fun i=>entry (f i))=emitted t k := by
    induction k with
    | zero=>exact ⟨fun _=>t.state 0,t.starts,rfl,by simp [count],by simp [count,emitted,entry,row]⟩
    | succ k ih=>
      obtain ⟨f,start,last,step,body⟩:=ih (by omega)
      cases test:t.keep k with
      | false=>
        have same := t.unchanged k (by omega) test
        have n:count t (k+1)=count t k := by simp [count,List.range_succ,test]
        have bytes:emitted t (k+1)=emitted t k := by simp [emitted,List.range_succ,test]
        exact ⟨f,start,n ▸ last.trans same.symm,n ▸ step,by rw [n,bytes,body]⟩
      | true=>
        let n:=count t k
        let g (i : ℕ) := if i=n+1 then t.state (k+1) else f i
        have len:count t (k+1)=n+1 := by simp [count,n,List.range_succ,test]
        have bytes:emitted t (k+1)=emitted t k++row t (k+1) := by simp [emitted,List.range_succ,test,List.append_assoc]
        refine ⟨g,by simpa [g] using start,by simp [len,g],?_,?_⟩
        · intro i hi
          rw [len] at hi
          by_cases e:i=n
          · subst i
            simpa [g,last,n] using t.merges k (by omega) test
          · have a:i<n:=by omega
            simpa [g,e,show i≠n+1 by omega,show i+1≠n+1 by omega] using step i a
        · have prev : (List.range (n+1)).flatMap (fun i=>entry (g i))=emitted t k := by
            rw [←body]
            apply List.flatMap_congr
            intro i h
            have hi:=List.mem_range.mp h
            simp [g,show i≠n+1 by omega]
          rw [len,List.range_succ,List.flatMap_append,prev,bytes]
          simp [g,entry,row]
  obtain ⟨f,start,last,steps,body⟩:=prefixRun t.ticks le_rfl
  let s : PartitionSequence G.edges d :=
    ⟨count t t.ticks,f,start,last ▸ t.ends,fun i h=>(steps i h).1,fun i h A ha=>by
      cases i with
      | zero=>rw [start] at ha ⊢;exact initial G d _ ha
      | succ i=>exact (steps i (by omega)).2 A ha⟩
  exact ⟨s,congrArg (encodeNat (count t t.ticks)++·) body⟩

open Lax552819Proofs.TableWriter Lax552819Proofs.CertificateConversion.Checks
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity Lax253009Proofs.RegisteredBridge

private theorem choice {X : Type} {enc : X→Word} {p : X→Prop} [DecidablePred p] {a b : X→Word}
    (test : Check enc p) (wa : Writes enc a) (wb : Writes enc b) : Writes enc (fun x=>if p x then a x else b x) := by
  classical
  obtain ⟨t,h,e⟩:=test;obtain ⟨f,bf,ef⟩:=wa;obtain ⟨g,bg,eg⟩:=wb
  exact ⟨_,h.ite_mem_FP bf bg,fun x=>by simp only [e,ef,eg]⟩

private theorem selectBytes {X : Type} {enc : X→Word} {k : X→ℕ} (n : Counts enc k) (flag : X→ℕ→Bool)
    (test : Check (indexed enc k) (fun p=>flag p.1 p.2.val=true)) (line : X→ℕ→Word)
    (rowT : Writes (indexed enc k) (fun p=>line p.1 p.2.val)) :
    Writes enc (fun x=>(List.range (k x)).flatMap fun i=>if flag x i then line x i else []) := by
  let data (x : X) (i : Fin (k x)):=if flag x i then line x i else []
  have hr : Writes (indexed enc k) (fun p=>data p.1 p.2):=choice test rowT (Writes.const [])
  apply (enumerate (row:=data) n hr).congr
  intro x
  rw [List.ofFn_eq_map,←List.flatMap_def]
  exact flatMap_range_finRange _ _ _ (fun _ _=>rfl) |>.symm

private theorem rowAt {G : Graph} {d : ℕ} (t : Tape G d) (i : ℕ) (hi : i≤t.ticks) :
    ((tables t).drop (i*(G.n*G.n))).take (G.n*G.n)=row t i := by
  let rows:=(List.range (t.ticks+1)).map (row t)
  have len : ∀w∈rows,w.length=G.n*G.n := by
    rintro w h;obtain ⟨j,_,rfl⟩:=List.mem_map.mp h;exact matrix_length ..
  have b:i<rows.length:=by simp [rows];omega
  simpa [tables,rows,List.flatMap_def] using slice rows len i b

/--
---
conclusion: Lax552819.TimedWriter.compile
---
Scan the polynomial timetable and its flags. Count retained rounds in unary, emit the initial matrix, then concatenate the matrices of the actual merges. Every emitted partition satisfies the original width bound. Prefixing the graph encoding writes the associated threshold requests.
-/
theorem compile {graphs : Word→Graph} {d : ℕ} (t : (x : Word)→Tape (graphs x) d)
    (graph_time : Poly id Graph.bits graphs)
    (clock_time : Poly id encodeNat (fun x=>(t x).ticks))
    (flag_time : Poly id id (fun x=>flags (t x)))
    (table_time : Poly id id (fun x=>tables (t x))) :
    ∃ f : Family .twin,(∀x,f.graph x=graphs x) ∧ ∀x,width .twin (f.sequence x)≤d := by
  classical
  choose s spec using fun x=>extract (t x)
  have hg:=Writes.ofPoly graph_time
  have ticks : Counts id (fun x=>(t x).ticks) := by
    have w:=Writes.ofPoly clock_time
    obtain ⟨f,h,e⟩:=w
    exact ⟨_,(UnaryFn.length h).sub (UnaryFn.const 1),fun x=>by have eq:=e x;change f x=encodeNat _ at eq;change (f x).length-1=(t x).ticks;rw [eq];simp [encodeNat]⟩
  have n : Counts id (fun x=>(graphs x).n):=Lax552819Proofs.TableWriter.first hg
  have stored := Writes.ofPoly table_time
  have table0 : Writes id (fun x=>row (t x) 0):= ((stored.chunk (Counts.const 0) (n.mul n))).congr (fun x=>rowAt _ 0 (Nat.zero_le _))
  let k:=fun x=>(t x).ticks
  let src:=indexed id k
  have oneMore : Counts src (fun p=>p.2.val+1):=index.add (Counts.const 1)
  have line : Writes src (fun p=>row (t p.1) (p.2.val+1)) :=
    (stored.lift.chunk oneMore ((n.mul n).lift)).congr (fun p=>rowAt _ _ (by have h:=p.2.isLt;exact h))
  have hflag : Check src (fun p=>(t p.1).keep p.2.val=true) := by
    refine (bit_test (Writes.ofPoly flag_time).lift index).of_iff ?_
    intro p
    have h:p.2.val<(flags (t p.1)).length:=by simpa [flags,k] using p.2.isLt
    change bitOf (flags (t p.1)) p.2.val=true ↔ _
    rw [bitOf_eq_getElem h];simp [flags]
  have digits := selectBytes ticks (fun x=>(t x).keep) hflag (fun _ _=>[true]) (Writes.const [true])
  have number : Counts id (fun x=>count (t x) (t x).ticks) := by
    obtain ⟨f,h,e⟩:=digits
    refine ⟨_,UnaryFn.length h,fun x=>?_⟩
    rw [e x]
    have num (l : List ℕ) : (l.flatMap (fun i=>if (t x).keep i then [true] else [])).length=(l.filter (t x).keep).length := by
      induction l with
      | nil=>rfl
      | cons a l ih=>cases v:(t x).keep a <;> simp [v,ih]
    exact num _
  have body:=table0.append (selectBytes ticks (fun x=>(t x).keep) hflag (fun x i=>row (t x) (i+1)) line)
  let family : Family .twin := {
    graph:=graphs
    sequence:=fun x=>⟨d,s x⟩
    writeGraph:=graph_time
    writeSequence:=Writes.poly ((number.encNat.append body).congr (fun x=>(spec x).symm))
    writeQuery:=fun k=>Writes.poly ((Writes.const (true::encodeNat k)).append hg) }
  refine ⟨family,fun _=>rfl,fun x=>?_⟩
  change contractionWidth (s x)≤d
  unfold contractionWidth
  apply Finset.sup_le
  intro i hi
  exact Finset.sup_le (fun A hA=>(s x).redDegree_le i (by have e:=Finset.mem_range.mp hi;omega) hA)
end Lax552819Proofs.TimedWriter
