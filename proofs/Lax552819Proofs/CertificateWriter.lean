import Lax552819Proofs.CanonicalConversion
import Lax552819Proofs.TwinWriter
import Lax552819Proofs.MergeWriter
import Mathlib.Tactic

namespace Lax552819Proofs.CertificateConversion
open Lax552819.Widths Lax228581.TwinWidth Lax185574.PartialGraphs
open Lax185574.ConstructionSequences Lax185574.ConstructionWidth Lax552819Proofs.Conversion

namespace Checks
open Lax552819.Widths Lax552819.Algorithms Lax429075.Encoding Lax228581.TwinWidth
open Lax552819Proofs.TableWriter Lax552819Proofs.DisjointUnion
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity Lax253009Proofs.RegisteredBridge

def Check {X : Type} (enc : X→Bits) (p : X→Prop) :=
  ∃ test : Bits→Prop, FPPred test ∧ ∀x,test (enc x) ↔ p x

variable {X Y : Type} {enc : X→Bits} {enc' : Y→Bits} {P Q : X→Prop}

theorem Check.of_iff (p : Check enc P) (eq : ∀x,P x ↔ Q x) : Check enc Q := by
  obtain ⟨F,c,e⟩:=p
  exact ⟨F,c,fun x=>(e x).trans (eq x)⟩

theorem Check.and (p : Check enc P) (q : Check enc Q) : Check enc (fun x=>P x ∧ Q x) := by
  obtain ⟨F,c,e⟩:=p;obtain ⟨H,d,h⟩:=q
  exact ⟨_,c.and d,fun x=>and_congr (e x) (h x)⟩
theorem Check.or (p : Check enc P) (q : Check enc Q) : Check enc (fun x=>P x ∨ Q x) := by
  obtain ⟨F,c,e⟩:=p;obtain ⟨H,d,h⟩:=q
  exact ⟨_,c.or d,fun x=>or_congr (e x) (h x)⟩
theorem Check.not (p : Check enc P) : Check enc (fun x=>¬P x) := by
  obtain ⟨F,c,e⟩:=p;exact ⟨_,c.not,fun x=>not_congr (e x)⟩
theorem Check.lt {a b : X→ℕ} (aT : Counts enc a) (bT : Counts enc b) : Check enc (fun x=>a x<b x) := by
  obtain ⟨f,h,e⟩:=aT;obtain ⟨g,k,u⟩:=bT
  exact ⟨_,FPPred.lt h k,fun x=>by rw [e,u]⟩
theorem Check.eq {a b : X→ℕ} (aT : Counts enc a) (bT : Counts enc b) : Check enc (fun x=>a x=b x) := by
  obtain ⟨f,h,e⟩:=aT;obtain ⟨g,k,u⟩:=bT
  exact ⟨_,FPPred.eq h k,fun x=>by rw [e,u]⟩
theorem Check.flag [DecidablePred P] (p : Check enc P) : Writes enc (fun x=>[decide (P x)]) := by
  classical
  obtain ⟨F,c,e⟩:=p
  exact ⟨_,c.flag_mem_FP,fun x=>by simp only [e]⟩

theorem checked_exists {n : X→ℕ} (hn : Counts enc n) {p : ∀x,Fin (n x)→Prop}
    (hp : Check (indexed enc n) (fun t=>p t.1 t.2)) : Check enc (fun x=>∃i,p x i) := by
  obtain ⟨N,h,e⟩:=hn;obtain ⟨F,c,u⟩:=hp
  refine ⟨_,FPPred.exists_lt h c,fun x=>?_⟩
  rw [e]
  exact ⟨fun ⟨i,hi,k⟩ => ⟨⟨i,hi⟩,(u ⟨x,⟨i,hi⟩⟩).mp k⟩,fun ⟨i,k⟩ => ⟨i,i.isLt,(u ⟨x,i⟩).mpr k⟩⟩

theorem count_div {a b : X→ℕ} (x : Counts enc a) (y : Counts enc b) : Counts enc fun t=>a t / b t := by
  obtain ⟨f,h,e⟩:=x;obtain ⟨g,k,j⟩:=y
  exact ⟨_,h.div k,fun t=>by rw [e,j]⟩
theorem count_mod {a b : X→ℕ} (x : Counts enc a) (y : Counts enc b) : Counts enc fun t=>a t % b t := by
  obtain ⟨f,h,e⟩:=x;obtain ⟨g,k,j⟩:=y
  exact ⟨_,h.mod k,fun t=>by rw [e,j]⟩
theorem count_min {a b : X→ℕ} (x : Counts enc a) (y : Counts enc b) : Counts enc fun t=>min (a t) (b t) := by
  obtain ⟨f,h,e⟩:=x;obtain ⟨g,k,j⟩:=y
  exact ⟨_,h.min k,fun t=>by rw [e,j]⟩

theorem bit_test {w : X→Bits} {i : X→ℕ} (hw : Writes enc w) (hi : Counts enc i) :
    Check enc (fun x=>bitOf (w x) (i x)=true) := by
  obtain ⟨F,h,e⟩:=hw;obtain ⟨J,k,t⟩:=hi
  have cut : FPPred fun z=>bitOf (F z) (J z)=true := by
    apply FPPred.of_flag
    simpa only [bitAt_eq,List.length_replicate] using
      (binFn_mem_FP (g := bitAt) Cobham.bitAtFn k.mem_FP h)
  exact ⟨_,cut,fun x=>by rw [e,t]⟩

theorem mat_bit (n : ℕ) (R : Fin n→Fin n→Prop) (a b : Fin n) :
    bitOf (matrix n R) (a.val*n+b.val)=true ↔ R a b := by
  classical
  let l := List.ofFn (fun u : Fin n=>List.ofFn fun v : Fin n => decide (R u v))
  have len : ∀ row∈l,row.length=n := by
    intro z hz
    obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hz
    simp
  have row := slice l len a.val (by simp [l])
  change bitOf l.flatten (a.val*n+b.val)=true ↔ _
  have bnd : b.val<((l.flatten.drop (a.val*n)).take n).length := by rw [row];simp [l]
  have entry : ((l.flatten.drop (a.val*n)).take n)[b.val] = decide (R a b) := by simp [row,l]
  have hlt : a.val*n+b.val<l.flatten.length := by simp only [List.length_take,List.length_drop] at bnd;omega
  rw [bitOf_eq_getElem hlt]
  simp only [List.getElem_take,List.getElem_drop] at entry
  simp [entry]

theorem checked_matrix {n : X→ℕ} (hn : Counts enc n) (R : ∀x,Fin (n x)→Fin (n x)→Prop)
    (entry : Check (indexed (indexed enc n) (fun p=>n p.1)) (fun p=>R p.1.1 p.1.2 p.2)) :
    Writes enc (fun x=>matrix (n x) (R x)) := by
  classical
  let word (p : Σx,Fin (n x)) (i : Fin (n p.1)) := [decide (R p.1 p.2 i)]
  have line := enumerate (n:=fun p : Σx,Fin (n x)=>n p.1) (row:=word) hn.lift entry.flag
  have table := enumerate (row:=fun x i => (List.ofFn (word ⟨x,i⟩)).flatten) hn line
  apply table.congr
  intro x
  have singles {A : Type} (f : A→Bool) (l : List A) : (l.map (fun i=>[f i])).flatten=l.map f := by
    induction l with | nil => rfl | cons a l ih => simp [ih]
  simp [word,matrix,List.ofFn_eq_map,singles]

end Checks

namespace Writer
open Checks
open Lax552819.Widths Lax552819.Algorithms Lax429075.Encoding Lax228581.TwinWidth
open Lax552819Proofs.TableWriter Lax552819Proofs.DisjointUnion
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity Lax253009Proofs.RegisteredBridge

variable {X : Type} {enc : X→Bits}

structure Data {X : Type} (enc : X→Bits) where
  G : X→Graph
  budget : X→ℕ
  seq : (x : X)→PartitionSequence (G x).edges (budget x)
  track : (x : X)→Canonical.Track (seq x)
  size : Counts enc fun x=>(G x).n
  clock : Counts enc fun x=>(seq x).stepCount
  graphBits : Writes enc fun x=>matrix (G x).n (G x).edges.Adj
  partitionBits : Writes enc fun x=>partBody (seq x)

def Data.lift (D : Data enc) (m : X→ℕ) : Data (indexed enc m) where
  G p := D.G p.1
  budget p := D.budget p.1
  seq p := D.seq p.1
  track p := D.track p.1
  size := D.size.lift
  clock := D.clock.lift
  graphBits := D.graphBits.lift
  partitionBits := D.partitionBits.lift

abbrev Data.N (D : Data enc) (x : X) := (D.G x).n
abbrev Data.Point (D : Data enc) := (x : X)→Fin (D.N x)
abbrev Data.num (D : Data enc) (a : D.Point) := Counts enc (fun x=>(a x).val)

theorem adj (D : Data enc) (a b : D.Point) (ha : D.num a) (hb : D.num b) :
    Check enc (fun x=>(D.G x).edges.Adj (a x) (b x)) :=
  (bit_test D.graphBits ((ha.mul D.size).add hb)).of_iff fun x=>mat_bit (D.N x) (D.G x).edges.Adj (a x) (b x)

theorem together_eq {n : ℕ} (c : Fin n→ℕ) (x y : Fin n) : together (blocks c) x y ↔ c x=c y := by
  constructor
  · rintro ⟨B,mem,hx,hy⟩
    obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp mem
    exact (mem_fiber.mp hx).trans (mem_fiber.mp hy).symm
  · intro eq
    exact ⟨_,active c y,mem_fiber.mpr eq,mem_fiber.mpr rfl⟩

theorem same (D : Data enc) (i : X→ℕ) (hi : Counts enc i) (range : ∀x,i x≤(D.seq x).stepCount)
    (a b : D.Point) (ha : D.num a) (hb : D.num b) :
    Check enc (fun x=>(D.track x).colors (i x) (a x)=(D.track x).colors (i x) (b x)) := by
  have block := D.partitionBits.chunk hi (D.size.mul D.size)
  obtain h := bit_test block ((ha.mul D.size).add hb)
  apply h.of_iff
  intro x
  change bitOf (chunk (partBody (D.seq x)) (i x) (D.N x*D.N x)) _=true ↔ _
  rw [part_lookup _ _ (range x)]
  exact (mat_bit _ _ _ _).trans (by rw [←(D.track x).atParts _ (range x),together_eq])

theorem cross (D : Data enc) (i : X→ℕ) (hi : Counts enc i) (range : ∀x,i x≤(D.seq x).stepCount)
    (a b : D.Point) (ha : D.num a) (hb : D.num b) (edge : Bool) :
    Check enc (fun x=>∃ u v : Fin (D.N x),
      (D.track x).colors (i x) u=(D.track x).colors (i x) (a x) ∧
      (D.track x).colors (i x) v=(D.track x).colors (i x) (b x) ∧
      ((D.G x).edges.Adj u v ↔ edge=true)) := by
  let A := D.lift D.N
  let B := A.lift A.N
  apply checked_exists D.size
  apply checked_exists A.size
  let u : B.Point := fun x=>x.1.2
  let v : B.Point := fun x=>x.2
  have hu : B.num u := (index (enc:=enc) (n:=D.N)).lift
  have hv : B.num v := index
  have left := same B (fun x=>i x.1.1) hi.lift.lift (fun x=>range x.1.1) u (fun x=>a x.1.1) hu ha.lift.lift
  have right := same B (fun x=>i x.1.1) hi.lift.lift (fun x=>range x.1.1) v (fun x=>b x.1.1) hv hb.lift.lift
  have bit:=adj B u v hu hv
  cases edge
  · exact (left.and (right.and bit.not)).of_iff fun _=>by simp [A,B,u,v,Data.lift]
  · exact (left.and (right.and bit)).of_iff fun _=>by simp [A,B,u,v,Data.lift]

theorem localNear (D : Data enc) (i : X→ℕ) (hi : Counts enc i) (range : ∀x,i x≤(D.seq x).stepCount)
    (a b : D.Point) (ha : D.num a) (hb : D.num b) :
    Check enc (fun x=>near (D.G x).edges ((D.track x).colors (i x)) (a x) (b x)) := by
  classical
  have result := (same D i hi range a b ha hb).or
    ((cross D i hi range a b ha hb true).and (cross D i hi range a b ha hb false))
  apply result.of_iff
  intro x
  simp only [near,Homogeneous,mem_fiber,iff_true,Bool.false_eq_true,iff_false,exists_and_left,not_or,not_forall,exists_prop,not_not]
  exact or_congr Iff.rfl and_comm

theorem pairSeen (D : Data enc) (i k : X→ℕ) (hi : Counts enc i) (hk : Counts enc k)
    (range : ∀x,i x≤(D.seq x).stepCount) (a b : D.Point) (ha : D.num a) (hb : D.num b) :
    Check enc (fun x=>Canonical.seen ((D.track x).colors (i x)) (k x) (a x) (b x)) := by
  let A := D.lift D.N
  let B := A.lift A.N
  apply checked_exists D.size
  apply checked_exists A.size
  let u : B.Point := fun x=>x.1.2
  let v : B.Point := fun x=>x.2
  have hu : B.num u := (index (enc:=enc) (n:=D.N)).lift
  have hv : B.num v := index
  have test := same B (fun x=>i x.1.1) hi.lift.lift (fun x=>range x.1.1)
  have f := test (fun x=>a x.1.1) u ha.lift.lift hu
  have g := test (fun x=>b x.1.1) v hb.lift.lift hv
  have h := test (fun x=>b x.1.1) u hb.lift.lift hu
  have j := test (fun x=>a x.1.1) v ha.lift.lift hv
  exact (Check.lt ((hu.mul B.size).add hv) hk.lift.lift).and ((f.and g).or (h.and j))

theorem maskRead (D : Data enc) (t : X→ℕ) (ht : Counts enc t) (valid : ∀x,t x<Canonical.length (D.seq x))
    (a b : D.Point) (ha : D.num a) (hb : D.num b) :
    let i x := t x / Canonical.slots (D.N x)
    let k x := t x % Canonical.slots (D.N x)
    Check enc (fun x=>Canonical.mask (D.G x).edges ((D.track x).colors (i x)) ((D.track x).colors (i x+1)) (k x) (a x) (b x)) := by
  let S x:=Canonical.slots (D.N x)
  let i x:=t x/S x
  let k x:=t x%S x
  let j x:=min (i x+1) (D.seq x).stepCount
  have hs : Counts enc S := (D.size.mul D.size).add (Counts.const 1)
  have hi : Counts enc i := count_div ht hs
  have hk : Counts enc k := count_mod ht hs
  have hj : Counts enc j := count_min (hi.add (Counts.const 1)) D.clock
  have pos (x : X) : 0<S x := by dsimp [S,Canonical.slots];omega
  have range (x : X) : i x≤(D.seq x).stepCount := by
    have l : t x≤(D.seq x).stepCount*S x := Nat.le_of_lt_succ (valid x)
    exact (Nat.div_le_div_right l).trans_eq (Nat.mul_div_cancel _ (pos x))
  have read := (localNear D i hi range a b ha hb).or
    ((localNear D j hj (fun x=>min_le_right ..) a b ha hb).and (pairSeen D i k hi hk range a b ha hb))
  apply read.of_iff
  intro x
  change _ ↔ Canonical.mask (D.G x).edges ((D.track x).colors (i x)) ((D.track x).colors (i x+1)) (k x) (a x) (b x)
  by_cases more : i x<(D.seq x).stepCount
  · simp only [j,min_eq_left (show i x+1≤_ from more),Canonical.mask]
  · have eq : i x=(D.seq x).stepCount := by have := range x;omega
    have high := Nat.div_mul_le_self (t x) (S x)
    change i x*S x≤t x at high
    have low : t x≤(D.seq x).stepCount*S x := Nat.le_of_lt_succ (valid x)
    have endAt : t x=(D.seq x).stepCount*S x := by rw [eq] at high;omega
    have ke : k x=0 := by simp [k,endAt]
    simp [Canonical.mask,ke,Canonical.seen]

theorem state_writes (D : Data enc) (t : X→ℕ) (ht : Counts enc t) (valid : ∀x,t x<Canonical.length (D.seq x)) :
    Writes enc fun x=>stateRow (Canonical.row (D.seq x) (D.track x) (t x)) := by
  classical
  let A:=D.lift D.N
  let B:=A.lift A.N
  let u : B.Point := fun x=>x.1.2
  let v : B.Point := fun x=>x.2
  have hu : B.num u := (index (enc:=enc) (n:=D.N)).lift
  have hv : B.num v := index
  let tt (x : Σ p : Σ x,Fin (D.N x), Fin (A.N p)) := t x.1.1
  have time : Counts _ tt := ht.lift.lift (m:=A.N)
  have range (x) : tt x<Canonical.length (B.seq x) := valid x.1.1
  let T x := Canonical.slots (B.N x)
  have slots : Counts _ T := (B.size.mul B.size).add (Counts.const 1)
  let i x:=tt x/T x
  have good (x) : i x≤(B.seq x).stepCount := by
    have p : 0<T x := by dsimp [T,Canonical.slots];omega
    have h : tt x≤(B.seq x).stepCount*T x := Nat.le_of_lt_succ (range x)
    exact (Nat.div_le_div_right h).trans_eq (Nat.mul_div_cancel _ p)
  have col := same B i (count_div time slots) good u v hu hv
  have edge := adj B u v hu hv
  have sep := (Check.eq hu hv).not.of_iff fun x=>(not_congr Fin.ext_iff).symm
  have vis := maskRead B tt time range u v hu hv
  let row x := Canonical.row (D.seq x) (D.track x) (t x)
  have colors := checked_matrix D.size (fun x a b=>(row x).color a=(row x).color b) col
  have edges := checked_matrix D.size (fun x=>(row x).edge.Adj) (edge.and vis)
  have nonedges := checked_matrix D.size (fun x=>(row x).nonEdge.Adj) ((sep.and edge.not).and vis)
  exact (colors.append edges).append nonedges

theorem writes (D : Data enc) :
    Writes enc fun x=>certificateBits (.merge 1) (⟨Canonical.rows (D.seq x) (D.track x), Canonical.valid _ _⟩ : Construction (D.G x)) := by
  let len x:=Canonical.length (D.seq x)
  have clock : Counts enc len := (D.clock.mul ((D.size.mul D.size).add (Counts.const 1))).add (Counts.const 1)
  let T:=D.lift len
  let row (x : X) (i : Fin (len x)):=stateRow (Canonical.row (D.seq x) (D.track x) i.val)
  have each := state_writes T (fun p=>p.2.val) index (fun p=>p.2.isLt)
  have all := enumerate (row:=row) clock each
  apply (clock.encNat.append all).congr
  intro x
  simp [certificateBits,Canonical.rows,row,len,stateRow,List.ofFn_eq_map,List.flatMap_def,Function.comp_def]

end Writer

open Lax552819.Widths Lax552819.Algorithms Lax185574.ConstructionWidth
open Lax552819Proofs.TableWriter Lax552819Proofs.DisjointUnion

/--
---
conclusion: Lax552819.CertificateConversion.family
---
Read the graph and partition matrices of the supplied polynomial-time family. Whether two parts are mixed is a bounded test for both an edge and a nonedge. A bounded pair search decides whether their ordered color pair has already been scanned. Write the color, edge and nonedge matrices of each state using these tests. The same output serves all radii.
-/
theorem family (f : Family .twin) :
    ∃ h : Family (.merge 1), (∀ x,h.graph x=f.graph x) ∧ ∀ x r B,
      RedBallBound (f.sequence x).2 r B → constructionWidth r (h.sequence x).val ≤ B+1 := by
  classical
  let s x := (f.sequence x).2
  let C x := (Canonical.track_exists (s x)).some
  have graph := Writes.ofPoly f.writeGraph
  have trace := Writes.ofPoly f.writeSequence
  let D : Writer.Data id := {
    G := f.graph
    budget := fun x=>(f.sequence x).1
    seq := s
    track := C
    size := first graph
    clock := first trace
    graphBits := body graph
    partitionBits := body trace }
  let h : Family (.merge 1) := {
    graph := f.graph
    sequence x := ⟨Canonical.rows (s x) (C x),Canonical.valid _ _⟩
    writeGraph := f.writeGraph
    writeSequence := Writes.poly (Writer.writes D)
    writeQuery := f.writeQuery }
  exact ⟨h,fun _=>rfl,fun x _ _ cap=>Canonical.width_bound (s x) (C x) cap⟩

end Lax552819Proofs.CertificateConversion
