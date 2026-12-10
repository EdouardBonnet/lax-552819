import Lax552819Proofs.UnionTwin
import Lax552819.Algorithms
import Lax253009Proofs.RegisteredBridge.GraphAlgorithm
import Lax253009Proofs.RegisteredBridge.MultitapeTransducer
import Lax253009Proofs.RegisteredBridge.TM2Functions

namespace Lax552819Proofs.TableWriter

open Lax552819.Widths Lax552819.Algorithms Lax429075.Encoding
open Lax552819Proofs.DisjointUnion
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity Lax253009Proofs.RegisteredBridge

abbrev Bits := List Bool

def Writes {X : Type} (enc : X → Bits) (f : X → Bits) : Prop :=
  ∃ F : Bits → Bits, F ∈ FP ∧ ∀ x, F (enc x) = f x

def Counts {X : Type} (enc : X → Bits) (f : X → ℕ) : Prop :=
  ∃ n : Bits → ℕ, UnaryFn n ∧ ∀ x, n (enc x) = f x

variable {X Y : Type} {enc : X → Bits} {other : Y → Bits}

theorem Writes.congr {f g : X → Bits} (hf : Writes enc f) (h : ∀ x, f x = g x) : Writes enc g := by
  obtain ⟨F,p,e⟩ := hf
  exact ⟨F,p,fun x => (e x).trans (h x)⟩

theorem Writes.const (w : Bits) : Writes enc (fun _ => w) := ⟨_,constFn_mem_FP _,fun _ => rfl⟩

theorem Writes.append {f g : X → Bits} (hf : Writes enc f) (hg : Writes enc g) :
    Writes enc (fun x => f x ++ g x) := by
  obtain ⟨F,p,e⟩ := hf
  obtain ⟨G,q,h⟩ := hg
  exact ⟨_,Cobham.appendFn_mem_FP p q,fun x => by rw [e,h]⟩

theorem Writes.comp {p : X → Y} {f : Y → Bits} (h : Writes enc (other ∘ p)) (hf : Writes other f) :
    Writes enc (f ∘ p) := by
  obtain ⟨F,a,e⟩ := h
  obtain ⟨G,b,h⟩ := hf
  exact ⟨_,mem_FP_comp a b,fun x => by simp only [Function.comp_apply,e,h]⟩

theorem Writes.fp {f : Bits → Bits} (h : Writes id f) : f ∈ FP := by
  obtain ⟨F,a,e⟩ := h
  exact mem_FP_of_eq a e

theorem Writes.ofPoly {Z : Type} {out : Z → Bits} {f : Bits → Z} (h : Poly id out f) :
    Writes id (fun x => out (f x)) := ⟨_,encoded_mem_FP h.some,fun _ => rfl⟩

theorem Writes.poly {Z : Type} {out : Z → Bits} {f : Bits → Z}
    (h : Writes id (fun x => out (f x))) : Poly id out f := by
  obtain ⟨M⟩ := FP_registered_computer h.fp
  exact ⟨{M with outputsFun := M.outputsFun}⟩

theorem Counts.const (c : ℕ) : Counts enc (fun _ => c) := ⟨_,UnaryFn.const c,fun _ => rfl⟩

theorem Counts.add {f g : X → ℕ} (hf : Counts enc f) (hg : Counts enc g) :
    Counts enc (fun x => f x + g x) := by
  obtain ⟨F,p,e⟩ := hf; obtain ⟨G,q,h⟩ := hg
  exact ⟨_,p.add q,fun x => by rw [e,h]⟩

theorem Counts.mul {f g : X → ℕ} (hf : Counts enc f) (hg : Counts enc g) :
    Counts enc (fun x => f x * g x) := by
  obtain ⟨F,p,e⟩ := hf; obtain ⟨G,q,h⟩ := hg
  exact ⟨_,p.mul q,fun x => by rw [e,h]⟩

theorem Counts.sub {f g : X → ℕ} (hf : Counts enc f) (hg : Counts enc g) :
    Counts enc (fun x => f x - g x) := by
  obtain ⟨F,p,e⟩ := hf; obtain ⟨G,q,h⟩ := hg
  exact ⟨_,p.sub q,fun x => by rw [e,h]⟩

theorem chooseLT {a b : X → ℕ} {f g : X → Bits} (ha : Counts enc a) (hb : Counts enc b)
    (hf : Writes enc f) (hg : Writes enc g) :
    Writes enc (fun x => if a x < b x then f x else g x) := by
  obtain ⟨A,p,ea⟩ := ha; obtain ⟨B,q,eb⟩ := hb
  obtain ⟨F,r,ef⟩ := hf; obtain ⟨G,s,eg⟩ := hg
  exact ⟨_,(FPPred.lt p q).ite_mem_FP r s,fun x => by simp only [ea,eb,ef,eg]⟩

theorem Counts.rep {f : X → ℕ} (hf : Counts enc f) (b : Bool) :
    Writes enc (fun x => List.replicate (f x) b) := by
  obtain ⟨F,p,e⟩ := hf
  exact ⟨_,p.replicate_mem_FP b,fun x => by rw [e]⟩

theorem Counts.encNat {f : X → ℕ} (hf : Counts enc f) :
    Writes enc (fun x => encodeNat (f x)) := (hf.rep true).append (Writes.const [false])

theorem Counts.comp {p : X → Y} {f : Y → ℕ} (h : Writes enc (other ∘ p)) (hf : Counts other f) :
    Counts enc (f ∘ p) := by
  obtain ⟨F,a,e⟩ := h; obtain ⟨G,b,h⟩ := hf
  exact ⟨_,b.comp a,fun x => by simp only [Function.comp_apply,e,h]⟩

theorem Writes.drop {f : X → Bits} {n : X → ℕ} (hf : Writes enc f) (hn : Counts enc n) :
    Writes enc (fun x => (f x).drop (n x)) := by
  obtain ⟨F,p,e⟩ := hf; obtain ⟨N,q,h⟩ := hn
  exact ⟨_,FiniteEncoding.variable_drop_mem_FP q p,fun x => by rw [e,h]⟩

theorem Writes.take {f : X → Bits} {n : X → ℕ} (hf : Writes enc f) (hn : Counts enc n) :
    Writes enc (fun x => (f x).take (n x)) := by
  obtain ⟨F,p,e⟩ := hf; obtain ⟨N,q,h⟩ := hn
  exact ⟨_,Cobham.takeLenFn_mem_FP q.mem_FP p,fun x => by simp only [List.length_replicate,e,h]⟩

def indexed (enc : X → Bits) (n : X → ℕ) (p : Σ x, Fin (n x)) : Bits :=
  pair (enc p.1) (List.replicate p.2.val true)

theorem base {n : X → ℕ} : Writes (indexed enc n) (enc ∘ Sigma.fst) :=
  ⟨_,pairFst_mem_FP,fun x => by simp [indexed]⟩

theorem Counts.lift {m f : X → ℕ} (h : Counts enc f) : Counts (indexed enc m) (fun p => f p.1) :=
  Counts.comp (p := Sigma.fst) (f := f) base h

theorem Writes.lift {m : X → ℕ} {f : X → Bits} (h : Writes enc f) : Writes (indexed enc m) (fun p => f p.1) :=
  Writes.comp (p := Sigma.fst) (f := f) base h

theorem index {n : X → ℕ} : Counts (indexed enc n) (fun p => p.2.val) :=
  ⟨_,UnaryFn.index,fun x => by simp [indexed]⟩

theorem enumerate {n : X → ℕ} (hn : Counts enc n) {row : ∀ x, Fin (n x) → Bits}
    (hr : Writes (indexed enc n) (fun p => row p.1 p.2)) :
    Writes enc (fun x => (List.ofFn (row x)).flatten) := by
  obtain ⟨N,q,h⟩ := hn; obtain ⟨F,p,e⟩ := hr
  refine ⟨_,flatMap_range_mem_FP p q.mem_FP,?_⟩
  intro x
  simp only [List.length_replicate,h,List.ofFn_eq_map,← List.flatMap_def]
  exact flatMap_range_finRange _ _ _ fun i hi => e ⟨x,⟨i,hi⟩⟩

private def headCount (w : Bits) := (runTrue w w.length).length

private theorem headCount_fp : UnaryFn headCount := by
  apply UnaryFn.length
  apply CobhamFP_subset_FP
  exact Cobham.runTrueFn (FP_subset_CobhamFP id_mem_FP) (FP_subset_CobhamFP id_mem_FP)

private theorem headCount_append (n : ℕ) (w : Bits) : headCount (encodeNat n ++ w) = n := by
  unfold headCount
  rw [runTrue_length (n := n)]
  · simp [encodeNat]
  · intro i hi
    rw [encodeNat,List.append_assoc,bitOf_append_left (by simpa using hi),bitOf_eq_getElem (by simpa using hi)]
    simp
  · rw [encodeNat,List.append_assoc,bitOf_append_right (by simp)]
    simp [bitOf]

theorem first {n : X → ℕ} {w : X → Bits} (h : Writes enc (fun x => encodeNat (n x) ++ w x)) :
    Counts enc n := by
  obtain ⟨F,p,e⟩ := h
  exact ⟨_,headCount_fp.comp p,fun x => by simp only [e,headCount_append]⟩

theorem body {n : X → ℕ} {w : X → Bits} (h : Writes enc (fun x => encodeNat (n x) ++ w x)) :
    Writes enc w := (h.drop ((first h).add (Counts.const 1))).congr fun x => List.drop_left' (by simp [encodeNat])

theorem slice {n : ℕ} (l : List Bits) (len : ∀ w ∈ l, w.length = n) (k : ℕ) (hk : k < l.length) :
    (l.flatten.drop (k*n)).take n = l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    have al := len a (by simp)
    cases k with
    | zero => simp [← al]
    | succ k =>
      have h : k < l.length := by simpa using hk
      simp only [List.flatten_cons,Nat.succ_mul,List.getElem_cons_succ]
      rw [Nat.add_comm,← List.drop_drop,List.drop_left' al]
      exact ih (fun w hw => len w (by simp [hw])) _ h

theorem Writes.chunk {a : X → Bits} {i n : X → ℕ} (ha : Writes enc a) (hi : Counts enc i) (hn : Counts enc n) :
    Writes enc (fun x => ((a x).drop (i x * n x)).take (n x)) := (ha.drop (hi.mul hn)).take hn

@[simp] theorem matrix_length (n : ℕ) (R : Fin n → Fin n → Prop) : (matrix n R).length = n*n := by
  classical
  simp [matrix,List.map_ofFn,List.ofFn_const,Function.comp_def]

theorem matrix_full (n : ℕ) (R : Fin n → Fin n → Prop) (all : ∀ i j, R i j) : matrix n R = List.replicate (n*n) true := by
  classical
  simp [matrix,all,List.ofFn_const]

private theorem width_row (n : ℕ) (R : Fin n → Fin n → Prop) (i : Fin n) :
    ((matrix n R).drop (i.val*n)).take n = List.ofFn fun j => @decide (R i j) (Classical.propDecidable _) := by
  classical
  have h := slice (n := n)
    (List.ofFn fun i => List.ofFn fun j => decide (R i j)) (by simp) i.val (by simp)
  exact h.trans (List.getElem_ofFn _)

def padTable (n m : ℕ) (a b : Bits) (cross : Bool) : Bits :=
  (List.ofFn fun i : Fin n => ((a.drop (i.val*n)).take n) ++ List.replicate m cross).flatten ++
  (List.ofFn fun i : Fin m => List.replicate n cross ++ (b.drop (i.val*m)).take m).flatten

theorem padTable_writes {n m : X → ℕ} {a b : X → Bits} (hn : Counts enc n) (hm : Counts enc m)
    (ha : Writes enc a) (hb : Writes enc b) (cross : Bool) :
    Writes enc (fun x => padTable (n x) (m x) (a x) (b x) cross) := by
  have ls : Writes (indexed enc n) (fun p =>
      ((a p.1).drop (p.2.val*n p.1)).take (n p.1) ++ List.replicate (m p.1) cross) :=
    (((base.comp ha).drop (index.mul (Counts.comp base hn))).take (Counts.comp base hn)).append
      ((Counts.comp base hm).rep cross)
  have rs : Writes (indexed enc m) (fun p =>
      List.replicate (n p.1) cross ++ ((b p.1).drop (p.2.val*m p.1)).take (m p.1)) :=
    ((Counts.comp base hn).rep cross).append (((base.comp hb).drop (index.mul (Counts.comp base hm))).take (Counts.comp base hm))
  exact (enumerate hn ls).append (enumerate hm rs)

theorem matrix_pad {n m : ℕ} (R : Fin (n+m) → Fin (n+m) → Prop) (A : Fin n → Fin n → Prop)
    (B : Fin m → Fin m → Prop) (cross : Bool)
    (ll : ∀ x y, R (left n m x) (left n m y) ↔ A x y)
    (rr : ∀ x y, R (right n m x) (right n m y) ↔ B x y)
    (lr : ∀ x y, R (left n m x) (right n m y) ↔ cross = true)
    (rl : ∀ x y, R (right n m x) (left n m y) ↔ cross = true) :
    matrix (n+m) R = padTable n m (matrix n A) (matrix m B) cross := by
  classical
  let row (i : Fin (n+m)) := List.ofFn fun j => decide (R i j)
  change (List.ofFn row).flatten = _
  rw [List.ofFn_add,List.flatten_append]
  apply congrArg₂ List.append
  · apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    change row (left n m i) = _
    unfold row
    rw [List.ofFn_add,width_row]
    apply congrArg₂ List.append
    · apply congrArg List.ofFn; funext j
      change decide (R (left n m i) (left n m j)) = decide (A i j)
      simp [ll]
    · rw [← List.ofFn_const]
      apply congrArg List.ofFn; funext j
      change decide (R (left n m i) (right n m j)) = cross
      simp [lr]
  · apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    change row (right n m i) = _
    unfold row
    rw [List.ofFn_add,width_row]
    apply congrArg₂ List.append
    · rw [← List.ofFn_const]
      apply congrArg List.ofFn; funext j
      change decide (R (right n m i) (left n m j)) = cross
      simp [rl]
    · apply congrArg List.ofFn; funext j
      change decide (R (right n m i) (right n m j)) = decide (B i j)
      simp [rr]

end Lax552819Proofs.TableWriter
