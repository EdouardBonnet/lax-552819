import Lax552819Proofs.TableWriter
import Lax552819.GameAccess
import Lax253009Proofs.PCPFoundation.Classes.P.Iterate
import Mathlib.Tactic

namespace Lax552819Proofs.GameAccess
open Lax552819 Lax552819.GameAccess
open ProjectionGames Lax429075.Encoding Lax434930.PolynomialTime
open Lax552819Proofs.TableWriter
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity Lax253009Proofs.RegisteredBridge

/--
---
conclusion: Lax552819.GameAccess.encoded
---
The 5 header integers are followed by one fixed-length row per edge. Flattening the rows and applying the unary encoding to each field recovers the registered binary game encoding.
-/
theorem encoded (g : Game) : g.bits=(fields g).flatMap encodeNat := by
  have blocks (t : List (List ℕ)) : t.flatten.flatMap encodeNat=(t.map (fun w=>w.flatMap encodeNat)).flatten := by
    induction t with
    | nil=>rfl
    | cons a t ih=>simp only [List.flatten_cons,List.flatMap_append,List.map_cons,ih]
  simp only [fields,Game.bits,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,blocks,List.map_ofFn,Function.comp_def]
  simp only [row,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatMap_def,List.map_append,List.map_cons,List.map_nil,List.flatten_append,List.flatten_cons,List.flatten_nil,List.map_ofFn,Function.comp_def,List.append_assoc]

def headCount (w : GameAccess.Bits) := (runTrue w w.length).length
def skipNumber (w : GameAccess.Bits) := w.drop (headCount w+1)
def read (w : GameAccess.Bits) (k : ℕ) := headCount (skipNumber^[k] w)

private theorem head_enc (n : ℕ) (s : GameAccess.Bits) : headCount (encodeNat n++s)=n := by
  unfold headCount
  rw [runTrue_length (n:=n)]
  · simp [encodeNat]
  · intro i hi
    rw [encodeNat,List.append_assoc,bitOf_append_left (by simpa using hi),bitOf_eq_getElem (by simpa using hi)]
    simp
  · rw [encodeNat,List.append_assoc,bitOf_append_right (by simp)]
    simp [bitOf]

private theorem skip_enc (n : ℕ) (s : GameAccess.Bits) : skipNumber (encodeNat n++s)=s := by
  simp only [skipNumber,head_enc]
  exact List.drop_left' (by simp [encodeNat])

private theorem field_at (s : List ℕ) (k : Fin s.length) : read (s.flatMap encodeNat) k.val=s[k.val] := by
  induction s with
  | nil => exact Fin.elim0 k
  | cons x xs ih =>
    cases k using Fin.cases with
    | zero => exact head_enc x _
    | succ k =>
      change headCount (skipNumber^[k.val+1] (encodeNat x++xs.flatMap encodeNat))=xs[k.val]
      rw [Function.iterate_succ_apply,skip_enc]
      exact ih k

theorem table (g : Game) (k : Fin (fields g).length) : read g.bits k.val=(fields g)[k.val] := by
  rw [encoded,field_at]

private theorem head_time : UnaryFn headCount := by
  apply UnaryFn.length
  apply CobhamFP_subset_FP
  exact Cobham.runTrueFn (FP_subset_CobhamFP id_mem_FP) (FP_subset_CobhamFP id_mem_FP)

private theorem skip_time : skipNumber∈FP := by
  have skip : Writes id skipNumber := by
    apply Writes.drop (f:=id) (n:=fun w=>headCount w+1) ⟨id,id_mem_FP,fun _=>rfl⟩
    exact (show Counts id headCount from ⟨headCount,head_time,fun _=>rfl⟩).add (Counts.const 1)
  exact skip.fp

theorem read_time {x : GameAccess.Bits→GameAccess.Bits} {i : GameAccess.Bits→ℕ} (hx : x∈FP) (hi : UnaryFn i) :
    UnaryFn (fun z=>read (x z) (i z)) := by
  have loop:=iterate_mem_FP_of_step_le skip_time hx hi.mem_FP 0 (fun z j _=>by
    rw [Function.iterate_succ_apply'];simp [skipNumber])
  exact (head_time.comp loop).of_eq (fun z=>by simp [read])

private theorem flat_entry {T : Type} (rows : List (List T)) (width : ℕ) (uniform : ∀w∈rows,w.length=width)
    (i : ℕ) (hi : i<rows.length) (j : ℕ) (hj : j<width) :
    rows.flatten[i*width+j]?=rows[i][j]? := by
  induction rows generalizing i with
  | nil=>simp at hi
  | cons x v ih=>
    have first:=uniform x (by simp)
    cases i with
    | zero=> simp [List.getElem?_append_left,first,hj]
    | succ i=>
      have next : i<v.length:=by simpa using hi
      simp only [List.flatten_cons,Nat.succ_mul,List.getElem_cons_succ]
      rw [List.getElem?_append_right (by omega)]
      simpa only [first,show i*width+width+j-width=i*width+j by omega] using
        (ih (fun w h=>uniform w (by simp [h])) i next)

/--
---
conclusion: Lax552819.GameAccess.header_at
---
The first 5 fields give the sizes of the two vertex sets, the two alphabets and the edge set.
-/
theorem header_at (g : Game) (i : Fin 5) : (fields g)[i.val]?=(header g)[i.val]? := by
  exact List.getElem?_append_left (l₂:=(List.ofFn (row g)).flatten) (show i.val<(header g).length from i.isLt)

/--
---
conclusion: Lax552819.GameAccess.row_at
---
All edge rows have length equal to the left alphabet size plus 2. The row and column formula locates the endpoints and projected labels in the flat list of fields.
-/
theorem row_at (g : Game) (e : Fin g.edgeCount) (j : Fin (2+g.leftAlphabet)) :
    (fields g)[rowIndex g e.val j.val]?=(row g e)[j.val]? := by
  let rows:=List.ofFn (row g)
  have uniform (w : List ℕ) (h : w∈rows) : w.length=2+g.leftAlphabet:=by
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
    simp only [row,List.length_append,List.length_cons,List.length_nil,List.length_ofFn]
  change (header g++rows.flatten)[5+e.val*(2+g.leftAlphabet)+j.val]?=_
  rw [List.getElem?_append_right (by change 5≤_;omega)]
  change rows.flatten[5+e.val*(2+g.leftAlphabet)+j.val-5]?=_
  rw [show 5+e.val*(2+g.leftAlphabet)+j.val-5=e.val*(2+g.leftAlphabet)+j.val by omega]
  have bound : e.val<rows.length:=by simpa [rows] using e.isLt
  simpa [rows,List.getElem_ofFn] using flat_entry rows (2+g.leftAlphabet) uniform e.val bound j.val j.isLt

/--
---
conclusion: Lax552819.GameAccess.lookup
---
Decode the unary number at the given position by repeatedly dropping a leading number. Each scan decreases or preserves the length, even on malformed inputs. Bounded iteration gives a total polynomial-time Turing transducer.
-/
theorem lookup {games : GameAccess.Bits→Game} (idx : ∀z,Fin (fields (games z)).length)
    (hg : Algorithms.Poly id Game.bits games)
    (hi : Algorithms.Poly id (fun n=>List.replicate n true) (fun z=>(idx z).val)) :
    Algorithms.Poly id (fun n=>List.replicate n true) (fun z=>(fields (games z))[(idx z).val]) := by
  have game:= (Writes.ofPoly hg).fp
  have natw:= (Writes.ofPoly hi).fp
  have idx_t : UnaryFn (fun z=>(idx z).val):= (UnaryFn.length natw).of_eq (fun z=>List.length_replicate)
  have good:=read_time game idx_t
  exact Writes.poly ((show Counts id (fun z=>(fields (games z))[(idx z).val]) from
    ⟨_,good,fun z=>table _ _⟩).rep true)


end Lax552819Proofs.GameAccess
