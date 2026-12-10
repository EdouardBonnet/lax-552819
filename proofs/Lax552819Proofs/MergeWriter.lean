import Lax552819Proofs.UnionMerge
import Lax552819Proofs.TwinWriter

namespace Lax552819Proofs.DisjointUnion

open Lax552819.Widths Lax552819.Algorithms Lax429075.Encoding Lax552819Proofs.TableWriter
open Lax552819Proofs.Restriction Lax185574.PartialGraphs Lax185574.ConstructionSequences

noncomputable def stateRow {n : ℕ} (H : PartialGraph (Fin n)) :=
  matrix n (fun x y => H.color x = H.color y) ++ matrix n H.edge.Adj ++ matrix n H.nonEdge.Adj

@[simp] theorem state_length {n : ℕ} (H : PartialGraph (Fin n)) : (stateRow H).length = 3*(n*n) := by
  simp [stateRow]; omega

private theorem fields {n : ℕ} (H : PartialGraph (Fin n)) :
    chunk (stateRow H) 0 (n*n) = matrix n (fun x y => H.color x = H.color y) ∧
    chunk (stateRow H) 1 (n*n) = matrix n H.edge.Adj ∧
    chunk (stateRow H) 2 (n*n) = matrix n H.nonEdge.Adj := by
  let l := [matrix n (fun x y => H.color x = H.color y),matrix n H.edge.Adj,matrix n H.nonEdge.Adj]
  have len : ∀ w ∈ l, w.length = n*n := by simp [l]
  have eq : l.flatten = stateRow H := by simp [l,stateRow,List.append_assoc]
  have one := slice l len 0 (by simp [l])
  have two := slice l len 1 (by simp [l])
  have three := slice l len 2 (by simp [l])
  rw [eq] at one two three
  exact ⟨one,two,three⟩

def stateWord (n m : ℕ) (a b : Bits) (single cross : Bool) :=
  (if single then fullTable (n+m) else padTable n m (chunk a 0 (n*n)) (chunk b 0 (m*m)) false) ++
    padTable n m (chunk a 1 (n*n)) (chunk b 1 (m*m)) false ++
    padTable n m (chunk a 2 (n*n)) (chunk b 2 (m*m)) cross

private theorem stateWord_writes {X : Type} {enc : X → Bits} {n : X → ℕ} (hn : Counts enc n)
    (m : ℕ) {a b : X → Bits} (ha : Writes enc a) (hb : Writes enc b) (single cross : Bool) :
    Writes enc (fun x => stateWord (n x) m (a x) (b x) single cross) := by
  have tab (j : ℕ) (bit : Bool) := padTable_writes hn (Counts.const m)
    (ha.chunk (Counts.const j) (hn.mul hn)) (hb.chunk (Counts.const j) (Counts.const (m*m))) bit
  have add := hn.add (Counts.const m)
  cases single
  · exact ((tab 0 false).append (tab 1 false)).append (tab 2 cross)
  · exact (((add.mul add).rep true).append (tab 1 false)).append (tab 2 cross)

def pack {n m : ℕ} (H : PartialGraph (Fin n ⊕ Fin m)) : PartialGraph (Fin (n+m)) :=
  restrictPartial finSumFinEquiv.symm.toEmbedding H

private theorem sum_matrix {n m : ℕ} (A : SimpleGraph (Fin n)) (B : SimpleGraph (Fin m)) :
    matrix (n+m) ((A ⊕g B).comap finSumFinEquiv.symm).Adj =
    padTable n m (matrix n A.Adj) (matrix m B.Adj) false := by
  apply matrix_pad
  all_goals simp [left,right]

private theorem pair_code {n m : ℕ} (H : PartialGraph (Fin n)) (J : PartialGraph (Fin m)) :
    stateRow (pack (combine H J)) = stateWord n m (stateRow H) (stateRow J) false false := by
  obtain ⟨hc,he,hn⟩ := fields H
  obtain ⟨jc,je,jn⟩ := fields J
  simp only [stateWord,Bool.false_eq_true,if_false,hc,he,hn,jc,je,jn]
  have colors : matrix (n+m) (fun x y => (pack (combine H J)).color x = (pack (combine H J)).color y) =
      padTable n m (matrix n (fun x y => H.color x = H.color y)) (matrix m (fun x y => J.color x = J.color y)) false := by
    apply matrix_pad
    all_goals intro x y; simp [pack,restrictPartial,combine,left,right]
  exact congrArg₂ List.append (congrArg₂ List.append colors (sum_matrix H.edge J.edge)) (sum_matrix H.nonEdge J.nonEdge)

private theorem joined_code {G T : Graph} (s : Construction G) (t : Construction T) :
    stateRow (pack (joined s t)) = stateWord G.n T.n (stateRow (finish s)) (stateRow (finish t)) true false := by
  obtain ⟨_,se,sn⟩ := fields (finish s)
  obtain ⟨_,te,tn⟩ := fields (finish t)
  simp only [stateWord,if_true,se,sn,te,tn]
  have color : matrix (G.n+T.n) (fun x y => (pack (joined s t)).color x = (pack (joined s t)).color y) =
      fullTable (G.n+T.n) := matrix_full _ _ fun _ _ => (joined_color s t _).trans (joined_color s t _).symm
  exact congrArg₂ List.append (congrArg₂ List.append color (sum_matrix (finish s).edge (finish t).edge))
    (sum_matrix (finish s).nonEdge (finish t).nonEdge)

private theorem finished_code {G T : Graph} (s : Construction G) (t : Construction T) :
    stateRow (pack (finished s t)) = stateWord G.n T.n (stateRow (finish s)) (stateRow (finish t)) true true := by
  obtain ⟨_,se,sn⟩ := fields (finish s); obtain ⟨_,te,tn⟩ := fields (finish t)
  simp only [stateWord,if_true,se,sn,te,tn]
  have color : matrix (G.n+T.n) (fun x y => (pack (finished s t)).color x = (pack (finished s t)).color y) =
      fullTable (G.n+T.n) := matrix_full _ _ fun _ _ => (joined_color s t _).trans (joined_color s t _).symm
  apply congrArg₂ List.append (congrArg₂ List.append color (sum_matrix (finish s).edge (finish t).edge))
  have sEnd : (finish s).nonEdge = G.edgesᶜ := s.property.choose_spec.2.2.2.2
  have tEnd : (finish t).nonEdge = T.edgesᶜ := t.property.choose_spec.2.2.2.2
  change matrix _ (((finished s t).nonEdge).comap finSumFinEquiv.symm).Adj = _
  rw [last_nonEdge,sEnd,tEnd]
  apply matrix_pad
  all_goals simp [left,right,SimpleGraph.compl_adj]

private theorem ofFn_flatMap {A : Type} (l : List A) (f : A → Bits) :
    (List.ofFn (fun i : Fin l.length => f l[i.val])).flatten = l.flatMap f := by
  change (List.ofFn (f ∘ (fun i : Fin l.length => l[i.val]))).flatten = _
  rw [← List.map_ofFn]
  simp [List.flatMap_def]

private theorem state_lookup {G : Graph} (s : Construction G) (i : ℕ) (hi : i < s.val.length) :
    chunk (s.val.flatMap stateRow) i (3*(G.n*G.n)) = stateRow s.val[i] := by
  have len : ∀ w ∈ s.val.map stateRow, w.length = 3*(G.n*G.n) := by simp
  have h := slice _ len i (by simpa using hi)
  simpa only [List.getElem_map,List.flatMap_def,chunk] using h

theorem merge_writer (f : Family (.merge 1)) (T : Graph) (t : Construction T) :
    Writes id (fun x => certificateBits (.merge 1) (mergeSequence (f.graph x) T (f.sequence x) t)) := by
  let s := fun x => f.sequence x
  let n := fun x => (f.graph x).n
  let D := fun x => (s x).val.length
  have orig : Writes id (fun x => encodeNat (D x) ++ (s x).val.flatMap stateRow) := Writes.ofPoly f.writeSequence
  have hg : Writes id (fun x => encodeNat (n x) ++ matrix (n x) (f.graph x).edges.Adj) := Writes.ofPoly f.writeGraph
  have hn := first hg
  have hd := first orig
  have sz := (Counts.const 3).mul (hn.mul hn)
  have lhs : Writes id (fun x => (s x).val.flatMap fun H => stateRow (pack (combine H (start t)))) := by
    have old := (body orig).lift.chunk (index (n := D)) sz.lift
    have code := stateWord_writes hn.lift T.n old (Writes.const (stateRow (start t))) false false
    have valid : Writes (indexed id D) (fun y => stateRow (pack (combine ((s y.1).val[y.2.val]) (start t)))) := by
      apply code.congr
      intro ⟨x,i⟩
      rw [pair_code]
      exact congrArg (fun w => stateWord (n x) T.n w _ false false) (state_lookup _ _ i.isLt)
    exact (enumerate hd (row := fun x i => stateRow (pack (combine ((s x).val[i.val]) (start t)))) valid).congr
      fun x => ofFn_flatMap (s x).val (fun H => stateRow (pack (combine H (start t))))
  have last : Writes id (fun x => stateRow (finish (s x))) := by
    apply ((body orig).chunk (hd.sub (Counts.const 1)) sz).congr
    intro x
    have h := List.length_pos_iff.mpr (s x).property.choose
    have e := state_lookup (s x) ((s x).val.length-1) (by omega)
    simpa only [D,n,chunk,finish,List.getLast_eq_getElem] using e
  have each (J : PartialGraph (Fin T.n)) : Writes id (fun x => stateRow (pack (combine (finish (s x)) J))) :=
    (stateWord_writes hn T.n last (Writes.const (stateRow J)) false false).congr fun x => (pair_code _ _).symm
  have fixed (l : List (PartialGraph (Fin T.n))) :
      Writes id (fun x => l.flatMap fun J => stateRow (pack (combine (finish (s x)) J))) := by
    induction l with
    | nil => exact Writes.const []
    | cons J l ih => exact (each J).append ih
  have join := (stateWord_writes hn T.n last (Writes.const (stateRow (finish t))) true false).congr
    fun x => (joined_code (s x) t).symm
  have done := (stateWord_writes hn T.n last (Writes.const (stateRow (finish t))) true true).congr
    fun x => (finished_code (s x) t).symm
  have header := ((hd.add (Counts.const t.val.length)).add (Counts.const 2)).encNat
  apply (header.append (((lhs.append (fixed t.val)).append join).append done)).congr
  intro x
  change _ = encodeNat (packedStates (s x) t).length ++ (packedStates (s x) t).flatMap stateRow
  simp [D,packedStates,sumStates,pack,List.flatMap_map,Function.comp_def,List.append_assoc,Nat.add_assoc]

end Lax552819Proofs.DisjointUnion
