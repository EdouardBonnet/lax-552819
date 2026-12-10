import Lax552819Proofs.TableWriter

namespace Lax552819Proofs.DisjointUnion

open Lax552819.Widths Lax552819.Algorithms Lax429075.Encoding Lax228581.TwinWidth
open Lax552819Proofs.TableWriter
open Lax253009Proofs.RegisteredBridge

def together {V : Type} (P : Finset (Finset V)) (x y : V) := ∃ B ∈ P, x ∈ B ∧ y ∈ B

private theorem same_side {V W X : Type} [DecidableEq V] [DecidableEq W] [DecidableEq X]
    (e : V ↪ X) (f : W ↪ X) (dis : ∀ u v, e u ≠ f v) (P : Finset (Finset V))
    (Q : Finset (Finset W)) (x y : V) :
    together (P.image (Finset.map e) ∪ Q.image (Finset.map f)) (e x) (e y) ↔ together P x y := by
  constructor
  · rintro ⟨B,hB,hx,hy⟩
    rcases Finset.mem_union.mp hB with h | h
    · obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp h
      exact ⟨C,hC,(Finset.mem_map' e).mp hx,(Finset.mem_map' e).mp hy⟩
    · obtain ⟨C,_,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨z,_,eq⟩ := Finset.mem_map.mp hx
      exact (dis x z eq.symm).elim
  · rintro ⟨B,hB,hx,hy⟩
    exact ⟨B.map e,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hB),
      Finset.mem_map_of_mem _ hx, Finset.mem_map_of_mem _ hy⟩

private theorem apart {n m : ℕ} (P : Finset (Finset (Fin n))) (Q : Finset (Finset (Fin m))) (x : Fin n) (y : Fin m) :
    ¬together (paired P Q) (left n m x) (right n m y) := by
  rintro ⟨B,hB,hx,hy⟩
  rcases Finset.mem_union.mp hB with h | h
  · obtain ⟨C,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨z,_,eq⟩ := Finset.mem_map.mp hy
    exact different z y eq
  · obtain ⟨C,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨z,_,eq⟩ := Finset.mem_map.mp hx
    exact different x z eq.symm

theorem paired_matrix {n m : ℕ} (P : Finset (Finset (Fin n))) (Q : Finset (Finset (Fin m))) :
    matrix (n+m) (together (paired P Q)) =
      padTable n m (matrix n (together P)) (matrix m (together Q)) false := by
  apply matrix_pad
  · exact same_side _ _ different P Q
  · intro x y
    simpa only [paired,Finset.union_comm] using same_side (right n m) (left n m) (fun y x => (different x y).symm) Q P x y
  · intro x y; simp [apart]
  · intro y x
    refine iff_of_false ?_ (by decide)
    rintro ⟨B,hB,hy,hx⟩
    exact apart P Q x y ⟨B,hB,hx,hy⟩

def fullTable (n : ℕ) := List.replicate (n*n) true

theorem onePart (n : ℕ) : matrix n (together ({Finset.univ} : Finset (Finset (Fin n)))) = fullTable n :=
  matrix_full _ _ fun _ _ => ⟨_,Finset.mem_singleton_self _,Finset.mem_univ _,Finset.mem_univ _⟩

noncomputable def partRow {G : Graph} {d : ℕ} (s : PartitionSequence G.edges d) (i : ℕ) :=
  matrix G.n (together (s.partition i))

noncomputable def partBody {G : Graph} {d : ℕ} (s : PartitionSequence G.edges d) :=
  (List.range (s.stepCount+1)).flatMap (partRow s)

def chunk (w : Bits) (i n : ℕ) := (w.drop (i*n)).take n

theorem part_lookup {G : Graph} {d : ℕ} (s : PartitionSequence G.edges d) (i : ℕ) (hi : i ≤ s.stepCount) :
    chunk (partBody s) i (G.n*G.n) = partRow s i := by
  let l := (List.range (s.stepCount+1)).map (partRow s)
  have size : ∀ row ∈ l, row.length = G.n*G.n := by
    intro row hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    exact matrix_length _ _
  have h := slice l size i (by simp [l]; omega)
  simpa [chunk,partBody,List.flatMap_def,l] using h

theorem graph_writes {p : Parameter} (f : Family p) (T : Graph) :
    Writes id (fun x => (union (f.graph x) T).bits) := by
  let n := fun x => (f.graph x).n
  let a := fun x => matrix (n x) (f.graph x).edges.Adj
  have original : Writes id (fun x => encodeNat (n x) ++ a x) := Writes.ofPoly f.writeGraph
  have hn := first original
  have head := (hn.add (Counts.const T.n)).encNat
  have table := padTable_writes hn (Counts.const T.n) (body original) (Writes.const (matrix T.n T.edges.Adj)) false
  apply (head.append table).congr
  intro x
  apply congrArg (encodeNat (n x+T.n) ++ ·)
  symm
  apply matrix_pad
  all_goals simp [union,left,right]

theorem twin_writer (f : Family .twin) (T : Graph) {k : ℕ} (t : PartitionSequence T.edges k) :
    Writes id (fun x => certificateBits .twin
      ⟨_,twinSequence (f.graph x) T (tighten (f.sequence x).2) t⟩) := by
  let s := fun x => (f.sequence x).2
  let n := fun x => (f.graph x).n
  let D := fun x => (s x).stepCount
  let N := fun x => D x+t.stepCount+2
  have orig : Writes id (fun x => encodeNat (D x) ++ partBody (s x)) := Writes.ofPoly f.writeSequence
  have hg : Writes id (fun x => encodeNat (n x) ++ matrix (n x) (f.graph x).edges.Adj) := Writes.ofPoly f.writeGraph
  have hn := first hg
  have hd := first orig
  have hN : Counts id N := (hd.add (Counts.const _)).add (Counts.const _)
  let p := indexed id N
  have countN : Counts p (fun y => n y.1) := hn.lift
  have countD : Counts p (fun y => D y.1) := hd.lift
  have idx : Counts p (fun y => y.2.val) := index
  let row := fun (y : Σ x, Fin (N x)) =>
    if y.2.val < D y.1+1 then padTable (n y.1) T.n
      (chunk (partBody (s y.1)) y.2.val (n y.1*n y.1)) (partRow t 0) false
    else if y.2.val < D y.1+t.stepCount+1 then padTable (n y.1) T.n (fullTable (n y.1))
      (chunk (partBody t) (y.2.val-D y.1) (T.n*T.n)) false
    else fullTable (n y.1+T.n)
  have rows : Writes p row := by
    have ca := Writes.chunk (body orig).lift idx (countN.mul countN)
    have cb := Writes.chunk (Writes.const (partBody t)) (idx.sub countD) (Counts.const (T.n*T.n))
    have add := countN.add (Counts.const T.n)
    exact chooseLT idx (countD.add (Counts.const 1))
      (padTable_writes countN (Counts.const T.n) ca (Writes.const (partRow t 0)) false)
      (chooseLT idx ((countD.add (Counts.const t.stepCount)).add (Counts.const 1))
        (padTable_writes countN (Counts.const T.n) ((countN.mul countN).rep true) cb false)
        ((add.mul add).rep true))
  let run := fun x => twinSequence (f.graph x) T (tighten (s x)) t
  have entry (x : Bits) (i : Fin (N x)) : row ⟨x,i⟩ = partRow (run x) i.val := by
    change row ⟨x,i⟩ = matrix _ (together (twinParts (f.graph x) T (tighten (s x)) t i.val))
    change _ = matrix _ (together (if i.val ≤ D x+t.stepCount then
        paired ((s x).partition (min i.val (D x))) (t.partition (i.val-D x)) else {Finset.univ}))
    by_cases h : i.val ≤ D x
    · simp only [row,if_pos (by omega : i.val < D x+1),if_pos (by omega : i.val ≤ D x+t.stepCount),
        Nat.min_eq_left h,Nat.sub_eq_zero_of_le h,paired_matrix]
      rw [part_lookup (s x) i h]
      rfl
    · by_cases r : i.val ≤ D x+t.stepCount
      · simp only [row,if_neg (by omega : ¬i.val < D x+1),if_pos (by omega : i.val < D x+t.stepCount+1),
          if_pos r,Nat.min_eq_right (by omega : D x ≤ i.val),paired_matrix,D]
        rw [part_lookup t _ (by change i.val - D x ≤ t.stepCount; omega),last_partition,onePart]
        rfl
      · simp only [row,if_neg (by omega : ¬i.val < D x+1),if_neg (by omega : ¬i.val < D x+t.stepCount+1),
          if_neg r,onePart]
        rfl
  have data := enumerate hN (row := fun x i => row ⟨x,i⟩) rows
  apply (((hd.add (Counts.const t.stepCount)).add (Counts.const 1)).encNat.append data).congr
  intro x
  change _ = encodeNat (D x+t.stepCount+1) ++ (List.range (N x)).flatMap (partRow (run x))
  apply congrArg (encodeNat (D x+t.stepCount+1) ++ ·)
  simp only [List.ofFn_eq_map,← List.flatMap_def]
  exact (flatMap_range_finRange _ _ _ fun i hi => (entry x ⟨i,hi⟩).symm).symm

end Lax552819Proofs.DisjointUnion
