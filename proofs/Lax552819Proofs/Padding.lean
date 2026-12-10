import Lax552819.Padding
import Lax552819Proofs.MergeWriter
import Lax552819Proofs.ExactWidthGraphs

namespace Lax552819Proofs.Padding

open Lax552819.Widths Lax552819.Algorithms Lax552819Proofs.DisjointUnion
open Lax552819Proofs.Restriction Lax552819Proofs.Conversion Lax552819Proofs.TableWriter
open Lax228581.TwinWidth Lax429075.Encoding

theorem union_optimum (q : Base) (G T : Graph) :
    optimum q.parameter (union G T) = max (optimum q.parameter G) (optimum q.parameter T) := by
  cases q with
  | twin =>
    refine le_antisymm ?_ (max_le (twin_mono _ _ _ (left_graph G T)) (twin_mono _ _ _ (right_graph G T)))
    obtain ⟨s⟩ := optimal_partition G
    obtain ⟨t⟩ := optimal_partition T
    apply Nat.sInf_le
    exact ⟨twinSequence _ _ s t⟩
  | mergeOne =>
    refine le_antisymm ?_ (max_le (merge_mono _ _ _ (left_graph G T)) (merge_mono _ _ _ (right_graph G T)))
    obtain ⟨s,h⟩ := optimal_construction G 1
    obtain ⟨t,j⟩ := optimal_construction T 1
    refine (Lax552819.Widths.optimum_le_width (union G T) (.merge 1) (mergeSequence G T s t)).trans ((merge_bound G T s t).trans ?_)
    exact max_le_max h.le j.le

private theorem query {p : Parameter} (f : Family p) (T : Graph) (u : ℕ) :
    Poly id Request.bits (fun x => ⟨union (f.graph x) T,some u⟩) :=
  Writes.poly (out := Request.bits) (f := fun x => ⟨union (f.graph x) T,some u⟩)
    ((Writes.const (true :: encodeNat u)).append (graph_writes f T))

/--
---
conclusion: Lax552819.Padding.pad
---
Choose a fixed component of width $k$. Intersecting a sequence with either
component proves the lower bound. Running its two component sequences in order
and joining their last blocks proves the upper bound. The polynomial-time
writers extend each row of the input matrices with its cross-component entries
and append the rows for the fixed component.
-/
theorem pad (q : Base) (k : ℕ) (hk : 0 < k) (f : Family q.parameter) :
    ∃ g : Family q.parameter, ∀ x,
      optimum q.parameter (g.graph x) = max k (optimum q.parameter (f.graph x)) ∧
      width q.parameter (g.sequence x) ≤ max k (width q.parameter (f.sequence x)) := by
  classical
  obtain ⟨T,hT⟩ := Lax552819.Padding.exact_width q k hk
  cases q with
  | twin =>
    obtain ⟨t⟩ := optimal_partition T
    let g : Family .twin := {
      graph := fun x => union (f.graph x) T
      sequence := fun x => ⟨_,twinSequence (f.graph x) T (tighten (f.sequence x).2) t⟩
      writeGraph := (graph_writes f T).poly
      writeSequence := Writes.poly (out := id) (twin_writer f T t)
      writeQuery := query f T }
    refine ⟨g, fun x => ⟨?_,?_⟩⟩
    · exact (union_optimum .twin (f.graph x) T).trans (by rw [hT,max_comm])
    · have H := measure (twinSequence (f.graph x) T (tighten (f.sequence x).2) t)
      change optimum .twin T = k at hT
      change contractionWidth (twinSequence (f.graph x) T (tighten (f.sequence x).2) t) ≤ max k (contractionWidth (f.sequence x).2)
      simpa only [hT, max_comm] using H
  | mergeOne =>
    obtain ⟨t,j⟩ := optimal_construction T 1
    let g : Family (.merge 1) := {
      graph := fun x => union (f.graph x) T
      sequence := fun x => mergeSequence (f.graph x) T (f.sequence x) t
      writeGraph := (graph_writes f T).poly
      writeSequence := Writes.poly (out := id) (merge_writer f T t)
      writeQuery := query f T }
    refine ⟨g, fun x => ⟨?_,?_⟩⟩
    · exact (union_optimum .mergeOne (f.graph x) T).trans (by rw [hT,max_comm])
    · have eq : width (.merge 1) t = k := j.trans hT
      exact (merge_bound _ _ _ _).trans (by rw [eq,max_comm]; rfl)

end Lax552819Proofs.Padding
