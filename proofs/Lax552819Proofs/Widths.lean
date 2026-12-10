import Lax552819.Widths
import Mathlib.Tactic

namespace Lax552819Proofs.Widths

open Lax552819.Widths Lax228581.TwinWidth Lax185574.PartialGraphs
open Lax185574.ConstructionWidth Lax185574.ConstructionSequences

/--
---
conclusion: Lax552819.Widths.optimum_le_width
---
The red degree at every step is bounded by the maximum over the recorded partitions.
For construction sequences their measured widths occur in the defining minimum.
-/
theorem optimum_le_width (G : Graph) (p : Parameter) (s : Certificate p G) :
    optimum p G ≤ width p s := by
  classical
  cases p with
  | twin =>
    rcases s with ⟨d, s⟩
    apply Nat.sInf_le
    refine ⟨{ s with redDegree_le := ?_ }⟩
    intro i hi B hB
    exact (Finset.le_sup hB).trans
      (Finset.le_sup (f := fun i => (s.partition i).sup (redDegree G.edges (s.partition i)))
        (Finset.mem_range.mpr (by omega : i < s.stepCount + 1)))
  | merge r => exact Nat.sInf_le ⟨s, rfl⟩

private def counts {n : ℕ} (s : List (PartialGraph (Fin n))) (r : ℕ) : Set ℕ :=
  {K | ∃ (i : ℕ) (hi : i < s.length) (v : Fin n), K = (s[i].color '' s[i].ball r v).ncard}

private theorem bounded {n : ℕ} (s : List (PartialGraph (Fin n))) (r : ℕ) :
    BddAbove (counts s r) := by
  refine ⟨n, ?_⟩
  rintro _ ⟨i, hi, v, rfl⟩
  exact (Set.ncard_image_le (s := s[i].ball r v) (f := s[i].color)).trans (by simpa using (s[i].ball r v).ncard_le_card)

/--
---
conclusion: Lax552819.Widths.state_le_width
---
The number of colors in a ball is one of the quantities maximized by the sequence width.
-/
theorem state_le_width {G : Graph} (s : Construction G) (r i : ℕ) (hi : i < s.val.length)
    (v : Fin G.n) : (s.val[i].color '' s.val[i].ball r v).ncard ≤ constructionWidth r s.val :=
  le_csSup (bounded s.val r) ⟨i, hi, v, rfl⟩

private theorem width_mono {G : Graph} (s : Construction G) {r t : ℕ} (h : r ≤ t) :
    constructionWidth r s.val ≤ constructionWidth t s.val := by
  apply csSup_le
  · have hi := List.length_pos_iff.mpr s.property.choose
    exact ⟨_, 0, hi, ⟨0, G.nonempty⟩, rfl⟩
  rintro a ⟨i, hi, v, rfl⟩
  have hball : s.val[i].ball r v ⊆ s.val[i].ball t v := fun _ ⟨w, hw⟩ => ⟨w, hw.trans h⟩
  apply (Set.ncard_le_ncard (Set.image_mono (f := s.val[i].color) hball)
    ((s.val[i].ball t v).toFinite.image _)).trans
  exact le_csSup (bounded s.val t) ⟨i, hi, v, rfl⟩

/--
---
conclusion: Lax552819.Widths.merge_radius_mono
---
Each smaller ball lies inside the larger ball in the same state. Apply this
inclusion to a sequence attaining the minimum for the larger radius.
-/
theorem radius_mono (G : Graph) {r t : ℕ} (h : r ≤ t) :
    optimum (.merge r) G ≤ optimum (.merge t) G := by
  classical
  by_cases existsSeq : Nonempty (Construction G)
  · obtain ⟨s, hs⟩ := Nat.sInf_mem (Set.range_nonempty (fun s : Construction G => constructionWidth t s.val))
    exact ((Nat.sInf_le ⟨s, rfl⟩ : optimum (.merge r) G ≤ _).trans (width_mono s h)).trans_eq hs
  · have empty : IsEmpty (Construction G) := ⟨fun s => existsSeq ⟨s⟩⟩
    simp [optimum, Set.range_eq_empty]

/--
---
conclusion: Lax552819.Widths.merge_positive
---
At the initial state the zero-length walk reaches its own vertex and hence
its own block. Every construction sequence on a nonempty graph has width at least 1.
-/
theorem positive (G : Graph) (r : ℕ) (s : Construction G) : 0 < optimum (.merge r) G := by
  let : Nonempty (Construction G) := ⟨s⟩
  obtain ⟨a, ha⟩ := Nat.sInf_mem (Set.range_nonempty (fun s : Construction G => constructionWidth r s.val))
  change 0 < sInf _
  rw [← ha]
  have hi : 0 < a.val.length := List.length_pos_iff.mpr a.property.choose
  let v : Fin G.n := ⟨0, G.nonempty⟩
  have hv : v ∈ a.val[0].ball r v := ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩
  exact ((Set.ncard_pos ((a.val[0].ball r v).toFinite.image _)).mpr
    ⟨_, Set.mem_image_of_mem _ hv⟩).trans_le (le_csSup (bounded a.val r) ⟨0, hi, v, rfl⟩)

end Lax552819Proofs.Widths
