import Lax552819.ListRounding
import Mathlib.Tactic

namespace Lax552819Proofs.ListRounding

open Lax552819.ListRounding

/--
---
conclusion: Lax552819.ListRounding.round
---
Count compatible triples of an edge and two positions. Every edge occurs
at least once. The largest score is at least the average over position pairs.
The choices on each side may use the same position at all its vertices.
-/
theorem round {E I J : Type} [Fintype E] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (win : E → I → J → Prop) (h : ∀ e, ∃ i j, win e i j) :
    ∃ i j, Fintype.card E ≤ Fintype.card I * Fintype.card J * score win i j := by
  classical
  let f (u : I × J) := score win u.1 u.2
  obtain ⟨u, _, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨u.1, u.2, ?_⟩
  calc
    Fintype.card E = ∑ _ : E, 1 := by simp
    _ ≤ ∑ e : E, ∑ v : I × J, if win e v.1 v.2 then 1 else 0 := by
      apply Finset.sum_le_sum
      intro e _
      obtain ⟨i, j, hij⟩ := h e
      exact (show 1 ≤ (if win e i j then 1 else 0) by simp [hij]).trans
        (Finset.single_le_sum (f := fun v : I × J => if win e v.1 v.2 then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i,j)))
    _ = ∑ v : I × J, f v := by
      rw [Finset.sum_comm]
      simp [f, score, Finset.sum_boole]
    _ ≤ ∑ _ : I × J, f u := Finset.sum_le_sum fun v _ => hmax v (Finset.mem_univ _)
    _ = _ := by simp [f, Fintype.card_prod]

end Lax552819Proofs.ListRounding
