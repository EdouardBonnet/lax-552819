import Lax552819Proofs.Restriction
import Mathlib.Tactic

namespace Lax552819Proofs.GridFinish

open Lax552819.Widths Lax228581.TwinWidth Lax552819Proofs.Restriction

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem red_cap (G : SimpleGraph V) (P : Finset (Finset V)) (A : Finset V) :
    redDegree G P A ≤ P.card := by
  classical
  unfold redDegree
  have sub : {B | B ∈ P ∧ B ≠ A ∧ ¬Homogeneous G A B} ⊆ (P : Set _) := fun _ h => h.1
  simpa using Set.ncard_le_ncard sub P.finite_toSet

private abbrev Steps (G : SimpleGraph V) (d : ℕ) := Relation.ReflTransGen
  (fun P Q => Merges P Q ∧ Bounded G d Q)

omit [Fintype V] in
theorem drain (G : SimpleGraph V) (d : ℕ) (P : Finset (Finset V)) (small : P.card ≤ d) :
    ∃ Q, Steps G d P Q ∧ Q.card ≤ 1 := by
  classical
  by_cases endP : P.card ≤ 1
  · exact ⟨P,.refl,endP⟩
  obtain ⟨A,ha,B,hb,ne⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  let Q := insert (A ∪ B) ((P.erase A).erase B)
  have less : Q.card < P.card := by
    have h₁ := Finset.card_erase_add_one ha
    have h₂ := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ne.symm,hb⟩ : B ∈ P.erase A)
    have h₃ := Finset.card_insert_le (A ∪ B) ((P.erase A).erase B)
    dsimp [Q]; omega
  obtain ⟨T,run,tiny⟩ := drain G d Q (less.le.trans small)
  exact ⟨T,(Relation.ReflTransGen.single ⟨⟨A,ha,B,hb,ne,rfl⟩,
    fun B _ => (red_cap G Q B).trans (less.le.trans small)⟩).trans run,tiny⟩
termination_by P.card

end Lax552819Proofs.GridFinish
