import Lax552819Proofs.ContractionInterfaces
import Mathlib.Tactic

namespace Lax552819Proofs.ChartContacts

open Lax552819Proofs.ContractionInterfaces

/-- Count colors visible across a relation defined by matching common digits.
Only vertices on an actual edge need to have uniquely decodable labels.
The bounded extra index can record a state type or a segment tuple. -/
theorem support {U V A B J T I : Type} [Fintype I] [DecidableEq I] [DecidableEq B] [DecidableEq T]
    {H L : ℕ} (R : U→V→Prop) (f : U→A) (g : V→B) (kind : U→J) (target : V→T)
    (S : J→Finset I) (Tm : T→Finset I) (digits : U→I→Fin H) (coords : V→I→Fin H)
    (stamp : V→Fin L) (valid : V→Prop) (near : J→Finset T)
    (row : ∀ u v, f u=f v → kind u=kind v ∧ ∀ i∈S (kind u), digits u i=digits v i)
    (column : ∀ v w, valid v → valid w → target v=target w → stamp v=stamp w →
      (∀ i∈Tm (target v),coords v i=coords w i) → g v=g w)
    (edge : ∀ u v, R u v → target v∈near (kind u) ∧ valid v ∧
      ∀ i∈S (kind u),i∈Tm (target v) → digits u i=coords v i) (u : U) :
    (varies R f g u).ncard ≤ ∑ b∈near (kind u), L*H^((Tm b) \ S (kind u)).card := by
  classical
  by_cases available : Nonempty V
  · let free (b : T) := Tm b \ S (kind u)
    let Pack (b : T) := Fin L × (free b → Fin H)
    let fits (b : T) (s : Pack b) (v : V) := valid v ∧ target v=b ∧ stamp v=s.1 ∧
      ∀ i∈Tm b,coords v i=if h : i∈free b then s.2 ⟨i,h⟩ else digits u i
    let representative (b : T) (s : Pack b) := if h : ∃v,fits b s v then g h.choose else g (Classical.choice available)
    let colors (b : T) := Finset.univ.image (representative b)
    let all := (near (kind u)).biUnion colors
    have included : varies R f g u ⊆ (all : Set B) := by
      rintro w ⟨⟨a,v,eq,rfl,yes⟩,_⟩
      obtain ⟨tag,pos⟩ := row _ _ eq
      obtain ⟨allowed,live,agree⟩ := edge _ _ yes
      let s : Pack (target v) := (stamp v,fun i => coords v i.val)
      have spec : fits (target v) s v := by
        refine ⟨live,rfl,rfl,?_⟩
        intro i hi
        split_ifs with cf
        · rfl
        · have shared : i∈S (kind a) := by
            rw [tag];by_contra absent;exact cf (Finset.mem_sdiff.mpr ⟨hi,absent⟩)
          exact (agree i shared hi).symm.trans (pos i shared)
      have ex : ∃y,fits (target v) s y := ⟨v,spec⟩
      have selected := ex.choose_spec
      apply Finset.mem_biUnion.mpr
      refine ⟨target v,tag ▸ allowed,Finset.mem_image.mpr ⟨s,Finset.mem_univ _,?_⟩⟩
      simp only [representative,dif_pos ex]
      apply column _ _ selected.1 live selected.2.1 selected.2.2.1
      intro i hi
      rw [selected.2.1] at hi
      exact (selected.2.2.2 i hi).trans (spec.2.2.2 i hi).symm
    apply (Set.ncard_le_ncard included).trans
    rw [Set.ncard_coe_finset]
    apply (Finset.card_biUnion_le ..).trans
    apply Finset.sum_le_sum
    intro b _
    exact Finset.card_image_le.trans (by simp only [Pack,Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin];exact le_rfl)
  · have no : varies R f g u = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => by
      obtain ⟨_,y,_,_,_⟩ := h.1; exact available ⟨y⟩
    rw [no,Set.ncard_empty];exact Nat.zero_le _

end Lax552819Proofs.ChartContacts
