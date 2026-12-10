import Lax552819.PortCatalog
import Mathlib.Tactic

namespace Lax552819Proofs.PortCatalog

open Lax552819.PortCatalog Lax552819.PortFormulas

@[simp] theorem formula_leaf {m : ℕ} {A : Type} (a : A) (h : ℕ) :
    formula (m:=m) h (leaf a h) = .leaf a := by cases h <;> rfl


/--
---
conclusion: Lax552819.PortCatalog.bounded
---
At a large family delete one distinct representative in each child. Each call uses one unit of height and decreases the number of tuples. At a small family one common atom gives a leaf.
-/
theorem bounded {m : ℕ} {A T : Type} (hm : 2 ≤ m) (S : Finset T)
    (live : T → A → Prop) (forbidden : A → Prop) (hne : S.Nonempty)
    (witness : ∀ U ⊆ S, U.Nonempty → U.card ≤ m-1 → ∃ a, ¬forbidden a ∧ ∀ t ∈ U, live t a)
    (h : ℕ) (enough : S.card ≤ h) :
    ∃ F : Trees m A h, (∀ t ∈ S, Strong (live t) (formula h F)) ∧ ¬Weak forbidden (formula h F) := by
  classical
  induction S using Finset.strongInductionOn generalizing h with
  | _ S ih =>
    by_cases small : S.card ≤ m-1
    · obtain ⟨a,no,all⟩ := witness S (by rfl) hne small
      exact ⟨leaf a h,by simpa [Strong] using all,by simpa [Weak] using no⟩
    have many : m ≤ S.card := by omega
    cases h with
    | zero => omega
    | succ h =>
      obtain ⟨M,sub,card⟩ := Finset.exists_subset_card_eq many
      let pick := (Fintype.equivFinOfCardEq (show Fintype.card M = m by simpa using card)).symm
      have present (i : Fin m) : (pick i).val ∈ S := sub (pick i).property
      have child (i : Fin m) : ∃ F : Trees m A h,
          (∀ t ∈ S.erase (pick i).val, Strong (live t) (formula h F)) ∧ ¬Weak forbidden (formula h F) := by
        have size : (S.erase (pick i).val).card = S.card-1 := Finset.card_erase_of_mem (present i)
        exact ih _ (Finset.erase_ssubset (present i))
          (Finset.card_pos.mp (by omega)) (fun U k => witness U (k.trans (Finset.erase_subset ..))) h (by omega)
      choose f yes no using child
      refine ⟨Sum.inr f,?_,?_⟩
      · intro t ht
        by_cases e : ∃ i, (pick i).val = t
        · obtain ⟨j,rfl⟩ := e
          refine ⟨Finset.univ.erase j,by simp,?_⟩
          intro i hi
          have ne : (pick j).val ≠ (pick i).val :=
            fun eq => (Finset.mem_erase.mp hi).1 ((pick.injective (Subtype.ext eq)).symm)
          exact yes i _ (Finset.mem_erase.mpr ⟨ne,ht⟩)
        · exact ⟨Finset.univ,by simp,fun i _ => yes i _ (Finset.mem_erase.mpr ⟨fun eq => e ⟨i,eq.symm⟩,ht⟩)⟩
      · rintro ⟨i,e⟩
        exact no i e

private theorem common {m : ℕ} {A T : Type} (hm : 2 ≤ m) (U : Finset T)
    (live : T → A → Prop) (W : A → Prop) (small : U.card ≤ m-1)
    (forced : ∀ a, (∀ t ∈ U, live t a) → W a) (F : Formula m A)
    (accepted : ∀ t ∈ U, Strong (live t) F) : Weak W F := by
  classical
  induction F with
  | leaf a => exact forced a accepted
  | gate f ih =>
    suffices ex : ∃ i, ∀ t∈U, Strong (live t) (f i) by
      obtain ⟨i,good⟩ := ex
      exact ⟨i,ih i good⟩
    by_contra! missing
    choose t member fails using missing
    let bad (i : Fin m) : U := ⟨t i,member i⟩
    have injective : Function.Injective bad := by
      intro i j eq
      have same : t i = t j := congrArg Subtype.val eq
      obtain ⟨I,size,hI⟩ := accepted (t i) (member i)
      have outside : (Finset.univ \ I).card ≤ 1 := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp; omega
      apply Finset.card_le_one.mp outside
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => fails i (hI i h)⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => fails j (same ▸ hI j h)⟩
    have count := Fintype.card_le_of_injective bad injective
    simp at count
    omega

/--
---
conclusion: Lax552819.PortCatalog.sufficient
---
A missed small-family witness yields a bounded separating tree. Conversely, at each internal node fewer than $m$ common strong tuples collectively miss fewer than $m$ children. A common child therefore carries all the tuples until a selected leaf is reached.
-/
theorem sufficient {m : ℕ} {A T : Type} (hm : 2 ≤ m) (S : Finset T)
    (live : T → A → Prop) (W : A → Prop) (hne : S.Nonempty)
    (tested : ∀ B : Trees m A S.card, (∀ t ∈ S, Strong (live t) (formula S.card B)) → Weak W (formula S.card B)) :
    ∀ F : Formula m A, (∀ t ∈ S, Strong (live t) F) → Weak W F := by
  classical
  have ex : ∃ U ⊆ S, U.Nonempty ∧ U.card ≤ m-1 ∧ ∀ a, (∀ t ∈ U, live t a) → W a := by
    by_contra! no
    have outside (U) (sub : U ⊆ S) (pos : U.Nonempty) (small : U.card ≤ m-1) :
        ∃ a, ¬W a ∧ ∀ t ∈ U, live t a := by
      obtain ⟨a,yes,miss⟩ := no U sub pos small
      exact ⟨a,miss,yes⟩
    obtain ⟨B,yes,miss⟩ := Lax552819.PortCatalog.bounded hm S live W hne outside S.card le_rfl
    exact miss (tested B yes)
  obtain ⟨U,sub,_,small,forced⟩ := ex
  exact fun F yes => common hm U live W small forced F fun t ht => yes t (sub ht)

end Lax552819Proofs.PortCatalog
