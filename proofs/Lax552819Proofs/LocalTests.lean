import Lax552819.LocalTests
import Mathlib.Tactic

namespace Lax552819Proofs.LocalTests

open Lax552819.LocalTests Lax552819.ProjectionGames

private def Apart {I V : Type} (D : Finset I) (sets : I → Finset V) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (sets i) (sets j)

/-- The union of a largest disjoint subfamily meets every member. -/
private theorem transversal {I V : Type} [DecidableEq V] (F : Finset I) (sets : I → Finset V)
    (p s : ℕ) (size : ∀ i ∈ F, (sets i).card ≤ s) (live : ∀ i ∈ F, (sets i).Nonempty)
    (packing : ∀ D ⊆ F, Apart D sets → D.card ≤ p) :
    ∃ C : Finset V, C.card ≤ p*s ∧ ∀ i ∈ F, ∃ v ∈ sets i, v ∈ C := by
  classical
  let packs := F.powerset.filter fun D => Apart D sets
  have empty : ∅ ∈ packs := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun _ h => (Finset.notMem_empty _ h).elim⟩
  obtain ⟨D, hD, best⟩ := Finset.exists_max_image packs Finset.card ⟨_, empty⟩
  obtain ⟨sub, dis⟩ : D ⊆ F ∧ Apart D sets := by simpa [packs] using hD
  refine ⟨D.biUnion sets, (Finset.card_biUnion_le_card_mul _ _ s (fun i hi => size i (sub hi))).trans
    (Nat.mul_le_mul_right s (packing D sub dis)), ?_⟩
  intro i hi
  by_contra! miss
  have fresh : i ∉ D := by
    intro h
    obtain ⟨v, hv⟩ := live i hi
    exact miss v hv (Finset.mem_biUnion.mpr ⟨i, h, hv⟩)
  have away (j : I) (hj : j ∈ D) : Disjoint (sets i) (sets j) :=
    Finset.disjoint_left.mpr fun _ hv hw => miss _ hv (Finset.mem_biUnion.mpr ⟨j, hj, hw⟩)
  have grows : insert i D ∈ packs := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hi sub), ?_⟩
    intro a ha b hb hab
    by_cases ai : a = i
    · subst a
      exact away _ ((Finset.mem_insert.mp hb).resolve_left hab.symm)
    · have ha' := (Finset.mem_insert.mp ha).resolve_left ai
      by_cases bi : b = i
      · subst b; exact (away _ ha').symm
      · exact dis _ ha' _ ((Finset.mem_insert.mp hb).resolve_left bi) hab
  have h := best _ grows
  rw [Finset.card_insert_of_notMem fresh] at h
  omega

private def Eligible {g : Game} {L : ℕ} (W : Selections g L) (ℓ : ℕ) (x : Fin g.leftSize)
    (S : Finset (Fin g.leftAlphabet)) : Prop :=
  S.Nonempty ∧ S.card ≤ ℓ ∧ ∀ f b, (∀ a ∈ S, f a = b) → b ∈ W x f

private theorem left_lists {g : Game} {L : ℕ} (W : Selections g L) (small : ∀ x f, (W x f).card ≤ L)
    (ℓ : ℕ) (x : Fin g.leftSize) :
    ∃ C : Finset (Fin g.leftAlphabet), C.card ≤ ℓ*L ∧
      ∀ S, Eligible W ℓ x S → ∃ a ∈ S, a ∈ C := by
  classical
  let F := Finset.univ.filter (Eligible W ℓ x)
  have member (S) : S ∈ F ↔ Eligible W ℓ x S := by simp [F]
  obtain ⟨C, hC, hit⟩ := transversal F id L ℓ (fun i hi => ((member i).mp hi).2.1)
    (fun i hi => ((member i).mp hi).1) (by
      intro D sub dis
      by_contra! many
      obtain ⟨U, hU, card⟩ := Finset.exists_subset_card_eq (show L+1 ≤ D.card from many)
      let e := (Fintype.equivFinOfCardEq (show Fintype.card U = L+1 by simpa using card)).symm
      let f (a : Fin g.leftAlphabet) : Fin (L+1) :=
        if h : ∃ i : Fin (L+1), a ∈ (e i).val then h.choose else 0
      have constant (i : Fin (L+1)) (a : Fin g.leftAlphabet) (ha : a ∈ (e i).val) : f a = i := by
        have ex : ∃ j : Fin (L+1), a ∈ (e j).val := ⟨i, ha⟩
        rw [show f a = ex.choose by simp [f, ex]]
        by_contra hne
        have diff : (e ex.choose).val ≠ (e i).val := fun he => hne (e.injective (Subtype.ext he))
        exact Finset.disjoint_left.mp (dis _ (hU (e _).property) _ (hU (e _).property) diff)
          ex.choose_spec ha
      have allmem (i : Fin (L+1)) : i ∈ W x f :=
        ((member _).mp (sub (hU (e i).property))).2.2 f i (constant i)
      have eq : W x f = Finset.univ := Finset.eq_univ_iff_forall.mpr allmem
      have bad := small x f
      simp [eq] at bad)
  exact ⟨C, (Nat.mul_comm L ℓ) ▸ hC, fun S hS => hit S ((member S).mpr hS)⟩

/-- Pad a finite list by repetitions, or by a default label if it is empty. -/
private theorem positions {V : Type} [Nonempty V] (C : Finset V) {B : ℕ} (bound : C.card ≤ B) :
    ∃ a : Fin B → V, ∀ v ∈ C, ∃ i, a i = v := by
  classical
  let e := Fintype.equivFin C
  let f (i : Fin B) : V := if h : i.val < Fintype.card C then (e.symm ⟨i.val,h⟩).val else Classical.ofNonempty
  refine ⟨f, fun v hv => ?_⟩
  let j := e ⟨v,hv⟩
  have b : Fintype.card C ≤ B := by simpa using bound
  refine ⟨⟨j.val, j.isLt.trans_le b⟩, ?_⟩
  simpa only [f, dif_pos j.isLt] using congrArg Subtype.val (e.symm_apply_apply ⟨v,hv⟩)

/--
---
conclusion: Lax552819.LocalTests.list_lemma
---
A function assigning distinct values to $L+1$ disjoint eligible sets would
force $L+1$ selected atoms. The union of a maximal disjoint family therefore
gives short left lists. At a right variable, $m$ disjoint projected lists
would all meet the at most $m-1$ right labels of a single test. Their
packing number is thus at most $m-1$. Apply the same union argument again.
-/
theorem list_lemma (g : Game) (m L : ℕ) (hm : 2 ≤ m) (hL : 0 < L) :
    HasLocalWitnesses g m L → ListsMeet g ((m-1)*L) ((m-1)*((m-1)*L)) := by
  classical
  rintro ⟨W, small, tests⟩
  let ℓ := m-1
  let B := ℓ*L
  have hB : 0 < B := Nat.mul_pos (by dsimp [ℓ]; omega) hL
  let : Nonempty (Fin g.leftAlphabet) := ⟨⟨0, g.left_pos⟩⟩
  let : Nonempty (Fin g.rightAlphabet) := ⟨⟨0, g.right_pos⟩⟩
  choose C bound hit using left_lists W small ℓ
  choose a span using fun x => positions (C x) (bound x)
  let projected (e : Fin g.edgeCount) := Finset.univ.image fun i : Fin B => g.project e (a (g.left e) i)
  have right (y : Fin g.rightSize) : ∃ S : Finset (Fin g.rightAlphabet), S.card ≤ ℓ*B ∧
      ∀ e, g.right e = y → ∃ v ∈ projected e, v ∈ S := by
    let F := Finset.univ.filter fun e => g.right e = y
    have mem (e) : e ∈ F ↔ g.right e = y := by simp [F]
    obtain ⟨S, hs, hits⟩ := transversal F projected ℓ B
      (fun i _ => (Finset.card_image_le).trans (by simp))
      (fun i _ => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0,hB⟩ : Fin B))⟩) (by
        intro D sub dis
        by_contra! many
        have hd : m ≤ D.card := by dsimp [ℓ] at many; omega
        obtain ⟨E, hE, card⟩ := Finset.exists_subset_card_eq hd
        obtain ⟨T, nonempty, short, compatible, forced⟩ :=
          tests y E card fun e he => (mem e).mp (sub (hE he))
        have common (e : E) : ∃ v ∈ projected e.val, v ∈ T.image Prod.snd := by
          let vals := T.image fun t => t.1 (g.left e.val)
          have eligible : Eligible W ℓ (g.left e.val) vals := by
            refine ⟨nonempty.image _, Finset.card_image_le.trans short, ?_⟩
            intro f b h
            exact forced e e.property f b (fun t ht => h _ (Finset.mem_image_of_mem _ ht))
          obtain ⟨v, hv, hc⟩ := hit _ vals eligible
          obtain ⟨t, ht, eq⟩ := Finset.mem_image.mp hv
          obtain ⟨i, hi⟩ := span _ v hc
          refine ⟨t.2, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩, Finset.mem_image_of_mem _ ht⟩
          rw [hi, ← eq]; exact compatible e e.property t ht
        choose v hv hvT using common
        let embed (e : E) : ↥(T.image Prod.snd) := ⟨v e, hvT e⟩
        have inj : Function.Injective embed := by
          intro e e' he
          by_contra diff
          have ve : v e = v e' := congrArg Subtype.val he
          exact Finset.disjoint_left.mp (dis _ (hE e.property) _ (hE e'.property)
            (fun eq => diff (Subtype.ext eq))) (hv e) (ve ▸ hv e')
        have bad := Fintype.card_le_of_injective embed inj
        simp only [Fintype.card_coe, card] at bad
        have lim := (Finset.card_image_le (s := T) (f := Prod.snd)).trans short
        omega)
    exact ⟨S, hs, fun e he => hits e ((mem e).mpr he)⟩
  choose R rb touches using right
  choose b covers using fun y => positions (R y) (rb y)
  refine ⟨fun i x => a x i, fun j y => b y j, ?_⟩
  intro e
  obtain ⟨v, hv, hR⟩ := touches (g.right e) e rfl
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
  obtain ⟨j, hj⟩ := covers _ v hR
  exact ⟨i, j, hi.trans hj.symm⟩

end Lax552819Proofs.LocalTests
