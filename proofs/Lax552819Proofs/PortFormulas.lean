import Lax552819.PortFormulas
import Mathlib.Tactic

namespace Lax552819Proofs.PortFormulas

open Lax552819.PortFormulas Lax552819.LocalTests Lax552819.ProjectionGames

/--
---
conclusion: Lax552819.PortFormulas.separate
---
In a large subfamily, choose $m$ different representatives. Child $i$ omits
representative $i$ and retains all other tuples. A tuple survives in at least
$m-1$ children. Each recursive call has smaller cardinality. At a small
nonempty subfamily take a common atom outside the forbidden selection.
-/
theorem separate {m : ℕ} {A T : Type} [Fintype T] (hm : 2 ≤ m) (S : Finset T)
    (live : T → A → Prop) (forbidden : A → Prop) (hne : S.Nonempty)
    (witness : ∀ U ⊆ S, U.Nonempty → U.card ≤ m-1 → ∃ a, ¬forbidden a ∧ ∀ t ∈ U, live t a) :
    ∃ F : Formula m A, (∀ t ∈ S, Strong (live t) F) ∧ ¬Weak forbidden F := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : S.card ≤ m-1
    · obtain ⟨a,no,all⟩ := witness S (by rfl) hne small
      exact ⟨.leaf a,all,no⟩
    have many : m ≤ S.card := by omega
    obtain ⟨M,sub,card⟩ := Finset.exists_subset_card_eq many
    let pick := (Fintype.equivFinOfCardEq (show Fintype.card M = m by simpa using card)).symm
    have present (i : Fin m) : (pick i).val ∈ S := sub (pick i).property
    have child (i : Fin m) : ∃ F : Formula m A,
        (∀ t ∈ S.erase (pick i).val, Strong (live t) F) ∧ ¬Weak forbidden F := by
      have size : (S.erase (pick i).val).card = S.card-1 := Finset.card_erase_of_mem (present i)
      exact ih _ (Finset.erase_ssubset (present i))
        (Finset.card_pos.mp (by omega)) (fun U h => witness U (h.trans (Finset.erase_subset ..)))
    choose f yes no using child
    refine ⟨.gate f,?_,?_⟩
    · intro t ht
      by_cases h : ∃ i, (pick i).val = t
      · obtain ⟨j,rfl⟩ := h
        refine ⟨Finset.univ.erase j,by simp,?_⟩
        intro i hi
        have ne : (pick j).val ≠ (pick i).val :=
          fun eq => (Finset.mem_erase.mp hi).1 ((pick.injective (Subtype.ext eq)).symm)
        exact yes i _ (Finset.mem_erase.mpr ⟨ne,ht⟩)
      · exact ⟨Finset.univ,by simp,fun i _ => yes i _ (Finset.mem_erase.mpr ⟨fun e => h ⟨i,e.symm⟩,ht⟩)⟩
    · rintro ⟨i,h⟩
      exact no i h

/--
---
conclusion: Lax552819.PortFormulas.decode
---
If no small family forces all its common atoms to be selected, construct a
formula avoiding every selected atom and accepting every compatible tuple.
This contradicts the hitting hypothesis. Extend the resulting local tuples
by a default label away from the test. This extension preserves their
projections, forced atoms and cardinality bound.
-/
theorem decode {g : Game} {m L : ℕ} (hm : 2 ≤ m) (W : Selections g L)
    (few : ∀ x f, (W x f).card ≤ L)
    (hit : ∀ (y : Fin g.rightSize) (E : Finset (Fin g.edgeCount)), E.card = m →
      (∀ e ∈ E, g.right e = y) →
        (∃ t : Tuple g E, Compatible g E t) ∧
        ∀ F : Formula m (Atom g E L), (∀ t : Tuple g E, Compatible g E t → Strong (Carries t) F) →
          Weak (Selected W) F) : HasLocalWitnesses g m L := by
  classical
  refine ⟨W,few,?_⟩
  intro y E card right
  obtain ⟨⟨a,ha⟩,all⟩ := hit y E card right
  let S : Finset (Tuple g E) := Finset.univ.filter (Compatible g E)
  have mem (t : Tuple g E) : t ∈ S ↔ Compatible g E t := by simp [S]
  have small : ∃ U ⊆ S, U.Nonempty ∧ U.card ≤ m-1 ∧
      ∀ z : Atom g E L, (∀ t ∈ U, Carries t z) → Selected W z := by
    by_contra! no
    have w (U : Finset (Tuple g E)) (sub : U ⊆ S) (h : U.Nonempty) (n : U.card ≤ m-1) :
        ∃ z : Atom g E L, ¬Selected W z ∧ ∀ t ∈ U, Carries t z := by
      obtain ⟨z,hz,notSel⟩ := no U sub h n
      exact ⟨z,notSel,hz⟩
    obtain ⟨F,yes,bad⟩ := Lax552819.PortFormulas.separate hm S (fun t z => Carries t z) (Selected W)
      ⟨a,(mem _).mpr ha⟩ w
    exact bad (all F fun t h => yes t ((mem _).mpr h))
  obtain ⟨U,sub,live,n,forced⟩ := small
  let extend (t : Tuple g E) : LeftLabels g × Fin g.rightAlphabet :=
    (fun x => if h : x ∈ E.image g.left then t.1 ⟨x,h⟩ else ⟨0,g.left_pos⟩,t.2)
  have at_edge (t : Tuple g E) (e : Fin g.edgeCount) (he : e ∈ E) :
      (extend t).1 (g.left e) = t.1 ⟨g.left e,Finset.mem_image_of_mem _ he⟩ := by
    simp [extend,Finset.mem_image_of_mem _ he]
  refine ⟨U.image extend,live.image _,Finset.card_image_le.trans n,?_,?_⟩
  · intro e he l hl
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hl
    rw [at_edge t e he]
    exact (mem t).mp (sub ht) e he
  · intro e he f b h
    apply forced (⟨⟨g.left e,Finset.mem_image_of_mem _ he⟩,f,b⟩ : Atom g E L)
    intro t ht
    simpa only [Carries,← at_edge t e he] using h (extend t) (Finset.mem_image_of_mem _ ht)

end Lax552819Proofs.PortFormulas
