import Lax552819.Precedence
import Mathlib.Tactic

namespace Lax552819Proofs.Precedence

open Lax552819.Widths Lax552819.Precedence Lax185574.PartialGraphs
open Lax185574.ConstructionSequences Lax185574.ConstructionWidth

private structure Agree {V : Type} (H : PartialGraph V) (x z y w : V) : Prop where
  first : H.color x = H.color y
  second : H.color z = H.color w
  edge : H.edge.Adj x z ↔ H.edge.Adj y w
  nonEdge : H.nonEdge.Adj x z ↔ H.nonEdge.Adj y w

private theorem advance {V : Type} {H H' : PartialGraph V} (step : IsStep H H')
    {x z y w : V} (hx : x ≠ z) (hy : y ≠ w) (h : Agree H x z y w) : Agree H' x z y w := by
  obtain ⟨P, Q, ⟨_, rfl⟩ | rfl | rfl⟩ := step
  · exact ⟨by simp only [merge, h.first], by simp only [merge, h.second], h.edge, h.nonEdge⟩
  all_goals
    have between_eq : (between H P Q).Adj x z ↔ (between H P Q).Adj y w := by
      simp [between, SimpleGraph.fromRel, hx, hy, h.first, h.second]
    constructor
    · exact h.first
    · exact h.second
    · simp [resolvePos, resolveNeg, between_eq, h.edge, h.nonEdge]
    · simp [resolvePos, resolveNeg, between_eq, h.edge, h.nonEdge]

private theorem at_end {G : Graph} (s : Construction G) {i : ℕ} (hi : i < s.val.length)
    {x z y w : Fin G.n} (hx : x ≠ z) (hy : y ≠ w) (h : Agree s.val[i] x z y w) :
    G.edges.Adj x z ↔ G.edges.Adj y w := by
  obtain ⟨hne, _, steps, _, final, _⟩ := s.property
  have after (j : ℕ) (hij : i ≤ j) (hj : j < s.val.length) : Agree s.val[j] x z y w := by
    induction j, hij using Nat.le_induction with
    | base => exact h
    | succ j _ ih => exact advance (steps j hj) hx hy (ih (by omega))
  have hlast := after (s.val.length-1) (by omega) (by omega)
  rw [← List.getLast_eq_getElem hne] at hlast
  simpa only [final] using hlast.edge

/--
---
conclusion: Lax552819.Precedence.resolved_witness
---
Two unresolved pairs of the same colors acquire the same value in every
later resolve. If their final adjacency differs, one pair was already
resolved. The resulting edge of the resolved graph can be traversed in
either direction.
-/
theorem resolved_witness {G : Graph} (s : Construction G) (i : ℕ) (hi : i < s.val.length)
    {x y z : Fin G.n} (hxy : s.val[i].color x = s.val[i].color y) (hz : Distinguishes G z x y) :
    s.val[i].color z ∈ visible s.val[i] x ∪ visible s.val[i] y ∧
      s.val[i].color x ∈ visible s.val[i] z := by
  let H := s.val[i]
  have resolved : H.resolved.Adj x z ∨ H.resolved.Adj y z := by
    by_contra! h
    change ¬(H.edge.Adj x z ∨ H.nonEdge.Adj x z) ∧ ¬(H.edge.Adj y z ∨ H.nonEdge.Adj y z) at h
    exact hz.2.2 (at_end s hi hz.1 hz.2.1
      ⟨hxy, rfl, iff_of_false (fun a => h.1 (.inl a)) (fun a => h.2 (.inl a)),
        iff_of_false (fun a => h.1 (.inr a)) (fun a => h.2 (.inr a))⟩)
  have reach {a b : Fin G.n} (e : H.resolved.Adj a b) : H.color b ∈ visible H a :=
    ⟨b, ⟨e.toWalk, by simp⟩, rfl⟩
  rcases resolved with e | e
  · exact ⟨Or.inl (reach e), reach e.symm⟩
  · exact ⟨Or.inr (reach e), hxy ▸ reach e.symm⟩

private theorem loses_one {V : Type} [DecidableEq V] {H H' : PartialGraph V}
    (step : IsStep H H') (Z : Finset V) :
    (Z.image H.color).card ≤ (Z.image H'.color).card+1 := by
  classical
  obtain ⟨P, Q, ⟨_, rfl⟩ | rfl | rfl⟩ := step
  · have sub : Z.image H.color ⊆ insert Q (Z.image (merge H P Q).color) := by
      intro c hc
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
      by_cases h : H.color z = Q
      · simp [h]
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z, hz, by simp [merge, h]⟩)
    exact (Finset.card_le_card sub).trans (Finset.card_insert_le ..)
  · exact Nat.le_succ _
  · exact Nat.le_succ _

/--
---
conclusion: Lax552819.Precedence.earlier_touch
---
One merge removes at most one color represented by the witness bank.
After the merge its colors lie in the union of two balls of width at most
$h$. Thus the bank could not have had more than $2h+1$ distinct colors
before the merge.
-/
theorem earlier_touch {G : Graph} (s : Construction G) (i : ℕ) (hi : i+1 < s.val.length)
    {x y : Fin G.n} (together : s.val[i+1].color x = s.val[i+1].color y)
    (Z : Finset (Fin G.n)) (hz : ∀ z ∈ Z, Distinguishes G z x y)
    (large : 2 * constructionWidth 1 s.val + 1 < Z.card) :
    ¬Set.InjOn s.val[i].color (Z : Set (Fin G.n)) := by
  classical
  intro inj
  let H := s.val[i+1]
  have sub : ↑(Z.image H.color) ⊆ visible H x ∪ visible H y := by
    intro c hc
    obtain ⟨z, hz', rfl⟩ := Finset.mem_image.mp hc
    exact (Lax552819.Precedence.resolved_witness s _ hi together (hz z hz')).1
  have finite (u : Fin G.n) : (visible H u).Finite := (H.ball 1 u).toFinite.image _
  have h₁ := Set.ncard_le_ncard sub ((finite x).union (finite y))
  rw [Set.ncard_coe_finset] at h₁
  have h₂ := Set.ncard_union_le (visible H x) (visible H y)
  have hx := state_le_width s 1 _ hi x
  have hy := state_le_width s 1 _ hi y
  change (visible H x).ncard ≤ _ at hx
  change (visible H y).ncard ≤ _ at hy
  have loss := loses_one (s.property.choose_spec.2.1 i hi) Z
  rw [Finset.card_image_of_injOn inj] at loss
  change Z.card ≤ (Z.image H.color).card + 1 at loss
  omega

end Lax552819Proofs.Precedence
