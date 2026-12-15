import Lax552819Proofs.TreeSites

namespace Lax552819Proofs.StateGraph
open Lax552819.WireNetwork Lax552819.StateModel
open Lax552819.MCP Lax552819.Widths Lax552819Proofs.WireBoard Lax552819Proofs.Strands
open Lax552819Proofs.Monotone
variable {C : Circuit} {s m y : ℕ}

open Lax552819 Lax552819.GroupBalls Lax552819.GridStrips Lax552819.LabelSteps
open Lax552819.RedSupport Lax552819.ContractionStages Lax228581.TwinWidth
open Finset Vertex
variable {X : C.Choice} {r : ℕ}

open Lax552819Proofs.TreeRouting
variable {M H : ℕ}

open scoped Classical
abbrev Region (C : Circuit) (s m : ℕ) := Token C s m → Prop

/-- Unfinished wires have at most one private site adjacent to the processed region. -/
def Frontier (R : Region C s m) :=
  ∃ U : Finset (Token C s m), U.card ≤ 1 ∧
    ∀ a, R a → ∀ e j, Touches a (.inl (.strand e j)) →
      ¬ R (.inl (.strand e j)) → Sum.inl (.strand e j) ∈ U

noncomputable def paint (M H : ℕ) (R : Region C s m) (a : Token C s m) : Paint C s m :=
  if R a then .inr (route M H a) else .inl a

noncomputable def layer (y M H : ℕ) (R : Region C s m) : Vertex C s m y → Paint C s m :=
  paint M H R ∘ token

theorem layer_contacts (q : Room C s M H) {R : Region C s m} (f : Frontier R)
    (k : Paint C s m) :
    ∃ T : Finset (Paint C s m), #T ≤ budget C m M ∧
    ∀ a b, paint M H R a = k → Touches a b → paint M H R b ∈ T := by
  cases k with
  | inl u =>
    refine ⟨(adjacent u ∪ residents C s m (route M H u)).image (paint M H R),?_,?_⟩
    · apply card_image_le.trans
      apply (card_union_le ..).trans
      have := adjacent_size u
      have := resident_size C s m (route M H u)
      unfold budget
      omega
    · intro a b eq e
      unfold paint at eq
      split at eq
      · contradiction
      obtain rfl := Sum.inl.inj eq
      exact mem_image_of_mem _ (local_touch _ _ e)
  | inr n =>
    obtain ⟨U,hU,border⟩ := f
    refine ⟨((neighbors M n).image Sum.inr) ∪
      ((residents C s m n ∪ U).image Sum.inl),?_,?_⟩
    · refine (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
      have := TreeRouting.size M n
      have := resident_size C s m n
      have := card_union_le (residents C s m n) U
      unfold budget
      omega
    intro a b eq e
    unfold paint at eq
    split at eq
    · rename_i done
      obtain rfl := Sum.inr.inj eq
      unfold paint
      split
      · apply mem_union_left
        exact mem_image_of_mem _ (include_near (by have := q.base; omega) (route_near q e))
      · rename_i pending
        apply mem_union_right
        apply mem_image_of_mem
        rcases outer q e with h|⟨t,j,rfl⟩
        · exact mem_union_left _ h
        exact mem_union_right _ (border _ done _ _ e pending)
    · contradiction

theorem layer_degree (q : Room C s M H) {R : Region C s m} (f : Frontier R) (y : ℕ)
    (A : Finset (Vertex C s m y)) (ha : A ∈ parts (layer y M H R)) :
    redDegree (graph C s m y) (parts (layer y M H R)) A ≤ budget C m M := by
  apply LabelSteps.degree _ _ _ ha
  intro k
  obtain ⟨T,le,cov⟩ := layer_contacts q f k
  exact ⟨T,le,fun _ _ eq e _ => cov _ _ eq (contact e)⟩

abbrev Sequence (C : Circuit) (s m y M : ℕ) :=
  Relation.ReflTransGen (Step (graph C s m y) (budget C m M))

theorem recolor (q : Room C s M H) (y : ℕ) {R S : Region C s m} (z : Token C s m)
    (add : ∀ a, S a ↔ a=z ∨ R a) (f : Frontier S) :
    Sequence C s m y M (parts (layer y M H R)) (parts (layer y M H S)) := by
  have eq : layer y M H S = changeKey (.inl z) (.inr (route M H z)) ∘ layer y M H R := by
    funext x
    by_cases h : token x = z
    · simp [layer,paint,changeKey,h,add]
    · simp [layer,paint,changeKey,h,add]
      split <;> simp [h]
  rw [eq]
  apply LabelSteps.move
  rw [← eq]
  exact layer_degree q f y

end Lax552819Proofs.StateGraph
