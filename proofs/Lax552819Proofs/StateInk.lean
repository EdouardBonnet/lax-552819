import Lax552819Proofs.StateAreas
import Lax552819.RadiusFinish
import Lax552819Proofs.RedSupport
import Lax552819Proofs.LabelSteps

namespace Lax552819Proofs.StateGraph
open Lax552819.WireNetwork Lax552819.StateModel
open Lax552819.MCP Lax552819.Widths Lax552819Proofs.WireBoard Lax552819Proofs.Strands
open Lax552819Proofs.Monotone
variable {C : Circuit} {s m y : ℕ}

open Lax552819 Lax552819.GroupBalls Lax552819.GridStrips Lax552819.LabelSteps
open Lax552819.RedSupport Lax552819.ContractionStages Lax228581.TwinWidth
open Finset Vertex
variable {X : C.Choice} {r : ℕ}


abbrev Group (m y : ℕ) := J m × Label m y

inductive Ink (m y : ℕ)
  | alone (a : State m y)
  | packed (w : Group m y)
  | done
  deriving DecidableEq

abbrev Key (C : Circuit) (s m y : ℕ) := (Site C s × Ink m y) ⊕ (Fin C.lists × Fin m)
abbrev Hue (C : Circuit) (s m y : ℕ) := Site C s → State m y → Ink m y

def label (k : Hue C s m y) : Vertex C s m y → Key C s m y
  | .node u a => .inl (u,k u a)
  | .pin l j => .inr (l,j)

def active (X : C.Choice) (Z : Finset (Site C s)) (extra : Option (Site C s)) (i : C.I) :=
  Enabled X i ∨ inputSite s i ∈ Z ∨ extra = some (inputSite s i)

structure Audit (X : C.Choice) (Z : Finset (Site C s)) (extra : Option (Site C s))
    (k : Hue C s m y) : Prop where
  collapsed : ∀ u ∈ Z, ∀ a, k u a = .done
  first : ∀ i, inputSite s i ∈ Z → ∀ u, Ordinary u → u ∈ Z
  single : ∀ u a b, k u a = .alone b → a=b
  even : ∀ u a, k u a = .alone a → ∀ x z, label k x = label k z →
    (graph C s m y).Adj (.node u a) x → (graph C s m y).Adj (.node u a) z
  bits : ∀ i, ¬ active X Z extra i → ∀ a b,
    k (inputSite s i) a = k (inputSite s i) b → a.2=b.2

variable {k : Hue C s m y} {Z : Finset (Site C s)} {extra : Option (Site C s)}

def swatch (k : Hue C s m y) (Z : Finset (Site C s)) :
    Area C s → Finset (Finset (Vertex C s m y))
  | .inr l => univ.image fun j => fiber (label k) (.inr (l,j))
  | .inl u =>
    let last := fiber (label k) (.inl (u,.done))
    if u ∈ Z then {last}
    else insert last (univ.image fun w => fiber (label k) (.inl (u,.packed w)))

theorem swatch_size (k : Hue C s m y) (Z : Finset (Site C s)) (i : Area C s) :
    #(swatch k Z i) ≤ cap C m y := by
  unfold cap
  cases i with
  | inr l =>
    exact card_image_le.trans (by rw [card_univ,Fintype.card_fin]; omega)
  | inl u =>
    simp only [swatch]
    split
    · simp
    · have c : Fintype.card (Group m y) = 2*m*side m y := by
        simp [StateGraph.Group,J,Label,side]
      refine (card_insert_le ..).trans ((Nat.add_le_add_right card_image_le _).trans ?_)
      rw [card_univ,c]
      omega

theorem tagged {A : Finset (Vertex C s m y)} (ha : A ∈ parts (label k))
    {x : Vertex C s m y} (hx : x ∈ A) :
    A = fiber (label k) (label k x) := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp ha
  have e : label k x = label k z := (mem_filter.mp hx).2
  rw [e]
  rfl

theorem same {A : Finset (Vertex C s m y)} (ha : A ∈ parts (label k))
    {x z : Vertex C s m y} (hx : x ∈ A) (hz : z ∈ A) : label k x = label k z := by
  rw [tagged ha hz] at hx
  exact (mem_filter.mp hx).2

noncomputable def district (a : Finset (Vertex C s m y)) : Area C s :=
  if h : a.Nonempty then axis h.choose else .inr ⟨0,C.nonempty⟩

theorem district_eq {A : Finset (Vertex C s m y)} (ha : A ∈ parts (label k))
    {x : Vertex C s m y} (hx : x ∈ A) : district A = axis x := by
  have ne : A.Nonempty := ⟨x,hx⟩
  unfold district
  rw [dif_pos ne]
  have e := same ha ne.choose_spec hx
  generalize ne.choose = v at *
  cases v <;> cases x <;> simp [label,axis] at e ⊢ <;> exact e.1

theorem swatch_mem (h : Audit X Z extra k) {A B : Finset (Vertex C s m y)}
    (ha : A ∈ parts (label k)) (hb : B ∈ parts (label k))
    (bad : ¬ Homogeneous (graph C s m y) A B)
    {x z : Vertex C s m y} (hx : x ∈ A) (hz : z ∈ B)
    (adj : (graph C s m y).Adj x z) : A ∈ swatch k Z (axis x) := by
  cases x with
  | pin l j =>
    rw [tagged ha hx]
    exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
  | node u a =>
    by_cases done : u ∈ Z
    · rw [tagged ha hx]
      simp [swatch,axis,label,h.collapsed u done,done]
    have live : k u a ≠ .alone a := by
      intro solo
      apply bad
      left
      intro x hx' w hw
      have e := same ha hx' hx
      have eq : x = .node u a := by
        cases x with
        | pin => contradiction
        | node v b =>
          simp only [label,Sum.inl.injEq,Prod.mk.injEq,solo] at e
          obtain ⟨rfl,f⟩ := e
          rw [h.single _ _ _ f]
      rw [eq]
      exact h.even u a solo z w (same hb hz hw) adj
    rw [tagged ha hx]
    simp only [axis,swatch,label,if_neg done]
    cases e : k u a with
    | alone b => exact (live ((h.single _ _ _ e).symm ▸ e)).elim
    | packed w => exact mem_insert_of_mem (mem_image.mpr ⟨w,mem_univ _,rfl⟩)
    | done => exact mem_insert_self ..

end Lax552819Proofs.StateGraph
