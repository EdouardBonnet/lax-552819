import Lax552819Proofs.StateProcess

namespace Lax552819Proofs.StateGraph
open Lax552819.WireNetwork Lax552819.StateModel
open Lax552819.MCP Lax552819.Widths Lax552819Proofs.WireBoard Lax552819Proofs.Strands
open Lax552819Proofs.Monotone
variable {C : Circuit} {s m y : ℕ}

open Lax552819 Lax552819.GroupBalls Lax552819.GridStrips Lax552819.LabelSteps
open Lax552819.RedSupport Lax552819.ContractionStages Lax228581.TwinWidth
open Finset Vertex
variable {X : C.Choice} {r : ℕ}

variable {T : Finset (Site C s)} {f : Rule C s} {u : Site C s}


def loaded (T : Finset (Site C s)) (f : Rule C s) : Hue C s m y :=
  fun v a => if v ∈ T then .packed (groupKey f v a) else .alone a

theorem put (hr : 0 < r) (gap : 2*r ≤ s) (thin : Thin X) (fresh : u ∉ T)
    (fits : ∀ v ∈ insert u T, Fits X T v (f v)) :
    Safe C s m y r (parts (label (loaded T f))) (parts (label (loaded (insert u T) f))) := by
  have walk (A : Finset (State m y)) :
      Safe C s m y r (parts (label (loaded T f))) (parts (label (loading T f u A))) := by
    induction A using Finset.induction_on with
    | empty =>
      have e : loading T f u (∅ : Finset (State m y)) = loaded T f := by
        funext v a; simp [loading,loaded]
      rw [e]
    | @insert a A ha ih =>
      apply ih.trans
      apply move thin hr gap _ _ u (.alone a) (.packed (groupKey f u a))
        (loading_ok (by omega) fits _)
      · intro b
        by_cases eq : b=a
        · subst b
          simp [loading,fresh,ha]
        · by_cases h : b ∈ A <;> simp [loading,fresh,h,eq]
      · intro v ne b
        simp [loading,ne]
  have e : loading T f u (univ : Finset (State m y)) = loaded (insert u T) f := by
    funext v a
    simp [loading,loaded,or_comm]
  exact e ▸ walk univ

theorem available (sat : C.Accepts X) (ne : T ≠ univ) :
    ∃ u ∉ T, ∃ b, Fits X T u b := by
  by_contra! no
  apply ne
  apply eq_univ_of_forall
  refine completed (S:=fun u => u ∈ T) sat ?_ ?_
  · intro i h
    by_contra off
    exact no _ off true (selected_fit h)
  · intro v can
    by_contra off
    obtain ⟨b,hb⟩ := can_fit (X:=X) can
    exact no _ off b hb

theorem extend (hr : 0 < r) (gap : 2*r ≤ s) (thin : Thin X) (sat : C.Accepts X)
    (fits : ∀ v ∈ T, Fits X T v (f v)) :
    ∃ g : Rule C s, (∀ v, Fits X univ v (g v)) ∧
      Safe C s m y r (parts (label (loaded T f))) (parts (label (loaded univ g))) := by
  suffices ∀ n : ℕ, ∀ (T : Finset (Site C s)) (f : Rule C s), (univ : Finset (Site C s)).card ≤ T.card + n →
      (∀ v ∈ T, Fits X T v (f v)) →
      ∃ g : Rule C s, (∀ v, Fits X univ v (g v)) ∧
        Safe C s m y r (parts (label (loaded T f))) (parts (label (loaded univ g))) from
    this (Fintype.card (Site C s)) T f (by simp) fits
  intro n
  induction n with
  | zero =>
    intro U _ count hyp
    have full : U = univ := eq_of_subset_of_card_le (subset_univ _) count
    subst U
    exact ⟨_,fun v => hyp v (mem_univ _),.refl⟩
  | succ n ih =>
    intro U k count hyp
    by_cases eq : U=univ
    · subst U; exact ⟨_,fun v => hyp v (mem_univ _),.refl⟩
    obtain ⟨v,hv,b,hb⟩ := available sat eq
    let g : Rule C s := fun w => if w=v then b else k w
    have hall (w : Site C s) (hw : w ∈ insert v U) : Fits X U w (g w) := by
      by_cases h : w=v
      · subst w; simpa [g] using hb
      · simpa [g,h] using hyp w ((mem_insert.mp hw).resolve_left h)
    have start : loaded (m:=m) (y:=y) U k = loaded U g := by
      funext w a
      by_cases h : w=v
      · subst w; simp [loaded,hv]
      · simp [loaded,groupKey,g,h]
    obtain ⟨last,ok,path⟩ := ih (insert v U) g (by rw [card_insert_of_notMem hv]; omega)
      (fun w hw => (hall w hw).weaken (subset_insert _ _))
    refine ⟨last,ok,?_⟩
    rw [start]
    exact (put hr gap thin hv hall).trans path

theorem start (f : Rule C s) :
    parts (label (loaded (m:=m) (y:=y) ∅ f)) = singletonPartition _ := by
  apply image_congr
  intro v _
  ext w
  cases w <;> cases v <;> simp [bag,label,loaded]

theorem process (hr : 0 < r) (gap : 2*r ≤ s) (thin : Thin X) (sat : C.Accepts X) :
    ∃ f : Rule C s, (∀ v, Fits X univ v (f v)) ∧
      Safe C s m y r (singletonPartition _) (parts (label (loaded univ f))) := by
  obtain ⟨f,h,p⟩ := extend (m:=m) (y:=y) (T:=∅) (f:=fun _ => false) hr gap thin sat (by simp)
  rw [start] at p
  exact ⟨f,h,p⟩

end Lax552819Proofs.StateGraph
