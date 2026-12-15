import Lax552819Proofs.StateRadius

namespace Lax552819Proofs.StateGraph
open Lax552819.WireNetwork Lax552819.StateModel
open Lax552819.MCP Lax552819.Widths Lax552819Proofs.WireBoard Lax552819Proofs.Strands
open Lax552819Proofs.Monotone
variable {C : Circuit} {s m y : ℕ}

open Lax552819 Lax552819.GroupBalls Lax552819.GridStrips Lax552819.LabelSteps
open Lax552819.RedSupport Lax552819.ContractionStages Lax228581.TwinWidth
open Finset Vertex
variable {X : C.Choice} {r : ℕ}


abbrev Safe (C : Circuit) (s m y r : ℕ) :=
  Lax552819Proofs.LabelSteps.Checked (graph C s m y) (radiusLimit C r m y)
    (Lax552819.RadiusFinish.Good (graph C s m y) r (radiusLimit C r m y))

theorem move (thin : Thin X) (hr : 0 < r) (gap : 2*r ≤ s)
    (k k' : Hue C s m y) {Z : Finset (Site C s)} {extra : Option (Site C s)}
    (u : Site C s) (p q : Ink m y) (ok : Audit X Z extra k')
    (atSite : ∀ a, k' u a = if k u a = p then q else k u a)
    (away : ∀ v, v ≠ u → ∀ a, k' v a = k v a) :
    Safe C s m y r (parts (label k)) (parts (label k')) := by
  let A : Key C s m y := .inl (u,p)
  let B : Key C s m y := .inl (u,q)
  have equal : label k' = changeKey A B ∘ label k := by
    funext x
    cases x with
    | pin => simp [label,changeKey,A]
    | node v a =>
      by_cases h : v=u
      · subst v
        by_cases e : k u a = p <;> simp [label,atSite,changeKey,A,B,e]
      · simp [label,away _ h,changeKey,A,h]
  have good := audited thin ok gap
  rw [equal] at good ⊢
  exact Lax552819Proofs.LabelSteps.moveChecked _ _ _ _ _ _ good (ball_degree hr good)

abbrev Rule (C : Circuit) (s : ℕ) := Site C s → Bool

def groupKey (f : Rule C s) (u : Site C s) (a : State m y) : Group m y := (slot a,field a (f u))

def Fits (X : C.Choice) (T : Finset (Site C s)) (u : Site C s) (b : Bool) : Prop :=
  (∀ i, u=inputSite s i → ¬ Enabled X i → b=false) ∧
  ∀ e : Seg C s, head e=u → tail e ∉ T →
    (if (raw u).isSome then b=true else face e=some b)

theorem Fits.weaken {T W : Finset (Site C s)} {u : Site C s} {b : Bool}
    (h : Fits X T u b) (sub : T ⊆ W) : Fits X W u b :=
  ⟨h.1,fun e he off => h.2 e he (fun a => off (sub a))⟩

theorem can_fit {T : Finset (Site C s)} {u : Site C s} (can : Can (· ∈ T) u) :
    ∃ b, Fits X T u b := by
  obtain ⟨j,live⟩ := can
  cases eq : raw u with
  | none =>
    refine ⟨!j,⟨?_,?_⟩⟩
    · intro i e
      rw [raw_eq.mpr e] at eq
      contradiction
    · intro a ha off
      have miss : ¬ covers (face a) j := fun c => off (live _ ha c)
      cases f : face a with
      | none => exact (miss (Or.inl f)).elim
      | some t =>
        have ne : t≠j := fun e => miss (Or.inr (by rw [f,e]))
        cases j <;> cases t <;> simp_all
  | some i =>
    refine ⟨false,⟨fun _ _ _ => rfl,?_⟩⟩
    intro a ha off
    have h : head a = inputSite s i := ha.trans (raw_eq.mp eq)
    obtain rfl := (enters_input a i).mp h
    exact (off (live _ ha (Or.inl (by rw [face_last]; rfl)))).elim

theorem selected_fit {T : Finset (Site C s)} {i : C.I} (h : Enabled X i) :
    Fits X T (inputSite s i) true := by
  constructor
  · intro j e no
    obtain rfl : i=j := by simpa [inputSite] using e
    exact (no h).elim
  · intro e _ _
    simp [raw,inputSite]

theorem fixed_reads {T : Finset (Site C s)} {e : Seg C s} {b : Bool} {j : J m}
    (h : Fits X T (head e) b) (off : tail e ∉ T)
    {a c : State m y} (eq : field a b = field c b) :
    reads e j a = reads e j c := by
  have fit := h.2 e rfl off
  unfold reads
  split at fit <;> rename_i hh
  · subst b; simp [hh,eq]
  · simp [hh,fit,eq]

def loading (T : Finset (Site C s)) (f : Rule C s) (u : Site C s)
    (A : Finset (State m y)) : Hue C s m y :=
  fun v a => if v ∈ T ∨ v = u ∧ a ∈ A then .packed (groupKey f v a) else .alone a

variable {T : Finset (Site C s)} {f : Rule C s} {u : Site C s}

theorem loading_same {A : Finset (State m y)} {v : Site C s} {a b : State m y}
    (h : loading T f u A v a = loading T f u A v b) :
    a=b ∨ v ∈ insert u T ∧ slot a = slot b ∧ field a (f v) = field b (f v) := by
  unfold loading at h
  split_ifs at h <;> simp [groupKey] at h
  · rename_i e _
    exact .inr ⟨e.elim (fun t => mem_insert_of_mem t) (fun t => mem_insert.mpr (.inl t.1)),h⟩
  · exact .inl h

theorem loading_ok (hs : 2 ≤ s) (fits : ∀ v ∈ insert u T, Fits X T v (f v)) (A : Finset (State m y)) :
    Audit X ∅ none (loading T f u A) := by
  constructor
  · simp
  · simp
  · intro v a b
    unfold loading
    split <;> simp
  · intro v a solo x z eq adj
    have off : v ∉ T := by intro inT; simp [loading,inT] at solo
    cases x with
    | pin l j =>
      cases z with
      | node => contradiction
      | pin k t =>
        simp [label] at eq
        obtain ⟨rfl,rfl⟩ := eq
        exact adj
    | node w b =>
      cases z with
      | pin => contradiction
      | node p c =>
        simp only [label,Sum.inl.injEq,Prod.mk.injEq] at eq
        obtain ⟨rfl,same⟩ := eq
        rcases loading_same same with rfl|⟨mem,key,keep⟩
        · exact adj
        rcases adj.2 with ⟨e,ht,hh,hit⟩|⟨e,ht,hh,hit⟩
        · have ne : v ≠ w := fun h => distinct hs e (ht.trans (h.trans hh.symm))
          refine ⟨node_ne _ _ ne,Or.inl ⟨e,ht,hh,?_⟩⟩
          rw [← fixed_reads (X:=X) (T:=T) (by rw [hh]; exact fits _ mem)
            (show tail e ∉ T by rwa [ht]) keep]
          exact hit
        · have ne : w ≠ v := fun h => distinct hs e (ht.trans (h.trans hh.symm))
          exact ⟨node_ne _ _ ne.symm,Or.inr ⟨e,ht,hh,by rwa [← key]⟩⟩
  · intro i no a b eq
    rcases loading_same eq with rfl|⟨mem,_,keep⟩
    · rfl
    have e := (fits _ mem).1 i rfl (fun h => no (.inl h))
    rw [e] at keep
    exact keep

end Lax552819Proofs.StateGraph
