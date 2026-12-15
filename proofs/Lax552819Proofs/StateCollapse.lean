import Lax552819Proofs.StateOrder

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


def Ordered (T : Finset (Site C s)) : Prop :=
  ∀ i, inputSite s i ∈ T → ∀ v, Ordinary v → v ∈ T

def merging (T : Finset (Site C s)) (f : Rule C s) (u : Site C s)
    (A : Finset (Group m y)) : Hue C s m y :=
  fun v a => if v ∈ T ∨ v=u ∧ groupKey f v a ∈ A then .done else .packed (groupKey f v a)

def merged (T : Finset (Site C s)) (f : Rule C s) : Hue C s m y :=
  fun v a => if v ∈ T then .done else .packed (groupKey f v a)

theorem merging_ok (ready : Ordered T) (fits : ∀ v, Fits X univ v (f v)) (A : Finset (Group m y)) :
    Audit X T (some u) (merging T f u A) := by
  constructor
  · intro v hv a; simp [merging,hv]
  · exact ready
  · intro v a b; unfold merging; split <;> simp
  · intro v a; unfold merging; split <;> simp
  · intro i off a b eq
    have no : ¬Enabled X i := fun h => off (.inl h)
    have notYet : inputSite s i ∉ T := fun h => off (.inr (.inl h))
    have other : inputSite s i ≠ u := fun h => off (.inr (.inr (congrArg some h.symm)))
    have e := (fits _).1 i rfl no
    simp [merging,notYet,other,groupKey,e,field] at eq
    exact eq.2

theorem coalesce (hr : 0 < r) (gap : 2*r ≤ s) (thin : Thin X)
    (fresh : u ∉ T) (ready : Ordered T) (fits : ∀ v, Fits X univ v (f v)) :
    Safe C s m y r (parts (label (merged T f))) (parts (label (merged (insert u T) f))) := by
  have walk (A : Finset (Group m y)) :
      Safe C s m y r (parts (label (merged T f))) (parts (label (merging T f u A))) := by
    induction A using Finset.induction_on with
    | empty =>
      have e : merging T f u (∅ : Finset (Group m y)) = merged T f := by
        funext v a; simp [merging,merged]
      rw [e]
    | @insert w A hw ih =>
      apply ih.trans
      apply move thin hr gap _ _ u (.packed w) .done (merging_ok ready fits _)
      · intro b
        by_cases eq : groupKey f u b=w
        · simp [merging,fresh,eq,hw]
        · by_cases h : groupKey f u b ∈ A <;> simp [merging,fresh,h,eq]
      · intro v ne b
        simp [merging,ne]
  have e : merging T f u (univ : Finset (Group m y)) = merged (insert u T) f := by
    funext v a
    simp [merging,merged,or_comm]
  exact e ▸ walk univ

theorem pending (h : T ≠ univ) (ready : Ordered T) : ∃ u ∉ T, Ordered (insert u T) := by
  by_cases full : ∀ v, Ordinary v → v ∈ T
  · obtain ⟨u,hu⟩ := not_forall.mp (mt eq_univ_of_forall h)
    exact ⟨u,hu,fun _ _ v hv => mem_insert_of_mem (full v hv)⟩
  · push Not at full
    obtain ⟨u,hv,hu⟩ := full
    refine ⟨u,hu,?_⟩
    intro i inside v h
    have p := (mem_insert.mp inside).resolve_left (Ne.symm (hv i))
    exact mem_insert_of_mem (ready i p v h)

def finalKey : Hue C s m y := fun _ _ => .done

def terminal (C : Circuit) (s m y : ℕ) := parts (label (finalKey (C:=C) (s:=s) (m:=m) (y:=y)))

theorem collapse (hr : 0 < r) (gap : 2*r ≤ s) (thin : Thin X) (fits : ∀ v, Fits X univ v (f v)) :
    Safe C s m y r (parts (label (loaded univ f))) (terminal C s m y) := by
  have path (n : ℕ) (U : Finset (Site C s)) (ord : Ordered U) (count : Fintype.card (Site C s) ≤ U.card+n) :
      Safe C s m y r (parts (label (merged U f))) (terminal C s m y) := by
    have done : merged (m:=m) (y:=y) univ f = finalKey := by funext v a; simp [merged,finalKey]
    induction n generalizing U with
    | zero =>
      have full : U = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using count)
      rw [full,done]
      exact .refl
    | succ n ih =>
      by_cases full : U=univ
      · rw [full,done]; exact .refl
      obtain ⟨v,hv,next⟩ := pending full ord
      exact (coalesce hr gap thin hv ord fits).trans (ih _ next (by rw [card_insert_of_notMem hv]; omega))
  have start : loaded (m:=m) (y:=y) univ f = merged ∅ f := by funext v a; simp [loaded,merged]
  rw [start]
  exact path (Fintype.card (Site C s)) ∅ (by simp [Ordered]) (by simp)

theorem safe_prefix (hr : 0 < r) (gap : 2*r ≤ s) (thin : Thin X) (sat : C.Accepts X) :
    Safe C s m y r (singletonPartition _) (terminal C s m y) := by
  obtain ⟨f,h,p⟩ := process (m:=m) (y:=y) hr gap thin sat
  exact p.trans (collapse hr gap thin h)

end Lax552819Proofs.StateGraph
