import Lax552819Proofs.WireTruth

namespace Lax552819Proofs.WireBoard
open Lax552819.WireNetwork
open Lax552819.MCP Lax552819.WireOrder
variable {C : Circuit} {X : C.Choice} {S : Core C → Prop}
open Core

/-- Once the output is reached, even the unselected inputs can be used. -/
theorem all_live (h : Closed X S) (sat : C.Accepts X) : ∀ a, S a := by
  have allGuards := guards h (feed h sat)
  have on (i : C.I) : S (.raw i) := h.gates _ ((ready_raw i).mpr (allGuards i))
  let full : C.Choice := fun _ => Finset.univ
  have cl : Closed full S := ⟨fun i _ => on i,h.gates⟩
  have beginLive (i : C.I) : S (.base (.inl i)) := h.gates _ ((ready_start i).mpr (on i))
  have ev : C.Evaluates full (fun _ => True) := by
    have every (w : C.Variable) : C.value full (fun _ => True) w := by
      cases w <;> simp [Circuit.value,full]
    intro g
    refine iff_of_true trivial ?_
    split
    · obtain ⟨e,he⟩ := C.incoming g
      exact ⟨e,he,every _⟩
    · exact fun _ _ => every _
  have baseLive (v : C.Variable) : S (.base v) := by
    cases v with
    | inl i => exact beginLive i
    | inr g =>
      exact propagate cl (f:=fun _ => True) (fun i _ => beginLive i)
        (fun a => (ev a).mp) g trivial
  have allFan (e : C.E) : S (.fan e) := send h e (baseLive _)
  intro a
  cases a with
  | raw i => exact on i
  | base v => exact baseLive v
  | guard i => exact allGuards i
  | fan i => exact allFan i
  | join e =>
    apply combine_live h
    unfold aggregate
    split
    · exact ⟨e,⟨rfl,le_rfl⟩,allFan e⟩
    · exact fun t _ => allFan t

def allowed (X : C.Choice) (f : C.G → Prop) : Core C → Prop
  | .raw i => Enabled X i
  | .guard _ => False
  | .base v => C.value X f v
  | .fan e => C.value X f (C.source e)
  | .join e => aggregate e (fun t => C.value X f (C.source t))

theorem no_feed (no : ¬ C.Accepts X) : ∃ T, Closed X T ∧ ¬ T (root C) := by
  obtain ⟨f,ev⟩ := evaluate X
  have stop : ¬ f C.output := fun pass => no ⟨f,ev,pass⟩
  refine ⟨allowed X f,⟨fun _ h => h,?_⟩,stop⟩
  intro u hit
  cases u with
  | raw i => exact ((ready_raw _).mp hit).elim
  | guard i =>
    rw [ready_guard,watchSrc] at hit
    cases he : (protect C).prev i <;> rw [he] at hit
    · exact stop hit
    · exact hit
  | base v =>
    cases v with
    | inl i => exact (ready_start i).mp hit
    | inr g =>
      apply (ev g).mpr
      exact (aggregate_final g _).mp ((ready_gate g).mp hit)
  | fan e =>
    rw [ready_fan,copySrc] at hit
    cases h : (distribute C).prev e with
    | none => rw [h] at hit; exact hit
    | some i =>
      rw [h] at hit
      have he : C.source i = C.source e := ((distribute C).prev_some.mp h).1.1
      change C.value X f (C.source i) at hit
      rw [he] at hit
      exact hit
  | join e =>
    rw [ready_join,carrySrc] at hit
    apply (aggregate_step e _).mpr
    cases h : (combine C).prev e <;> rw [h] at hit <;> exact hit

/-- Isolate the guard chain until the output is active. -/
def free : Core C → Prop
  | .guard _ => False
  | .base (.inr g) => g ≠ C.output
  | _ => True

theorem free_of_ready (u : Core C) (ne : u ≠ root C) (h : Ready free u) : free u := by
  cases u with
  | base v =>
    cases v with
    | inl i => trivial
    | inr g => exact fun e => ne (by rw [e]; rfl)
  | guard i =>
    rw [ready_guard,watchSrc] at h
    cases e : (protect C).prev i <;> rw [e] at h
    · exact h rfl
    · exact h
  | _ => trivial

end Lax552819Proofs.WireBoard
