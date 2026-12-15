import Lax552819Proofs.WireBoard

namespace Lax552819Proofs.WireBoard
open Lax552819.WireNetwork
open Lax552819.MCP Lax552819.WireOrder
variable {C : Circuit} {X : C.Choice} {S : Core C → Prop}
open Core

/-- The least family closed under all gates satisfies their equations. -/
theorem evaluate (X : C.Choice) : ∃ f, C.Evaluates X f := by
  let step (f : C.G → Prop) (g : C.G) :=
    if C.isOr g then ∃ e, C.target e = g ∧ C.value X f (C.source e)
    else ∀ e, C.target e = g → C.value X f (C.source e)
  have mono {f t : C.G → Prop} (le : ∀ g, f g → t g) (g : C.G) : step f g → step t g := by
    have wire (v : C.Variable) : C.value X f v → C.value X t v := by
      cases v with
      | inl i => exact id
      | inr u => exact le u
    unfold step
    split
    · rintro ⟨e,h,w⟩; exact ⟨e,h,wire _ w⟩
    · exact fun h e he => wire _ (h _ he)
  let least (g : C.G) := ∀ f : C.G → Prop, (∀ u, step f u → f u) → f g
  have closed (g : C.G) (hg : step least g) : least g :=
    fun f hf => hf g (mono (fun _ l => l f hf) g hg)
  exact ⟨least,fun g => ⟨fun h => h (step least) (mono closed),closed g⟩⟩

theorem send (h : Closed X S) (e : C.E) : S (.base (C.source e)) → S (.fan e) := by
  apply (distribute C).walk (P:=fun i => S (.base (C.source i)) → S (.fan i)) _ _ e
  · intro a ha u
    exact h.gates _ ((ready_fan _).mpr (by simpa [copySrc,ha] using u))
  · intro a b hb ih u
    have k : C.source a = C.source b := ((distribute C).prev_some.mp hb).1.1
    exact h.gates _ ((ready_fan _).mpr (by
      simp [copySrc,hb]
      exact ih (k.symm ▸ u)))

def earlier (e t : C.E) := C.target t = C.target e ∧ t.val ≤ e.val

def aggregate (e : C.E) (P : C.E → Prop) :=
  if C.isOr (C.target e) then ∃ t, earlier e t ∧ P t
  else ∀ t, earlier e t → P t

theorem in_prefix {e t : C.E} :
    earlier e t ↔ t=e ∨ ∃ u, (combine C).prev e = some u ∧ earlier u t := by
  constructor
  · rintro ⟨k,l⟩
    by_cases he : t=e
    · exact .inl he
    have lt : t.val < e.val := lt_of_le_of_ne l (fun e => he (Fin.ext e))
    obtain ⟨u,h,hk,hu⟩ := (combine C).adjacent ⟨k,lt⟩
    exact .inr ⟨u,h,k.trans hk.symm,hu⟩
  · rintro (rfl|⟨u,h,ht,hu⟩)
    · exact ⟨rfl,le_rfl⟩
    have hc := ((combine C).prev_some.mp h).1
    exact ⟨ht.trans hc.1,hu.trans hc.2.le⟩

theorem aggregate_step (e : C.E) (P : C.E → Prop) :
    aggregate e P ↔
      if C.isOr (C.target e) then P e ∨ ((combine C).prev e).elim (P e) (fun u => aggregate u P)
      else P e ∧ ((combine C).prev e).elim (P e) (fun u => aggregate u P) := by
  cases h : (combine C).prev e with
  | none =>
    have eq (t : C.E) : earlier e t ↔ t=e := by rw [in_prefix]; simp [h]
    cases k : C.isOr (C.target e) <;> simp [aggregate,k,eq]
  | some u =>
    have key : C.target u = C.target e := ((combine C).prev_some.mp h).1.1
    have eq (t : C.E) : earlier e t ↔ t=e ∨ earlier u t := by
      rw [in_prefix]; simp [h]
    cases k : C.isOr (C.target e) <;>
      simp [aggregate,k,key,eq,or_imp,forall_and,or_and_right,exists_or]

theorem aggregate_final (g : C.G) (P : C.E → Prop) :
    aggregate (finalWire C g) P ↔
      if C.isOr g then ∃ t, C.target t = g ∧ P t else ∀ t, C.target t = g → P t := by
  have eq (t) : earlier (finalWire C g) t ↔ C.target t = g :=
    ⟨fun h => h.1.trans (last_wire C g).1,fun h => ⟨h.trans (last_wire C g).1.symm,(last_wire C g).2 t h⟩⟩
  simp only [aggregate,eq,(last_wire C g).1]

theorem combine_live (h : Closed X S) (e : C.E) :
    aggregate e (fun t => S (.fan t)) → S (.join e) := by
  apply (combine C).walk (P:=fun i => aggregate i (fun t => S (.fan t)) → S (.join i)) _ _ e
  · intro a ha u
    apply h.gates
    rw [ready_join,carrySrc,ha]
    rw [aggregate_step,ha] at u
    exact u
  · intro a b hb ih u
    apply h.gates
    rw [ready_join,carrySrc,hb]
    rw [aggregate_step,hb] at u
    split at u <;> rename_i hh <;> simp only [hh,if_true,Option.elim_some] at *
    · exact u.imp id ih
    · exact ⟨u.1,ih u.2⟩

theorem deliver (h : Closed X S) (g : C.G)
    (ok : if C.isOr g then ∃ e, C.target e = g ∧ S (.base (C.source e))
      else ∀ e, C.target e = g → S (.base (C.source e))) : S (.base (.inr g)) := by
  apply h.gates
  rw [ready_gate]
  apply combine_live h
  rw [aggregate_final]
  by_cases op : C.isOr g = true <;> simp only [op,if_true] at ok ⊢
  · obtain ⟨e,he,hv⟩ := ok
    exact ⟨e,he,send h _ hv⟩
  · exact fun e he => send h _ (ok e he)

theorem propagate (h : Closed X S) {f : C.G → Prop}
    (inp : ∀ i, C.value X f (.inl i) → S (.base (.inl i)))
    (req : ∀ g, f g → (if C.isOr g then ∃ e, C.target e = g ∧ C.value X f (C.source e)
      else ∀ e, C.target e = g → C.value X f (C.source e))) :
    ∀ g, f g → S (.base (.inr g)) := by
  obtain ⟨rank,lt⟩ := C.acyclic
  suffices ∀ n : ℕ, ∀ g, rank g < n → f g → S (.base (.inr g)) from
    fun g => this _ g (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ e => (Nat.not_lt_zero _ e).elim
  | succ n ih =>
    intro g hg hit
    have wire (e : C.E) (he : C.target e=g) :
        C.value X f (C.source e) → S (.base (C.source e)) := by
      cases eq : C.source e with
      | inl i => exact inp i
      | inr a =>
        have := lt e a eq
        rw [he] at this
        exact ih _ (by omega)
    apply deliver h
    have ok := req g hit
    by_cases op : C.isOr g = true <;> simp only [op,if_true] at ok ⊢
    · obtain ⟨e,he,hot⟩ := ok; exact ⟨e,he,wire e he hot⟩
    · exact fun e he => wire e he (ok e he)

theorem feed (h : Closed X S) (sat : C.Accepts X) : S (root C) := by
  obtain ⟨f,eval,pass⟩ := sat
  exact propagate h (f:=f) (fun i hi => h.gates _ ((ready_start _).mpr (h.inputs i hi)))
    (fun g => (eval g).mp) _ pass

theorem guards (h : Closed X S) (output : S (root C)) : ∀ i, S (.guard i) := by
  refine (protect C).walk (P:=fun i => S (.guard i)) ?_ ?_
  · intro i hi
    exact h.gates _ ((ready_guard i).mpr (by simpa [watchSrc,hi] using output))
  · intro i j hj ih
    exact h.gates _ ((ready_guard j).mpr (by simpa [watchSrc,hj] using ih))

end Lax552819Proofs.WireBoard
