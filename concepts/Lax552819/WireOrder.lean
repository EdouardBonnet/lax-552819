import Lax552819.MCP
import Mathlib.Tactic

/-!
---
title: Predecessor chains at a shared gate
type: definition
---
Order the wires within each group having the same source or the same
target. An entry has at most 1 successor in each chain. The input guards
use a single chain ordered by the input numbers.
-/
namespace Lax552819.WireOrder
open Finset Lax552819.MCP

structure Thread (α β : Type) where
  key : α → β
  num : α → ℕ
  inj : Function.Injective num

namespace Thread

variable {α β : Type} [Fintype α] (t : Thread α β)

def Before (a b : α) := t.key a = t.key b ∧ t.num a < t.num b

theorem pick (s : α → Prop) (h : ∃ a, s a) :
    ∃ b, s b ∧ ∀ a, s a → t.num a ≤ t.num b := by
  classical
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb,top⟩ := exists_max_image (univ.filter s) t.num
    ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  exact ⟨b,(mem_filter.mp hb).2,fun c hc => top c (mem_filter.mpr ⟨mem_univ _,hc⟩)⟩

noncomputable def prev (b : α) : Option α := by
  classical
  exact if h : ∃ a, t.Before a b then some (t.pick _ h).choose else none

omit [Fintype α] in
theorem smaller {a b : α} (h : t.Before a b) : t.num a < t.num b := h.2

theorem prev_none {b : α} : t.prev b = none ↔ ¬ ∃ a, t.Before a b := by
  classical
  unfold prev
  split <;> simp_all

theorem prev_some {b a : α} :
    t.prev b = some a ↔ t.Before a b ∧ ∀ i, t.Before i b → t.num i ≤ t.num a := by
  classical
  unfold prev
  split
  · rename_i h
    have spec := (t.pick _ h).choose_spec
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ spec,fun e => t.inj (le_antisymm (e.2 _ spec.1) (spec.2 _ e.1))⟩
  · rename_i h
    exact iff_of_false (by simp) (fun e => h ⟨a,e.1⟩)

theorem adjacent {a b : α} (h : t.Before a b) :
    ∃ i, t.prev b = some i ∧ t.key i = t.key b ∧ t.num a ≤ t.num i := by
  cases e : t.prev b with
  | none => exact (t.prev_none.mp e ⟨a,h⟩).elim
  | some i =>
    have z := t.prev_some.mp e
    exact ⟨i,rfl,z.1.1,z.2 _ h⟩

theorem pinned {a b : α} (h : t.key a = t.key b) (e : t.prev a = t.prev b) : a = b := by
  have ge (a b : α) (h : t.key a = t.key b) (e : t.prev a = t.prev b) : t.num b ≤ t.num a := by
    by_contra! lt
    obtain ⟨i,hi,_,le⟩ := t.adjacent ⟨h,lt⟩
    exact (t.prev_some.mp (e.trans hi)).1.2.not_ge le
  exact t.inj (le_antisymm (ge _ _ h.symm e.symm) (ge _ _ h e))

noncomputable def last (surj : Function.Surjective t.key) (b : β) :=
  (t.pick (fun a => t.key a = b) (surj b)).choose

theorem last_spec (surj : Function.Surjective t.key) (b : β) :
    t.key (t.last surj b) = b ∧ ∀ a, t.key a = b → t.num a ≤ t.num (t.last surj b) :=
  (t.pick _ (surj b)).choose_spec

theorem walk {P : α → Prop}
    (start : ∀ a, t.prev a = none → P a)
    (step : ∀ a b, t.prev b = some a → P a → P b) : ∀ a, P a := by
  suffices ∀ n : ℕ, ∀ a, t.num a < n → P a from fun a => this _ a (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro a ha
    cases e : t.prev a with
    | none => exact start a e
    | some i => exact step i a e (ih i ((t.prev_some.mp e).1.2.trans_le (Nat.lt_succ_iff.mp ha)))

end Thread

def distribute (C : Circuit) : Thread C.E C.Variable :=
  ⟨C.source,Fin.val,Fin.val_injective⟩

def combine (C : Circuit) : Thread C.E C.G :=
  ⟨C.target,Fin.val,Fin.val_injective⟩

def protect (C : Circuit) : Thread C.I Unit :=
  ⟨fun _ => (),fun i => (finProdFinEquiv i).val,Fin.val_injective.comp finProdFinEquiv.injective⟩

noncomputable def finalWire (C : Circuit) := (combine C).last C.incoming

theorem last_wire (C : Circuit) (g : C.G) :
    C.target (finalWire C g) = g ∧ ∀ e, C.target e = g → e.val ≤ (finalWire C g).val :=
  (combine C).last_spec C.incoming g

end Lax552819.WireOrder
