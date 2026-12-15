import Lax552819Proofs.WireClosed

namespace Lax552819Proofs.WireBoard
open Lax552819.WireNetwork
open Lax552819.MCP Lax552819.WireOrder
variable {C : Circuit} {X : C.Choice} {S : Core C → Prop}
open Core

theorem watch_inj : Function.Injective (watchSrc (C:=C)) := by
  intro i j h
  apply (protect C).pinned (a:=i) (b:=j) rfl
  unfold watchSrc root at h
  cases a : (protect C).prev i <;> cases b : (protect C).prev j <;>
    simp [a,b] at h ⊢
  assumption

theorem copy_inj : Function.Injective (copySrc (C:=C)) := by
  intro i j h
  unfold copySrc at h
  cases a : (distribute C).prev i <;> cases b : (distribute C).prev j <;> simp [a,b] at h
  · exact (distribute C).pinned h (a.trans b.symm)
  · subst_vars
    exact (distribute C).pinned (((distribute C).prev_some.mp a).1.1.symm.trans
      ((distribute C).prev_some.mp b).1.1) (a.trans b.symm)

theorem carry_inj : Function.Injective (carrySrc (C:=C)) := by
  intro i j h
  unfold carrySrc at h
  cases a : (combine C).prev i <;> cases b : (combine C).prev j <;> simp [a,b] at h
  · exact h
  · subst_vars
    exact (combine C).pinned (((combine C).prev_some.mp a).1.1.symm.trans
      ((combine C).prev_some.mp b).1.1) (a.trans b.symm)

theorem final_inj : Function.Injective (finalWire C) := by
  intro i j h
  exact (last_wire C i).1.symm.trans ((congrArg C.target h).trans (last_wire C j).1)

def port : Link C → Fin 7
  | .exit _ => 0
  | .back _ => 1
  | .watch _ => 2
  | .copy _ => 3
  | .pick _ => 4
  | .carry _ => 5
  | .result _ => 6

theorem port_src {a b : Link C} (e : src a = src b) (h : port a = port b) : a = b := by
  cases a <;> cases b <;> simp [port] at h
  all_goals simp [src,watch_inj.eq_iff,copy_inj.eq_iff,carry_inj.eq_iff,final_inj.eq_iff] at e ⊢
  all_goals assumption

theorem port_dst {a b : Link C} (e : dst a = dst b) (h : port a = port b) : a = b := by
  cases a <;> cases b <;> simp [port] at h
  all_goals simp [dst] at e ⊢
  all_goals assumption

end Lax552819Proofs.WireBoard
