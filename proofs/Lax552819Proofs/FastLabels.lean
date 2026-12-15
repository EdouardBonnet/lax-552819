import Lax552819Proofs.ListArithmetic

/-! Polynomial-time manipulation of numbered products and sums. -/
namespace Lax552819Proofs.ListTime
open Lax552819Proofs.ListCode Lax552819Proofs.TableWriter
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity
open Lax552819Proofs.Monotone Lax552819Proofs.Monotone.Labels

variable {A B : Bits → Type} {l : (z : Bits) → Labels (A z)} {r : (z : Bits) → Labels (B z)}

structure Good {A : Bits → Type} (l : (z : Bits) → Labels (A z)) : Prop where
  sz : UnaryFn fun z => (l z).size
  pos : ∀ z, 0 < (l z).size

def Fast {A : Bits → Type} (l : (z : Bits) → Labels (A z)) (v : (z : Bits) → A z) : Prop :=
  UnaryFn fun z => ((l z).code (v z)).val

def Easy {A : Bits → Type} (l : (z : Bits) → Labels (A z)) (f : (z : Bits) → A z → ℕ) : Prop :=
  ∀ v : (z : Bits) → A z, Fast l v → UnaryFn fun z => f z (v z)

theorem Good.pair (h : Good l) (k : Good r) : Good fun z => Labels.pair (l z) (r z) :=
  ⟨h.sz.mul k.sz,fun z => Nat.mul_pos (h.pos z) (k.pos z)⟩

theorem Good.prod (h : Good l) (k : Good r) : Good fun z => Labels.prod (l z) (r z) :=
  ⟨h.sz.mul k.sz,fun z => Nat.mul_pos (h.pos z) (k.pos z)⟩

theorem Good.plus (h : Good l) (k : Good r) : Good fun z => Labels.plus (l z) (r z) :=
  ⟨h.sz.add k.sz,fun z => Nat.add_pos_left (h.pos z) _⟩

theorem Good.along (e : (z : Bits) → A z ≃ B z) (k : Good r) :
    Good fun z => Labels.along (e z) (r z) := ⟨k.sz,k.pos⟩

theorem Fast.pair {a : (z : Bits) → A z} {b : (z : Bits) → B z}
    (ha : Fast l a) (hb : Fast r b) (k : Good r) :
    Fast (fun z => Labels.pair (l z) (r z)) (fun z => ⟨a z,b z⟩) := by
  unfold Fast at *
  exact hb.add (k.sz.mul ha)

theorem Fast.prod {a : (z : Bits) → A z} {b : (z : Bits) → B z}
    (ha : Fast l a) (hb : Fast r b) (k : Good r) :
    Fast (fun z => Labels.prod (l z) (r z)) (fun z => (a z,b z)) := by
  unfold Fast at *
  exact hb.add (k.sz.mul ha)

theorem Fast.fst {v : (z : Bits) → A z × B z}
    (h : Fast (fun z => Labels.prod (l z) (r z)) v) (k : Good r) : Fast l (fun z => (v z).1) := by
  unfold Fast at *
  apply (h.div k.sz).of_eq
  intro z
  exact congrArg (fun t => t.1.val) (finProdFinEquiv.symm_apply_apply
    ((l z).code (v z).1,(r z).code (v z).2))

theorem Fast.snd {v : (z : Bits) → A z × B z}
    (h : Fast (fun z => Labels.prod (l z) (r z)) v) (k : Good r) : Fast r (fun z => (v z).2) := by
  unfold Fast at *
  apply (h.mod k.sz).of_eq
  intro z
  exact congrArg (fun t => t.2.val) (finProdFinEquiv.symm_apply_apply
    ((l z).code (v z).1,(r z).code (v z).2))

theorem Fast.left {v : (z : Bits) → ((_ : A z) × B z)}
    (h : Fast (fun z => Labels.pair (l z) (r z)) v) (k : Good r) : Fast l (fun z => (v z).1) :=
  Fast.fst (l:=l) (r:=r) (v:=fun z => ((v z).1,(v z).2)) h k

theorem Fast.right {v : (z : Bits) → ((_ : A z) × B z)}
    (h : Fast (fun z => Labels.pair (l z) (r z)) v) (k : Good r) : Fast r (fun z => (v z).2) :=
  Fast.snd (l:=l) (r:=r) (v:=fun z => ((v z).1,(v z).2)) h k

def pick {T : Type} (c : Labels T) (pos : 0 < c.size) (i : ℕ) :=
  c.code.symm ⟨i%c.size,Nat.mod_lt _ pos⟩

theorem Good.pick (h : Good l) {i : Bits → ℕ} (hi : UnaryFn i) :
    Fast l fun z => ListTime.pick (l z) (h.pos z) (i z) := by
  unfold Fast
  apply (hi.mod h.sz).of_eq
  intro z
  simp [ListTime.pick]

theorem pick_same {T : Type} (c : Labels T) (pos : 0 < c.size) (a : T) :
    pick c pos (c.code a).val = a := by
  unfold pick
  rw [show (⟨(c.code a).val%c.size,Nat.mod_lt _ pos⟩ : Fin c.size) = c.code a from
    Fin.ext (Nat.mod_eq_of_lt (c.code a).isLt),Equiv.symm_apply_apply]

theorem Easy.plus (h : Good l) (k : Good r) {f : (z : Bits) → A z ⊕ B z → ℕ}
    (hl : Easy l (fun z a => f z (.inl a))) (hr : Easy r (fun z b => f z (.inr b))) :
    Easy (fun z => Labels.plus (l z) (r z)) f := by
  intro v hv
  unfold Fast at hv
  refine (UnaryFn.ite (FPPred.lt hv h.sz) (hl _ (h.pick hv))
    (hr _ (k.pick (hv.sub h.sz)))).of_eq ?_
  intro z
  cases v z with
  | inl a =>
    change (if ((l z).code a).val < (l z).size then
      f z (.inl (pick (l z) _ ((l z).code a).val)) else _) = _
    rw [if_pos (Fin.isLt _),pick_same]
  | inr b =>
    change (if (l z).size + ((r z).code b).val < (l z).size then _ else
      f z (.inr (pick (r z) _ ((l z).size + ((r z).code b).val - (l z).size)))) = _
    rw [if_neg (by omega),Nat.add_sub_cancel_left,pick_same]

theorem Easy.pair (k : Good r) {f : (z : Bits) → ((_ : A z) × B z) → ℕ}
    (h : ∀ (a : (z : Bits) → A z) (b : (z : Bits) → B z), Fast l a → Fast r b →
      UnaryFn fun z => f z ⟨a z,b z⟩) :
    Easy (fun z => Labels.pair (l z) (r z)) f :=
  fun _ hv => h _ _ (hv.left k) (hv.right k)

theorem Easy.along (e : (z : Bits) → A z ≃ B z) {f : (z : Bits) → A z → ℕ}
    (h : Easy r (fun z b => f z ((e z).symm b))) :
    Easy (fun z => Labels.along (e z) (r z)) f := by
  intro a ha
  exact (h (fun z => e z (a z)) ha).of_eq fun z => congrArg (f z) ((e z).symm_apply_apply (a z))

theorem goodCoord {n : Bits → ℕ} (hn : UnaryFn n) (hp : ∀ z, 0 < n z) :
    Good (fun z => basic (n z)) := ⟨hn,hp⟩
theorem goodBool : Good (fun _ => flag) := ⟨UnaryFn.const 2,fun _ => Nat.zero_lt_two⟩
theorem goodUnit : Good (fun _ => unit) := ⟨UnaryFn.const 1,fun _ => Nat.zero_lt_one⟩

theorem fastBool {b : Bits → Bool} :
    Fast (fun _ => flag) b ↔ Flag b := by
  have he (z : Bits) : (flag.code (b z)).val = (b z).toNat := by cases b z <;> rfl
  exact ⟨fun h => bool_flag (UnaryFn.of_eq h he),fun h => (bool_value h).of_eq fun z => (he z).symm⟩

variable {q : Bits → ℕ} [∀ z, Fact (q z).Prime]

theorem goodMod (h : UnaryFn q) : Good (fun z => zlabel (q z)) :=
  ⟨h,fun z => (Fact.out : (q z).Prime).pos⟩

theorem index_val {u : ℕ} [NeZero u] (a : ZMod u) : ((zlabel u).code a).val = a.val := by
  cases u with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ u => rfl

theorem fastMod {x : (z : Bits) → ZMod (q z)} :
    Fast (fun z => zlabel (q z)) x ↔ ListTime.Mod x :=
  ⟨fun h => UnaryFn.of_eq h fun _ => index_val _,fun h => UnaryFn.of_eq h fun _ => (index_val _).symm⟩

end Lax552819Proofs.ListTime
