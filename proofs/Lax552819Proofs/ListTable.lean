import Lax552819Proofs.ListCode
import Lax552819.GridCircuit

/-! A monotone table for extending prefixes and checking clauses. -/
namespace Lax552819Proofs.ListCode
open Finset Lax552819.GridCircuit
variable {q Q n m p : ℕ} [Fact q.Prime] [Fact Q.Prime]

abbrev Lists (q : ℕ) := ℕ → ZMod q → Finset (ZMod q)

def extend (S : Finset Prefix) := S.image (List.cons true) ∪ S.image (List.cons false)

theorem extend_iff {S : Finset Prefix} {a : Prefix} :
    a ∈ extend S ↔ ∃ b c, c ∈ S ∧ b :: c = a := by
  simp only [extend, mem_union,mem_image]
  constructor
  · rintro (h|h)
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  · rintro ⟨_|_,h⟩
    · exact Or.inr h
    · exact Or.inl h

noncomputable def alive (L : Lists q) : ℕ → Finset Prefix := by
  classical
  exact Nat.rec {[]} fun i S => (extend S).filter (fun a => ∀ x, hash a x ∈ L i x)

theorem alive_succ {L : Lists q} {i : ℕ} {a : Prefix} :
    a ∈ alive L (i+1) ↔ a ∈ extend (alive L i) ∧ ∀ x, hash a x ∈ L i x := by
  classical
  exact mem_filter

theorem alive_len {L : Lists q} {i : ℕ} {a : Prefix} (h : a ∈ alive L i) : a.length = i := by
  induction i generalizing a with
  | zero => simp [alive] at h; simp [h]
  | succ i ih =>
    obtain ⟨b,c,hc,rfl⟩ := extend_iff.mp (alive_succ.mp h).1
    simpa using ih hc

theorem separator (hp : 0 < p) (hq : 4*(n+1)*p < q) (hQ : n*(4*p*(4*p*(n+1))) < Q)
    (L : Lists q) (cost : ∀ i < n, ∑ x, #(L i x) ≤ q*p) :
    ∃ z : ZMod Q, ∀ i < n, Set.InjOn (fun a => hash a z) ↑(extend (alive L i)) := by
  have h (i : Fin n) : #(alive L i.val) ≤ 2*p := by
    rcases i with ⟨_|i,hi⟩
    · simp [alive]; omega
    · exact (survivors hp (lt_of_le_of_lt (Nat.mul_le_mul_right p
        (Nat.mul_le_mul_left 4 (by omega : i+1+1 ≤ n+1))) hq) (L i)
        (cost i (by omega)) _ (fun _ a => alive_len a) (fun _ a => (alive_succ.mp a).2)).le
  have sizes (i : Fin n) : #(extend (alive L i.val)) ≤ 4*p :=
    (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans
      (by have := h i; omega))
  obtain ⟨z,hz⟩ := simultaneous hQ (fun i => extend (alive L i.val)) (by
    intro i a ha
    obtain ⟨b,c,hc,rfl⟩ := extend_iff.mp ha
    simp [alive_len hc]) sizes
  exact ⟨z,fun i hi => hz ⟨i,hi⟩⟩

/-- The second copy of the coordinate set reads individual assignment bits. -/
noncomputable def probe (a : Prefix) (readBit : Bool) (x : ZMod q) : ZMod q :=
  if readBit then digit (a.reverse[x.val]?.getD false) else hash a x

def mult (readBit : Bool) (x : ZMod q) : ZMod q := if readBit then 1 else point x

def shift (i : ℕ) (b readBit : Bool) (x : ZMod q) : ZMod q :=
  if readBit && decide (x.val ≠ i) then 0 else digit b

noncomputable def prev (i : ℕ) (b readBit : Bool) (x u : ZMod q) : ZMod q :=
  (u - shift i b readBit x) / mult readBit x

theorem prev_iff (i : ℕ) (b readBit : Bool) (x u w : ZMod q) :
    prev i b readBit x u = w ↔ u = shift i b readBit x + mult readBit x * w := by
  have ne : mult readBit x ≠ 0 := by cases readBit <;> simp [mult,point_ne]
  rw [prev, div_eq_iff ne,sub_eq_iff_eq_add]
  ring_nf

theorem probe_nil (r : Bool) (x : ZMod q) : probe [] r x = 0 := by
  cases r <;> simp [probe,digit]

theorem probe_next (a : Prefix) (b r : Bool) (x : ZMod q) :
    probe (b::a) r x = shift a.length b r x + mult r x * probe a r x := by
  cases r with
  | false => simp [probe,shift,mult,hash_cons]
  | true =>
    simp only [probe,shift,mult,if_true,List.reverse_cons,List.getElem?_append,
      List.length_reverse,one_mul,Bool.true_and,decide_eq_true_eq]
    rcases lt_trichotomy x.val a.length with h|h|h
    · simp [h,ne_of_lt h]
    · simp [h,digit]
    · rw [List.getElem?_eq_none (by simpa using h.le : a.reverse.length ≤ x.val)]
      simp [h.not_gt,h.ne',List.getElem?_eq_none (by simp; omega :
        [b].length ≤ x.val - a.length),digit]

theorem back_hash {i : ℕ} {a : Prefix} (b : Bool) (x u : ZMod q) :
    hash a x = prev i b false x u ↔ hash (b::a) x = u := by
  rw [eq_comm,prev_iff,hash_cons]
  simp [shift,mult,eq_comm]

theorem back_probe {i : ℕ} {a : Prefix} (ha : a.length = i) (b r : Bool) (x u : ZMod q) :
    probe a r x = prev i b r x u ↔ probe (b::a) r x = u := by
  rw [eq_comm,prev_iff,probe_next,ha,eq_comm]

/-- With no constants, use a disjunction and a conjunction of the inputs. -/
def someEntry (n : ℕ) (L : Lists q) := ∃ i : Fin n, ∃ x w, w ∈ L i.val x

def allEntries (n : ℕ) (L : Lists q) := ∀ i : Fin n, ∀ x w, w ∈ L i.val x

abbrev Row (Q q : ℕ) := ZMod Q → Bool → ZMod q → ZMod q → Prop

def before (z : ZMod Q) (i : ℕ) (A : Row Q q) (v : ZMod Q) (r : Bool) (x u : ZMod q) :=
  ∃ b, A (prev i b false z v) r x (prev i b r x u)

def checkRow (L : Lists q) (z : ZMod Q) (i : ℕ) (A : Row Q q) (v : ZMod Q) :=
  ∀ y, ∃ w, before z i A v false y w ∧ w ∈ L i y

def table (n : ℕ) (L : Lists q) (z : ZMod Q) : ℕ → Row Q q
  | 0 => fun v _ _ u => if v = 0 ∧ u = 0 then someEntry n L else allEntries n L
  | i+1 => fun v r x u =>
    before z i (table n L z i) v r x u ∧ checkRow L z i (table n L z i) v

def accepts (Q : ℕ) [Fact Q.Prime] (F : Formula n m) (L : Lists q) : Prop :=
  ∀ z : ZMod Q, ∃ v, ∀ c, ∃ j, table n L z n v true ((F.variableAt c j).val : ZMod q) (digit (F.sign c j))

end Lax552819Proofs.ListCode
