import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-! Prefix hashes and the total per-level collision budget. -/
namespace Lax552819Proofs.ListCode
open Finset Polynomial

abbrev Prefix := List Bool
variable {q : ℕ} [Fact q.Prime]

def digit (b : Bool) : ZMod q := if b then 1 else 0

theorem digit_inj : Function.Injective (digit (q:=q)) := by
  intro a b e
  cases a <;> cases b <;> simp_all [digit]

noncomputable def word : Prefix → Polynomial (ZMod q)
  | [] => 0
  | b :: a => C (digit b) + X * word a

theorem deg (a : Prefix) : (word (q:=q) a).natDegree ≤ a.length := by
  induction a with
  | nil => simp [word]
  | cons b a ih =>
    rw [word, List.length_cons]
    apply le_trans (natDegree_add_le _ _)
    apply max_le
    · simp
    · apply le_trans natDegree_mul_le
      rw [natDegree_X]
      omega

theorem inj {a b : Prefix} (h : a.length = b.length)
    (e : word (q:=q) a = word b) : a = b := by
  induction a generalizing b with
  | nil => simpa using h.symm
  | cons u a ih =>
    cases b with
    | nil => simp at h
    | cons v b =>
      rw [word, word] at e
      have h0 := congrArg (fun p : Polynomial (ZMod q) => p.coeff 0) e
      simp at h0
      obtain rfl := digit_inj h0
      have he : word (q:=q) a = word b :=
        mul_left_cancel₀ X_ne_zero (add_left_cancel e)
      rw [ih (by simpa using h) he]

def point (x : ZMod q) := if x = 0 then 1 else x

theorem point_ne (x : ZMod q) : point x ≠ 0 := by
  unfold point
  split <;> simp_all

noncomputable def hash (a : Prefix) (x : ZMod q) := (word a).eval (point x)

@[simp] theorem hash_nil (x : ZMod q) : hash [] x = 0 := by simp [hash,word]
theorem hash_cons (b : Bool) (a : Prefix) (x : ZMod q) :
    hash (b :: a) x = digit b + point x * hash a x := by simp [hash,word]

noncomputable def clash (q : ℕ) [Fact q.Prime] (a b : Prefix) : Finset (ZMod q) :=
  {x | a ≠ b ∧ hash a x = hash b x}

theorem clash_bound {a b : Prefix} {m : ℕ} (ha : a.length = m) (hb : b.length = m) :
    #(clash q a b) ≤ m + 1 := by
  by_cases e : a = b
  · simp [e,clash]
  let f := word (q:=q) a - word b
  have ne : f ≠ 0 := sub_ne_zero.mpr (fun h => e (inj (ha.trans hb.symm) h))
  have sub : clash q a b ⊆ insert 0 f.roots.toFinset := by
    intro x hx
    have he := (mem_filter.mp hx).2.2
    by_cases h : x = 0
    · simp [h]
    simp only [hash, point, if_neg h] at he
    exact mem_insert_of_mem (Multiset.mem_toFinset.mpr
      ((mem_roots ne).mpr (by simp [Polynomial.IsRoot,f,he])))
  calc
    _ ≤ #(insert 0 f.roots.toFinset) := card_le_card sub
    _ ≤ f.roots.toFinset.card + 1 := card_insert_le _ _
    _ ≤ f.natDegree + 1 := Nat.add_le_add_right
      ((Multiset.toFinset_card_le f.roots).trans (card_roots' f)) _
    _ ≤ _ := Nat.add_le_add_right ((natDegree_sub_le _ _).trans
      (max_le ((deg _).trans ha.le) ((deg _).trans hb.le))) _

noncomputable def bad (q : ℕ) [Fact q.Prime] (T : Finset Prefix) (a : Prefix) :=
  T.biUnion (clash q a)

theorem card_bad {T : Finset Prefix} {m : ℕ} (ht : ∀ a ∈ T, a.length = m)
    {a : Prefix} (ha : a ∈ T) : #(bad q T a) ≤ #T * (m+1) := by
  refine card_biUnion_le.trans ?_
  simpa using sum_le_card_nsmul T (fun b => #(clash q a b)) (m+1)
    (fun b hb => clash_bound (ht a ha) (ht b hb))

theorem bad_mem {x : ZMod q} {T : Finset Prefix} {a b : Prefix} (hb : b ∈ T)
    (hne : a ≠ b) (e : hash a x = hash b x) : x ∈ bad q T a :=
  mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨mem_univ _,hne,e⟩⟩

theorem survivors {m p : ℕ} (hp : 0 < p) (hq : 4*(m+1)*p < q)
    (L : ZMod q → Finset (ZMod q)) (budget : ∑ x, #(L x) ≤ q*p)
    (S : Finset Prefix) (len : ∀ a ∈ S, a.length = m)
    (pass : ∀ a ∈ S, ∀ x, hash a x ∈ L x) : #S < 2*p := by
  by_contra! h
  obtain ⟨T,sub,ct⟩ := exists_subset_card_eq h
  have bound (x : ZMod q) :
      #T ≤ #(L x) + ∑ a ∈ T, if x ∈ bad q T a then 1 else 0 := by
    let good := T.filter (fun a => x ∉ bad q T a)
    have hi : Set.InjOn (fun a => hash a x) ↑good := by
      intro a ha b hb e
      by_contra ne
      exact (mem_filter.mp ha).2 (bad_mem (mem_filter.mp hb).1 ne e)
    have hl : #good ≤ #(L x) := by
      rw [← card_image_of_injOn hi]
      exact card_le_card (image_subset_iff.mpr fun a ha => pass a (sub (mem_filter.mp ha).1) x)
    have part := card_filter_add_card_filter_not (s:=T) (fun a => x ∈ bad q T a)
    rw [sum_boole, Nat.cast_id]
    dsimp [good] at hl
    omega
  have b := sum_le_sum (s:=univ) (fun x _ => bound x)
  rw [sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,sum_comm] at b
  have sum_bad : ∑ a ∈ T, ∑ x : ZMod q, (if x ∈ bad q T a then 1 else 0 : ℕ) ≤
      #T*(#T*(m+1)) := by
    simp only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]
    simpa using sum_le_card_nsmul T (fun a => #(bad q T a)) (#T*(m+1))
      (fun a ha => card_bad (fun i hi => len i (sub hi)) ha)
  have lt : #T*(#T*(m+1)) < q*p := by
    rw [ct]
    convert Nat.mul_lt_mul_of_pos_right hq hp using 1
    ring
  rw [ct] at b
  rw [show q*(2*p) = q*p+q*p by ring] at b
  omega

theorem simultaneous {m Q p : ℕ} [Fact Q.Prime]
    (hQ : m*(4*p*(4*p*(m+1))) < Q)
    (U : Fin m → Finset Prefix)
    (len : ∀ i, ∀ a ∈ U i, a.length = i.val + 1) (small : ∀ i, #(U i) ≤ 4*p) :
    ∃ z : ZMod Q, ∀ i, Set.InjOn (fun a => hash a z) ↑(U i) := by
  let excluded := fun i => (U i).biUnion (bad Q (U i))
  have count (i : Fin m) : #(excluded i) ≤ 4*p*(4*p*(m+1)) := by
    refine card_biUnion_le.trans ?_
    have h : ∀ a ∈ U i, #(bad Q (U i) a) ≤ 4*p*(m+1) := fun a ha =>
      (card_bad (len i) ha).trans (Nat.mul_le_mul (small i) (by omega))
    refine le_trans ?_ (Nat.mul_le_mul_right _ (small i))
    simpa using sum_le_card_nsmul (U i) (fun a => #(bad Q (U i) a)) (4*p*(m+1)) h
  have lt : #(univ.biUnion excluded) < #(univ : Finset (ZMod Q)) := by
    rw [card_univ,ZMod.card]
    refine lt_of_le_of_lt card_biUnion_le (lt_of_le_of_lt ?_ hQ)
    simpa using sum_le_card_nsmul univ (fun i => #(excluded i)) (4*p*(4*p*(m+1)))
      (fun i _ => count i)
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card lt
  refine ⟨z,?_⟩
  intro i a ha b hb e
  by_contra ne
  exact hz (mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨a,ha,bad_mem hb ne e⟩⟩)


end Lax552819Proofs.ListCode
