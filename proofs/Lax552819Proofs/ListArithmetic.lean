import Lax552819Proofs.CircuitSize
import Lax552819Proofs.NormalWriter
import Lax253009Proofs.PCPFoundation.Classes.P.BoundedQuant

namespace Lax552819Proofs.ListTime
open Lax552819Proofs.ListCode Lax552819Proofs.TableWriter
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity

theorem search {bound f : Bits → ℕ} (h : UnaryFn bound) (lt : ∀ z, f z < bound z)
    {P : Bits → Prop} (check : FPPred P)
    (hit : ∀ z, P (pair z (List.replicate (f z) true)))
    (first : ∀ z i, i < f z → ¬ P (pair z (List.replicate i true))) :
    UnaryFn f := by
  classical
  apply (UnaryFn.find h check).of_eq
  intro z
  rw [List.findIdx_eq (by simpa using lt z)]
  simp [hit]
  exact first z

theorem uniqueSearch {bound f : Bits → ℕ} (h : UnaryFn bound) (lt : ∀ z, f z < bound z)
    {P : Bits → Prop} (check : FPPred P)
    (correct : ∀ z i, i < bound z → (P (pair z (List.replicate i true)) ↔ i = f z)) :
    UnaryFn f :=
  search h lt check (fun z => (correct _ _ (lt z)).mpr rfl)
    (fun z _ hi a => hi.ne ((correct _ _ (hi.trans (lt z))).mp a))

theorem primality {n : Bits → ℕ} (hn : UnaryFn n) : FPPred fun z => (n z).Prime := by
  have divisor := FPPred.eq (hn.lift.mod UnaryFn.index) (UnaryFn.const 0)
  have prop := divisor.not.or (FPPred.eq UnaryFn.index (UnaryFn.const 1))
  apply ((FPPred.le (UnaryFn.const 2) hn).and (FPPred.forall_lt hn prop)).of_iff
  intro z
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate,Nat.prime_def_lt,Nat.dvd_iff_mod_eq_zero]
  simp only [← imp_iff_not_or]

def primeAbove (n : ℕ) (hn : 0 < n) : ℕ :=
  Nat.find (Nat.exists_prime_lt_and_le_two_mul n hn.ne')

theorem primeAbove_spec (n : ℕ) (hn : 0 < n) : (primeAbove n hn).Prime ∧
    n < primeAbove n hn ∧ primeAbove n hn ≤ 2*n :=
  Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul n hn.ne')

theorem prime_time {n : Bits → ℕ} (hn : UnaryFn n) (pos : ∀ z, 0 < n z) :
    UnaryFn fun z => primeAbove (n z) (pos z) := by
  let B := (UnaryFn.const 2).mul hn
  have check := (primality UnaryFn.index).and
    ((FPPred.lt hn.lift UnaryFn.index).and (FPPred.le UnaryFn.index B.lift))
  refine search (B.add (UnaryFn.const 1)) (fun z => Nat.lt_succ_of_le
    (primeAbove_spec (n z) (pos z)).2.2) check ?_ ?_
  · intro z
    simpa only [pairFst_pair,pairSnd_pair,List.length_replicate] using
      primeAbove_spec (n z) (pos z)
  · intro z i hi
    simpa only [pairFst_pair,pairSnd_pair,List.length_replicate] using
      (Nat.find_min (Nat.exists_prime_lt_and_le_two_mul (n z) (pos z).ne') hi)

abbrev Flag (b : Bits → Bool) := FPPred fun z => b z = true
abbrev Coord {n : Bits → ℕ} (k : (z : Bits) → Fin (n z)) := UnaryFn fun z => (k z).val
abbrev Mod {q : Bits → ℕ} (a : (z : Bits) → ZMod (q z)) := UnaryFn fun z => (a z).val

theorem bool_value {b : Bits → Bool} (h : Flag b) : UnaryFn fun z => (b z).toNat :=
  (UnaryFn.ite h (UnaryFn.const 1) (UnaryFn.const 0)).of_eq fun z => by cases b z <;> rfl

theorem bool_flag {b : Bits → Bool} (h : UnaryFn fun z => (b z).toNat) : Flag b :=
  (FPPred.eq h (UnaryFn.const 1)).of_iff fun z => by cases b z <;> decide

theorem fixed_power {n : Bits → ℕ} (h : UnaryFn n) (k : ℕ) : UnaryFn fun z => n z ^ k :=
  Lax552819Proofs.GridCodeWriter.fixed_pow h k

variable {q : Bits → ℕ} [∀ z, Fact (q z).Prime]

theorem zero_test {x : (z : Bits) → ZMod (q z)} (hx : Mod x) :
    FPPred (fun z => x z = 0) :=
  (FPPred.eq hx (UnaryFn.const 0)).of_iff fun z => by simp

theorem zDigit {b : Bits → Bool} (hb : Flag b) :
    Mod (q:=q) fun z => digit (q:=q z) (b z) := by
  apply (bool_value hb).of_eq
  intro z
  have : Fact (1 < q z) := ⟨(Fact.out : (q z).Prime).one_lt⟩
  cases h : b z <;> simp [digit,h,ZMod.val_one]

theorem prev_time {i : Bits → ℕ} {b r : Bits → Bool}
    {x u : (z : Bits) → ZMod (q z)} (hq : UnaryFn q)
    (hi : UnaryFn i) (hb : Flag b) (hr : Flag r) (hx : Mod x) (hu : Mod u) :
    Mod (q:=q) fun z => prev (i z) (b z) (r z) (x z) (u z) := by
  have sh : Mod (q:=q) (fun z => shift (i z) (b z) (r z) (x z)) := by
    refine (UnaryFn.ite (hr.and (FPPred.eq hx hi).not) (UnaryFn.const 0)
      (zDigit (q:=q) hb)).of_eq ?_
    intro z
    simp only [shift,Bool.and_eq_true,decide_eq_true_eq]
    split <;> simp
  have mul : Mod (q:=q) (fun z => mult (r z) (x z)) := by
    refine (UnaryFn.ite (hr.or (zero_test hx)) (UnaryFn.const 1) hx).of_eq ?_
    intro z
    have : Fact (1 < q z) := ⟨(Fact.out : (q z).Prime).one_lt⟩
    by_cases h : r z = true <;> by_cases k : x z = 0 <;> simp [mult,point,h,k,ZMod.val_one]
  have test := FPPred.eq hu.lift
    ((sh.lift.add ((mul.lift.mul UnaryFn.index).mod hq.lift)).mod hq.lift)
  refine uniqueSearch hq (fun z => ZMod.val_lt _) test ?_
  intro z a ha
  dsimp only
  rw [pairFst_pair,pairSnd_pair,List.length_replicate]
  have key : a = (prev (i z) (b z) (r z) (x z) (u z)).val ↔
      prev (i z) (b z) (r z) (x z) (u z) = (a : ZMod (q z)) := by
    rw [← (ZMod.val_injective _).eq_iff,ZMod.val_cast_of_lt ha,eq_comm]
  rw [key,prev_iff,← (ZMod.val_injective (q z)).eq_iff,ZMod.val_add,ZMod.val_mul,
    ZMod.val_cast_of_lt ha]

end Lax552819Proofs.ListTime
