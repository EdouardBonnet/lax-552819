import Lax552819.GridCodes
import Lax552819Proofs.TableWriter
import Lax253009Proofs.PCPFoundation.Classes.P.BoundedQuant
import Lax253009Proofs.PCPFoundation.Classes.P.Iterate

namespace Lax552819Proofs.GridCodeWriter

open Lax552819 Lax552819.GridCodes Lax552819.GridReduction Lax552819Proofs.TableWriter
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity

private theorem flag {a j : Bits → ℕ} (ha : UnaryFn a) (hj : UnaryFn j) :
    FPPred (fun z => (a z).testBit (j z) = true) := by
  have cap := (UnaryFn.const 2).powMin hj (ha.add (UnaryFn.const 1))
  apply (FPPred.eq ((ha.div cap).mod (UnaryFn.const 2)) (UnaryFn.const 1)).of_iff
  intro z
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  by_cases small : 2^j z ≤ a z+1
  · rw [min_eq_left small]
  · rw [min_eq_right (by omega),Nat.div_eq_of_lt (by omega : a z < a z+1),
      Nat.div_eq_of_lt (by omega : a z < 2^j z)]

private theorem readBit {a : Bits → Bits} {i : Bits → ℕ} (ha : a ∈ FP) (hi : UnaryFn i) :
    FPPred (fun z => bitOf (a z) (i z) = true) := by
  apply FPPred.of_flag
  simpa only [bitAt_eq,List.length_replicate] using
    (binFn_mem_FP (g := bitAt) Cobham.bitAtFn hi.mem_FP ha)

private theorem dist {n a b : Bits → ℕ} (hn : UnaryFn n) (ha : UnaryFn a) (hb : UnaryFn b) :
    UnaryFn fun z => hammingDist (bits (n z) (a z)) (bits (n z) (b z)) := by
  let test (w : Bits) := (a (pairFst w)).testBit (pairSnd w).length ≠
      (b (pairFst w)).testBit (pairSnd w).length
  have x := flag (ha.comp pairFst_mem_FP) UnaryFn.index
  have y := flag (hb.comp pairFst_mem_FP) UnaryFn.index
  have check : FPPred test := ((x.and y.not).or (x.not.and y)).of_iff fun w => by
    dsimp [test,Function.comp_def]
    cases (a (pairFst w)).testBit (pairSnd w).length <;>
      cases (b (pairFst w)).testBit (pairSnd w).length <;> decide
  apply (hn.count check).of_eq
  intro z
  simp only [test,pairFst_pair,pairSnd_pair,List.length_replicate,hammingDist,Finset.card_filter]
  exact Finset.sum_range _

private def distanceAt (n a b : ℕ) := hammingDist (bits n a) (bits n b)

private theorem accept_fp {n r : Bits → ℕ} {mask : Bits → Bits} (hn : UnaryFn n) (hr : UnaryFn r)
    (hm : mask ∈ FP) : (fun z => [accept (n z) (r z) (mask z)]) ∈ FP := by
  let len := fun z => (mask z).length
  have hl : UnaryFn len := UnaryFn.length hm
  have c : UnaryFn (fun w => distanceAt (n (pairFst w)) (pairSnd w).length (len (pairFst w))) :=
    dist (hn.comp pairFst_mem_FP) UnaryFn.index (hl.comp pairFst_mem_FP)
  have selected := readBit (mem_FP_comp pairFst_mem_FP hm) UnaryFn.index
  have check := FPPred.forall_lt hl (selected.not.or (FPPred.lt (hr.comp pairFst_mem_FP) c))
  have flagP : FPPred fun z => accept (n z) (r z) (mask z) = true := check.of_iff fun z => by
    simp only [Function.comp_apply,accept,decide_eq_true_eq,len,pairFst_pair,pairSnd_pair,List.length_replicate]
    constructor
    · intro h i yes
      exact (h i.val i.isLt).resolve_left (by rw [bitOf_eq_getElem i.isLt]; exact not_not_intro yes)
    · intro h i hi
      rw [bitOf_eq_getElem hi]
      by_cases yes : (mask z)[i] = true
      · exact Or.inr (h ⟨i,hi⟩ yes)
      · exact Or.inl yes
  simpa using flagP.flag_mem_FP

private theorem fixed_pow {f : Bits → ℕ} (hf : UnaryFn f) (k : ℕ) : UnaryFn (fun z => f z ^ k) := by
  induction k with
  | zero => simpa using (UnaryFn.const 1)
  | succ k ih => simpa [pow_succ] using ih.mul hf

private theorem sizes (A t₀ : ℕ) : UnaryFn (scale A t₀) ∧ UnaryFn (fun z => 2^(96*scale A t₀ z)) := by
  have hs : UnaryFn size := (UnaryFn.const 2).max ((UnaryFn.length id_mem_FP).add (UnaryFn.const 1))
  have lg := (UnaryFn.const 2).clog hs
  have t : UnaryFn (scale A t₀) := (UnaryFn.const t₀).max ((UnaryFn.const A).mul lg)
  refine ⟨t,(UnaryFn.const 2).pow_of_le ((UnaryFn.const 96).mul t)
    ((UnaryFn.const (2^(96*t₀))).mul (fixed_pow ((UnaryFn.const 2).mul hs) (96*A))) ?_⟩
  intro z
  have hsize : 1 < size z := by unfold size; omega
  have cl := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hsize
  have pos : 0 < Nat.clog 2 (size z) := (Nat.lt_clog_iff_pow_lt (by decide)).2 (by simpa using hsize)
  have grow : 2^(Nat.clog 2 (size z)) ≤ 2*size z := by
    have eq : (Nat.clog 2 (size z)).pred + 1 = Nat.clog 2 (size z) := Nat.succ_pred_eq_of_pos pos
    calc _ = 2^((Nat.clog 2 (size z)).pred+1) := by rw [eq]
         _ ≤ _ := by rw [pow_succ]; omega
  calc
    _ ≤ 2^(96*(t₀+A*Nat.clog 2 (size z))) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (max_le (by omega) (by omega)))
    _ = 2^(96*t₀) * (2^Nat.clog 2 (size z))^(96*A) := by
      rw [Nat.mul_add,pow_add,← pow_mul]; congr 2; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left grow _)

private theorem mask_fp {n r N : Bits → ℕ} (hn : UnaryFn n) (hr : UnaryFn r) (hN : UnaryFn N) :
    (fun z => scan (n z) (r z) (N z)) ∈ FP := by
  let advance (w : Bits) := pair (pairFst w) (pairSnd w ++ [accept (n (pairFst w)) (r (pairFst w)) (pairSnd w)])
  let init (z : Bits) := pair z []
  have step : advance ∈ FP := Cobham.pairFn_mem_FP pairFst_mem_FP (Cobham.appendFn_mem_FP pairSnd_mem_FP
    (accept_fp (hn.comp pairFst_mem_FP) (hr.comp pairFst_mem_FP) pairSnd_mem_FP))
  have start : init ∈ FP := Cobham.pairFn_mem_FP id_mem_FP (constFn_mem_FP [])
  have form (z : Bits) (k : ℕ) : advance^[k] (init z) = pair z (scan (n z) (r z) k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih]; simp [advance,scan]
  have iter := iterate_mem_FP_of_step_le step start hN.mem_FP 1 (fun z k _ => by
    simp only [form,scan,pair_length,List.length_append,List.length_singleton]; omega)
  apply mem_FP_of_eq (mem_FP_comp iter pairSnd_mem_FP)
  intro z
  simp only [Function.comp_apply,form,List.length_replicate,pairSnd_pair]

private theorem testChunk {n a : Bits → ℕ} (hn : UnaryFn n) (ha : UnaryFn a) :
    (fun z => List.ofFn (bits (n z) (a z))) ∈ FP := by
  have body := (flag (ha.comp pairFst_mem_FP) UnaryFn.index).flag_mem_FP
  have w := flatMap_range_mem_FP (mem_FP_of_eq body (g := fun p =>
    [(a (pairFst p)).testBit (pairSnd p).length]) (fun p => by simp)) hn.mem_FP
  apply mem_FP_of_eq w
  intro z
  simp only [List.length_replicate,pairFst_pair,pairSnd_pair]
  rw [List.ofFn_eq_map,List.finRange_eq_pmap_range]
  simp [bits,List.map_pmap]
  generalize List.range (n z) = l
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih]

private theorem emit_filter {α β : Type} (p : α → Bool) (f : α → List β) (l : List α) :
    (l.filter p).flatMap f = l.flatMap (fun i => if p i then f i else []) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : p a <;> simp [e,ih]

private theorem take_rows {α β : Type} (f : α → List β) {n : ℕ} (sz : ∀ i, (f i).length = n)
    (l : List α) (k : ℕ) : (l.take k).flatMap f = (l.flatMap f).take (k*n) := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k => simp only [List.take_succ_cons,List.flatMap_cons,ih,Nat.succ_mul]
                rw [Nat.add_comm,← sz a,List.take_length_add_append]

/--
---
conclusion: Lax552819.GridCodes.write_table
---
Store one acceptance bit per visited word. A bounded loop tests all
previously retained words, counting differing bit positions. Each round
appends one bit. The cube size is polynomial in the input length for
fixed scale constants. A second pass writes the retained rows and takes
the prefix of the required length.
-/
theorem write_table (A t₀ : ℕ) : Algorithms.Poly id id (fun x =>
    (words (scale A t₀ x)).flatMap (fun w => List.ofFn w)) := by
  let t := scale A t₀
  let n := fun z => 96*t z
  let N := fun z => 2^(n z)
  obtain ⟨ht,hN⟩ := sizes A t₀
  have hn : UnaryFn n := (UnaryFn.const 96).mul ht
  have mask := mask_fp hn ((UnaryFn.const 24).mul ht) hN
  have live := readBit (mem_FP_comp pairFst_mem_FP mask) UnaryFn.index
  have rows := (live.ite_mem_FP (testChunk (hn.comp pairFst_mem_FP) UnaryFn.index) (constFn_mem_FP []))
  have all := flatMap_range_mem_FP rows hN.mem_FP
  have cnt : UnaryFn (fun z => 64^(t z)) := (UnaryFn.const 64).pow_of_le ht hN (fun z => by
    change 64^(t z) ≤ 2^(96*t z)
    rw [show 64 = 2^6 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega))
  apply Writes.poly
  refine ⟨_,Cobham.takeLenFn_mem_FP (cnt.mul hn).mem_FP all,?_⟩
  intro z
  simp only [id_eq,List.length_replicate,pairFst_pair,pairSnd_pair,Function.comp_apply]
  rw [words,List.flatMap_map,take_rows (n := n z) _ (by simp [n,t]) _ _]
  apply congrArg (List.take (64^(t z) * n z))
  rw [indices,emit_filter]
  apply List.flatMap_congr
  intro i hi
  have hlen : (scan (n z) (24*t z) (N z)).length = N z := by
    generalize N z = k; induction k with
    | zero => rfl
    | succ k ih => simp [scan,ih]
  have hit : i < (scan (n z) (24*t z) (N z)).length := by rw [hlen]; exact List.mem_range.mp hi
  change (if bitOf (scan (n z) (24*t z) (N z)) i = true then List.ofFn (bits (n z) i) else []) =
    (if ((scan (n z) (24*t z) (N z))[i]?).getD false then List.ofFn (bits (n z) i) else [])
  simp only [List.getElem?_eq_getElem hit,Option.getD_some,bitOf_eq_getElem hit]

end Lax552819Proofs.GridCodeWriter
