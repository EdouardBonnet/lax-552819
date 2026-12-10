import Lax552819.GridNormal
import Lax552819Proofs.TableWriter
import Lax253009Proofs.PCPFoundation.Classes.P.Iterate
import Mathlib.Tactic

namespace Lax552819Proofs.NormalWriter

open Lax552819 Lax552819.GridNormal Lax552819Proofs.TableWriter
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity

private def code : Phase → ℕ
  | .outer => 0 | .clause => 1 | .done => 2 | .bad => 3
  | .unary n => 4+2*n | .sign n => 5+2*n

private def update (c : ℕ) (b : Bool) :=
  if c=0 then (if b then 1 else 2)
  else if c=1 then (if b then 4 else 0)
  else if c<4 then 3 else if c%2=0 then (if b then c+2 else c+1) else 1

private lemma changes (s : Phase) (b : Bool) : update (code s) b = code (next s b) := by
  cases s <;> cases b <;> simp [code,update,next] <;> (repeat' split) <;> omega

private abbrev PolyBit (b : Bits → Bool) := FPPred (fun z => b z = true)

private theorem getBit {x : Bits → Bits} {i : Bits → ℕ} (hx : x ∈ FP) (hi : UnaryFn i) :
    PolyBit (fun z => bit (x z) (i z)) := by
  apply FPPred.of_flag
  have same (a : Bits) (j : ℕ) : bitOf a j = bit a j := by
    by_cases h : j<a.length
    · simp [bit,bitOf_eq_getElem h,List.getElem?_eq_getElem h]
    · simp [bit,bitOf_of_le (by omega : a.length ≤ j),List.getElem?_eq_none (by omega : a.length ≤ j)]
  simpa only [bitAt_eq,same,List.length_replicate] using
    (binFn_mem_FP (g := bitAt) Cobham.bitAtFn hi.mem_FP hx)

private theorem update_time {c : Bits → ℕ} {b : Bits → Bool} (hc : UnaryFn c) (hb : PolyBit b) :
    UnaryFn fun z => update (c z) (b z) := by
  unfold update
  apply UnaryFn.ite (FPPred.eq hc (UnaryFn.const 0)) (UnaryFn.ite hb (UnaryFn.const _) (UnaryFn.const _))
  apply UnaryFn.ite (FPPred.eq hc (UnaryFn.const 1)) (UnaryFn.ite hb (UnaryFn.const _) (UnaryFn.const _))
  apply UnaryFn.ite (FPPred.lt hc (UnaryFn.const 4)) (UnaryFn.const _)
  exact UnaryFn.ite (FPPred.eq (hc.mod (UnaryFn.const 2)) (UnaryFn.const 0))
    (UnaryFn.ite hb (hc.add (UnaryFn.const 2)) (hc.add (UnaryFn.const 1))) (UnaryFn.const 1)

private theorem phase_time {x : Bits → Bits} {i : Bits → ℕ} (hx : x ∈ FP) (hi : UnaryFn i) :
    UnaryFn fun z => code (phaseAt (x z) (i z)) := by
  let enc (a : Bits) (j n : ℕ) := pair (pair a (List.replicate j true)) (List.replicate n true)
  let word (w : Bits) := pairFst (pairFst w)
  let index (w : Bits) := (pairSnd (pairFst w)).length
  let state (w : Bits) := (pairSnd w).length
  let step (w : Bits) := enc (word w) (index w+1) (update (state w) (bit (word w) (index w)))
  have hw : word ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hj : UnaryFn index := UnaryFn.index.comp pairFst_mem_FP
  have hs : UnaryFn state := UnaryFn.index
  have mem : step ∈ FP := Cobham.pairFn_mem_FP (Cobham.pairFn_mem_FP hw (hj.add (UnaryFn.const 1)).mem_FP)
    (update_time hs (getBit hw hj)).mem_FP
  let start (z : Bits) := enc (x z) 0 0
  have first : start ∈ FP := Cobham.pairFn_mem_FP (Cobham.pairFn_mem_FP hx (constFn_mem_FP [])) (constFn_mem_FP [])
  have form (z : Bits) (j : ℕ) : step^[j] (start z) = enc (x z) j (code (phaseAt (x z) j)) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih]; simp [step,enc,word,index,state,phaseAt,changes]
  have grow (s : Phase) (b : Bool) : code (next s b) ≤ code s+4 := by
    cases s <;> cases b <;> simp [next,code] <;> omega
  have loop := iterate_mem_FP_of_step_le mem first hi.mem_FP 6 (fun z j _ => by
    simp only [form,enc,pair_length,List.length_replicate,phaseAt]
    have h := grow (phaseAt (x z) j) (bit (x z) j); omega)
  have out := UnaryFn.index.comp loop
  apply out.of_eq
  intro z
  simp [form,enc]

private theorem bit_number {a j : Bits → ℕ} (ha : UnaryFn a) (hj : UnaryFn j) :
    PolyBit fun z => (a z).testBit (j z) := by
  have cap := (UnaryFn.const 2).powMin hj (ha.add (UnaryFn.const 1))
  apply (FPPred.eq ((ha.div cap).mod (UnaryFn.const 2)) (UnaryFn.const 1)).of_iff
  intro z
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  by_cases small : 2^j z ≤ a z+1
  · rw [min_eq_left small]
  · rw [min_eq_right (by omega),Nat.div_eq_of_lt (by omega : a z < a z+1),
      Nat.div_eq_of_lt (by omega : a z < 2^j z)]

private theorem poly_eq {b c : Bits → Bool} (hb : PolyBit b) (hc : PolyBit c) :
    FPPred fun z => b z = c z := ((hb.and hc).or (hb.not.and hc.not)).of_iff fun z => by
  cases b z <;> cases c z <;> decide

private theorem read_var {x : Bits → Bits} {i : Bits → ℕ} (hx : x ∈ FP) (hi : UnaryFn i) :
    UnaryFn fun z => variableIndex (phaseAt (x z) (i z)) := by
  let c := fun z => code (phaseAt (x z) (i z))
  have hc : UnaryFn c := phase_time hx hi
  have pred := (FPPred.le (UnaryFn.const 5) hc).and (FPPred.eq (hc.mod (UnaryFn.const 2)) (UnaryFn.const 1))
  apply (UnaryFn.ite pred ((hc.sub (UnaryFn.const 5)).div (UnaryFn.const 2)) (UnaryFn.const 0)).of_eq
  intro z
  unfold c
  cases phaseAt (x z) (i z) <;> simp [code,variableIndex]

private theorem allowed_time {x : Bits → Bits} {c : Bits → ℕ} (hx : x ∈ FP) (hc : UnaryFn c) :
    PolyBit fun z => allowed (x z) (c z) := by
  let i := fun z => c z / 8
  let s := fun z => phaseAt (x z) (i z)
  let B := fun z => bit (x z) (i z)
  let T := fun j z => (c z%8).testBit j
  have hi : UnaryFn i := hc.div (UnaryFn.const 8)
  have hs : UnaryFn (fun z => code (s z)) := phase_time hx hi
  have hb : PolyBit B := getBit hx hi
  have ht (j) : PolyBit (T j) := bit_number (hc.mod (UnaryFn.const 8)) (UnaryFn.const j)
  have guard_rule (p : Phase) (b u : Bool) : (code p ≠ 1 ∨ b=true ∨ u=true) ↔ permit p b u=true := by
    cases p <;> cases b <;> cases u <;> simp [permit,code] <;> omega
  have value_rule (p : Phase) (b u a : Bool) :
      (code p ≠ 0 ∧ (u=true ∨ (5 ≤ code p ∧ code p%2=1) ∧ a=b)) ↔ storeBit p b u a=true := by
    cases p <;> cases b <;> cases u <;> cases a <;> simp [storeBit,code]
  have letpass : PolyBit fun z => permit (s z) (B z) (T 0 z) :=
    ((FPPred.eq hs (UnaryFn.const 1)).not.or (hb.or (ht 0))).of_iff (fun z => guard_rule _ _ _)
  have val : PolyBit fun z => storeBit (s z) (B z) (T 0 z) (T 2 z) := by
    have sg := (FPPred.le (UnaryFn.const 5) hs).and (FPPred.eq (hs.mod (UnaryFn.const 2)) (UnaryFn.const 1))
    exact ((FPPred.eq hs (UnaryFn.const 0)).not.and ((ht 0).or (sg.and (poly_eq (ht 2) hb)))).of_iff
      (fun z => value_rule _ _ _ _)
  have matched := letpass.and (poly_eq (ht 1) val)
  have final := FPPred.eq hs (UnaryFn.const 2)
  apply (((FPPred.lt hi (UnaryFn.length hx)).and matched).or ((FPPred.lt hi (UnaryFn.length hx)).not.and final)).of_iff
  intro z
  have terminal (p : Phase) : code p = 2 ↔ p = .done := by cases p <;> simp [code] <;> omega
  change ((i z < (x z).length ∧ permit (s z) (B z) (T 0 z)=true ∧ T 1 z = storeBit (s z) (B z) (T 0 z) (T 2 z)) ∨
    ¬i z < (x z).length ∧ code (s z)=2) ↔
    (if i z < (x z).length then permit (s z) (B z) (T 0 z) && (T 1 z == storeBit (s z) (B z) (T 0 z) (T 2 z))
     else decide (s z = .done)) = true
  by_cases small : i z < (x z).length <;> simp [small,terminal]

theorem variable_time {x : Bits → Bits} {c j : Bits → ℕ} (hx : x ∈ FP) (hc : UnaryFn c) (hj : UnaryFn j) :
    UnaryFn fun z => variableQuery (x z) (c z) (j z) := by
  let l := UnaryFn.length hx
  let pre := l.add (UnaryFn.const 1)
  let i := hc.div (UnaryFn.const 8)
  exact UnaryFn.ite (allowed_time hx hc) ((pre.add (l.add (UnaryFn.const 2))).add hj)
    (UnaryFn.ite (FPPred.eq hj (UnaryFn.const 0)) (pre.add i)
      (UnaryFn.ite (FPPred.eq hj (UnaryFn.const 1)) (pre.add (i.add (UnaryFn.const 1))) ((read_var hx i).min l)))

theorem sign_time {x : Bits → Bits} {c j : Bits → ℕ} (hx : x ∈ FP) (hc : UnaryFn c) (hj : UnaryFn j) :
    PolyBit fun z => signQuery (x z) (c z) (j z) :=
  ((allowed_time hx hc).or (bit_number (hc.mod (UnaryFn.const 8)) hj).not).of_iff fun z => by simp [signQuery]

theorem eq_query (x : Bits) (c : Fin (nclauses x)) (j : Fin 3) :
    variableQuery x c j = ((normalized x).variableAt c j).val ∧ signQuery x c j = (normalized x).sign c j := by
  have digit (a : Fin 8) (p : Fin 3) : triple a p = a.val.testBit p.val := by decide +revert
  let p := (finProdFinEquiv.symm c : Fin (x.length+1) × Fin 8)
  have p₁ : p.1.val = c.val/8 := rfl
  have p₂ : p.2.val = c.val%8 := rfl
  change _ = ((if check x p.1 (triple p.2 0) (triple p.2 1) (triple p.2 2) then dummy x else locals x p.1) j).val ∧
    _ = (if check x p.1 (triple p.2 0) (triple p.2 1) (triple p.2 2) then true else !(triple p.2 j))
  simp only [digit,p₂,p₁,variableQuery,signQuery,allowed,show ((0 : Fin 3) : ℕ) = 0 from rfl,
    show ((1 : Fin 3) : ℕ) = 1 from rfl,show ((2 : Fin 3) : ℕ) = 2 from rfl]
  let test := check x (c.val/8) ((c.val%8).testBit 0) ((c.val%8).testBit 1) ((c.val%8).testBit 2)
  by_cases h : test = true
  · dsimp [test] at h
    simp only [h,if_true,Bool.true_or]
    exact ⟨rfl,True.intro⟩
  · have off : test = false := Bool.eq_false_iff.mpr h
    dsimp [test] at off
    simp only [off,Bool.false_eq_true,if_false,Bool.false_or,and_true]
    fin_cases j <;> simp [locals,p₁]

/--
---
conclusion: Lax552819.GridNormal.write_formula
---
Encode the phase and unary index as a number. Each scan step changes its length by a constant. A polynomial-time loop reads the required prefix for each clause position, retrieves the three signs and indices, and writes the complete table.
-/
theorem write_formula : Algorithms.Poly id id formulaBits := by
  let X := (Σ x : Bits, Fin (nclauses x))
  let Y := (Σ _ : X, Fin 3)
  let encX := indexed id nclauses
  let encY := indexed encX (fun _ : X => 3)
  have hx : Writes encY (fun a : Y => a.1.1) := (base (enc := id) (n := nclauses)).lift
  have hc : Counts encY (fun a : Y => a.1.2.val) := (index (enc := id) (n := nclauses)).lift
  have hj : Counts encY (fun a : Y => a.2.val) := index
  obtain ⟨Xb,hX,ex⟩ := hx
  obtain ⟨Cb,hC,ec⟩ := hc
  obtain ⟨Jb,hJ,ej⟩ := hj
  have num : Counts encY (fun a : Y => ((normalized a.1.1).variableAt a.1.2 a.2).val) :=
    ⟨_,variable_time hX hC hJ,fun a => by rw [ex,ec,ej]; exact (eq_query ..).1⟩
  have sign : Writes encY (fun a : Y => [(normalized a.1.1).sign a.1.2 a.2]) := by
    refine ⟨_,(sign_time hX hC hJ).flag_mem_FP,fun a => ?_⟩
    simp only [ex,ec,ej,(eq_query ..).2]
    cases (normalized a.1.1).sign a.1.2 a.2 <;> rfl
  have entries := num.encNat.append sign
  let row (a : X) (j : Fin 3) := Lax429075.Encoding.encodeNat ((normalized a.1).variableAt a.2 j).val ++ [(normalized a.1).sign a.2 j]
  have rows := enumerate (enc := encX) (n := fun _ => 3) (row := row) (Counts.const 3) entries
  have count : Counts id nclauses := ⟨_,((UnaryFn.length id_mem_FP).add (UnaryFn.const 1)).mul (UnaryFn.const 8),fun _ => rfl⟩
  exact Writes.poly (enumerate (row := fun x c => (List.ofFn (row ⟨x,c⟩)).flatten) count rows)

end Lax552819Proofs.NormalWriter
