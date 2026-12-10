import Lax552819.GridNormal
import Mathlib.Tactic

namespace Lax552819Proofs.GridNormal
open Lax552819.GridNormal Lax552819.GridCircuit Lax434930.PolynomialTime
open Lax429075.CNF Lax429075.Encoding Lax429075.Satisfiability

private def good (ρ : Assignment) (C : Clause) : Prop := ∃ l ∈ C, ρ l.index = l.positive

private def goodForm (ρ : Assignment) (F : Lax429075.CNF.Formula) : Prop := ∀ c ∈ F, good ρ c

private theorem eval_good (ρ : Assignment) (F : Lax429075.CNF.Formula) :
    eval F ρ = true ↔ goodForm ρ F := by
  have literal (l : Literal) : l.eval ρ = true ↔ ρ l.index = l.positive := by
    cases l with | mk i b => cases b <;> cases e : ρ i <;> simp [Literal.eval,e]
  simp only [eval,List.all_eq_true,List.any_eq_true,literal,goodForm,good]

private def spec (ρ : Assignment) (w : Word) : Phase → Bool → Prop
  | .outer,_ => ∃ F, w = encodeCNF F ∧ goodForm ρ F
  | .clause,u => ∃ C F, w = encodeClause C ++ encodeCNF F ∧ (u=true ∨ good ρ C) ∧ goodForm ρ F
  | .unary n,u => ∃ d b C F, w = encodeNat d ++ b :: (encodeClause C ++ encodeCNF F) ∧
      (u=true ∨ ρ (n+d) = b ∨ good ρ C) ∧ goodForm ρ F
  | .sign n,u => ∃ b C F, w = b :: (encodeClause C ++ encodeCNF F) ∧
      (u=true ∨ ρ n = b ∨ good ρ C) ∧ goodForm ρ F
  | .done,_ => w=[]
  | .bad,_ => False

private theorem no_nil_C (c : Clause) : encodeClause c ≠ [] := by cases c <;> simp [encodeClause,encodeList]
private theorem no_nil_F (F : Lax429075.CNF.Formula) : encodeCNF F ≠ [] := by cases F <;> simp [encodeCNF,encodeList]
private theorem no_nil_nat (n : ℕ) : encodeNat n ≠ [] := by simp [encodeNat]

private theorem spec_run (ρ : Assignment) (w : Word) (s : Phase) (u : Bool) :
    run ρ w s u ↔ spec ρ w s u := by
  induction w generalizing s u with
  | nil =>
    cases s <;> simp [spec,run,eq_comm (a := ([] : Word)),no_nil_C,no_nil_F,no_nil_nat]
  | cons b w ih =>
    simp only [run,ih]
    cases s with
    | outer =>
      cases b with
      | false =>
        simp only [permit,next,storeBit,spec,true_and]
        constructor
        · rintro rfl; exact ⟨[],rfl,by simp [goodForm]⟩
        · rintro ⟨_|⟨c,F⟩,eq,_⟩
          · exact List.cons.inj eq |>.2
          · simp [encodeCNF,encodeList] at eq
      | true =>
        simp only [permit,next,storeBit,spec,true_and,Bool.false_eq_true,false_or]
        constructor
        · rintro ⟨c,F,rfl,ok,all⟩; exact ⟨c::F,rfl,by simpa [goodForm] using And.intro ok all⟩
        · rintro ⟨_|⟨c,F⟩,eq,all⟩
          · simp [encodeCNF,encodeList] at eq
          · exact ⟨c,F,(List.cons.inj eq).2,all c (by simp),fun d hd => all d (by simp [hd])⟩
    | clause =>
      cases b with
      | false =>
        simp only [permit,next,storeBit,spec]
        constructor
        · rintro ⟨pre,F,eq,all⟩; exact ⟨[],F,by simpa [encodeClause,encodeList] using eq,Or.inl pre,all⟩
        · rintro ⟨_|⟨l,c⟩,F,eq,hit,all⟩
          · refine ⟨hit.elim id (by simp [good]),F,(List.cons.inj eq).2,all⟩
          · simp [encodeClause,encodeList] at eq
      | true =>
        simp only [permit,next,storeBit,spec,true_and,Nat.zero_add]
        constructor
        · rintro ⟨d,b,c,F,eq,hit,all⟩
          refine ⟨⟨d,b⟩::c,F,?_,?_,all⟩
          · simpa [encodeClause,encodeList,encodeLiteral,List.append_assoc] using congrArg (List.cons true) eq
          · simpa [good] using hit
        · rintro ⟨_|⟨l,c⟩,F,eq,hit,all⟩
          · simp [encodeClause,encodeList] at eq
          · refine ⟨l.index,l.positive,c,F,?_,?_,all⟩
            · simpa [encodeClause,encodeList,encodeLiteral,List.append_assoc] using (List.cons.inj eq).2
            · simpa [good] using hit
    | unary n =>
      cases b with
      | false =>
        simp only [permit,next,storeBit,spec,true_and]
        constructor
        · rintro ⟨b,C,F,rfl,hit,all⟩
          exact ⟨0,b,C,F,rfl,by simpa using hit,all⟩
        · rintro ⟨_|d,b,C,F,eq,hit,all⟩
          · exact ⟨b,C,F,(List.cons.inj eq).2,by simpa using hit,all⟩
          · simp [encodeNat,List.replicate_succ] at eq
      | true =>
        simp only [permit,next,storeBit,spec,true_and]
        constructor
        · rintro ⟨d,b,C,F,eq,hit,all⟩
          refine ⟨d+1,b,C,F,?_,?_,all⟩
          · simpa [encodeNat,List.replicate_succ] using congrArg (List.cons true) eq
          · simpa [Nat.add_assoc,Nat.add_comm 1 d] using hit
        · rintro ⟨_|d,b,C,F,eq,hit,all⟩
          · simp [encodeNat] at eq
          · refine ⟨d,b,C,F,?_,?_,all⟩
            · simpa [encodeNat,List.replicate_succ] using eq
            · simpa [Nat.add_assoc,Nat.add_comm 1 d] using hit
    | sign n =>
      simp only [permit,next,storeBit,variableIndex,spec,true_and,Bool.or_eq_true,beq_iff_eq]
      constructor
      · rintro ⟨C,F,e,hit,all⟩; exact ⟨b,C,F,congrArg _ e,by tauto,all⟩
      · rintro ⟨v,C,F,e,hit,all⟩; obtain ⟨rfl,tail⟩ := List.cons.inj e; exact ⟨C,F,tail,by tauto,all⟩
    | done => simp [permit,next,spec]
    | bad => simp [permit,next,spec]

private theorem correct_run (x : Word) (u : Bool) :
    x ∈ SAT ↔ ∃ ρ : Assignment, run ρ x .outer u := by
  simp only [spec_run,spec]
  constructor
  · rintro ⟨F,rfl,ρ,h⟩; exact ⟨ρ,F,rfl,(eval_good ..).mp h⟩
  · rintro ⟨ρ,F,rfl,h⟩; exact ⟨F,rfl,ρ,(eval_good ..).mpr h⟩


private def counter : Phase → ℕ
  | .sign n | .unary n => n
  | _ => 0

private theorem index_le (x : Word) (i : ℕ) : variableIndex (phaseAt x i) ≤ i := by
  have count : counter (phaseAt x i) ≤ i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have inc (s : Phase) (b : Bool) : counter (next s b) ≤ counter s + 1 := by
        cases s <;> cases b <;> simp [next,counter]
      exact (inc _ _).trans (Nat.add_le_add_right ih 1)
  exact (show variableIndex (phaseAt x i) ≤ counter (phaseAt x i) by cases phaseAt x i <;> simp [variableIndex,counter]).trans count

private theorem run_checks (x : Word) (ρ : Assignment) (u : ℕ → Bool)
    (flow : ∀ i < x.length, u (i+1) = storeBit (phaseAt x i) (bit x i) (u i) (ρ (variableIndex (phaseAt x i)))) :
    run ρ x .outer (u 0) ↔
    (∀ i < x.length, permit (phaseAt x i) (bit x i) (u i) = true) ∧ phaseAt x x.length = .done := by
  have all (r i : ℕ) (len : i+r = x.length) :
      run ρ (x.drop i) (phaseAt x i) (u i) ↔
      (∀ j, i ≤ j → j < x.length → permit (phaseAt x j) (bit x j) (u j) = true) ∧ phaseAt x x.length = .done := by
    induction r generalizing i with
    | zero =>
      have h : i=x.length := by omega
      subst i; simp [run]; omega
    | succ r ih =>
      have hi : i < x.length := by omega
      have b : bit x i = x[i] := by simp [bit,List.getElem?_eq_getElem hi]
      rw [List.drop_eq_getElem_cons hi,←b,run,←phaseAt,←flow i hi,ih (i+1) (by omega)]
      constructor
      · rintro ⟨h,all,final⟩; refine ⟨?_,final⟩
        intro j ge lt
        rcases eq_or_lt_of_le ge with eq|gt
        · exact eq ▸ h
        · exact all j gt lt
      · rintro ⟨all,final⟩; exact ⟨all i le_rfl hi,fun j hj => all j (by omega),final⟩
  simpa [phaseAt] using all x.length 0 (by omega)

private def carry (x : Word) (ρ : Assignment) : ℕ → Bool
  | 0 => false
  | i+1 => storeBit (phaseAt x i) (bit x i) (carry x ρ i) (ρ (variableIndex (phaseAt x i)))

private theorem distinct_local (x : Word) (i : Fin (x.length+1)) : Function.Injective (locals x i) := by
  intro j k eq
  have h := congrArg Fin.val eq
  fin_cases j <;> fin_cases k <;> simp [locals] at * <;> omega

/--
---
conclusion: Lax552819.GridNormal.distinct
---
The two accumulator indices are consecutive and exceed every original variable index. The 3 fresh variables used for a permitted triple also have distinct indices.
-/
theorem distinct (x : Word) (c : Fin (nclauses x)) : Function.Injective ((normalized x).variableAt c) := by
  dsimp only [normalized]
  split
  · intro j k h; exact Fin.ext (by have := congrArg Fin.val h; dsimp [dummy] at this; omega)
  · apply distinct_local

private def permitted (x : Word) (v : Fin (nvars x) → Bool) (i : Fin (x.length+1)) :=
  check x i (v (locals x i 0)) (v (locals x i 1)) (v (locals x i 2))

private theorem actual (x : Word) (v : Fin (nvars x) → Bool) (h : Satisfies (normalized x) v)
    (i : Fin (x.length+1)) : permitted x v i = true := by
  let b := v ∘ locals x i
  let c := finProdFinEquiv (i,triple.symm b)
  obtain ⟨j,hit⟩ := h c
  cases ok : permitted x v i with
  | true => rfl
  | false =>
    have no : check x i (b 0) (b 1) (b 2) = false := ok
    simp only [c,normalized,Equiv.symm_apply_apply,Equiv.apply_symm_apply] at hit
    change v ((if check x i (b 0) (b 1) (b 2) then dummy x else locals x i) j) =
      (if check x i (b 0) (b 1) (b 2) then true else !(b j)) at hit
    rw [no] at hit
    change b j = !(b j) at hit
    cases h : b j <;> simp [h] at hit

private theorem make (x : Word) (v : Fin (nvars x) → Bool) (pos : v (dummy x 0) = true)
    (ok : ∀ i, permitted x v i = true) : Satisfies (normalized x) v := by
  intro c
  obtain ⟨⟨i,k⟩,rfl⟩ := (finProdFinEquiv (m := x.length+1) (n := 8)).surjective c
  simp only [normalized,Equiv.symm_apply_apply]
  split
  · exact ⟨0,pos⟩
  · rename_i off
    by_contra! no
    have eq (j) : v (locals x i j) = triple k j := (show ∀ b c : Bool, b ≠ !c → b=c by decide) _ _ (no j)
    have impossible := ok i
    simp [permitted,eq,off] at impossible

private def input (x : Word) (i : ℕ) : Fin (nvars x) := ⟨min i x.length,by unfold nvars; omega⟩
private def flag (x : Word) (i : ℕ) : Fin (nvars x) := ⟨x.length+1+min i (x.length+1),by unfold nvars; omega⟩

private theorem three (x : Word) (i : Fin (x.length+1)) :
    locals x i 0 = flag x i ∧ locals x i 1 = flag x (i.val+1) ∧
      locals x i 2 = input x (variableIndex (phaseAt x i)) := by
  simp [locals,flag,input,Nat.min_eq_left (show i.val+1 ≤ x.length+1 by omega)]

/--
---
conclusion: Lax552819.GridNormal.correct
---
Read unary variable indices, literal signs, and the delimiters of the clause and formula lists. In each clause an accumulator records whether a satisfied literal has occurred. The local constraints enforce that recurrence and the required final state. Malformed words and unsatisfied clauses each prevent acceptance.
-/
theorem correct (x : Word) : x ∈ SAT ↔ ∃ a, Satisfies (normalized x) a := by
  constructor
  · intro sat
    obtain ⟨ρ,hr⟩ := (correct_run x false).mp sat
    let u := carry x ρ
    have flow (i) (_ : i < x.length) : u (i+1) = storeBit (phaseAt x i) (bit x i) (u i) (ρ (variableIndex (phaseAt x i))) := rfl
    obtain ⟨guards,fin⟩ := (run_checks x ρ u flow).mp hr
    let a (v : Fin (nvars x)) := if v.val < x.length+1 then ρ v.val
      else if v.val < (x.length+1)+(x.length+2) then u (v.val-(x.length+1)) else true
    have fa (i) (hi : i ≤ x.length+1) : a (flag x i) = u i := by
      simp only [a,flag,Nat.min_eq_left hi,if_neg (show ¬x.length+1+i < x.length+1 by omega),
        if_pos (show x.length+1+i < (x.length+1)+(x.length+2) by omega),Nat.add_sub_cancel_left]
    have ia (i) (hi : i ≤ x.length) : a (input x i) = ρ i := by simp only [a,input,Nat.min_eq_left hi,if_pos (show i<x.length+1 by omega)]
    refine ⟨a,make x a (by simp [a,dummy]; omega) ?_⟩
    intro i
    obtain ⟨h₀,h₁,h₂⟩ := three x i
    have vi := (index_le x i).trans (show i.val ≤ x.length by omega)
    simp only [permitted,h₀,h₁,h₂,fa _ (show i.val ≤ _ by omega),fa _ (show i.val+1 ≤ _ by omega),ia _ vi,check]
    split
    · rename_i hi; simp [guards _ hi,flow _ hi]
    · rename_i hi; have e : i.val = x.length := by omega
      simp [e,fin]
  · rintro ⟨a,ha⟩
    let ρ := a ∘ input x
    let u := a ∘ flag x
    have all (i : Fin (x.length+1)) : check x i (u i) (u (i.val+1)) (ρ (variableIndex (phaseAt x i))) = true := by
      obtain ⟨h₀,h₁,h₂⟩ := three x i
      simpa only [permitted,h₀,h₁,h₂,u,ρ,Function.comp_apply] using actual x a ha i
    have step (i) (hi : i<x.length) : permit (phaseAt x i) (bit x i) (u i) = true ∧
        u (i+1) = storeBit (phaseAt x i) (bit x i) (u i) (ρ (variableIndex (phaseAt x i))) := by
      simpa [check,hi] using all ⟨i,by omega⟩
    have fin : phaseAt x x.length = .done := by simpa [check] using all ⟨x.length,by omega⟩
    exact (correct_run x (u 0)).mpr ⟨ρ,(run_checks x ρ u (fun i hi => (step i hi).2)).mpr ⟨fun i hi => (step i hi).1,fin⟩⟩

end Lax552819Proofs.GridNormal
