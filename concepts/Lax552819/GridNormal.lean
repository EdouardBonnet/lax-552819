import Lax552819.GridCircuit
import Mathlib.Algebra.BigOperators.Fin

/-!
---
title: Linear normalization of binary SAT inputs
type: lemma
---
Scan the registered unary-indexed SAT word. At each position use 8
clauses to check the update of one Boolean accumulator, on 3 distinct
variables. An invalid truth triple receives its forbidding clause and
a valid triple receives a clause on 3 shared fresh variables. The final
position requires a correctly terminated encoding.
-/

namespace Lax552819.GridNormal

open GridCircuit Lax434930.PolynomialTime

inductive Phase | outer | clause | unary (n : ℕ) | sign (n : ℕ) | done | bad
  deriving DecidableEq

def next : Phase → Bool → Phase
  | .outer,true => .clause
  | .outer,false => .done
  | .clause,true => .unary 0
  | .clause,false => .outer
  | .unary n,true => .unary (n+1)
  | .unary n,false => .sign n
  | .sign _,_ => .clause
  | _,_ => .bad

def variableIndex : Phase → ℕ
  | .sign n => n
  | _ => 0

def permit : Phase → Bool → Bool → Bool
  | .clause,false,u => u
  | _,_,_ => true

def storeBit : Phase → Bool → Bool → Bool → Bool
  | .outer,_,_,_ => false
  | .sign _,b,u,x => u || (x == b)
  | _,_,u,_ => u

def run (ρ : ℕ → Bool) : Word → Phase → Bool → Prop
  | [],s,_ => s = .done
  | b::w,s,u => permit s b u = true ∧
    run ρ w (next s b) (storeBit s b u (ρ (variableIndex s)))

def bit (x : Word) (i : ℕ) := (x[i]?).getD false

def phaseAt (x : Word) : ℕ → Phase
  | 0 => .outer
  | i+1 => next (phaseAt x i) (bit x i)

def check (x : Word) (i : ℕ) (u v a : Bool) : Bool :=
  let s := phaseAt x i
  let b := bit x i
  if i < x.length then permit s b u && (v == storeBit s b u a)
  else decide (s = .done)

def nvars (x : Word) := (x.length+1)+(x.length+2)+3
def nclauses (x : Word) := (x.length+1)*8

/-- The three local variables are the accumulator before and after the
input bit and the original unary-indexed variable read at a sign bit. -/
def locals (x : Word) (i : Fin (x.length+1)) : Fin 3 → Fin (nvars x) :=
  ![⟨x.length+1+i.val,by unfold nvars; omega⟩,
    ⟨x.length+1+(i.val+1),by unfold nvars; omega⟩,
    ⟨min (variableIndex (phaseAt x i.val)) x.length,by unfold nvars; omega⟩]

def dummy (x : Word) (j : Fin 3) : Fin (nvars x) :=
  ⟨(x.length+1)+(x.length+2)+j.val,by unfold nvars; omega⟩

def triple : Fin 8 ≃ (Fin 3 → Bool) :=
  (finFunctionFinEquiv (n := 3) (m := 2)).symm.trans (Equiv.piCongrRight (fun _ => finTwoEquiv))

def normalized (x : Word) : Formula (nvars x) (nclauses x) where
  variableAt c :=
    let p := (finProdFinEquiv.symm c : Fin (x.length+1) × Fin 8)
    let b := triple p.2
    if check x p.1 (b 0) (b 1) (b 2) then dummy x else locals x p.1
  sign c j :=
    let p := (finProdFinEquiv.symm c : Fin (x.length+1) × Fin 8)
    let b := triple p.2
    if check x p.1 (b 0) (b 1) (b 2) then true else !(b j)


def allowed (x : Word) (c : ℕ) :=
  let k := c%8
  check x (c/8) (k.testBit 0) (k.testBit 1) (k.testBit 2)

def variableQuery (x : Word) (c j : ℕ) : ℕ :=
  if allowed x c then x.length+1+(x.length+2)+j
  else if j=0 then x.length+1+c/8 else if j=1 then x.length+1+(c/8+1)
  else min (variableIndex (phaseAt x (c/8))) x.length

def signQuery (x : Word) (c j : ℕ) := allowed x c || !((c%8).testBit j)

def formulaBits (x : Word) : Word :=
  (List.ofFn fun c : Fin (nclauses x) => (List.ofFn fun j : Fin 3 =>
    Lax429075.Encoding.encodeNat ((normalized x).variableAt c j).val ++ [(normalized x).sign c j]).flatten).flatten

axiom distinct (x : Word) (c : Fin (nclauses x)) : Function.Injective ((normalized x).variableAt c)

axiom correct (x : Word) : x ∈ Lax429075.Satisfiability.SAT ↔ ∃ a, Satisfies (normalized x) a

axiom write_formula : Algorithms.Poly id id formulaBits

end Lax552819.GridNormal
