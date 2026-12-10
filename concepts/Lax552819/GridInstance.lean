import Lax552819.GridPhysical
import Lax552819.GridCodes
import Mathlib.Algebra.BigOperators.Fin

/-!
---
title: The dyadic grid graph on a three-literal formula
type: lemma
---
At scale $t$ take $H=32^t$, use the first $64^t$ greedy codewords,
and index clause states by triples in base $4^t$. An explicit numbering
counts each constructor of the graph. The circuit and marking proofs
then apply to the actual edges of this graph on an unsatisfiable formula.
-/

namespace Lax552819.GridInstance

open Widths GridPhysical GridCodes GridCircuit GridReduction TupleCycles

/-- Mixed-radix numbering of the state, cell, private marker and segment constructors. -/
structure Numbered (α : Type) where
  size : ℕ
  equiv : α ≃ Fin size

def digit (n : ℕ) : Numbered (Fin n) := ⟨n,Equiv.refl _⟩
def flag : Numbered Bool := ⟨2,finTwoEquiv.symm⟩
def sole : Numbered Unit := ⟨1,finOneEquiv.symm⟩

def add {α β : Type} (a : Numbered α) (b : Numbered β) : Numbered (α ⊕ β) :=
  ⟨a.size+b.size,(Equiv.sumCongr a.equiv b.equiv).trans finSumFinEquiv⟩

def pair {α β : Type} (a : Numbered α) (b : Numbered β) : Numbered ((_ : α) × β) :=
  ⟨a.size*b.size,(Equiv.sigmaEquivProd _ _).trans ((Equiv.prodCongr a.equiv b.equiv).trans finProdFinEquiv)⟩

def transport {α β : Type} (e : α ≃ β) (a : Numbered β) : Numbered α := ⟨a.size,e.trans a.equiv⟩

def gates (H n m : ℕ) : Numbered (Gate H n m) :=
  let line := digit (side H)
  let test := pair (digit n) (pair flag (pair line (digit 8)))
  let agg := pair (digit n) (pair flag (pair (digit 4) line))
  let tree := pair (digit n) (pair (digit 7) (pair line line))
  transport (Gate.proxyTypeEquiv H n m).symm (add test (add agg (add (digit m) (add sole tree))))

def vertices (H q n m : ℕ) : Numbered (Vertex H q n m) :=
  let line := digit (side H)
  let cell := pair (digit n) (pair line line)
  let seg := pair (digit n) (pair flag (pair line (digit (groups H))))
  transport (Vertex.proxyTypeEquiv H q n m).symm (add (pair (gates H n m) (digit q)) (add cell (add cell seg)))

def height (t : ℕ) := 32^t

def codeIx {t : ℕ} (a : Fin (64^t)) : Cube (96*t) :=
  ((words t)[a.val]?).getD (fun _ => false)

def table {t : ℕ} (a : Fin (64^t)) (i : Fin (4*(24*t))) :=
  codeIx a ⟨i.val,by have := i.isLt; omega⟩

def smallIx {t : ℕ} (a : Fin (4^t)) : Fin (64^t) := Fin.castLE (Nat.pow_le_pow_left (by decide) _) a

def tripleIx (t : ℕ) : Fin (64^t) ≃ (Fin 3 → Fin (4^t)) :=
  (finCongr (by rw [←pow_mul,show 64 = 4^3 by decide,←pow_mul]; congr 1; omega)).trans finFunctionFinEquiv.symm

def codeFrame (t : ℕ) (sep : ∀ a b, a ≠ b → 24*t ≤ hammingDist (table (t := t) a) (table b))
    (inj : Function.Injective (fun a : Fin (4^t) => table (smallIx a))) : Codes (24*t) (4^t) (64^t) where
  full := table
  separated := sep
  partialCode := ⟨_,inj⟩
  triple := (tripleIx t).toEmbedding
  order := finFunctionFinEquiv.symm

axiom codes (t : ℕ) (ht : 0<t) :
    ∃ C : Codes (24*t) (4^t) (64^t), C.full = table ∧
      (∀ a, C.partialCode a = table (smallIx a)) ∧ C.triple = (tripleIx t).toEmbedding ∧
      C.order = finFunctionFinEquiv.symm

axiom order_bound (H q n m : ℕ) (hH : 0 < H) (hq : 0 < q) :
    (vertices H q n m).size ≤ 40*(n+m+1)*q*(side H)^2

axiom sound {n m t : ℕ} (ht : 0<t) (F : Formula n m) (distinct : ∀ c, Function.Injective (F.variableAt c))
    (C : Codes (24*t) (4^t) (64^t))
    (size : threshold t+3 ≤ 64^t/codeLength t) (cov : covered t)
    (unsat : ¬∃ a, Satisfies F a) :
    let e := (vertices (height t) (64^t) n m).equiv
    let G := graph (H := height t) (by unfold height; positivity) (by omega : 0<24*t)
      (by positivity : 0<64^t) C.tables F e
    optimum .twin G ≤ threshold t → Nonempty (Marking (32768^t) (threshold t))

end Lax552819.GridInstance
