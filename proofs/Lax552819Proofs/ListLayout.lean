import Lax552819Proofs.Scheme
import Lax552819Proofs.ListGap
import Mathlib.Tactic.DeriveFintype

set_option synthInstance.maxSize 4096

namespace Lax552819Proofs.ListCode
open Lax552819Proofs.Monotone Lax552819.GridCircuit

inductive Gate (n m : ℕ) (K R : Type) where
  | anyIn
  | allIn
  | row (a : Fin (n+1)) (z : R) (v : R) (r : Bool) (x : K) (u : K)
  | pre (i : Fin n) (z : R) (v : R) (r : Bool) (x : K) (u : K)
  | hit (i : Fin n) (z : R) (v : R) (x : K) (u : K)
  | existsHit (i : Fin n) (z : R) (v : R) (x : K)
  | check (i : Fin n) (z : R) (v : R)
  | clause (z : R) (v : R) (c : Fin m)
  | allClauses (z : R) (v : R)
  | witness (z : R)
  | out
  deriving Fintype

inductive Wire (n m : ℕ) (K R : Type) where
  | anyIn (j : Fin n × K × K)
  | allIn (j : Fin n × K × K)
  | row (a : Fin (n+1)) (z : R) (v : R) (r : Bool) (x : K) (u : K) (j : Bool)
  | pre (i : Fin n) (z : R) (v : R) (r : Bool) (x : K) (u : K) (j : Bool)
  | hit (i : Fin n) (z : R) (v : R) (x : K) (u : K) (j : Bool)
  | existsHit (i : Fin n) (z : R) (v : R) (x : K) (j : K)
  | check (i : Fin n) (z : R) (v : R) (j : K)
  | clause (z : R) (v : R) (c : Fin m) (j : Fin 3)
  | allClauses (z : R) (v : R) (j : Fin m)
  | witness (z : R) (j : R)
  | out (j : R)
  deriving Fintype

variable {n m q Q : ℕ} {K R : Type}

def Pin : Gate n m K R → Type
  | .anyIn => Fin n × K × K
  | .allIn => Fin n × K × K
  | .row .. => Bool
  | .pre .. => Bool
  | .hit .. => Bool
  | .existsHit .. => K
  | .check .. => K
  | .clause .. => Fin 3
  | .allClauses .. => Fin m
  | .witness .. => R
  | .out => R

def wireEquiv : Wire n m K R ≃ (Σ g : Gate n m K R, Pin g) where
  toFun
    | .anyIn j => ⟨.anyIn,j⟩
    | .allIn j => ⟨.allIn,j⟩
    | .row a z v r x u j => ⟨.row a z v r x u,j⟩
    | .pre i z v r x u j => ⟨.pre i z v r x u,j⟩
    | .hit i z v x u j => ⟨.hit i z v x u,j⟩
    | .existsHit i z v x j => ⟨.existsHit i z v x,j⟩
    | .check i z v j => ⟨.check i z v,j⟩
    | .clause z v c j => ⟨.clause z v c,j⟩
    | .allClauses z v j => ⟨.allClauses z v,j⟩
    | .witness z j => ⟨.witness z,j⟩
    | .out j => ⟨.out,j⟩
  invFun
    | ⟨.anyIn,j⟩ => .anyIn j
    | ⟨.allIn,j⟩ => .allIn j
    | ⟨.row a z v r x u,j⟩ => .row a z v r x u j
    | ⟨.pre i z v r x u,j⟩ => .pre i z v r x u j
    | ⟨.hit i z v x u,j⟩ => .hit i z v x u j
    | ⟨.existsHit i z v x,j⟩ => .existsHit i z v x j
    | ⟨.check i z v,j⟩ => .check i z v j
    | ⟨.clause z v c,j⟩ => .clause z v c j
    | ⟨.allClauses z v,j⟩ => .allClauses z v j
    | ⟨.witness z,j⟩ => .witness z j
    | ⟨.out,j⟩ => .out j
  left_inv := by intro w; cases w <;> rfl
  right_inv := by rintro ⟨g,j⟩; cases g <;> rfl

open Monotone.Labels in
def gateCode (n m : ℕ) (kq : Labels K) (kQ : Labels R) : Labels (Gate n m K R) :=
  along (Gate.proxyTypeEquiv n m K R).symm
    (plus unit
     (plus unit
     (plus (pair (basic (n+1)) (pair kQ (pair kQ (pair flag (pair kq kq)))))
     (plus (pair (basic n) (pair kQ (pair kQ (pair flag (pair kq kq)))))
     (plus (pair (basic n) (pair kQ (pair kQ (pair kq kq))))
     (plus (pair (basic n) (pair kQ (pair kQ kq)))
     (plus (pair (basic n) (pair kQ kQ))
     (plus (pair kQ (pair kQ (basic m)))
     (plus (pair kQ kQ)
     (plus kQ
     unit))))))))))

open Monotone.Labels in
def wireCode (n m : ℕ) (kq : Labels K) (kQ : Labels R) : Labels (Wire n m K R) :=
  along (Wire.proxyTypeEquiv n m K R).symm
    (plus (prod (basic n) (prod kq kq))
     (plus (prod (basic n) (prod kq kq))
     (plus (pair (basic (n+1)) (pair kQ (pair kQ (pair flag (pair kq (pair kq flag))))))
     (plus (pair (basic n) (pair kQ (pair kQ (pair flag (pair kq (pair kq flag))))))
     (plus (pair (basic n) (pair kQ (pair kQ (pair kq (pair kq flag)))))
     (plus (pair (basic n) (pair kQ (pair kQ (pair kq kq))))
     (plus (pair (basic n) (pair kQ (pair kQ kq)))
     (plus (pair kQ (pair kQ (pair (basic m) (basic 3))))
     (plus (pair kQ (pair kQ (basic m)))
     (plus (pair kQ kQ)
     kQ))))))))))

def rank : Gate n m K R → ℕ
  | .anyIn => 0
  | .allIn => 0
  | .row a .. => 6*a.val+1
  | .pre i .. => 6*i.val+2
  | .hit i .. => 6*i.val+3
  | .existsHit i .. => 6*i.val+4
  | .check i .. => 6*i.val+5
  | .clause .. => 6*n+2
  | .allClauses .. => 6*n+3
  | .witness .. => 6*n+4
  | .out => 6*n+5

def isOr : Gate n m K R → Bool
  | .anyIn => true
  | .allIn => false
  | .row .. => false
  | .pre .. => true
  | .hit .. => false
  | .existsHit .. => true
  | .check .. => false
  | .clause .. => true
  | .allClauses .. => false
  | .witness .. => true
  | .out => false

variable [Fact q.Prime] [Fact Q.Prime]
abbrev Slot (n q : ℕ) := Fin n × ZMod q × ZMod q
abbrev Node (n m q Q : ℕ) := Gate n m (ZMod q) (ZMod Q)

noncomputable def source (F : Formula n m) :
    (g : Node n m q Q) → Pin g → Slot n q ⊕ Node n m q Q
  | .anyIn, j =>
      .inl j
  | .allIn, j =>
      .inl j
  | .row a z v r x u, j =>
      if h : a.val=0 then
        if v=0 ∧ u=0 then .inr .anyIn else .inr .allIn
      else
        let i : Fin n := ⟨a.val-1,by omega⟩
        if (show Bool from j) = true then .inr (.check i z v) else .inr (.pre i z v r x u)
  | .pre i z v r x u, j =>
      .inr (.row i.castSucc z (prev i.val j false z v) r x (prev i.val j r x u))
  | .hit i z v x u, j =>
      if (show Bool from j) = true then .inl (i,x,u) else .inr (.pre i z v false x u)
  | .existsHit i z v x, j =>
      .inr (.hit i z v x j)
  | .check i z v, j =>
      .inr (.existsHit i z v j)
  | .clause z v c, j =>
      .inr (.row (Fin.last n) z v true ((F.variableAt c j).val : ZMod q) (digit (F.sign c j)))
  | .allClauses z v, j =>
      .inr (.clause z v j)
  | .witness z, j =>
      .inr (.allClauses z j)
  | .out, j =>
      .inr (.witness j)

theorem earlier (F : Formula n m) (g : Node n m q Q) (j : Pin g) (t : Node n m q Q)
    (h : source F g j = .inr t) : rank t < rank g := by
  cases g <;> simp only [source] at h <;>
    (try split_ifs at h) <;> cases h <;> simp [rank] <;> omega

omit [Fact q.Prime] [Fact Q.Prime] in
theorem occupied (hn : 0 < n) (hm : 0 < m) (g : Node n m q Q) : Nonempty (Pin g) := by
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero m := ⟨hm.ne'⟩
  cases g <;> simp only [Pin] <;> infer_instance

def zlabel (q : ℕ) [NeZero q] : Labels (ZMod q) := ⟨q, (ZMod.finEquiv q).toEquiv.symm⟩

def input (n q : ℕ) [NeZero q] : Slot n q ≃ Lax552819.MCP.Input (n*q) q :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr ((Equiv.prodCongr (Equiv.refl (Fin n)) (zlabel q).code).trans
      finProdFinEquiv) (zlabel q).code)

noncomputable def scheme (q Q : ℕ) [Fact q.Prime] [Fact Q.Prime]
    (F : Formula n m) (hn : 0 < n) (hm : 0 < m) : Scheme (Slot n q) (Node n m q Q) where
  lists := n*q
  width := q
  hl := Nat.mul_pos hn (Nat.pos_of_ne_zero (NeZero.ne _))
  hw := Nat.pos_of_ne_zero (NeZero.ne _)
  input := input n q
  gate := gateCode n m (zlabel q) (zlabel Q)
  Pin := Pin
  wire := Labels.along wireEquiv.symm (wireCode n m (zlabel q) (zlabel Q))
  inhabited := occupied hn hm
  output := .out
  isOr := isOr
  source := source F
  rank := rank
  earlier := earlier F

end Lax552819Proofs.ListCode
