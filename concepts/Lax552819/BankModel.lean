import Lax552819.BankNetwork

/-!
---
title: Threshold sweeps on all numbered port vertices
type: lemma
---
An ordinary or raw bank belongs to one family per group of up to 32 targets. Variables contribute single coordinate vertices. A port can have several incident families. Pulling the adjacency table back along this numbering identifies every physical edge, including the private guards.
-/

namespace Lax552819.BankModel
open BankNetwork PortEvents PortPhysical ContractionStages
open GridStrips (bag parts)

inductive Place (P X : Type) (m : ℕ)
  | signal (p : P)
  | coordinate (x : X) (i : Fin m)
  | spare
  deriving Fintype,DecidableEq
inductive Family (E X : Type) (l m : ℕ)
  | ordinary (e : E) (g : Fin (groups m))
  | raw (x : X) (b : Fin l) (g : Fin (groups m))
  deriving Fintype,DecidableEq

variable {P E X : Type} {m l q N : ℕ}
def size (q : ℕ) : Place P X m→ℕ
  | .signal _ => q
  | _=>1

noncomputable def role (d : Net P X E m l) : Family E X l m → Place P X m → Role m := by
  classical
  exact fun f p => match f,p with
  | .ordinary e g,.signal u =>
    if ∃t, u=d.target e t ∧ groupOf (d.bound e) t=g then .target
    else if h : (∃t,groupOf (d.bound e) t=g) ∧ ∃i,u=d.input e i then .source h.2.choose else .absent
  | .raw x b g,.signal u =>
    if u=d.guard x b then .uniform
    else if ∃i,u=d.source x b i ∧ groupOf le_rfl i=g then .target else .absent
  | .raw x _ _,.coordinate y i => if x=y then .source i else .absent
  | _,_ => .absent

noncomputable def system (d : Net P X E m l) (q : ℕ) : System (Place P X m) (Family E X l m) m :=
  ⟨size q,role d⟩
variable (d : Net P X E m l)

abbrev Points (d : Net P X E m l) (q : ℕ) := Vert (system d q) q

noncomputable def toPhysical : Points d q→Vertex P X E m q l
  | .port (.signal p) u => .state p u
  | .port (.coordinate x i) _ => .coordinate x i
  | .port .spare _ => .spare
  | .bank (.ordinary e g) j w => .bank e g j w
  | .bank (.raw x b g) j w => .raw x b (finProdFinEquiv (g,j)) w

noncomputable def fromPhysical : Vertex P X E m q l→Points d q
  | .state p u => .port (.signal p) u
  | .coordinate x i => .port (.coordinate x i) (0 : Fin 1)
  | .spare => .port .spare (0 : Fin 1)
  | .bank e g j w => .bank (.ordinary e g) j w
  | .raw x b t w => .bank (.raw x b (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2 w

noncomputable def equiv : Points d q ≃ Vertex P X E m q l where
  toFun := toPhysical d
  invFun := fromPhysical d
  left_inv
    | .port (.signal _) _ => rfl
    | .port (.coordinate x i) u => congrArg (fun v : Fin 1 => (V.port (Place.coordinate x i) v : Points d q)) (Subsingleton.elim (α:=Fin 1) 0 u)
    | .port .spare u => congrArg (fun v : Fin 1 => (V.port Place.spare v : Points d q)) (Subsingleton.elim (α:=Fin 1) 0 u)
    | .bank (.ordinary _ _) _ _ => rfl
    | .bank (.raw _ _ _) _ _ => by simp [toPhysical,fromPhysical]
  right_inv
    | .state _ _ | .coordinate _ _ | .spare | .bank _ _ _ _ => rfl
    | .raw x b j w => by
      change Vertex.raw x b (finProdFinEquiv (finProdFinEquiv.symm j)) w=_
      rw [Equiv.apply_symm_apply]

axiom numbered (num : Vertex P X E m q l≃Fin N) :
    (PortPhysical.graph d num).edges.comap ((equiv d).trans num) = BankNetwork.graph (system d q) q

variable [Fintype P] [Fintype E] [Fintype X] [DecidableEq P] [DecidableEq E] [DecidableEq X]

axiom source_size (q : ℕ) (f : Family E X l m) : (sources (system d q) f).card≤m

axiom target_size (q : ℕ) (f : Family E X l m) : (targets (system d q) f).card≤32

axiom physical_sweep (num : Vertex P X E m q l≃Fin N) (hq : 0<q)
    (A : Cut (Place P X m) (Family E X l m) m) (D : Batch (Place P X m) (Family E X l m))
    (forced : Family E X l m→Bool) (coarse : Bool) (allowed : ∀ f,forced f=true → coarse=true)
    (ok : CanSweep (system d q) A D forced) (degree : ℕ)
    (inc : ∀ p,(incident (system d q) (sweepCut A D q q) p).card≤degree) :
    Relation.ReflTransGen (Step ((PortPhysical.graph d num).edges.comap ((equiv d).trans num))
      (max (4*degree+1) ((if coarse then 2*m*q else m)+65)))
      (parts (color (system d q) A)) (parts (color (system d q) (sweepCut A D q q)))

end Lax552819.BankModel
