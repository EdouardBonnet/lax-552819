import Lax552819.GridStrips
import Lax552819.PortPhysical

/-!
---
title: Binary sweep of a group of threshold banks
type: lemma
---
At each threshold gather the word vertices before increasing the prefix in each target port. With one input still undelivered, group the words separately by its bit. A port can be mixed only with these grouped banks. When all input ports are forced to remain unprepared, the sweep pays for their individual states.
-/

namespace Lax552819.BankSweep
open PortEvents ContractionStages GridStrips Lax228581.TwinWidth

inductive V (m q s : ℕ)
  | input (i : Fin m) (u : Fin q)
  | target (i : Fin s) (u : Fin q)
  | bank (j : Fin q) (w : Bits m)
  deriving DecidableEq,Fintype

inductive Mode (m : ℕ)
  | normal (late : Option (Fin m))
  | forced
  deriving DecidableEq

def ready {m : ℕ} : Mode m→Fin m→Bool
  | .normal u,i => u≠some i
  | .forced,_ => false
def bit {m : ℕ} (mode : Mode m) (w : Bits m) :=
  match mode with
  | .normal (some i) => w i
  | _ => false

inductive Key (m q s : ℕ)
  | input (i : Fin m) | singleIn (i : Fin m) (u : Fin q)
  | target (i : Fin s) | singleOut (i : Fin s) (u : Fin q)
  | bank (b : Bool) | word (j : Fin q) (w : Bits m)
  deriving DecidableEq,Fintype

variable {m q s : ℕ}
def color (M : Mode m) (b t : ℕ) : V m q s→Key m q s
  | .input i u => if ready M i then .input i else .singleIn i u
  | .target i u => if u.val<t then .target i else .singleOut i u
  | .bank j w => if j.val<b then .bank (bit M w) else .word j w

def rel : V m q s→V m q s→Prop
  | .bank _ w,.input i _ => w i=true
  | .bank j _,.target _ u => j≤u
  | _,_ => False

def G (m q s : ℕ) := SimpleGraph.fromRel (rel : V m q s→V m q s→Prop)
def cost (M : Mode m) (q : ℕ) := match M with
  | .normal _ => m
  | .forced => m*q

noncomputable def bankSet (M : Mode m) (b : ℕ) (c : Bool) : Finset (V m q s) := by
  classical
  exact Finset.univ.filter fun x => match x with | .bank j w => j.val<b ∧ bit M w=c | _=>False

def portSide : V m q s → Bool
  | .bank _ _ => false
  | _ => true

axiom port_contacts (M : Mode m) (b t b' t' : ℕ) (hi : t'≤b) (v : V m q s) (pv : portSide v=true) :
    mixed (G m q s) (bag (color M b' t') v) (parts (color M b t)) ⊆
      ((Finset.univ.image (bankSet M b) : Finset (Finset (V m q s))) : Set _)

axiom sweep (M : Mode m) (height : ℕ) :
    Relation.ReflTransGen (Step (G m q s) (cost M q + 2*s + 5))
      (parts (color M 0 0)) (parts (color M height height))

section Physical
open Lax552819.PortPhysical
variable {P X E : Type} {l N : ℕ} (d : Net P X E m l) (num : Vertex P X E m q l ≃ Fin N)
    (e : E) (select : Fin s ↪ Fin (d.arity e)) (g : Fin (groups m))

def physical : V m q s → Fin N
  | .input i u => num (.state (d.input e i) u)
  | .target i u => num (.state (d.target e (select i)) u)
  | .bank j w => num (.bank e g j w)

axiom operate (occupied : ∃ t, groupOf (d.bound e) t=g) (same : ∀i,groupOf (d.bound e) (select i)=g)
    (M : Mode m) (small : s≤32) :
    Function.Injective (physical d num e select g) ∧
    Relation.ReflTransGen (Step ((graph d num).edges.comap (physical d num e select g)) (cost M q + 69))
      (parts (color M 0 0)) (parts (color M q q))

end Physical
end Lax552819.BankSweep
