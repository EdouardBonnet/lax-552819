import Lax552819.PortCircuit

/-!
---
title: Finite vertex addresses for port formulas
type: lemma
---
Each leaf has one vertex address. An internal node has a root address and disjoint copies of the addresses of its children. The local instruction at an address names either its atom or its children.
-/

set_option synthInstance.maxSize 1024

namespace Lax552819.PortTrees
open PortCatalog PortFormulas

variable {m : ℕ} {A : Type}

def Nodes : (h : ℕ) → Trees m A h → Type
  | 0,_ => Unit
  | _+1,.inl _ => Unit
  | h+1,.inr f => Option ((i : Fin m) × Nodes h (f i))

instance (h : ℕ) (f : Trees m A h) : Fintype (Nodes h f) := by
  induction h with
  | zero => exact (inferInstance : Fintype Unit)
  | succ h ih => cases f with
    | inl a => exact (inferInstance : Fintype Unit)
    | inr f =>
      letI (i : Fin m) := ih (f i)
      exact (inferInstance : Fintype (Option ((i : Fin m) × Nodes h (f i))))

def root : (h : ℕ) → (f : Trees m A h) → Nodes h f
  | 0,_ => ()
  | _+1,.inl _ => ()
  | _+1,.inr _ => none

inductive Op (m : ℕ) (A V : Type)
  | atom (a : A)
  | node (child : Fin m→V)
  deriving DecidableEq

def Op.rename {A' V' V : Type} (g : A→A') (j : V→V') : Op m A V→Op m A' V'
  | .atom a => .atom (g a)
  | .node f => .node (j ∘ f)

theorem rename_twice {A B C V W X : Type} (f : A→B) (g : B→C) (j : V→W) (b : W→X) (e : Op m A V) :
    (e.rename f j).rename g b=e.rename (g ∘ f) (b ∘ j) := by cases e <;> rfl

def op : (h : ℕ) → (f : Trees m A h) → Nodes h f → Op m A (Nodes h f)
  | 0,a,_ => .atom a
  | _+1,.inl a,_ => .atom a
  | h+1,.inr f,none => .node fun i => some ⟨i,root h (f i)⟩
  | h+1,.inr f,some ⟨i,t⟩ => (op h (f i) t).rename id (fun v=>some ⟨i,v⟩)

open Widths PortCircuit
variable {G : Graph} {q : ℕ}
axiom tree {V B : Type} (label : A→B) {src : B→Signal G m q} (W : V→Signal G m q) (description : V→ Op m B V)
    (leaves : ∀ v a,description v=.atom a → Relation.ReflTransGen Feeds (src a) (W v))
    (nodes : ∀ v f,description v=.node f → ∃ pins : Fin m→Port G q,
      (∀i,Relation.TransGen Feeds (W (f i)) (fun _=>pins i)) ∧ Feeds pins (W v))
    (h : ℕ) (f : Trees m A h) (site : Nodes h f→V)
    (inside : ∀ v,description (site v)=(op h f v).rename label site) :
    Realizes (src ∘ label) (formula h f) (W (site (root h f)))

axiom card_sites (h : ℕ) (f : Trees m A h) :
    Fintype.card (Nodes h f) ≤ (m+1)^h

end Lax552819.PortTrees
