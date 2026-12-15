import Lax552819.Widths
import Mathlib.Algebra.BigOperators.Fin

/-!
---
title: Numbering finite sums and products
type: definition
---
Tag disjoint unions by consecutive intervals and number pairs by mixed radix.
-/

namespace Lax552819.GridInstance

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

end Lax552819.GridInstance
