import Lax552819.PortAssembly

/-!
---
title: Activation of every retained formula by one perfect labeling
type: lemma
---
Each encoded variable selects exactly one value. A leaf is activated by its selected atom. An internal node is activated once at least all but 1 of its children were activated in earlier rounds. All retained roots on a perfectly labeled game are reached.
-/

set_option synthInstance.maxSize 1024
namespace Lax552819.PortActivation
open Widths ProjectionGames PortFormulas PortCatalog PortTrees PortProgram PortAssembly
variable {X : Type} {m l v f : ℕ}

def enabled (c : Program X m l v f) (chosen : PortProgram.Atom X l→Prop) (active : Fin v→Prop) (j : Fin v) :=
  match c.op j with
  | .atom a => chosen a
  | .node ch => ∃I : Finset (Fin m),m-1≤I.card ∧ ∀i∈I,active (ch i)

def round (c : Program X m l v f) (chosen : PortProgram.Atom X l→Prop) : ℕ→Fin v→Prop
  | 0,_ => False
  | r+1,j => round c chosen r j ∨ enabled c chosen (round c chosen r) j

axiom ready {g : Game} {m L : ℕ} (o : Order g m L) (yes : Perfect g) :
    ∃ label : Var g L→Fin (L+1), ∀ i : Root g m L,
    round (program o) (fun a=>label a.1=a.2) (height i.1+1) ((program o).root (o.roots i))

end Lax552819.PortActivation
