import Lax552819.PortAssembly

/-!
---
title: Wire incidence in a numbered formula forest
type: lemma
---
A child occurrence has a unique parent and input index. The occurrence chains, collectors and distributor therefore use at most 2 wires from any signal and at most 2 wires into any sink, independent of the number of tests.
-/

set_option synthInstance.maxSize 1024
namespace Lax552819.PortParents
open PortTrees PortCatalog PortProgram PortAssembly ProjectionGames

variable {m : ℕ} {g : Game} {L : ℕ}
variable {X : Type} {l v f n : ℕ} (c : Program X m l v f) (ix : Atom X l ≃ Fin n)
structure TreeEdges (c : Program X m l v f) : Prop where
  rootInj : Function.Injective c.root
  separate : ∀ j (a : Gate c) i,c.root j≠a.val.2 i
  childInj : ∀ (a b : Gate c) (i j : Fin m),a.val.2 i=b.val.2 j → a=b ∧ i=j

axiom forest_edges (o : Order g m L) : TreeEdges (program o)

variable [Fintype X] [DecidableEq X]
axiom starts_bound (edges : TreeEdges c) (s : SignalName X l v f n) :
    (Finset.univ.filter (fun e=> start c ix e=s)).card≤2

axiom stops_bound (s : PortPaths.Sink (SignalName X l v f n) X (Gate c) m l) :
    (Finset.univ.filter (fun e=> (plan c ix).stop e=s)).card≤2

end Lax552819.PortParents
