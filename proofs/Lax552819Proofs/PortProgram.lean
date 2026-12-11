import Lax552819.PortProgram
import Mathlib.Tactic

set_option synthInstance.maxSize 1024

namespace Lax552819Proofs.PortProgram
open Lax552819 Lax552819.PortProgram
open Widths PortCircuit PortPhysical PortPaths PortTrees
variable {X : Type} {m l v f n q N : ℕ} (c : Program X m l v f) (ix : Atom X l≃Fin n) (hm : 0<m) (d : ℕ)
variable (num : V c n d q ≃ Fin N)

private theorem chain {Y : Type} {R : Y→Y→Prop} {u : Y} {t : ℕ} {w : Fin (t+1)→Y}
    (zero : Relation.TransGen R u (w 0)) (step : ∀j : Fin t,Relation.TransGen R (w j.castSucc) (w j.succ))
    (i : Fin (t+1)) : Relation.TransGen R u (w i) := by
  induction i using Fin.induction with
  | zero => exact zero
  | succ j ih => exact ih.trans (step j)

/--
---
conclusion: Lax552819.PortProgram.leaf
---
Follow the atom’s copy chain to the address of this occurrence, then follow its dedicated wire to the formula leaf.
-/
theorem leaf (j : Fin v) (a : Atom X l) (u : c.op j=.atom a) :
    Relation.TransGen Feeds (signal c ix hm d num (.raw a)) (signal c ix hm d num (.expr j)) := by
  let W := signal c ix hm d num
  have walk (i : Fin (v+1)) : Relation.TransGen Feeds (W (.raw a)) (W (.copy a i)) :=
    chain (R:=Feeds) (u:=W (.raw a)) (w:=fun j=>W (.copy a j)) (PortPaths.path (plan c ix) hm d num (.raw a))
      (fun t => PortPaths.path (plan c ix) hm d num (.copy a t)) i
  exact (walk j.castSucc).trans (PortPaths.path (plan c ix) hm d num (.leaf ⟨(j,a),u⟩))

/--
---
conclusion: Lax552819.PortProgram.node
---
Each child ends at a distinct dedicated pin. The internal connection from these pins drives the parent output.
-/
theorem node (j : Fin v) (ch : Fin m→Fin v) (e : c.op j=.node ch) :
    ∃ pins : Fin m→Port (graph (net (plan c ix) hm d) num) q,
      (∀i,Relation.TransGen Feeds (signal c ix hm d num (.expr (ch i))) (fun _=>pins i)) ∧
      Feeds pins (signal c ix hm d num (.expr j)) := by
  let g : Gate c := ⟨(j,ch),e⟩
  refine ⟨line (plan c ix) hm d num (.pin g),fun i=>?_,PortPaths.internal (plan c ix) hm d num g⟩
  exact PortPaths.path (plan c ix) hm d num (.child g i)

/--
---
conclusion: Lax552819.PortProgram.collector
---
The root enters the collector at its own index. Induct downwards from the last index to obtain a path from every collector position to the final output.
-/
theorem collector (j : Fin f) : Relation.TransGen Feeds (signal c ix hm d num (.expr (c.root j)))
    (signal c ix hm d num .output) := by
  let W := signal c ix hm d num
  have last : Relation.TransGen Feeds (W (.collect (Fin.last f))) (W .output) := PortPaths.path (plan c ix) hm d num .last
  have down (i : Fin (f+1)) : Relation.TransGen Feeds (W (.collect i)) (W .output) := by
    induction i using Fin.reverseInduction with
    | last => exact last
    | cast i ih => exact (PortPaths.path (plan c ix) hm d num (.prev i)).trans ih
  exact (PortPaths.path (plan c ix) hm d num (.term j)).trans (down j.succ)

/--
---
conclusion: Lax552819.PortProgram.guards
---
Starting at the final output, follow the distribution chain to the index of the label, then traverse its entry path and its private guard path.
-/
theorem guards (a : Atom X l) : Relation.TransGen Feeds (signal c ix hm d num .output)
    (line (plan c ix) hm d num (fun _=>.guard a.1 a.2)) := by
  let W := signal c ix hm d num
  have walk (i : Fin (n+1)) : Relation.TransGen Feeds (W .output) (W (.send i)) :=
    chain (R:=Feeds) (u:=W .output) (w:=fun j=>W (.send j)) (PortPaths.path (plan c ix) hm d num .distribute) (fun j=>PortPaths.path (plan c ix) hm d num (.next j)) i
  exact ((walk (ix a).castSucc).trans (PortPaths.path (plan c ix) hm d num (.entry a))).trans
    (PortPaths.path (plan c ix) hm d num (.guard a))

end Lax552819Proofs.PortProgram
