import Lax552819.PortActivation
import Mathlib.Tactic

set_option synthInstance.maxSize 1024
namespace Lax552819Proofs.PortActivation
open Lax552819 Lax552819.PortActivation
open Widths ProjectionGames PortFormulas PortCatalog PortTrees PortProgram PortAssembly
variable {X : Type} {m l v f : ℕ}

theorem monotone {c : Program X m l v f} {chosen : PortProgram.Atom X l→Prop} {j : Fin v} {r s : ℕ}
    (rs : r≤s) (h : round c chosen r j) : round c chosen s j := by
  induction rs with | refl => exact h | step _ ih => exact .inl ih

theorem activation {A : Type} (label : A→PortProgram.Atom X l) (c : Program X m l v f)
    (chosen : PortProgram.Atom X l→Prop) (h : ℕ) (F : Trees m A h) (site : Nodes h F→Fin v)
    (assigned : ∀z,c.op (site z)=(op h F z).rename label site)
    (yes : Strong (chosen ∘ label) (formula h F)) : round c chosen (h+1) (site (PortTrees.root h F)) := by
  induction h with
  | zero =>
    apply Or.inr
    unfold enabled
    rw [assigned];exact yes
  | succ h ih =>
    cases F with
    | inl a =>
      apply Or.inr
      unfold enabled
      rw [assigned];exact yes
    | inr ch =>
      let whereChild (i : Fin m) (u : Nodes h (ch i)) := site (some ⟨i,u⟩)
      have entry (i : Fin m) (u : Nodes h (ch i)) : c.op (whereChild i u)=(op h (ch i) u).rename label (whereChild i) :=
        (assigned (some ⟨i,u⟩)).trans (rename_twice id label _ site _)
      obtain ⟨I,size,live⟩ := yes
      apply Or.inr
      unfold enabled
      rw [assigned]
      dsimp only [op,Op.rename,PortTrees.root]
      exact ⟨I,size,fun i hi => ih _ (whereChild i) (entry i) (live i hi)⟩

/--
---
conclusion: Lax552819.PortActivation.ready
---
Choose the global perfect label at every left vertex. On a test, restrict this labeling to its incident endpoints and use the selected right value. This is a compatible tuple, so every retained formula is strong for these same chosen atoms. Induction over its addresses delivers the root within its height plus 1 rounds.
-/
theorem ready {g : Game} {m L : ℕ} (o : Order g m L) (yes : Perfect g) :
    ∃ label : Var g L→Fin (L+1), ∀ i : Root g m L,
    round (program o) (fun a=>label a.1=a.2) (height i.1+1) ((program o).root (o.roots i)) := by
  obtain ⟨left,right,all⟩ := yes
  let label (x : Var g L) := x.2 (left x.1)
  refine ⟨label,?_⟩
  intro j
  let t := j.1
  let chosen (a : Global g L) := label a.1=a.2
  let site (u : Nodes (height t) j.2.val) := o.sites ⟨j,u⟩
  let row : Tuple g t.val.2 := (fun x=>left x.val,right t.val.1)
  have wins : Compatible g t.val.2 row := by
    intro e he
    have good := all e
    change g.project e (left (g.left e))=right (g.right e) at good
    exact good.trans (congrArg right (t.property.2 e he))
  have mem : row∈PortCircuit.tuples g t.val.2 := by classical simpa [PortCircuit.tuples] using wins
  have strong : Strong (chosen ∘ atom (t:=t)) (formula (height t) j.2.val) := j.2.property row mem
  have eq (z : Nodes (height t) j.2.val) : (program o).op (site z)=(op (height t) j.2.val z).rename (atom (t:=t)) site := by
    dsimp only [program,site];rw [Equiv.symm_apply_apply]
  have active := activation (atom (t:=t)) (program o) chosen (height t) j.2.val site eq strong
  have rootEq : (program o).root (o.roots j)=site (PortTrees.root (height t) j.2.val) := by dsimp only [program,site];rw [Equiv.symm_apply_apply]
  rw [rootEq];exact active

end Lax552819Proofs.PortActivation
