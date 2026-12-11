import Lax552819.PortProgram
import Lax552819.PortConstruction

/-!
---
title: The projection game as an explicit numbered port graph
type: lemma
---
Enumerate the retained local trees, their addresses and the variable-function-value atoms. Build the signal program, add its relays and banks, and number the resulting graph. Any ordering of the enumerations works.
-/

set_option synthInstance.maxSize 1024

namespace Lax552819.PortAssembly
open Widths ProjectionGames PortFormulas PortCatalog PortCircuit PortPhysical PortTrees PortProgram

abbrev Var (g : Game) (L : ℕ) := Fin g.leftSize × (Fin g.leftAlphabet→Fin (L+1))
abbrev Global (g : Game) (L : ℕ) := PortProgram.Atom (Var g L) (L+1)
abbrev Test (g : Game) (m : ℕ) := {u : Fin g.rightSize × Finset (Fin g.edgeCount) //
    u.2.card=m ∧ ∀e∈u.2,g.right e=u.1}
noncomputable def height {g : Game} {m : ℕ} (t : Test g m) := (tuples g t.val.2).card
abbrev TreeAt (g : Game) (m L : ℕ) (t : Test g m) := Trees m (PortFormulas.Atom g t.val.2 L) (height t)
abbrev Retained (g : Game) (m L : ℕ) (t : Test g m) := {F : TreeAt g m L t //
    ∀u∈tuples g t.val.2,Strong (Carries u) (formula (height t) F)}
abbrev Root (g : Game) (m L : ℕ) := (t : Test g m) × Retained g m L t
abbrev Site (g : Game) (m L : ℕ) := (i : Root g m L) × Nodes (height i.1) i.2.val

noncomputable instance finiteTest (g : Game) (m : ℕ) : Fintype (Test g m) := by classical exact Fintype.ofFinite _
noncomputable instance finiteKeep (g : Game) (m L : ℕ) (t : Test g m) : Fintype (Retained g m L t) := by
  classical
  exact Fintype.ofFinite _
noncomputable abbrev nroot (g : Game) (m L : ℕ) := Fintype.card (Root g m L)
noncomputable abbrev nsite (g : Game) (m L : ℕ) := Fintype.card (Site g m L)
noncomputable abbrev natom (g : Game) (L : ℕ) := Fintype.card (Global g L)

def atom {g : Game} {m L : ℕ} {t : Test g m} (z : PortFormulas.Atom g t.val.2 L) : Global g L :=
  ((z.1.val,z.2.1),z.2.2)

structure Order (g : Game) (m L : ℕ) where
  roots : Root g m L ≃ Fin (nroot g m L)
  sites : Site g m L ≃ Fin (nsite g m L)
  atoms : Global g L ≃ Fin (natom g L)

noncomputable def naturalOrder (g : Game) (m L : ℕ) : Order g m L :=
  ⟨Fintype.equivFin _,Fintype.equivFin _,Fintype.equivFin _⟩

variable {g : Game} {m L : ℕ} (o : Order g m L)

noncomputable def program : Program (Var g L) m (L+1) (nsite g m L) (nroot g m L) where
  op j :=
    let t := (o.sites).symm j
    (PortTrees.op (height t.1.1) t.1.2.val t.2).rename (atom (t:=t.1.1)) (fun v=>o.sites ⟨t.1,v⟩)
  root j :=
    let t := (o.roots).symm j
    o.sites ⟨t,PortTrees.root (height t.1) t.2.val⟩

variable (hm : 0<m) (d q : ℕ)
abbrev Vertices := PortProgram.V (program o) (natom g L) d q

variable {N : ℕ} (num : Vertices o d q ≃ Fin N)

noncomputable def output := graph (PortPaths.net (plan (program o) o.atoms) hm d) num

def Possible (g : Game) (m : ℕ) : Prop := ∀ t : Test g m,(tuples g t.val.2).Nonempty

axiom wired (possible : Possible g m) : Nonempty (Wiring (output o hm d q num) g m q L)

axiom sound (hm : 3≤m) (o : Order g m (PortConstruction.labelBound m)) (d : ℕ)
    (num : Vertices o d (2^m) ≃ Fin N) (possible : Possible g m) :
    optimum (.merge 1) (output o (Nat.lt_of_lt_of_le (by decide : 0<3) hm) d (2^m) num)≤2^(m-2) → LocalTests.HasLocalWitnesses g m (PortConstruction.labelBound m)

end Lax552819.PortAssembly
