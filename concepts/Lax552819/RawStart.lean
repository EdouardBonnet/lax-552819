import Lax552819.BankModel
import Lax552819.PortActivation

/-!
---
title: Contracting the labels selected by a perfect game assignment
type: lemma
---
A chosen raw bank reads the single coordinate vertices of its variable. Its private guard is uniform throughout. All chosen label ports can therefore be contracted from the singleton partition, even when a later wire already reads them. The same choice makes every retained root active.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.RawStart
open BankNetwork BankModel PortPhysical PortEvents ContractionStages Lax228581.TwinWidth
open GridStrips (parts bag)
variable {P X E : Type} {l m q N : ℕ} (d : Net P X E m l)

def initial : Cut (Place P X m) (Family E X l m) m where
  take
    | .coordinate _ _ => 1
    | _ => 0
  group _ := 0
  mask _ _ := false

def selectedBank (pick : X→Fin l) : Family E X l m→Prop
  | .raw x b _ => b=pick x
  | _ => False

def selectedPort (pick : X→Fin l) (p : Place P X m) := ∃ x i,p=.signal (d.source x (pick x) i)

structure Separate (d : Net P X E m l) : Prop where
  distinct : ∀ x b i y c j, d.source x b i=d.source y c j → x=y ∧ b=c
  external : ∀ e t x b i,d.target e t≠d.source x b i

variable [Fintype P] [Fintype X] [Fintype E] [DecidableEq P] [DecidableEq X] [DecidableEq E]
noncomputable def batch (pick : X→Fin l) : Batch (Place P X m) (Family E X l m) := by
  classical
  exact ⟨Finset.univ.filter (selectedPort d pick),Finset.univ.filter (selectedBank pick)⟩

noncomputable def Starts (num : Vertex P X E m q l≃Fin N) (pick : X→Fin l) : Prop :=
    Relation.ReflTransGen (Step ((graph d num).edges.comap ((equiv d).trans num)) (m+65))
      (singletonPartition _) (parts (color (system d q) (sweepCut initial (batch d pick) q q)))

axiom start (num : Vertex P X E m q l≃Fin N) (hq : 0<q) (dis : Separate d) (pick : X→Fin l) :
    Relation.ReflTransGen (Step ((graph d num).edges.comap ((equiv d).trans num)) (m+65))
      (singletonPartition _) (parts (color (system d q) (sweepCut initial (batch d pick) q q)))

section Program
open PortProgram PortPaths
variable {v f n : ℕ} (c : Program X m l v f) (ix : Atom X l ≃ Fin n) (hm : 0<m) (len : ℕ)

axiom program_separate : Separate (net (plan c ix) hm len)

end Program

section Forest
open ProjectionGames PortConstruction PortAssembly
variable {g : Game} {m L d N : ℕ} (o : Order g m L) (hm : 0<m) (num : Vertices o d (2^m)≃Fin N)
noncomputable abbrev forest := PortPaths.net (PortProgram.plan (program o) o.atoms) hm d

axiom perfect_start (yes : Perfect g) : ∃ pick : Var g L→Fin (L+1),
    (∀ i : Root g m L, PortActivation.round (program o) (fun a=>pick a.1=a.2) (height i.1+1)
      ((program o).root (o.roots i))) ∧
    Starts (forest (d:=d) o hm) num pick

end Forest
end Lax552819.RawStart
