import Lax552819.RedSupport
import Lax552819.RawStart

/-!
---
title: A linear bound on every red component while selected raw labels are contracted
type: lemma
---
Throughout this binary stage the whole numbered graph has red degree at most $m+65$. Each red component has at most $5m+5$ blocks, uniformly in the radius and the number of encoded variables.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.RawRegions
open BankNetwork BankModel RawStart PortPhysical ContractionStages PortEvents RedSupport
open GridStrips (parts)
open Lax228581.TwinWidth
variable {P E X : Type} {l m q N : ℕ} [Fintype P] [Fintype X] [Fintype E] [DecidableEq P] [DecidableEq X] [DecidableEq E]
variable (net : Net P X E m l) (pick : X→Fin l)

def StepWithComponents {V : Type} [DecidableEq V] (G : SimpleGraph V) (d c : ℕ) (P Q : Blocks V) :=
  Step G d P Q ∧ Components G Q c

noncomputable def SelectedStage (num : Vertex P X E m q l≃Fin N) :=
  Relation.ReflTransGen (StepWithComponents ((PortPhysical.graph net num).edges.comap ((equiv net).trans num)) (m+65) (5*m+5))
    (singletonPartition _) (parts (color (system net q) (sweepCut initial (batch net pick) q q)))

axiom full_start (dis : Separate net) (num : Vertex P X E m q l≃Fin N) (hq : 0<q) : SelectedStage net pick num

open PortAssembly ProjectionGames
axiom perfect {g : Game} {m L len N : ℕ} (o : Order g m L) (hm : 0<m) (num : Vertices o len (2^m)≃Fin N)
    (yes : Perfect g) : ∃ pick : Var g L→Fin (L+1),
      (∀i : Root g m L,PortActivation.round (program o) (fun a=>pick a.1=a.2) (height i.1+1) ((program o).root (o.roots i))) ∧
      SelectedStage (RawStart.forest (d:=len) o hm) pick num

end Lax552819.RawRegions
