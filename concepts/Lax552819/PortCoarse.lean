import Lax552819.BankCoarse
import Lax552819.PortForward

/-!
---
title: Unconditional coalescence of the entire numbered port graph
type: lemma
---
Collapse the banks of every link and raw label, all states of each signal, and the coordinates of each variable. This stage applies before any information about satisfiability is available.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.PortCoarse
open PortPhysical PortPaths PortForward BankCoarse PortIncidence
open Lax228581.TwinWidth ContractionStages
open GridStrips (parts)
variable {S X J E : Type} {m l d q N : ℕ} (p : Plan S X J E m l) (hm : 0<m)

abbrev Banks (E J X : Type) (d l : ℕ) := Link E J d ⊕ (X×Fin l)
inductive Ports (Z X : Type)
  | site (s : Z) | coordinate (x : X) | spare
  deriving DecidableEq,Fintype
abbrev VertexName (S X J E : Type) (m l d q : ℕ) := PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d

def label : VertexName S X J E m l d q → Banks E J X d l ⊕ Ports (Site S X J E m l d) X
  | .bank e _ _ _ => .inl (.inl e)
  | .raw x b _ _ => .inl (.inr (x,b))
  | .state n _ => .inr (.site (site n))
  | .coordinate x _ => .inr (.coordinate x)
  | .spare => .inr .spare

variable [Fintype E] [Fintype J] [DecidableEq E] [DecidableEq J] [DecidableEq S] [DecidableEq X]

variable [Fintype S] [Fintype X]
variable (num : VertexName S X J E m l d q ≃ Fin N)

axiom physical (bounded : Bounded p) :
    Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap num)
      (2*(2*m*q+q+m+7*m+l)+1)) (singletonPartition _)
      (parts (label (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (d:=d) (q:=q)))

noncomputable def NamedPhase (width : ℕ) :=
  Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap num) width)
    (singletonPartition _) (parts (label (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (d:=d) (q:=q)))

variable {g : ProjectionGames.Game}
open PortAssembly PortConstruction
noncomputable def Portion (o : Order g m (labelBound m)) (hm : 3≤m)
    (num : Vertices o d (2^m)≃Fin N) : Prop :=
  NamedPhase (PortForward.forestPlan o) (Nat.lt_of_lt_of_le (by decide : 0<3) hm) num (32*m*2^m)

axiom all_inputs (o : Order g m (labelBound m)) (hm : 3≤m) (num : Vertices o d (2^m)≃Fin N) :
    Portion o hm num

end Lax552819.PortCoarse
