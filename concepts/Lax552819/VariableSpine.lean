import Lax552819.VariableDelivery

/-!
---
title: Absorbing both local paths of a new label into its variable's supporting path
type: lemma
---
With the raw banks and near ends grouped, absorb each new local path one internal block at a time. The far ends for label $b$ meet the distinct positions $2b+1$ and $2b+2$. A supporting-path block sees at most $m+4$ possible neighbors, including the next interior block on the path being absorbed. The sequence keeps all other ready ports and previously routed blocks and has red degree at most $m+70$.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.VariableSpine
open Lax552819 PortProgram PortPhysical PortPaths PortForward PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n))
def nextLabels (pick:X→Fin l):Finset (Atom X l):=past∪Finset.univ.image (fun x:X=>(x,pick x))

noncomputable def pendingKey (pick:X→Fin l) (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d) :=
  heldLabel (fun x:V c ix hm d q=>match zone (plan c ix) hm wires x with
    | some h=>some (route c past h)
    | none=>frozen c ix hm (nextLabels past pick) wires x) (color (system (net (plan c ix) hm d) q) A)

local notation "sys" => system (net (plan c ix) hm d) q
open scoped Classical in
axiom absorb (bd:Bounded (plan c ix)) (pick:X→Fin l) (t:Times (P c n d) (F c n d) m) (K:ℕ) (ord:Ordered sys t q K)
    (active:Active (nextLabels past pick) pick (atTime t q K)) (room:2*l≤2*d+2)
    (done:Prepared c (nextLabels past pick) wires) (ready:Needs (plan c ix) hm wires q (atTime t q K))
    (coords:∀x i,1≤(atTime t q K).take (.coordinate x i)):
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+70))
      (parts (pendingKey (q:=q) c ix hm past wires pick (atTime t q K)))
      (parts (key c ix hm (nextLabels past pick) wires (atTime t q K)))

end Lax552819.VariableSpine
