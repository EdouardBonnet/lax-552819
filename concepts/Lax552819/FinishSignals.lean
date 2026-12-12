import Lax552819.VariableRounds

/-!
---
title: Contracting ready signals, formula banks and variable coordinates
type: lemma
---
Complete the prefix on a perfectly labeled numbered graph by grouping every remaining signal, the banks of each internal formula connection, and the coordinates of each variable. The surviving blocks have a direct description as variable path positions, ordinary wire interiors, core signals and formula parts. The prefix has red degree at most $m+88$.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.FinishSignals
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory
open scoped Classical
section Network
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
inductive NameOf (cell signal gate:Type) (m:ℕ)
  | routed (h:cell)
  | full (s:signal)
  | pin (j:gate) (i:Fin m)
  | formula (j:gate)
  | spare
  deriving DecidableEq

abbrev NameIn (c:Program X m l v f) (n d:ℕ):=NameOf (C c n d) (SignalName X l v f n) (Gate c) m

def label : V c ix hm d q→NameIn c n d
  | .bank (.raw x _ _) .. =>.routed (.hub x)
  | .bank (.ordinary (.formula j) _) .. =>.formula j
  | .bank (.ordinary k _) .. =>.routed (route c Finset.univ (.inr k))
  | .port (.signal (.relay e j _)) _=>.routed (route c Finset.univ (.inl (e,j)))
  | .port (.signal (.pin j i)) _=>.pin j i
  | .port (.signal (.guard x _)) _ | .port (.coordinate x _) _=>.routed (.hub x)
  | .port (.signal (.full (.raw a) _)) _=>.routed (.hub a.1)
  | .port (.signal (.full (.entry a) _)) _=>.routed (.entry a)
  | .port (.signal (.full s _)) _=>.full s
  | .port .spare _=>.spare

def Compact (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (d q:ℕ):Prop:=
  Relation.ReflTransGen (Step (BankNetwork.graph (system (net (plan c ix) hm d) q) q) (m+88)) (singletonPartition _)
    (parts (label (d:=d) (q:=q) c ix hm))

end Network

open PortAssembly ProjectionGames ForestOrder
axiom canonical {g:Game} {m a:ℕ} [Catalogues m a] (hm:3≤m) (hl:g.leftAlphabet≤a) (hr:g.rightAlphabet≤a)
    (r:ℕ) (yes:Perfect g):
    let s:=PortNumber.layout hm hl hr r
    Compact (program s.order) s.order.atoms (by omega) s.length (2^m)

end Lax552819.FinishSignals
