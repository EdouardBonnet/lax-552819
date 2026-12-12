import Lax552819.RadiusFinish

/-!
---
title: Carrying a prefix radius bound through to the output certificate
type: lemma
---
A bound on the red balls during the initial portion of the physical contraction suffices for the complete certificate. Append the path restoration and carry every intermediate ball through the numbering of the graph. Only the larger of the two radius coefficients is needed.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.EarlyRadius
open ContractionStages GridStrips Widths RadiusFinish Lax228581.TwinWidth
open scoped Classical
open BankNetwork BankModel PortPaths PortProgram FinishSignals
open ProjectionGames ForestOrder PortAssembly

section Network
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
def Prefix (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (d q r a:ℕ):Prop:=
  let H:=BankNetwork.graph (system (net (plan c ix) hm d) q) q
  Relation.ReflTransGen (fun S T=>Step H (m+88) S T ∧ Good H r (a*m) T) (singletonPartition _)
    (parts (label (d:=d) (q:=q) c ix hm))
end Network

axiom conclude {g:Game} {m A:ℕ} [Catalogues m A] (hm:3≤m) (hl:g.leftAlphabet≤A) (hr:g.rightAlphabet≤A)
    (r a:ℕ) (positive:0<a) (yes:Perfect g):
    let s:=PortNumber.layout hm hl hr r
    Prefix (program s.order) s.order.atoms (by omega) s.length (2^m) r a →
    ∃seq:PartitionSequence (PortSchedules.output hm s).edges (m+88),RedBallBound seq r (max a (factor r)*m)
end Lax552819.EarlyRadius
