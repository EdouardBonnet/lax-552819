import Lax552819.RadiusFinish
import Lax552819.PortParents

/-!
---
title: Linear red balls while contracting the ready network
type: lemma
---
After delivery of the final external connection, the signals, formula banks and variable coordinates are contracted. Each radius-$r$ red ball meets at most a radius-dependent constant times $m$ parts at every binary merger in this phase.
-/
namespace Lax552819.ReadyBalls
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.VariableHistory Lax552819.FinishSignals Lax552819.RadiusFinish
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
local notation "W" => system (net (plan c ix) hm d) q

def budget (r:ℕ):=1+17*(∑j∈Finset.range (r+1),16^j)

axiom cleanup (r:ℕ) (space:2*r+1<2*d+3) (room:2*l≤2*d+2) (hq:0<q) (tree:PortParents.TreeEdges c) (pick:X→Fin l)
    (t:Times (P c n d) (F c n d) m) (K:ℕ) (ord:Ordered W t q K)
    (ports:∀p,(atTime t q K).take p=q) (banks:∀f,(atTime t q K).group f=q):
    let H:=BankNetwork.graph W q
    Relation.ReflTransGen (fun S T=>Step H (m+88) S T ∧ Good H r (budget r*m) T)
      (parts (key (q:=q) c ix hm Finset.univ Finset.univ (atTime t q K))) (parts (label (d:=d) (q:=q) c ix hm))
end Lax552819.ReadyBalls
