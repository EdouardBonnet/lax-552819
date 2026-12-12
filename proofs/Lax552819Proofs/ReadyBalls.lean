import Lax552819Proofs.ReadyBalls.Radius
namespace Lax552819Proofs.ReadyBalls
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.VariableHistory Lax552819.FinishSignals Lax552819.RadiusFinish
open Lax552819Proofs.FinishSignals
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
local notation "W" => system (net (plan c ix) hm d) q

set_option maxHeartbeats 1300000 in
/--
---
conclusion: Lax552819.ReadyBalls.cleanup
---
Each completed exterior position has just 1 possible fine label. Every ordinary or formula group contains at most $4m$ fine labels, including all its ports and grouped banks. Away from formulas a group has at most 12 variable neighbors and 4 exterior ends. At a formula the completed inputs contribute at most $m$ thin arms and the central group and its 2 outputs account for the remaining contacts. The same count applies to every intervening binary merger.
-/
theorem cleanup (r:ℕ) (space:2*r+1<2*d+3) (room:2*l≤2*d+2) (hq:0<q) (tree:PortParents.TreeEdges c) (pick:X→Fin l)
    (t:Times (P c n d) (F c n d) m) (K:ℕ) (ord:Ordered W t q K)
    (ports:∀p,(atTime t q K).take p=q) (banks:∀f,(atTime t q K).group f=q):
    let H:=BankNetwork.graph W q
    Relation.ReflTransGen (fun S T=>Step H (m+88) S T ∧ Good H r (Lax552819.ReadyBalls.budget r*m) T)
      (parts (key (q:=q) c ix hm Finset.univ Finset.univ (atTime t q K))) (parts (label (d:=d) (q:=q) c ix hm)):=by
  intro H
  apply Between.check H (m+88) _ _ _ (GridStrips.partition_parts _)
  · intro S part lo hi
    exact good c ix hm _ r space room hq tree ports banks S part lo hi
  · apply VariableHistory.retype H (m+88) (key (q:=q) c ix hm Finset.univ Finset.univ (atTime t q K)) (label c ix hm)
    exact FinishSignals.finishReady c ix hm (Lax552819.PortIncidence.program_bounded c ix tree) room hq pick t K ord ports banks

end Lax552819Proofs.ReadyBalls
