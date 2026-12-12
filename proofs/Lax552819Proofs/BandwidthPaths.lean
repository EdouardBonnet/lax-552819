import Lax552819Proofs.RoutedPaths
namespace Lax552819Proofs.BandwidthPaths
open Lax552819 ContractionStages GridStrips Lax228581.TwinWidth Lax552819.RoutedPaths Lax552819.BandwidthPaths
variable {V E:Type} {L:ℕ} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]

/--
---
conclusion: Lax552819.BandwidthPaths.finish
---
When the core is ordered with bandwidth $B$, an uncontracted core vertex has at most $2B+1$ possible core neighbors. A surviving neighbor of a contracted prefix lies at most $B$ places beyond the last position of that prefix. These windows bound both the routing of exterior paths and the subsequent alternate folding of core and path positions.
-/
theorem finish (r:Routes E L) (B emax:ℕ) (ends:ℕ→Finset (E×Fin L))
    (small:∀i,(ends i).card≤emax)
    (incident:∀i e j,(i=r.first e ∧ j.val=0) ∨ (i=r.last e ∧ j.val+1=L) → (e,j)∈ends i)
    (G:SimpleGraph V) (tag:V→Named E L)
    (edges:∀x y,G.Adj x y → tag x≠tag y → allowed r (band B) (tag x) (tag y)):
    ∃Q,Relation.ReflTransGen (Step G (max (2*B+1+emax+3) 6)) (parts tag) Q ∧ Q.card≤1:=by
  classical
  let row (i:ℕ):=Finset.Icc (i-B) (i+B)
  have size (i:ℕ):(row i).card≤2*B+1:=by simp [row,Nat.card_Icc];omega
  have inside (i j:ℕ) (h:band B i j):j∈row i:=by
    unfold band at h;apply Finset.mem_Icc.mpr;omega
  let support:RoutedPaths.Support r (band B) (2*B+1) emax:=⟨row,ends,size,small,inside,incident⟩
  apply RoutedPaths.finishWithin r (band B) support _ G tag edges
  intro a x y close far
  change y∈row (if RoutedPaths.shrink a x=0 then a else RoutedPaths.shrink a x)
  by_cases done:x≤a
  · simp only [RoutedPaths.shrink,if_pos done,if_true]
    apply Finset.mem_Icc.mpr;unfold band at close;omega
  · have positive:x≠0:=by omega
    simp only [RoutedPaths.shrink,if_neg done,if_neg positive];exact inside x y close

end Lax552819Proofs.BandwidthPaths
