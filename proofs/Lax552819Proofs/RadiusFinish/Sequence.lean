import Lax552819Proofs.RadiusFinish.Fold
namespace Lax552819Proofs.RadiusLabels
open Lax552819 ContractionStages GridStrips LabelSteps RedSupport GroupBalls BandwidthPaths
open Lax552819.RadiusFinish
open scoped Classical

open Lax552819.RoutedPaths
section Finish
variable {V E:Type} {L:ℕ} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
theorem smallBall (G:SimpleGraph V) (P:Blocks V) (r:ℕ):Good G r P.card P:=by
  intro A mem
  have reached {S T:Finset V} (w:(red G P).Walk S T) (last:T∈P):S∈P:=by
    cases w with | nil=>exact last | cons e _=>exact (RedSupport.edge_mixed e).1
  have within:ball (red G P) A r⊆(P:Set (Finset V)):=fun B ⟨w,_⟩=>reached w.reverse mem
  exact (Set.ncard_le_ncard within P.finite_toSet).trans_eq (Set.ncard_coe_finset _)

/--
---
conclusion: Lax552819.RadiusFinish.finish
---
Track each binary merger. While painting a wire, the core and spine positions reached by a red walk lie in a single interval. Other reached vertices lie near a wire end in that interval, near the starting point, or near the one active cut. When the two prefixes fold, subtract their lengths from their respective position numbers. The two remaining lines still have bounded bandwidth.
-/
theorem finish (R:Routes E L) (D emax r:ℕ) (one:1≤D) (ends:ℕ→Finset (E×Fin L))
    (small:∀i,(ends i).card≤emax)
    (incident:∀i e j,(i=R.first e ∧ j.val=0) ∨ (i=R.last e ∧ j.val+1=L) → (e,j)∈ends i)
    (G:SimpleGraph V) (tag:V→Named E L)
    (edges:∀x y,G.Adj x y → tag x≠tag y → allowed R (band D) (tag x) (tag y)):
    ∃Q,Relation.ReflTransGen (fun S T=>Step G (max (2*D+1+emax+3) 6) S T ∧ Good G r (budget r D emax) T)
      (parts tag) Q ∧ Q.card≤1:=by
  classical
  let row (i:ℕ):=window i D
  let support:RoutedPaths.Support R (band D) (2*D+1) emax:=⟨row,ends,fun i=>windowSize i D,small,fun _ _ h=>inside h,incident⟩
  have front (a x y:ℕ) (close:band D x y) (far:¬y≤a):
      y∈support.members (if RoutedPaths.shrink a x=0 then a else RoutedPaths.shrink a x):=by
    change y∈row _
    by_cases done:x≤a
    · simp only [RoutedPaths.shrink,if_pos done,if_true];apply inside;unfold band at close ⊢;omega
    · have positive:x≠0:=by omega
      simp only [RoutedPaths.shrink,if_neg done,if_neg positive];exact inside close
  apply RoutedPaths.finishChecked R (band D) support front G tag (Good G r (budget r D emax)) _ _ _ edges
  · intro F now k A mem;exact paintBalls R D emax r one ends small incident G tag edges F now k A mem
  · intro a b near A mem
    have h:=foldBalls R D r one G tag edges a b near A mem
    apply h.trans
    have low:=Nat.mul_le_mul_left (2*(r*D)+1) (Nat.le_add_right 2 (emax*(2*r+1)))
    rw [Nat.mul_comm 2 (2*(r*D)+1)];exact low.trans (Nat.le_add_right ..)
  · intro P tiny A mem
    have cap:1≤budget r D emax:=by unfold budget;omega
    exact (smallBall G P r A mem).trans (tiny.trans cap)
end Finish


end Lax552819Proofs.RadiusLabels
