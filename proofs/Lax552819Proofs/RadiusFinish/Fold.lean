import Lax552819Proofs.RadiusFinish.Counts
namespace Lax552819Proofs.RadiusLabels
open Lax552819 ContractionStages GridStrips LabelSteps RedSupport GroupBalls BandwidthPaths
open Lax552819.RadiusFinish
open scoped Classical

open Lax552819.RoutedPaths
section Fold
variable {V E:Type} {L:ℕ} [Fintype V] [DecidableEq V] [DecidableEq E]
def foldColor (R:Routes E L) (a b:ℕ):Named E L→Bool×ℕ
  | .core i=>(false,i-a)
  | .path e j=>(true,R.position e j-b)

def recover (a b:ℕ) (u:Bool×ℕ):Ink E L:=match u with
  | (false,i)=>.core (if i=0 then 0 else i+a)
  | (true,i)=>.spine (if i=0 then 0 else i+b)

theorem recoverFold (s i:ℕ):(if i-s=0 then 0 else i-s+s)=RoutedPaths.shrink s i:=by
  unfold RoutedPaths.shrink;split_ifs <;> omega

theorem foldEqual (R:Routes E L) (a b:ℕ) (u v:Named E L):
    RoutedPaths.collapse a b (arrived R u)=RoutedPaths.collapse a b (arrived R v) ↔ foldColor R a b u=foldColor R a b v:=by
  have back (w:Named E L):recover a b (foldColor R a b w)=RoutedPaths.collapse a b (arrived R w):=by
    cases w <;> simp [recover,foldColor,arrived,RoutedPaths.collapse,recoverFold]
  have forward (w:Named E L):
      (match RoutedPaths.collapse a b (arrived R w) with
       | .core i=>(false,i-a) | .spine i=>(true,i-b) | .path ..=>(false,0))=foldColor R a b w:=by
    cases w <;> simp only [arrived,RoutedPaths.collapse,foldColor,RoutedPaths.shrink]
    all_goals split_ifs <;> simp_all <;> omega
  constructor
  · intro eq;rw [←forward u,←forward v,eq]
  · intro eq;rw [←back u,←back v,eq]

theorem foldStep (R:Routes E L) (D:ℕ) (one:1≤D) (a b:ℕ) (together:near a b)
    (u v:Named E L) (step:allowed R (band D) u v):
    band D (foldColor R a b u).2 (foldColor R a b v).2:=by
  cases u with
  | core i=>cases v with
    | core j=>change band D i j at step;dsimp only [foldColor,band] at step ⊢;omega
    | path e j=>
      rcases step with ⟨rfl,lo⟩|⟨rfl,hi⟩
      · dsimp only [foldColor];rw [R.start e j lo];dsimp only [near,band] at *;omega
      · dsimp only [foldColor];rw [R.finish e j hi];dsimp only [near,band] at *;omega
  | path e i=>cases v with
    | core j=>
      rcases step with ⟨rfl,lo⟩|⟨rfl,hi⟩
      · dsimp only [foldColor];rw [R.start e i lo];dsimp only [near,band] at *;omega
      · dsimp only [foldColor];rw [R.finish e i hi];dsimp only [near,band] at *;omega
    | path f j=>
      obtain ⟨rfl,nearIx⟩:=step
      have h:=R.walk e i j nearIx
      dsimp only [foldColor,near,band] at h ⊢;omega

theorem foldBalls (R:Routes E L) (D r:ℕ) (one:1≤D) (G:SimpleGraph V) (tag:V→Named E L)
    (edges:∀x y,G.Adj x y→tag x≠tag y→allowed R (band D) (tag x) (tag y))
    (a b:ℕ) (together:near a b) (A:Finset V) (mem:A∈parts (RoutedPaths.collapse a b ∘ arrived R ∘ tag)):
    (ball (red G (parts (RoutedPaths.collapse a b ∘ arrived R ∘ tag))) A r).ncard≤2*(2*(r*D)+1):=by
  have same:parts (RoutedPaths.collapse a b ∘ arrived R ∘ tag)=parts (foldColor R a b ∘ tag):=by
    apply Finset.image_congr;intro x _;ext y
    simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,foldEqual]
  rw [same] at mem ⊢
  apply twoRows G (foldColor R a b ∘ tag) D r _ A mem
  intro x y adj ne
  exact foldStep R D one a b together _ _ (edges x y adj (fun h=>ne (congrArg (foldColor R a b) h)))
end Fold


end Lax552819Proofs.RadiusLabels
