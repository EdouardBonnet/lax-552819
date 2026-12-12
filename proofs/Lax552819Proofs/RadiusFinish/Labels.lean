import Lax552819Proofs.LabelSteps
import Lax552819Proofs.RedSupport
import Lax552819.RadiusFinish
import Lax552819.BandwidthPaths
import Lax552819Proofs.RoutedPaths

namespace Lax552819Proofs.RadiusLabels
open Lax552819 ContractionStages GridStrips LabelSteps RedSupport GroupBalls BandwidthPaths
open Lax552819.RadiusFinish
open scoped Classical

inductive Trace {K:Type} (step:K→K→Prop) (start:K):ℕ→K→Prop
  | nil:Trace step start 0 start
  | extend {n u v}:Trace step start n u→step u v→Trace step start (n+1) v

section Lift
variable {V K:Type} [Fintype V] [DecidableEq V] [DecidableEq K]
variable (G:SimpleGraph V) (key:V→K) (edge:K→K→Prop)
variable (ok:∀u v,G.Adj u v→key u≠key v→edge (key u) (key v))
include ok in
theorem follow {A C:Finset V} (w:(red G (parts key)).Walk A C) (u:V) (base:C=bag key u):
    ∃v:V,A=bag key v ∧ Trace edge (key u) w.length (key v):=by
  induction w with
  | nil=>exact ⟨u,base,.nil⟩
  | @cons A B C e w ih=>
    obtain ⟨b,rfl,trace⟩:=ih base
    obtain ⟨mem,_,mixed⟩:=RedSupport.edge_mixed e
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp mem
    obtain ⟨x,hx,y,hy,adj⟩:=ContractionStages.touches G mixed
    have ex:key x=key a:=(LabelSteps.fiber_mem key).mp hx
    have ey:key y=key b:=(LabelSteps.fiber_mem key).mp hy
    have neq:key b≠key a:=fun same=>e.1 (congrArg (fiber key) same.symm)
    have step:edge (key b) (key a):=by
      rw [←ey,←ex];exact ok y x adj.symm (ey.symm ▸ ex.symm ▸ neq)
    exact ⟨a,rfl,.extend trace step⟩

include ok in
theorem count (r n:ℕ) (cover:∀a,∃S:Finset K,S.card≤n ∧ ∀k z,Trace edge a k z→k≤r→z∈S)
    (A:Finset V) (mem:A∈parts key):(ball (red G (parts key)) A r).ncard≤n:=by
  classical
  obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp mem
  obtain ⟨S,size,inS⟩:=cover (key a)
  have inc:ball (red G (parts key)) (bag key a) r⊆(S.image (fiber key):Set (Finset V)):=by
    intro b hit
    obtain ⟨w,le⟩:=hit
    obtain ⟨v,rfl,trace⟩:=follow G key edge ok w.reverse a rfl
    rw [SimpleGraph.Walk.length_reverse] at trace
    exact Finset.mem_image_of_mem _ (inS w.length (key v) trace le)
  exact ((Set.ncard_le_ncard inc (S.image _).finite_toSet).trans_eq (Set.ncard_coe_finset _)).trans
    (Finset.card_image_le.trans size)
end Lift

def window (a d:ℕ):Finset ℕ:=Finset.Icc (a-d) (a+d)
theorem windowSize (a d:ℕ):(window a d).card≤2*d+1:=by simp [window,Nat.card_Icc];omega
theorem inside {a i d:ℕ} (h:band d a i):i∈window a d:=by
  apply Finset.mem_Icc.mpr;unfold band at h;omega

theorem location {K:Type} (edge:K→K→Prop) (position:K→ℕ) (D:ℕ)
    (step:∀a b,edge a b→band D (position a) (position b)) {x y:K} {n:ℕ} (path:Trace edge x n y):
    band (n*D) (position x) (position y):=by
  induction path with
  | nil=>simp [band]
  | @extend n a b history adj ih=>
    have near:=step a b adj
    dsimp only [band] at ih near ⊢;rw [Nat.succ_mul];omega

theorem twoRows {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) (key:V→Bool×ℕ) (D r:ℕ)
    (step:∀x y,G.Adj x y→key x≠key y→band D (key x).2 (key y).2) (A:Finset V) (hA:A∈parts key):
    (ball (red G (parts key)) A r).ncard≤2*(2*(r*D)+1):=by
  let edge (a b:Bool×ℕ):=band D a.2 b.2
  apply count G key edge step r _ _ A hA
  intro a
  let row:=window a.2 (r*D)
  refine ⟨Finset.univ×ˢrow,?_,?_⟩
  · rw [Finset.card_product];apply Nat.mul_le_mul (by decide : Finset.card (Finset.univ:Finset Bool)≤2) (windowSize _ _)
  · intro k z trace le
    have close:=location edge Prod.snd D (fun _ _ h=>h) trace
    have grow:=Nat.mul_le_mul_right D le
    apply Finset.mem_product.mpr ⟨Finset.mem_univ _,inside ?_⟩
    dsimp only [band] at close ⊢;omega



end Lax552819Proofs.RadiusLabels
