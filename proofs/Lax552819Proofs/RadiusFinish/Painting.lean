import Lax552819Proofs.RadiusFinish.Labels
namespace Lax552819Proofs.RadiusLabels
open Lax552819 ContractionStages GridStrips LabelSteps RedSupport GroupBalls BandwidthPaths
open Lax552819.RadiusFinish
open scoped Classical

open Lax552819.RoutedPaths
section Painting
variable {E:Type} {L:ℕ} [DecidableEq E]
variable (R:Routes E L) (D:ℕ) (now:Option E) (k:ℕ)
def point : Ink E L→ℕ
  | .core i|.spine i=>i
  | .path e j=>R.position e j

def basePoint : Named E L→ℕ
  | .core i=>i
  | .path e j=>R.position e j

theorem paintedPoint (F:Finset E) (v:Named E L):point R (paint R F now k v)=basePoint R v:=by
  cases v with | core=>rfl | path e j=>simp only [paint];split <;> rfl

def inlet (a:Ink E L) (e:E) (j:Fin L):Prop:=
  (∃i,a=.path e i ∧ near i.val j.val) ∨
  (a=.core (R.first e) ∧ j.val=0) ∨ (a=.core (R.last e) ∧ j.val+1=L) ∨ (now=some e ∧ j.val=k)

def paintEdge (a b:Ink E L):Prop:=
  band D (point R a) (point R b) ∧ ∀e j,b=.path e j→inlet R now k a e j

theorem pointStep (one:1≤D) (a b:Named E L) (h:allowed R (band D) a b):band D (basePoint R a) (basePoint R b):=by
  cases a with
  | core x=>cases b with
    | core=>exact h
    | path e j=>
      rcases h with ⟨rfl,start⟩|⟨rfl,stop⟩
      · dsimp only [basePoint];rw [R.start _ _ start];simp [band]
      · dsimp only [basePoint];rw [R.finish _ _ stop];simp [band]
  | path e i=>cases b with
    | core y=>
      rcases h with ⟨rfl,start⟩|⟨rfl,stop⟩
      · dsimp only [basePoint];rw [R.start _ _ start];simp [band]
      · dsimp only [basePoint];rw [R.finish _ _ stop];simp [band]
    | path f j=>
      obtain ⟨rfl,walk⟩:=h
      have p:=R.walk e i j walk
      dsimp only [basePoint,near,band] at p ⊢;omega

theorem paintedStep (one:1≤D) (F:Finset E) (a b:Named E L) (h:allowed R (band D) a b):
    paintEdge R D now k (paint R F now k a) (paint R F now k b):=by
  refine ⟨by rw [paintedPoint,paintedPoint];exact pointStep R D one a b h,?_⟩
  intro e j out
  cases b with
  | core=>contradiction
  | path f t=>
    by_cases on:done F now k f t
    · simp [paint,on] at out
    · obtain ⟨rfl,rfl⟩:=Ink.path.inj (by simpa [paint,on] using out)
      cases a with
      | core z=>
        rcases h with ⟨rfl,lo⟩|⟨rfl,hi⟩
        · exact .inr (.inl ⟨rfl,lo⟩)
        · exact .inr (.inr (.inl ⟨rfl,hi⟩))
      | path g i=>
        obtain ⟨rfl,walk⟩:=h
        by_cases before:done F now k g i
        · have off:g∉F:=fun mem=>on (.inl mem)
          obtain ⟨active,less⟩:=before.resolve_left off
          have after:k≤t.val:=Nat.le_of_not_gt (fun ht=>on (.inr ⟨active,ht⟩))
          exact .inr (.inr (.inr ⟨active,by dsimp only [near] at walk;omega⟩))
        · exact .inl ⟨i,by simp [paint,before],walk⟩

theorem closeMore {a i j n:ℕ} (close:band n a i) (h:near i j):band (n+1) a j:=by
  dsimp only [band,near] at *;omega

def targets (ends:ℕ→Finset (E×Fin L)) (start:Ink E L) (n:ℕ) (e:E) (j:Fin L):Prop:=
  (∃i,start=.path e i ∧ band n i.val j.val) ∨
  (now=some e ∧ band n k j.val) ∨
  ∃h t,band (n*D) (point R start) h ∧ (e,t)∈ends h ∧ band n t.val j.val

variable (ends:ℕ→Finset (E×Fin L))
variable (incident:∀i e (j:Fin L),(i=R.first e ∧ j.val=0) ∨ (i=R.last e ∧ j.val+1=L)→(e,j)∈ends i)
include incident in
theorem targetReach {a b:Ink E L} {n:ℕ} (h:Trace (paintEdge R D now k) a n b):
    ∀e j,b=.path e j→targets R D now k ends a n e j:=by
  induction h with
  | nil=>
    intro e j eq;exact .inl ⟨j,eq,by simp [band]⟩
  | @extend n u v prev adj ih=>
    intro e j eq
    have last:=adj.2 e j eq
    have atU:=location (paintEdge R D now k) (point R) D (fun _ _ step=>step.1) prev
    have grow:n*D≤(n+1)*D:=Nat.mul_le_mul_right D (Nat.le_succ n)
    rcases last with ⟨i,old,walk⟩|⟨old,left⟩|⟨old,right⟩|⟨active,whereAt⟩
    · rcases ih e i old with ⟨t,atT,close⟩|⟨active,close⟩|⟨z,t,range,enter,close⟩
      · exact .inl ⟨t,atT,closeMore close walk⟩
      · exact .inr (.inl ⟨active,closeMore close walk⟩)
      · exact .inr (.inr ⟨z,t,by dsimp only [band] at range ⊢;omega,enter,closeMore close walk⟩)
    · rw [old] at atU
      exact .inr (.inr ⟨R.first e,j,by dsimp only [band,point] at atU ⊢;omega,incident _ _ _ (.inl ⟨rfl,left⟩),by simp [band]⟩)
    · rw [old] at atU
      exact .inr (.inr ⟨R.last e,j,by dsimp only [band,point] at atU ⊢;omega,incident _ _ _ (.inr ⟨rfl,right⟩),by simp [band]⟩)
    · exact .inr (.inl ⟨active,by rw [whereAt];simp [band]⟩)

end Painting


end Lax552819Proofs.RadiusLabels
