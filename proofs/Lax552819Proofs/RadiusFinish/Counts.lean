import Lax552819Proofs.RadiusFinish.Painting
namespace Lax552819Proofs.RadiusLabels
open Lax552819 ContractionStages GridStrips LabelSteps RedSupport GroupBalls BandwidthPaths
open Lax552819.RadiusFinish
open scoped Classical

open Lax552819.RoutedPaths
section Counts
variable {E V:Type} {L:ℕ} [DecidableEq E] [Fintype V] [DecidableEq V]

def indices (L n t:ℕ):Finset (Fin L):=Finset.univ.filter (fun j=>j.val∈window t n)
theorem indexSize (L n t:ℕ):(indices L n t).card≤2*n+1:=by
  calc _ = ((indices L n t).image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
       _ ≤ (window t n).card := Finset.card_le_card (by
          intro j hj;obtain ⟨i,mem,rfl⟩:=Finset.mem_image.mp hj;exact (Finset.mem_filter.mp mem).2)
       _ ≤ _ := windowSize _ _
def segment (e:E) (r t:ℕ):Finset (Ink E L):=(indices L r t).image (Ink.path e)
theorem segmentSize (e:E) (r t:ℕ):(segment (L:=L) e r t).card≤2*r+1:=Finset.card_image_le.trans (indexSize _ _ _)
theorem segmentMem {r t:ℕ} {e:E} {j:Fin L} (close:band r t j.val):Ink.path e j∈segment e r t:=
  Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside close⟩)

def rootSegment (r:ℕ):Ink E L→Finset (Ink E L)
  | .path e j=>segment e r j.val
  | _=>∅
def cutSegment (r k:ℕ):Option E→Finset (Ink E L)
  | some e=>segment e r k
  | none=>∅

theorem unionSize {I K:Type} [DecidableEq K] (s:Finset I) (sets:I→Finset K) {n:ℕ} (cap:∀i∈s,(sets i).card≤n):
    (s.biUnion sets).card≤s.card*n:=by
  apply Finset.card_biUnion_le.trans
  simpa using Finset.sum_le_sum cap

theorem paintCover (R:Routes E L) (D:ℕ) (now:Option E) (k:ℕ) (ends:ℕ→Finset (E×Fin L)) (emax r:ℕ)
    (incident:∀i e (j:Fin L),(i=R.first e ∧ j.val=0) ∨ (i=R.last e ∧ j.val+1=L)→(e,j)∈ends i)
    (size:∀i,(ends i).card≤emax) (a:Ink E L):
    ∃S:Finset (Ink E L),S.card≤budget r D emax ∧
      ∀n z,Trace (paintEdge R D now k) a n z→n≤r→z∈S:=by
  classical
  let row:=window (point R a) (r*D)
  let paths (i:ℕ):Finset (Ink E L):=(ends i).biUnion (fun p=>segment p.1 r p.2.val)
  let basics (i:ℕ):Finset (Ink E L):={.core i,.spine i}
  let around (i:ℕ):=basics i ∪ paths i
  let origin:=rootSegment r a
  let cut:=cutSegment (L:=L) r k now
  refine ⟨(row.biUnion around ∪ origin) ∪ cut,?_,?_⟩
  · have ps (i:ℕ):(paths i).card≤emax*(2*r+1):=
      (unionSize (ends i) _ (fun p _=>segmentSize (L:=L) p.1 r p.2.val)).trans (Nat.mul_le_mul_right _ (size i))
    have cover (i:ℕ):(around i).card≤2+emax*(2*r+1):=
      (Finset.card_union_le ..).trans (Nat.add_le_add (Finset.card_le_two) (ps i))
    have main: (row.biUnion around).card≤(2*(r*D)+1)*(2+emax*(2*r+1)):=
      (unionSize row _ (fun i _=>cover i)).trans (Nat.mul_le_mul_right _ (windowSize _ _))
    have one:origin.card≤2*r+1:=by cases a with | path e j=>exact segmentSize .. | core|spine=>simp [origin,rootSegment]
    have two:cut.card≤2*r+1:=by cases now with | some e=>exact segmentSize .. | none=>simp [cut,cutSegment]
    have h:=Finset.card_union_le (row.biUnion around) origin
    have e:=Finset.card_union_le (row.biUnion around ∪ origin) cut
    dsimp only [budget];omega
  · intro n z walk le
    have place:=location _ (point R) D (fun _ _ (step:paintEdge R D now k _ _)=>step.1) walk
    have expand:=Nat.mul_le_mul_right D le
    have inRow {i:ℕ} (h:band (n*D) (point R a) i):i∈row:=inside (by dsimp only [band] at h ⊢;omega)
    have main {i:ℕ} {b:Ink E L} (hi:i∈row) (mem:b∈around i):
        b∈(row.biUnion around ∪ origin) ∪ cut:=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,hi,mem⟩))
    cases z with
    | core i=>exact main (inRow place) (Finset.mem_union_left _ (by simp [basics,point]))
    | spine i=>exact main (inRow place) (Finset.mem_union_left _ (by simp [basics,point]))
    | path e j=>
      rcases targetReach R D now k ends incident walk e j rfl with ⟨i,src,close⟩|⟨active,close⟩|⟨h,t,range,entry,close⟩
      · apply Finset.mem_union_left _;apply Finset.mem_union_right
        dsimp only [origin];rw [src];exact segmentMem (by dsimp only [band] at close ⊢;omega)
      · apply Finset.mem_union_right
        dsimp only [cut];rw [active];exact segmentMem (by dsimp only [band] at close ⊢;omega)
      · apply main (inRow range);apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨(e,t),entry,segmentMem (by dsimp only [band] at close ⊢;omega)⟩

theorem paintBalls (R:Routes E L) (D emax r:ℕ) (one:1≤D) (ends:ℕ→Finset (E×Fin L))
    (small:∀i,(ends i).card≤emax)
    (incident:∀i e (j:Fin L),(i=R.first e ∧ j.val=0) ∨ (i=R.last e ∧ j.val+1=L)→(e,j)∈ends i)
    (G:SimpleGraph V) (tag:V→Named E L)
    (edges:∀x y,G.Adj x y →tag x≠tag y → allowed R (band D) (tag x) (tag y))
    (F:Finset E) (now:Option E) (k:ℕ) (A:Finset V) (mem:A∈parts (paint R F now k ∘ tag)):
    (ball (red G (parts (paint R F now k ∘ tag))) A r).ncard≤budget r D emax:=by
  apply count G (paint R F now k ∘ tag) (paintEdge R D now k) _ r _ (paintCover R D now k ends emax r incident small) A mem
  intro x y adj diff
  exact paintedStep R D now k one F _ _ (edges x y adj (fun h=>diff (congrArg (paint R F now k) h)))

end Counts


end Lax552819Proofs.RadiusLabels
