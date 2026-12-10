import Lax552819.PortCircuit
import Lax552819Proofs.PortEvents
import Lax552819Proofs.Conversion
import Mathlib.Tactic

namespace Lax552819Proofs.PortCircuit

open Lax552819.Widths Lax552819.PortCircuit Lax552819.ProjectionGames Lax552819.PortEvents
open Lax552819.PortFormulas Lax552819.PortCatalog Lax552819.Precedence
open Lax185574.PartialGraphs Lax185574.ConstructionSequences Lax185574.ConstructionWidth

variable {G : Graph} {m q : ℕ}
private def Touched (s : Construction G) (k : Fin s.val.length) (A : Signal G m q) :=
  ∃ i, Collision s k (A i)

private theorem later (s : Construction G) {i j : Fin s.val.length} (le : i ≤ j)
    {T : Type} {v : T → Fin G.n} (hit : Collision s i v) : Collision s j v := by
  obtain ⟨a,b,ne,h⟩ := hit
  refine ⟨a,b,ne,?_⟩
  have mono (l : ℕ) (il : i.val ≤ l) (hl : l<s.val.length) : s.val[l].color (v a) = s.val[l].color (v b) := by
    induction l, il using Nat.le_induction with
    | base => exact h
    | succ l _ ih =>
      have e := ih (by omega)
      obtain ⟨P,Q,⟨_,eq⟩|eq|eq⟩ := s.property.choose_spec.2.1 l hl
      · simp only [eq,merge,e]
      · simpa only [eq,resolvePos] using e
      · simpa only [eq,resolveNeg] using e
  exact mono j.val le j.isLt

private theorem feed (s : Construction G) (nq : 2*constructionWidth 1 s.val+1<q)
    (nb : 2*constructionWidth 1 s.val+1<2^m) {A B : Signal G m q} (edge : Feeds A B)
    {k : Fin s.val.length} (hit : Touched s k B) : ∃ j<k, Touched s j A := by
  obtain ⟨t,h⟩ := hit
  obtain ⟨c,tar,src⟩ := edge t
  obtain ⟨i,j,lt,p⟩ := Lax552819.PortEvents.input_before c s nq nb k (tar ▸ h)
  exact ⟨j,lt,i,src i ▸ p⟩

private theorem path (s : Construction G) (nq : 2*constructionWidth 1 s.val+1<q)
    (nb : 2*constructionWidth 1 s.val+1<2^m) {A B : Signal G m q}
    (edges : Relation.TransGen Feeds A B) {k : Fin s.val.length} (hit : Touched s k B) :
    ∃ j<k, Touched s j A := by
  induction edges generalizing k with
  | single edge => exact feed s nq nb edge hit
  | tail walk edge ih =>
    obtain ⟨i,ik,t⟩ := feed s nq nb edge hit
    obtain ⟨j,ji,h⟩ := ih t
    exact ⟨j,ji.trans ik,h⟩

private theorem raw_before {l h : ℕ} {v : RawVariable G m q l h} {b : Fin l} {A : Signal G m q}
    (link : RawLink v b A) (s : Construction G) (nb : 2*constructionWidth 1 s.val+1 < 2^m)
    {k : Fin s.val.length} (hit : Touched s k A) : ∃ j<k, ∃ t, Collision s j (v.bank b t) := by
  obtain ⟨i,u,z,ne,same⟩ := hit
  wlog lt : u<z generalizing u z
  · exact this z u ne.symm same.symm (lt_of_le_of_ne (le_of_not_gt lt) ne.symm)
  let t := link.group i z
  have inj : Function.Injective (v.bank b t) := by
    intro a c eq; simpa [RawVariable.bank,v.site.injective.eq_iff] using eq
  obtain ⟨j,jk,p⟩ := Lax552819Proofs.PortEvents.distinguishers_before s k
    (fun eq => ne (link.injective i eq)) same (v.bank b t) inj (fun w => by
      refine ⟨link.separate i u z w,link.separate i z z w,?_⟩
      dsimp [t]; rw [link.threshold,link.threshold]; simp [not_le.mpr lt])
    (by simpa [Bits] using nb)
  exact ⟨j,jk,t,p⟩

private theorem circuit {A : Type} {src : A → Signal G m q} {F : Formula m A} {B : Signal G m q}
    (tree : Realizes src F B) (s : Construction G) (nq : 2*constructionWidth 1 s.val+1<q)
    (nb : 2*constructionWidth 1 s.val+1<2^m) {cap : Fin s.val.length} (W : A → Prop)
    (start : ∀ a (j : Fin s.val.length), j≤cap → Touched s j (src a) → W a)
    {k : Fin s.val.length} (le : k≤cap) (hit : Touched s k B) : Weak W F := by
  induction tree generalizing k with
  | leaf a B way =>
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp way with eq|edges
    · exact start a k le (eq ▸ hit)
    · obtain ⟨j,jk,h⟩ := path s nq nb edges hit
      exact start a j (jk.le.trans le) h
  | gate f children pins B sub ways inside ih =>
    obtain ⟨i,ik,t,p⟩ := feed s nq nb inside hit
    obtain ⟨j,ji,h⟩ := path s nq nb (ways t) (k:=i) ⟨t,p⟩
    exact ⟨t,ih t (ji.le.trans (ik.le.trans le)) h⟩

private theorem snapshot (s : Construction G) (F : Signal G m q) (one : 0<m) (two : 1<q)
    (inj : ∀ i, Function.Injective (F i)) :
    ∃ (k l : Fin s.val.length), l.val=k.val+1 ∧ Touched s l F ∧ ∀ j≤k, ¬Touched s j F := by
  classical
  obtain ⟨nz,init,_,ends,_⟩ := s.property
  have pos := List.length_pos_iff.mpr nz
  let P (k : ℕ) := ∃ h : k < s.val.length, Touched s ⟨k,h⟩ F
  have ex : ∃ k, P k := by
    refine ⟨s.val.length-1,by omega,⟨0,one⟩,⟨0,by omega⟩,⟨1,two⟩,by simp,?_⟩
    rw [← List.getLast_eq_getElem nz]
    apply ends
  obtain ⟨inrange,touch⟩ := Nat.find_spec ex
  have positive : 0 < Nat.find ex := by
    by_contra! early
    have zero : Nat.find ex=0 := by omega
    obtain ⟨j,a,b,ne,same⟩ := touch
    change s.val[Nat.find ex].color (F j a) = s.val[Nat.find ex].color (F j b) at same
    simp only [zero,← List.head_eq_getElem nz] at same
    exact ne (inj j (init.2.2 same))
  refine ⟨⟨Nat.find ex-1,by omega⟩,⟨Nat.find ex,inrange⟩,by simp; omega,touch,?_⟩
  intro j hj h
  exact Nat.find_min ex (by change j.val ≤ Nat.find ex-1 at hj; omega : j.val<Nat.find ex) ⟨j.isLt,h⟩

/--
---
conclusion: Lax552819.PortCircuit.decode
---
At the last state before any output port collides, the paths to every private guard exclude guard collisions. Each finite test root feeds the output. Trace its collision through each internal connection, then through one child, until a raw threshold supplies a selected bank. Monotonicity puts all these collisions in one snapshot. The coordinate bound controls each selected list and the finite test family suffices to decode local witnesses.
-/
theorem decode {G : Graph} {g : Game} {m q L D : ℕ} (w : Wiring G g m q L) (hm : 2 ≤ m)
    (nq : 2*D+1 < q) (nb : 2*D+1 < 2^m) (capacity : m*D ≤ L) (small : optimum (.merge 1) G ≤ D) :
    Lax552819.LocalTests.HasLocalWitnesses g m L := by
  classical
  obtain ⟨s,opt⟩ := Lax552819Proofs.Conversion.optimal_construction G 1
  have width := opt.le.trans small
  have qlarge : 2*constructionWidth 1 s.val+1<q := by omega
  have blarge : 2*constructionWidth 1 s.val+1<2^m := by omega
  obtain ⟨k,l,succ,hit,first⟩ := snapshot s w.output (by omega) (by omega) w.distinct
  let W : Lax552819.LocalTests.Selections g L := fun x f => Finset.univ.filter (fun b => ∃ j,Collision s k ((w.raw x f).bank b j))
  have chosen (x f b) : b∈W x f ↔ ∃ j,Collision s k ((w.raw x f).bank b j) := by simp [W]
  apply Lax552819.PortFormulas.decode hm W
  · intro x f
    apply (Lax552819.PortEvents.selected_bound (w.raw x f) s k (by omega) ?_ (W x f) (fun b h => (chosen x f b).mp h)).trans
      ((Nat.mul_le_mul_left m width).trans capacity)
    intro b collision
    obtain ⟨i,ik,t⟩ := path s qlarge blarge (w.guardPath x f b) (k:=k) ⟨⟨0,by omega⟩,collision⟩
    exact first i ik.le t
  · intro y E size incident
    obtain ⟨nonempty,tests⟩ := w.tests y E size incident
    have mem (t) : t ∈ tuples g E ↔ Compatible g E t := by simp [tuples]
    obtain ⟨t,ht⟩ := nonempty
    refine ⟨⟨t,(mem t).mp ht⟩,?_⟩
    intro F good
    apply Lax552819.PortCatalog.sufficient hm (tuples g E) Carries (Selected W) ⟨t,ht⟩ _ F
      (fun a ha => good a ((mem a).mp ha))
    intro B accepts
    obtain ⟨root,tree,trace⟩ := tests B accepts
    obtain ⟨j,jl,rootHit⟩ := path s qlarge blarge trace hit
    have jk : j ≤ k := by change j.val < l.val at jl; change j.val ≤ k.val; omega
    refine circuit tree s qlarge blarge (Selected W) ?_ jk rootHit
    intro a i cap touched
    obtain ⟨j,ji,bank,merged⟩ := raw_before (w.rawLink a.1.val a.2.1 a.2.2) s blarge touched
    exact (chosen _ _ _).mpr ⟨bank,later s (ji.le.trans cap) merged⟩

end Lax552819Proofs.PortCircuit
