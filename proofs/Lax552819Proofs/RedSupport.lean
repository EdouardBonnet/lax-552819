import Lax552819.RedSupport
import Mathlib.Tactic

namespace Lax552819Proofs.RedSupport
open Lax552819 Lax552819.RedSupport ContractionStages Lax228581.TwinWidth

/--
---
conclusion: Lax552819.RedSupport.confined
---
A walk starting on a red edge preserves the owner of each successive vertex. All of its vertices lie in the same finite set. An isolated starting vertex reaches only itself.
-/
theorem confined {U X : Type} [DecidableEq U] (H : SimpleGraph U) (tag : U→Option X) (cells : X→Finset U)
    (d : ℕ) (size : ∀x,(cells x).card≤d)
    (cover : ∀a b,H.Adj a b → ∃x,tag a=some x ∧ tag b=some x ∧ a∈cells x ∧ b∈cells x) (a : U) :
    {b | H.Reachable a b}.ncard≤max d 1 := by
  classical
  by_cases neighbor : ∃u,H.Adj a u
  · obtain ⟨u,edge⟩:=neighbor
    obtain ⟨x,own,_,start,_⟩:=cover a u edge
    have inside {p v : U} (w : H.Walk p v) (hp : tag p=some x) (mem : p∈cells x) : v∈cells x := by
      induction w with
      | nil=>exact mem
      | @cons p q v e w ih=>
        obtain ⟨y,yp,yq,_,cq⟩:=cover p q e
        have eq:=Option.some.inj (yp.symm.trans hp)
        subst y
        exact ih yq cq
    have sub : {b | H.Reachable a b}⊆(cells x : Set U):= fun _ ⟨w⟩=>inside w own start
    exact (Set.ncard_le_ncard sub (cells x).finite_toSet).trans (by simpa using (size x).trans (le_max_left d 1))
  · have sub : {b | H.Reachable a b}⊆{a} := by
      intro b h;obtain ⟨w⟩:=h
      cases w with
      | nil=>rfl
      | cons e _=>exact (neighbor ⟨_,e⟩).elim
    exact (Set.ncard_le_ncard sub).trans (by simp)

theorem edge_mixed {V : Type} {G : SimpleGraph V} {P : Blocks V} {a b : Finset V}
    (edge : (red G P).Adj a b) : a∈P ∧ b∈P ∧ ¬Homogeneous G a b := by
  rcases edge.2 with e|e
  · exact e
  · refine ⟨e.2.1,e.1,fun h=>e.2.2 ?_⟩
    rcases h with yes|no
    · exact .inl fun x hx y hy=>(yes y hy x hx).symm
    · exact .inr fun x hx y hy ex=>no y hy x hx ex.symm

theorem enlarge {V : Type} {G : SimpleGraph V} {a b c e : Finset V} (ac : a⊆c) (be : b⊆e)
    (bad : ¬Homogeneous G a b) : ¬Homogeneous G c e := by
  rintro (all|none)
  · exact bad (.inl fun x hx y hy=>all _ (ac hx) _ (be hy))
  · exact bad (.inr fun x hx y hy=>none _ (ac hx) _ (be hy))

theorem within {V X : Type} [DecidableEq V] (G : SimpleGraph V) (P : Blocks V) (part : Partition P)
    (own : V→Option X) (cells : X→Finset (Finset V)) (d : ℕ) (size : ∀x,(cells x).card≤d)
    (each : ∀A∈P,∀B∈P,¬Homogeneous G A B →
      ∃x,(∀u∈A,own u=some x) ∧ (∀u∈B,own u=some x) ∧ A∈cells x ∧ B∈cells x) :
    Components G P (max d 1) := by
  classical
  let tag (A : Finset V) := if mem : A.Nonempty then own mem.choose else none
  have tagged {A : Finset V} (hA : A∈P) {x : X} (all : ∀u∈A,own u=some x) : tag A=some x := by
    have mem:=part.1 hA
    simp only [tag,dif_pos mem]
    exact all _ mem.choose_spec
  intro a _
  apply confined _ tag cells d size
  intro A B edge
  obtain ⟨hA,hB,bad⟩:=edge_mixed edge
  obtain ⟨x,ax,bx,ma,mb⟩:=each A hA B hB bad
  exact ⟨x,tagged hA ax,tagged hB bx,ma,mb⟩


/--
---
conclusion: Lax552819.RedSupport.ball
---
Every walk witnessing membership in a radius-$r$ ball also witnesses membership in the red component of its center.
-/
theorem ball {V : Type} [Fintype V] (G : SimpleGraph V) (P : Blocks V) (d r : ℕ)
    (h : Components G P d) (A : Finset V) (ha : A∈P) :
    {B | ∃w : (red G P).Walk A B,w.length≤r}.ncard≤d := by
  have sub : {B | ∃w : (red G P).Walk A B,w.length≤r}⊆{B | (red G P).Reachable A B} :=
    fun _ ⟨w,_⟩=>⟨w⟩
  exact (Set.ncard_le_ncard sub).trans (h A ha)

end Lax552819Proofs.RedSupport
