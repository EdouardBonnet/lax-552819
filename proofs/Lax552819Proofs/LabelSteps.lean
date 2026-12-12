import Lax552819.LabelSteps
import Lax552819Proofs.ContractionStages
import Mathlib.Tactic

namespace Lax552819Proofs.LabelSteps
open Lax552819 Lax552819.LabelSteps
open ContractionStages Lax228581.TwinWidth GridStrips
variable {V K : Type} [Fintype V] [DecidableEq V] [DecidableEq K] (key : V→K)

theorem fiber_mem {v : V} {a : K} : v∈fiber key a ↔ key v=a := by simp [fiber]

theorem in_parts {a : K} (v : V) (h : key v=a) : fiber key a∈parts key := by
  exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,congrArg (fiber key) h⟩

private theorem equal_keys {T : Type} [DecidableEq T] (g : V→T)
    (h : ∀x y,key x=key y ↔ g x=g y) : parts key=parts g := by
  apply Finset.image_congr
  intro v _
  ext z
  simp [bag,h]

private theorem join_bag (a b : K) (v : V) :
    bag (changeKey a b ∘ key) v =
    if key v=a ∨ key v=b then fiber key a ∪ fiber key b else bag key v := by
  classical
  ext u
  simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply]
  split_ifs with on
  · rw [Finset.mem_union,fiber_mem,fiber_mem]
    rcases on with h|h <;> rw [h] <;> simp [changeKey] <;> tauto
  · simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and]
    obtain ⟨nea,neb⟩:=not_or.mp on
    by_cases ua : key u=a
    · simp [changeKey,ua,nea,neb,Ne.symm nea,Ne.symm neb]
    · simp [changeKey,ua,nea]

abbrev Checked {V:Type} [DecidableEq V] (G:SimpleGraph V) (d:ℕ) (test:Blocks V→Prop):Blocks V→Blocks V→Prop:=
  Relation.ReflTransGen (fun S T=>Step G d S T ∧ test T)

theorem moveChecked (G : SimpleGraph V) (a b : K) (d : ℕ)
    (test : Blocks V→Prop) (mark : test (parts (changeKey a b ∘ key)))
    (checked : ∀Z∈parts (changeKey a b ∘ key),redDegree G (parts (changeKey a b ∘ key)) Z≤d) :
    Checked G d test (parts key) (parts (changeKey a b ∘ key)) := by
  classical
  by_cases same : a=b
  · subst b;have eq : changeKey a a ∘ key=key := by funext x;by_cases h : key x=a <;> simp [changeKey,h]
    rw [eq]
  by_cases left : ∃x,key x=a
  · by_cases right : ∃x,key x=b
    · obtain ⟨x,hx⟩:=left
      obtain ⟨y,hy⟩:=right
      let A:=fiber key a
      let B:=fiber key b
      have neq : A≠B := by
        intro eq
        have inside : x∈B:=eq ▸ (fiber_mem key).mpr hx
        exact same (hx.symm.trans ((fiber_mem key).mp inside))
      have ax := in_parts key x hx
      have bx := in_parts key y hy
      apply Relation.ReflTransGen.single
      refine ⟨⟨⟨A,ax,B,bx,neq,?_⟩,checked⟩,mark⟩
      ext Z
      constructor
      · intro h
        obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp h
        rw [join_bag]
        split_ifs with h
        · exact Finset.mem_insert_self ..
        · apply Finset.mem_insert_of_mem
          have old : bag key u∈parts key := Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩
          have self : u∈bag key u := by simp [bag]
          have diff {v : K} (e : bag key u=fiber key v) : key u=v := (fiber_mem key).mp (e ▸ self)
          exact Finset.mem_erase.mpr ⟨fun e=>h (.inr (diff e)),Finset.mem_erase.mpr ⟨fun e=>h (.inl (diff e)),old⟩⟩
      · intro z
        rcases Finset.mem_insert.mp z with rfl|rest
        · exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,by rw [join_bag];simp [hx,A,B]⟩
        · obtain ⟨nb,ha⟩:=Finset.mem_erase.mp rest
          obtain ⟨na,hZ⟩:=Finset.mem_erase.mp ha
          obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hZ
          have off : ¬(key u=a ∨ key u=b) := by
            rintro (eq|eq)
            · exact na (congrArg (fiber key) eq)
            · exact nb (congrArg (fiber key) eq)
          exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,by rw [join_bag,if_neg off]⟩
    · have eq := equal_keys key (changeKey a b ∘ key) (by
        intro x y
        have nx : key x≠b:=fun h=>right ⟨x,h⟩
        have ny : key y≠b:=fun h=>right ⟨y,h⟩
        simp only [Function.comp_apply,changeKey]
        split_ifs <;> grind)
      rw [eq]
  · have eq : changeKey a b ∘ key=key := by
      funext x
      simp [changeKey,show key x≠a from fun h=>left ⟨x,h⟩]
    rw [eq]

/--
---
conclusion: Lax552819.LabelSteps.move
---
Test whether either color class is empty. With two nonempty distinct classes the new partition replaces exactly these classes by their union.
-/
theorem move (G : SimpleGraph V) (a b : K) (d : ℕ)
    (checked : ∀Z∈parts (changeKey a b ∘ key),redDegree G (parts (changeKey a b ∘ key)) Z≤d) :
    Relation.ReflTransGen (Step G d) (parts key) (parts (changeKey a b ∘ key)) := by
  exact Relation.ReflTransGen.mono (fun _ _ h=>h.1) _ _
    (moveChecked key G a b d (fun _=>True) trivial checked)

/--
---
conclusion: Lax552819.LabelSteps.degree
---
Each mixed neighbor contains a vertex adjacent to the given class. Its color belongs to the chosen finite cover, and a color identifies a unique block.
-/
theorem degree (G : SimpleGraph V) (C : Finset V) (hC : C∈parts key) (limit : ℕ)
    (contacts : ∀ k,∃ T : Finset K,T.card≤limit ∧
      ∀x y,key x=k → G.Adj x y → key y≠k → key y∈T) :
    redDegree G (parts key) C≤limit := by
  classical
  obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hC
  obtain ⟨T,cap,cover⟩:=contacts (key v)
  let Z := {D | D∈parts key ∧ D≠bag key v ∧ ¬Homogeneous G (bag key v) D}
  have subset : Z⊆(T.image (fiber key) : Set (Finset V)) := by
    rintro D ⟨hd,ne,bad⟩
    obtain ⟨w,_,rfl⟩:=Finset.mem_image.mp hd
    obtain ⟨x,hx,y,hy,edge⟩:=Lax552819Proofs.ContractionStages.touches G bad
    have ey: key y=key w := (fiber_mem key).mp hy
    have notsame : key y≠key v := fun eq=>ne (congrArg (fiber key) (ey.symm.trans eq))
    exact Finset.mem_image.mpr ⟨key y,cover x y ((fiber_mem key).mp hx) edge notsame,congrArg (fiber key) ey⟩
  have count:=Set.ncard_le_ncard subset
  rw [Set.ncard_coe_finset] at count
  exact count.trans (Finset.card_image_le.trans cap)

end Lax552819Proofs.LabelSteps
