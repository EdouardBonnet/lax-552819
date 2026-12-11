import Lax552819.GridStrips
import Lax552819Proofs.GridStrips
import Mathlib.Tactic

namespace Lax552819Proofs.ContractionInterfaces

open Lax552819.GridStrips Lax552819.ContractionStages

def sample {U V A B : Type} (R : U→V→Prop) (f : U→A) (g : V→B) (u : U) (b : B) : Prop :=
  ∃ x y, f x=f u ∧ g y=b ∧ R x y

def varies {U V A B : Type} (R : U→V→Prop) (f : U→A) (g : V→B) (u : U) : Set B :=
  {b | sample R f g u b ∧ sample (fun x y => ¬R x y) f g u b}

def combine {V X Y A B : Type} (e : V ≃ X ⊕ Y) (f : X→A) (g : Y→B) (v : V) :=
  Sum.map f g (e v)

end Lax552819Proofs.ContractionInterfaces

namespace Lax552819Proofs.ContractionInterfaces

open Lax552819.GridStrips Lax552819.ContractionStages

theorem count {V A B : Type} [Fintype V] [DecidableEq V] [DecidableEq A] [DecidableEq B]
    (G : SimpleGraph V) (f : V→A) (g : V→B) (u : V) :
    (mixed G (bag f u) (parts g)).ncard = (varies G.Adj f g u).ncard := by
  classical
  let atKey (b : B) := Finset.univ.filter (fun y => g y=b)
  have same : mixed G (bag f u) (parts g) = atKey '' varies G.Adj f g u := by
    ext Z
    constructor
    · rintro ⟨inside,bad⟩
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp inside
      have pos : ∃ x∈bag f u, ∃ y∈bag g v,G.Adj x y := by
        by_contra! no; exact bad (.inr no)
      have neg : ∃ x∈bag f u, ∃ y∈bag g v,¬G.Adj x y := by
        by_contra! no; exact bad (.inl no)
      obtain ⟨x,hx,y,hy,e⟩ := pos
      obtain ⟨a,ha,b,hb,n⟩ := neg
      exact ⟨g v,⟨⟨x,y,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2,e⟩,
        ⟨a,b,(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2,n⟩⟩,rfl⟩
    · rintro ⟨b,⟨⟨x,y,cx,cy,yes⟩,a,v,ca,cv,no⟩,rfl⟩
      refine ⟨Finset.mem_image.mpr ⟨y,Finset.mem_univ _,by simp [bag,atKey,cy]⟩,?_⟩
      rintro (all|none)
      · exact no (all a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ca⟩) v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,cv⟩))
      · exact none x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,cx⟩) y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,cy⟩) yes
  rw [same]
  apply Set.InjOn.ncard_image
  rintro a ⟨⟨x,y,_,cy,_⟩,_⟩ b _ eq
  have mem : y∈atKey a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,cy⟩
  exact cy.symm.trans (Finset.mem_filter.mp (eq ▸ mem : y ∈ atKey b)).2

private theorem left_pre {V X Y A B : Type} (e : V≃X⊕Y) (f : X→A) (g : Y→B) (v : V) (a : A) :
    combine e f g v=.inl a ↔ ∃ x,v=e.symm (.inl x) ∧ f x=a := by
  cases h : e v with
  | inl x =>
    have eq := e.injective (h.trans (e.apply_symm_apply _).symm)
    constructor
    · intro yes; exact ⟨x,eq,by simpa [combine,h] using yes⟩
    · rintro ⟨z,rfl,hz⟩; simp [combine,hz]
  | inr y =>
    constructor
    · simp [combine,h]
    · rintro ⟨x,rfl,_⟩; simp at h

private theorem right_pre {V X Y A B : Type} (e : V≃X⊕Y) (f : X→A) (g : Y→B) (v : V) (b : B) :
    combine e f g v=.inr b ↔ ∃ y,v=e.symm (.inr y) ∧ g y=b := by
  cases h : e v with
  | inr y =>
    have eq := e.injective (h.trans (e.apply_symm_apply _).symm)
    constructor
    · intro yes; exact ⟨y,eq,by simpa [combine,h] using yes⟩
    · rintro ⟨z,rfl,hz⟩; simp [combine,hz]
  | inl x =>
    constructor
    · simp [combine,h]
    · rintro ⟨y,rfl,_⟩; simp at h

private theorem rows {U V X F A B : Type} (R : U→V→Prop) (inj : X→U) (classU : U→A) (classX : X→F)
    (col : V→B) (rel : ∀ u x, classU u=classU (inj x) ↔ ∃ y,u=inj y ∧ classX y=classX x) (x : X) :
    varies R classU col (inj x) = varies (fun y v => R (inj y) v) classX col x := by
  have lift (S : U→V→Prop) (b : B) :
      sample S classU col (inj x) b ↔ sample (fun y v => S (inj y) v) classX col x b := by
    constructor
    · rintro ⟨u,v,same,c,e⟩; obtain ⟨y,rfl,id⟩ := (rel u x).mp same
      exact ⟨y,v,id,c,e⟩
    · rintro ⟨y,v,id,c,e⟩; exact ⟨inj y,v,(rel _ x).mpr ⟨y,rfl,id⟩,c,e⟩
  ext b; exact and_congr (lift R b) (lift (fun u v => ¬R u v) b)

theorem left {U V X Y A B T : Type} (R : U→V→Prop) (e : U≃X⊕Y) (a : X→A) (b : Y→B) (t : V→T) (x : X) :
    varies R (combine e a b) t (e.symm (.inl x)) = varies (fun g v => R (e.symm (.inl g)) v) a t x := by
  apply rows R (fun v => e.symm (.inl v)) (combine e a b) a t _ x
  intro u x
  simpa [combine] using left_pre e a b u (a x)

theorem right {U V X Y A B T : Type} (R : U→V→Prop) (e : U≃X⊕Y) (a : X→A) (b : Y→B) (t : V→T) (y : Y) :
    varies R (combine e a b) t (e.symm (.inr y)) = varies (fun g v => R (e.symm (.inr g)) v) b t y := by
  apply rows R (fun v => e.symm (.inr v)) (combine e a b) b t _ y
  intro u y
  simpa [combine] using right_pre e a b u (b y)

theorem split {U V X Y A B T : Type} [Finite X] [Finite Y]
    (R : U→V→Prop) (t : U→T) (e : V≃X⊕Y) (a : X→A) (b : Y→B) (u : U) :
    (varies R t (combine e a b) u).ncard ≤
    (varies (fun v x => R v (e.symm (.inl x))) t a u).ncard +
    (varies (fun v y => R v (e.symm (.inr y))) t b u).ncard := by
  let L := varies (fun v x => R v (e.symm (.inl x))) t a u
  let K := varies (fun v y => R v (e.symm (.inr y))) t b u
  have finL : L.Finite := (Set.finite_range a).subset (fun z h => by obtain ⟨_,x,_,eq,_⟩:=h.1; exact ⟨x,eq⟩)
  have finK : K.Finite := (Set.finite_range b).subset (fun z h => by obtain ⟨_,y,_,eq,_⟩:=h.1; exact ⟨y,eq⟩)
  have sub : varies R t (combine e a b) u ⊆ Sum.inl '' L ∪ Sum.inr '' K := by
    rintro (v|v) ⟨⟨x,w,cx,cw,yes⟩,z,w',cz,cw',no⟩
    · obtain ⟨s,rfl,cs⟩ := (left_pre e a b w v).mp cw
      obtain ⟨s',rfl,cs'⟩ := (left_pre e a b w' v).mp cw'
      exact .inl ⟨v,⟨⟨x,s,cx,cs,yes⟩,z,s',cz,cs',no⟩,rfl⟩
    · obtain ⟨s,rfl,cs⟩ := (right_pre e a b w v).mp cw
      obtain ⟨s',rfl,cs'⟩ := (right_pre e a b w' v).mp cw'
      exact .inr ⟨v,⟨⟨x,s,cx,cs,yes⟩,z,s',cz,cs',no⟩,rfl⟩
  exact (Set.ncard_le_ncard sub ((finL.image _).union (finK.image _))).trans ((Set.ncard_union_le (Sum.inl '' L) (Sum.inr '' K)).trans
    (Nat.add_le_add (Set.ncard_image_le finL) (Set.ncard_image_le finK)))

end Lax552819Proofs.ContractionInterfaces
