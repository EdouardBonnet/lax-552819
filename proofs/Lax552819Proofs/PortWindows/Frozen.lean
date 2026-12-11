import Lax552819.PortWindows
import Lax552819Proofs.RelayCompression.Sites

namespace Lax552819Proofs.FrozenSweep
open Lax552819 ContractionStages GridStrips Lax228581.TwinWidth
variable {V I K J : Type} [Fintype V] [DecidableEq V] [DecidableEq I] [DecidableEq K] [DecidableEq J]
abbrev label (held : V→Option I) (key : V→K) := Lax552819.PortWindows.heldLabel held key
def active (held : V→Option I) (s : Finset V) := s.filter (fun a=>held a=none)
def cell (held : V→Option I) (i : I) := Finset.univ.filter (fun a=>held a=some i)
theorem cutActive (held : V→Option I) (key : V→K) (x : V) (free : held x=none) :
    bag (label held key) x=active held (bag key x):=by
  ext y;cases eq:held y <;> simp [bag,label,Lax552819.PortWindows.heldLabel,active,eq,free]
theorem cutHeld (held : V→Option I) (key : V→K) (x : V) {i : I} (inside : held x=some i) :
    bag (label held key) x=cell held i:=by
  ext y;cases eq:held y <;> simp [bag,label,Lax552819.PortWindows.heldLabel,cell,eq,inside]

variable (H G : SimpleGraph V) (held : V→Option I) (fine : V→K) (coarse : V→J)
private theorem inherited (agree : ∀x y,held x=none → held y=none → (H.Adj x y ↔ G.Adj x y))
    {C D : Finset V} (mixed : ¬Homogeneous H (active held C) (active held D)) : ¬Homogeneous G C D:=by
  rintro (all|none)
  · apply mixed;left;intro x hx y hy
    exact (agree x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2).mpr
      (all x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
  · apply mixed;right;intro x hx y hy e
    exact none x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      ((agree x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2).mp e)

theorem sweep (same : ∀x y,fine x=fine y → coarse x=coarse y)
    (agree : ∀x y,held x=none → held y=none → (H.Adj x y ↔ G.Adj x y))
    (d : ℕ) (budget : J→Finset I)
    (boundary : ∀x y i,held x=none → held y=some i → H.Adj x y → i∈budget (coarse x))
    (live : ∀x,held x=none → (mixed G (bag coarse x) (parts fine) ∪ mixed G (bag coarse x) (parts coarse)).ncard+
      (budget (coarse x)).card+1≤d)
    (frozen : ∀i,(mixed H (cell held i) (parts (label held fine)) ∪ mixed H (cell held i) (parts (label held coarse))).ncard+1≤d) :
    ∀extra:Blocks V→Prop,
      (∀S,Partition S → Refines S (parts (label held coarse)) →
        (∃E,∀B∈S,B∈parts (label held fine) ∨ B∈parts (label held coarse) ∨ B=E) → extra S) →
      Relation.ReflTransGen (fun S T=>Step H d S T ∧ extra T) (parts (label held fine)) (parts (label held coarse)):=by
  classical
  apply ContractionStages.tracked H _ _ d (GridStrips.partition_parts _) (GridStrips.partition_parts _)
  · intro C hc
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hc
    refine ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ x),?_⟩
    intro y hy
    apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩
    have origin:label held fine y=label held fine x:=(Finset.mem_filter.mp hy).2
    cases ey:held y <;> cases ex:held x <;> simp [label,Lax552819.PortWindows.heldLabel,ey,ex] at origin ⊢ <;> first | assumption | exact same y x origin
  intro C hc
  obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hc
  cases ex:held x with
  | some i=>rw [cutHeld held coarse x ex];exact frozen i
  | none=>
    rw [cutActive held coarse x ex]
    let M:=mixed G (bag coarse x) (parts fine) ∪ mixed G (bag coarse x) (parts coarse)
    let F:=(budget (coarse x)).image (cell held)
    have one {T : Type} [DecidableEq T] (k : V→T) {B : Finset V}
        (h : B∈mixed H (active held (bag coarse x)) (parts (label held k))) :
        B∈active held '' mixed G (bag coarse x) (parts k) ∨ B∈F:=by
      obtain ⟨y,_,rfl⟩:=Finset.mem_image.mp h.1
      cases ey:held y with
      | none=>
        have eq:=cutActive held k y ey
        refine .inl ⟨bag k y,⟨Finset.mem_image_of_mem _ (Finset.mem_univ y),?_⟩,eq.symm⟩
        exact inherited H G held agree (eq ▸ h.2)
      | some i=>
        have eq:=cutHeld held k y ey
        obtain ⟨u,hu,v,hv,adj⟩:=ContractionStages.touches H h.2
        have co:coarse u=coarse x:=(Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
        have inside:v∈cell held i:=eq ▸ hv
        have color:held v=some i:=(Finset.mem_filter.mp inside).2
        have touch:=boundary u v i (Finset.mem_filter.mp hu).2 color adj
        exact .inr (Finset.mem_image.mpr ⟨i,co ▸ touch,eq.symm⟩)
    have sub : mixed H (active held (bag coarse x)) (parts (label held fine)) ∪
        mixed H (active held (bag coarse x)) (parts (label held coarse)) ⊆ active held '' M ∪ (F:Set (Finset V)):=by
      rintro B (h|h)
      · rcases one fine h with ⟨S,m,e⟩|yes
        · exact .inl ⟨S,.inl m,e⟩
        · exact .inr yes
      · rcases one coarse h with ⟨S,m,e⟩|yes
        · exact .inl ⟨S,.inr m,e⟩
        · exact .inr yes
    have n:=(Set.ncard_le_ncard sub).trans (Set.ncard_union_le ..)
    rw [Set.ncard_coe_finset] at n
    have a:(active held '' M).ncard≤M.ncard:=Set.ncard_image_le
    have b:F.card≤(budget (coarse x)).card:=Finset.card_image_le
    have c:=live x ex
    change M.ncard+_+1≤d at c
    omega

end Lax552819Proofs.FrozenSweep
