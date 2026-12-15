import Lax552819.GridStrips
import Mathlib.Tactic

namespace Lax552819Proofs.GridStrips
open Lax552819.GridStrips Lax552819.ContractionStages

theorem partition_parts {U X : Type} [Fintype U] [DecidableEq U] [DecidableEq X] (f : U→X) : Partition (parts f) := by
  classical
  have self (u : U) : u∈bag f u := by simp [bag]
  refine ⟨?_,?_,fun u => ⟨bag f u,Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩,self _⟩⟩
  · rintro _ ha; obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha; exact ⟨u,self u⟩
  · rintro _ _ ha hb ne
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha; obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hb
    apply Finset.disjoint_left.mpr
    intro w hu hv
    have eq : f u = f v := (Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hv).2
    exact ne (by ext z; simp [bag,eq])

theorem byColor {U A B : Type} [Fintype U] [DecidableEq U] [DecidableEq A] [DecidableEq B]
    (f : U→A) (g : U→B) (sub : ∀ u v, f u=f v → g u=g v) : Refines (parts f) (parts g) := by
  intro A hA; obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hA
  exact ⟨bag g v,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩,fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub u v (Finset.mem_filter.mp hu).2⟩⟩

end Lax552819Proofs.GridStrips
