import Lax552819Proofs.Restriction
import Mathlib.Tactic

namespace Lax552819Proofs.PositivePath
open Lax552819.Widths Lax228581.TwinWidth

abbrev P4 : Graph := ⟨4,by decide,{
  Adj := fun i j => i.val+1=j.val ∨ j.val+1=i.val
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun i h => by rcases h with h|h <;> omega⟩ }⟩

theorem positive_path : 0 < optimum .twin P4 := by
  classical
  obtain ⟨s⟩ := Lax552819Proofs.Conversion.optimal_partition P4
  have len : 0 < s.stepCount := by
    by_contra! bad
    have fin := s.ends
    rw [Nat.eq_zero_of_le_zero bad,s.starts] at fin
    have four : (Finset.univ.image (fun v : Fin 4 => ({v} : Finset (Fin 4)))).card = 4 := by decide
    change (Finset.univ.image (fun v : Fin 4 => ({v} : Finset (Fin 4)))).card ≤ 1 at fin
    omega
  obtain ⟨A,hA,B,hB,ne,step⟩ := s.step_merges 0 len
  rw [s.starts] at hA hB
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hB
  have diff : a ≠ b := fun e => ne (e ▸ rfl)
  have test : ∀ i j : Fin 4, i ≠ j → ∃ z : Fin 4, z ≠ i ∧ z ≠ j ∧
      ¬((i.val+1=z.val ∨ z.val+1=i.val) ↔ (j.val+1=z.val ∨ z.val+1=j.val)) := by decide
  obtain ⟨z,za,zb,mixed⟩ := test a b diff
  let T : Finset (Fin 4) := {a} ∪ {b}
  have hT : T ∈ s.partition 1 := by rw [step]; exact Finset.mem_insert_self _ _
  have hz : ({z} : Finset (Fin 4)) ∈ s.partition 1 := by
    rw [step,s.starts]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_erase.mpr
    refine ⟨by simpa using zb,Finset.mem_erase.mpr ⟨by simpa using za,?_⟩⟩
    exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩
  have az : a ∈ T := by simp [T]
  have bz : b ∈ T := by simp [T]
  have red : ({z} : Finset (Fin 4)) ∈ {C | C ∈ s.partition 1 ∧ C ≠ T ∧ ¬ Homogeneous P4.edges T C} := by
    refine ⟨hz,fun eq => za.symm (Finset.mem_singleton.mp (eq ▸ az)),?_⟩
    rintro (all|none)
    · exact mixed (iff_of_true (all a az z (by simp)) (all b bz z (by simp)))
    · exact mixed (iff_of_false (none a az z (by simp)) (none b bz z (by simp)))
  have pos : 0 < redDegree P4.edges (s.partition 1) T :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,red⟩
  exact pos.trans_le (s.redDegree_le 1 len hT)


end Lax552819Proofs.PositivePath
