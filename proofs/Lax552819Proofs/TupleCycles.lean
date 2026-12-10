import Lax552819.TupleCycles
import Mathlib.Tactic

namespace Lax552819Proofs.TupleCycles

open Lax552819.TupleCycles

/--
---
conclusion: Lax552819.TupleCycles.coverage
---
In each complete period, a tuple misses all eight differing-coordinate
sets only if every coordinate is one of at most $3k$ bad values. At most
$(3k)^8$ of the $(4k)^8$ tuples miss. Inject one copy of the remaining
tuples for each complete period into the interval indices. The incomplete
last period costs fewer than $(4k)^8$ indices.
-/
theorem coverage (k g : ℕ) (hk : 0 < k) (order : Fin ((4*k)^8) ≃ Tuple (4*k))
    (J : Fin 8 → Finset (Fin (4*k))) (quarter : ∀ e, k ≤ (J e).card) :
    58975*g ≤ 65536*(Finset.univ.filter (fun i : Fin g =>
      ∃ e, cycle (Nat.mul_pos (by decide) hk) order i.val e ∈ J e)).card + 58975*(4*k)^8 := by
  classical
  let T := (4*k)^8
  let complete := g/T
  let good := Finset.univ.filter (fun u : Tuple (4*k) => ∃ e, u e ∈ J e)
  let bad := Fintype.piFinset (fun e => (J e)ᶜ)
  have complement : goodᶜ = bad := by ext u; simp [good,bad,Fintype.mem_piFinset]
  have bound (e : Fin 8) : (J e)ᶜ.card ≤ 3*k := by
    rw [Finset.card_compl,Fintype.card_fin]; have := quarter e; omega
  have few : bad.card ≤ (3*k)^8 := by
    rw [show bad.card = ∏ e, (J e)ᶜ.card from Fintype.card_piFinset _]
    simpa using (Finset.prod_le_prod' (s := Finset.univ) (fun e _ => bound e))
  have tot : bad.card + good.card = T := by
    rw [← complement,Finset.card_compl_add_card]; simp [T]
  have many : 58975*k^8 ≤ good.card := by
    simp only [T,mul_pow] at tot few; norm_num at tot few; omega
  let selected := Finset.univ.filter (fun i : Fin g =>
    ∃ e, cycle (Nat.mul_pos (by decide) hk) order i.val e ∈ J e)
  let slot (z : Fin complete × good) : Fin g :=
    (finProdFinEquiv (z.1,order.symm z.2.val)).castLE (Nat.div_mul_le_self g T)
  have recover (z : Fin complete × good) :
      cycle (Nat.mul_pos (by decide) hk) order (slot z).val = z.2.val := by
    unfold cycle
    apply order.eq_symm_apply.mp
    apply Fin.ext
    change ((order.symm z.2.val).val + T*z.1.val) % T = (order.symm z.2.val).val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (order.symm z.2.val).isLt]
  have inj : Function.Injective slot := by
    intro a b h
    have p : finProdFinEquiv (a.1,order.symm a.2.val) = finProdFinEquiv (b.1,order.symm b.2.val) :=
      Fin.ext (congrArg (fun z : Fin g => z.val) h)
    have eq := finProdFinEquiv.injective p
    exact Prod.ext (congrArg (Prod.fst : Fin complete × Fin T → Fin complete) eq)
      (Subtype.ext (order.symm.injective (congrArg (Prod.snd : Fin complete × Fin T → Fin T) eq)))
  have sub : Finset.univ.image slot ⊆ selected := by
    intro i hi
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(recover z).symm ▸ (Finset.mem_filter.mp z.2.property).2⟩
  have cnt := Finset.card_le_card sub
  simp only [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_coe] at cnt
  have sz : complete*(58975*k^8) ≤ selected.card := (Nat.mul_le_mul_left _ many).trans cnt
  have tpos : 0 < T := by dsimp [T]; positivity
  have rem := Nat.mod_lt g tpos
  have total := Nat.div_add_mod g T
  have covered : g ≤ complete*T+T := by dsimp [complete]; rw [Nat.mul_comm (g/T) T]; omega
  calc
    58975*g ≤ 58975*(complete*T+T) := Nat.mul_le_mul_left _ covered
    _ = 65536*(complete*(58975*k^8))+58975*T := by dsimp [T]; ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left 65536 sz) _

end Lax552819Proofs.TupleCycles
