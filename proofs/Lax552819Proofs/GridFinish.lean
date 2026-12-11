import Lax552819.GridFinish
import Lax552819Proofs.Restriction
import Mathlib.Tactic

namespace Lax552819Proofs.GridFinish

open Lax552819.Widths Lax552819.GridFinish Lax228581.TwinWidth Lax552819Proofs.Restriction

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem red_cap (G : SimpleGraph V) (P : Finset (Finset V)) (A : Finset V) :
    redDegree G P A ≤ P.card := by
  classical
  unfold redDegree
  have sub : {B | B ∈ P ∧ B ≠ A ∧ ¬Homogeneous G A B} ⊆ (P : Set _) := fun _ h => h.1
  simpa using Set.ncard_le_ncard sub P.finite_toSet

private abbrev Steps (G : SimpleGraph V) (d : ℕ) := Relation.ReflTransGen
  (fun P Q => Merges P Q ∧ Bounded G d Q)

theorem drain (G : SimpleGraph V) (d : ℕ) (P : Finset (Finset V)) (small : P.card ≤ d) :
    ∃ Q, Steps G d P Q ∧ Q.card ≤ 1 := by
  classical
  by_cases endP : P.card ≤ 1
  · exact ⟨P,.refl,endP⟩
  obtain ⟨A,ha,B,hb,ne⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  let Q := insert (A ∪ B) ((P.erase A).erase B)
  have less : Q.card < P.card := by
    have h₁ := Finset.card_erase_add_one ha
    have h₂ := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ne.symm,hb⟩ : B ∈ P.erase A)
    have h₃ := Finset.card_insert_le (A ∪ B) ((P.erase A).erase B)
    dsimp [Q]; omega
  obtain ⟨T,run,tiny⟩ := drain G d Q (less.le.trans small)
  exact ⟨T,(Relation.ReflTransGen.single ⟨⟨A,ha,B,hb,ne,rfl⟩,
    fun B _ => (red_cap G Q B).trans (less.le.trans small)⟩).trans run,tiny⟩
termination_by P.card

/--
---
conclusion: Lax552819.GridFinish.finish
---
After the explicit prefix has at most $d$ blocks, merge arbitrary pairs.
Each step strictly decreases the number of blocks. No red degree can
exceed the number remaining. Joining the two sequences therefore
preserves the width bound.
-/
theorem finish {G : Graph} {d : ℕ} (p : Prefix G d) (small : (p.parts p.length).card ≤ d) :
    optimum .twin G ≤ d := by
  have path (i : ℕ) (hi : i ≤ p.length) : Steps G.edges d (singletonPartition _) (p.parts i) := by
    induction i with
    | zero => rw [p.starts]
    | succ i ih => exact (ih (by omega)).tail ⟨p.merges i (by omega),p.red _ hi⟩
  obtain ⟨Q,h,last⟩ := drain G.edges d _ small
  exact Nat.sInf_le (s := {v | HasTwinWidthAtMost G.edges v}) (of_chain ((path _ le_rfl).trans h) last)

/--
---
conclusion: Lax552819.GridFinish.core_size
---
At the dyadic scale $M\le 2^t$, even a residual core of order
$O(M(1+\log(2M)))$ fits within $O(32^t)$ parts. Bound the logarithm by
$2M$ and compare $M^2$ to $4^t$.
-/
theorem core_size {M t : ℕ} (positive : 0 < M) (size : M ≤ 2^t) :
    M*(1 + Nat.clog 2 (2*M)) ≤ 3*32^t := by
  have lg : Nat.clog 2 (2*M) ≤ 2*M := Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide) (n := 2*M)).le
  have m2 := Nat.pow_le_pow_left size 2
  have pow : (2^t)^2 ≤ 32^t := by
    rw [← pow_mul,Nat.mul_comm t 2,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  calc
    _ ≤ M*(1+2*M) := Nat.mul_le_mul_left _ (Nat.add_le_add_left lg 1)
    _ ≤ 3*M^2 := by nlinarith [Nat.mul_le_mul_left M (show 1 ≤ M by omega)]
    _ ≤ _ := Nat.mul_le_mul_left _ (m2.trans pow)

end Lax552819Proofs.GridFinish
