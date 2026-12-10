import Lax552819.GridInstance
import Lax552819Proofs.Conversion
import Mathlib.Tactic

namespace Lax552819Proofs.GridInstance

open Lax552819.Widths Lax552819.GridPhysical Lax552819.GridCodes Lax552819.GridCircuit Lax552819.GridReduction Lax552819.GridInstance
open Lax228581.TwinWidth

private theorem pair_dist {I : ℕ} (l : List (Cube I)) (s q : ℕ) (len : l.length = q)
    (pairs : l.Pairwise (fun a b => s < hammingDist a b)) (a b : Fin q) (ne : a ≠ b) :
    s ≤ hammingDist (l[a.val]'(len ▸ a.isLt)) (l[b.val]'(len ▸ b.isLt)) := by
  have p := List.pairwise_iff_getElem.mp pairs
  rcases lt_or_gt_of_ne ne with ab | ba
  · exact (p _ _ _ _ ab).le
  · rw [hammingDist_comm]; exact (p _ _ _ _ ba).le

private theorem reindex {a b : ℕ} (eq : b=a) (f g : Cube a) :
    hammingDist (fun i : Fin b => f ⟨i.val,eq ▸ i.isLt⟩) (fun i : Fin b => g ⟨i.val,eq ▸ i.isLt⟩) =
      hammingDist f g := by subst b; rfl

/--
---
conclusion: Lax552819.GridInstance.codes
---
Read the rows of the greedy code in order. The first $4^t$ rows distinguish the partial labels. Base-$4^t$ digits give the three clause coordinates, and base-$96t$ digits give the eight-coordinate cycle.
-/
theorem codes (t : ℕ) (ht : 0<t) :
    ∃ C : Codes (24*t) (4^t) (64^t), C.full = table ∧
      (∀ a, C.partialCode a = table (smallIx a)) ∧ C.triple = (tripleIx t).toEmbedding ∧
      C.order = finFunctionFinEquiv.symm := by
  obtain ⟨len,pairs⟩ := Lax552819.GridCodes.distance t ht
  have hi (a : Fin (64^t)) : a.val < (words t).length := by rw [len]; exact a.isLt
  have spec (a : Fin (64^t)) : codeIx a = (words t)[a.val]'(hi a) := by
    simp [codeIx,List.getElem?_eq_getElem (hi a)]
  have sep (a b : Fin (64^t)) (ne : a ≠ b) : 24*t ≤ hammingDist (table a) (table b) := by
    unfold table
    rw [reindex (show 4*(24*t) = 96*t by omega),spec,spec]
    exact pair_dist _ _ _ len pairs a b ne
  have inj : Function.Injective (fun a : Fin (4^t) => table (smallIx a)) := by
    intro a b eq
    by_contra ne
    have ab : smallIx a ≠ smallIx b := fun h => ne (Fin.ext (congrArg (Fin.val (n := 64^t)) h))
    have bound := sep _ _ ab
    dsimp only at eq; rw [eq,hammingDist_self] at bound; omega
  exact ⟨codeFrame t sep inj,rfl,fun _ => rfl,rfl,rfl⟩

/--
---
conclusion: Lax552819.GridInstance.order_bound
---
Count the gate, cell, marker and segment constructors using disjoint sums and products. There are $7ns^2$ marker gates, $24ns$ tests and aggregation gates, and $m+1$ exterior gates. Each gate has $q$ states. The remaining vertices contribute $2ns^2+2nsg$.
-/
theorem order_bound (H q n m : ℕ) (hH : 0 < H) (hq : 0 < q) :
    (vertices H q n m).size ≤ 40*(n+m+1)*q*(side H)^2 := by
  let s := side H
  let g := groups H
  have hs : 1 ≤ s := by change 0 < H*H*H; positivity
  have hg : g ≤ s := by change g ≤ g*H; exact Nat.le_mul_of_pos_right g hH
  change (n*(2*(s*8))+(n*(2*(4*s))+(m+(1+n*(7*(s*s))))))*q+
    (n*(s*s)+(n*(s*s)+n*(2*(s*g)))) ≤ 40*(n+m+1)*q*s^2
  have g1 := Nat.mul_le_mul_left (n*2*s) hg
  have sq : s ≤ s^2 := by simpa [sq] using Nat.le_mul_of_pos_right s hs
  have one : 1 ≤ s^2 := hs.trans sq
  have n1 := Nat.mul_le_mul_left (n*q) sq
  have m1 := Nat.mul_le_mul_left (m*q) one
  have q1 := Nat.mul_le_mul_left q one
  have lift := Nat.mul_le_mul_left (n*s^2) hq
  nlinarith only [g1,n1,m1,q1,lift]

/--
---
conclusion: Lax552819.GridInstance.sound
---
Use an optimal contraction of the numbered graph. The line and marker incidences and all prerequisite paths have been proved for its adjacency relation. Substituting the dyadic parameters into the circuit soundness theorem produces the required marked cells.
-/
theorem sound {n m t : ℕ} (ht : 0<t) (F : Formula n m) (distinct : ∀ c, Function.Injective (F.variableAt c))
    (C : Codes (24*t) (4^t) (64^t))
    (size : threshold t+3 ≤ 64^t/codeLength t) (cov : covered t)
    (unsat : ¬∃ a, Satisfies F a) :
    let e := (vertices (height t) (64^t) n m).equiv
    let G := graph (H := height t) (by unfold height; positivity) (by omega : 0<24*t)
      (by positivity : 0<64^t) C.tables F e
    optimum .twin G ≤ threshold t → Nonempty (Marking (32768^t) (threshold t)) := by
  intro e G opt
  obtain ⟨seq⟩ := Lax552819Proofs.Conversion.optimal_partition G
  let s : PartitionSequence G.edges (threshold t) := { seq with
    redDegree_le := fun i hi B hb => (seq.redDegree_le i hi hb).trans opt }
  have pos : 0<height t := by unfold height; positivity
  obtain ⟨w⟩ := Lax552819.GridPhysical.wired pos (by omega) (by positivity) C F e distinct
  have g : groups (height t) = 1024^t := by unfold groups height; rw [← Nat.mul_pow]
  have side : groups (height t)*(height t) = 32768^t := by rw [g]; unfold height; rw [← Nat.mul_pow]
  have k : 4*(24*t) = codeLength t := by unfold codeLength; omega
  rw [←side]
  apply Lax552819.GridCircuit.negative w s
  · rwa [k]
  · simpa only [g,k,covered] using cov
  · exact unsat

end Lax552819Proofs.GridInstance
