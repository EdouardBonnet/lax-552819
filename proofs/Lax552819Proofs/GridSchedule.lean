import Lax552819.SATGrid
import Lax552819.GridSpatial
import Lax552819Proofs.GridFinish
import Lax228581Proofs.Main
import Mathlib.Tactic

set_option synthInstance.maxSize 1024
namespace Lax552819Proofs.GridSchedule

open Lax552819.Widths Lax552819.GridPhysical Lax552819.GridInstance Lax552819.GridNormal Lax552819.GridReduction
open Lax552819.SATGrid Lax552819.GridStrips Lax552819.ContractionStages
open Lax228581.TwinWidth Lax429075.Satisfiability Lax434930.PolynomialTime

private theorem bigger {V : Type} [DecidableEq V] {G : SimpleGraph V} {b d : ℕ} (le : b≤d) {P Q : Blocks V}
    (h : Relation.ReflTransGen (Step G b) P Q) : Relation.ReflTransGen (Step G d) P Q := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail ⟨step.1,fun A hA => (step.2 A hA).trans le⟩

private theorem countKeys {V T : Type} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T] (f : V → T) :
    (parts f).card ≤ Fintype.card T := by
  classical
  let fiber (t : T) := Finset.univ.filter (fun v => f v=t)
  apply (Finset.card_le_card (t:=Finset.univ.image fiber) ?_).trans (Finset.card_image_le.trans (by simp))
  intro A hA
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hA
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (f v))

private theorem sizes (A t₀ : ℕ) (hA : 0<A) (x : Word) :
    nvars x≤6*2^(scale A t₀ x) ∧ nclauses x≤8*2^(scale A t₀ x) := by
  have e := Nat.le_pow_clog (by decide : 1<2) (size x)
  have s : Nat.clog 2 (size x) ≤ scale A t₀ x :=
    (Nat.le_mul_of_pos_left _ hA).trans (le_max_right ..)
  have lim := e.trans (Nat.pow_le_pow_right (by decide : 0<2) s)
  have leng : x.length+1 ≤ size x := le_max_right ..
  unfold nvars nclauses; omega

private theorem finish_cost (t n m : ℕ) (nle : n≤6*2^t) (mle : m≤8*2^t) :
    2*Lax552819.GridLate.cost (height t) n m+1 ≤ (128*Fintype.card Lax552819.GridLate.Shape+8)*allowance t := by
  let X := 2^t
  have pos : 0<X := by dsimp [X]; positivity
  have nn : n+1 ≤ 7*X := by change n≤6*X at nle; omega
  have mm : m+1 ≤ 9*X := by change m≤8*X at mle; omega
  have square : X*X≤height t := by
    dsimp [X,height]; rw [←Nat.mul_pow]; exact Nat.pow_le_pow_left (by decide) _
  have prod : (n+1)*(m+1)≤63*height t := calc
    _ ≤ (7*X)*(9*X) := Nat.mul_le_mul nn mm
    _ = 63*(X*X) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ square
  let S := Fintype.card Lax552819.GridLate.Shape
  have hpos : 0<height t := by unfold height; positivity
  have ale : height t ≤ allowance t := by unfold height allowance; omega
  have c := Nat.mul_le_mul_left S (show height t+(n+1)*(m+1)≤64*height t by omega)
  have b := Nat.mul_le_mul_left (128*S+8) ale
  change 2*(S*(height t+(n+1)*(m+1)))+1 ≤ _
  change _ ≤ (128*S+8)*allowance t
  nlinarith

private theorem forward_cost (t n m : ℕ) (ht : 0<t) (hn : n≤6*2^t) (hm : m≤8*2^t) :
    let H := height t
    let K := 4*(24*t)
    2*(Lax552819.GridGateStates.gateBudget H n m K (4^t)+H*K^8+8*K+3*H)+1 ≤ 256*allowance t := by
  intro H K
  have xh : 2^t≤H := Nat.pow_le_pow_left (by decide) _
  have h0 : 0<H := by dsimp [H,height];positivity
  have k0 : 0<K := by dsimp [K];omega
  have k8 : K≤K^8 := by simpa only [pow_one] using Nat.pow_le_pow_right k0 (by decide : 1≤8)
  have square : 2^t*(4^t)^2=H := by
    dsimp [H,height]; rw [pow_two,←Nat.mul_pow,←Nat.mul_pow]
  have px : m*(4^t)^2≤8*H := calc
    _ ≤ (8*2^t)*(4^t)^2 := Nat.mul_le_mul_right _ hm
    _ = _ := by rw [Nat.mul_assoc,square]
  have total : 2*H+3*n+m+10≤38*H := by omega
  have ord := Nat.mul_le_mul total k8
  have cls := Nat.mul_le_mul px k8
  have less := Nat.mul_le_mul h0 k8
  have a1 : H+H*K^8 ≤ allowance t := by
    have eq : K=codeLength t := by unfold codeLength;dsimp [K];omega
    rw [eq];unfold allowance;exact Nat.le_add_right _ _
  unfold Lax552819.GridGateStates.gateBudget
  nlinarith [Nat.mul_le_mul_left 256 a1]

/--
---
conclusion: Lax552819.SATGrid.middle
---
Compose the tile contraction, the return through the unchosen gates and the last two coordinate changes. In the dyadic instance the number of variable-clause labels and the sum of all clause triple costs fit the radix allowance, uniformly in the formula and the satisfying assignment.
-/
theorem middle : ∃ c : ℕ, ∀ t : ℕ, ∀ ht : 0<t, ∀ n m : ℕ, n≤6*2^t → m≤8*2^t →
    ∀ F : Lax552819.GridCircuit.Formula n m, (∀ z, Function.Injective (F.variableAt z)) →
    ∀ (a : Fin n→Bool) (skip : Fin m→Fin 3), (∀ z,F.sign z (skip z)=a (F.variableAt z (skip z))) →
    let hH : 0 < height t := by unfold height; positivity
    Relation.ReflTransGen (Step (native (q:=64^t) hH (by omega : 0<24*t) (codesAt t) F) (c*allowance t))
      (parts (Lax552819.GridGateWorld.joint (by omega : 0<24*t) (codesAt t) a skip (Lax552819.GridGateStates.triggered a)))
      (parts (Lax552819.GridLate.color hH)) := by
  let S := Fintype.card Lax552819.GridLate.Shape
  let R := Fintype.card Lax552819.GridSpatial.Role
  let c := 512+2*R+128*S
  refine ⟨c,?_⟩
  intro t ht n m hn hm F _ a skip ok hH
  let H := height t
  let K := 4*(24*t)
  let X := 2^t
  have xpos : 0<X := by dsimp [X];positivity
  have hp : 0<H := hH
  have kp : 0<K := by dsimp [K];omega
  have hk : 0<24*t := by omega
  have xh : X≤H := Nat.pow_le_pow_left (by decide) _
  have hx : H+(H*K^8)≤allowance t := by
    have id : K=codeLength t := by unfold codeLength;dsimp [K];omega
    rw [id];exact Nat.le_add_right _ _
  have pk : K≤K^8 := by simpa only [pow_one] using Nat.pow_le_pow_right kp (by decide : 1≤8)
  have one : 1≤H*K^8 := Nat.mul_pos hp (pow_pos kp 8)
  have limX : X*X≤H := by dsimp [X,H,height];rw [←Nat.mul_pow];exact Nat.pow_le_pow_left (by decide) _
  have nn : n+1≤7*X := by change n≤6*X at hn;omega
  have mm : m+1≤9*X := by change m≤8*X at hm;omega
  have prod : (n+1)*(m+1) ≤ 63*H := calc
    _ ≤ (7*X)*(9*X) := Nat.mul_le_mul nn mm
    _ = 63*(X*X) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ limX
  have pool : K^8*Lax552819.GridLate.cost H n m ≤ 64*S*(H*K^8) := calc
    _ = (S*K^8)*(H+(n+1)*(m+1)) := by unfold Lax552819.GridLate.cost;dsimp [S];ring
    _ ≤ (S*K^8)*(64*H) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have leH : H*K^8≤allowance t := by omega
  have le1 : 1≤allowance t := by omega
  have gateCap := forward_cost t n m ht hn hm
  change 2*(Lax552819.GridGateStates.gateBudget H n m K (4^t)+H*K^8+8*K+3*H)+1≤256*allowance t at gateCap
  have dim : H+n≤7*H := by change n≤6*X at hn;omega
  have external : (H+n)*K^8≤7*(H*K^8) := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (K^8) dim
  have smallK : K≤H*K^8 := pk.trans (Nat.le_mul_of_pos_left _ hp)
  have spatial : 2*Lax552819.GridSpatial.budget H n m K (4^t)+1≤c*allowance t := by
    unfold Lax552819.GridSpatial.budget
    change 2*(_+(H+n)*K^8+9*K+R*(K^8*H))+1≤(512+2*R+128*S)*allowance t
    rw [Nat.mul_comm (K^8) H]
    nlinarith [Nat.mul_le_mul_left R leH,Nat.zero_le (S*allowance t)]
  have coarse : 2*(K^8*Lax552819.GridLate.cost H n m)+1≤c*allowance t := by
    dsimp [c]
    nlinarith [Nat.mul_le_mul_left (64*S) leH,Nat.zero_le (R*allowance t)]
  exact ((bigger spatial (Lax552819.GridSpatial.tiles hH hk (codesAt t) F a skip ok)).trans
    (bigger spatial (Lax552819.GridSpatial.return_pass hH hk (codesAt t) F a skip ok))).trans
    (bigger coarse (Lax552819.GridSpatial.coarse hH hk (codesAt t) F a))

/--
---
conclusion: Lax552819.SATGrid.satisfying
---
Read an assignment of the normalized formula. Start with its chosen strips and segment parts. Group the selected gates up to the output and marker leaves. The tile folds and the return through the unchosen gates lead to the coarse coordinate keys. Fold the remaining base digits and finish by arbitrary merges of the label blocks. Their number and the cost of the fold fit the dyadic allowance because the normalized dimensions are linear in $2^t$. Relabel the sequence by the same numbering as the graph writer.
-/
theorem satisfying : ∃ c : ℕ, ∀ A : ℕ, 0<A → ∀ t₀ : ℕ, ∀ h₀ : 0<t₀, ∀ x : Word,
    x ∈ SAT →
    let t := scale A t₀ x
    optimum .twin (output A t₀ h₀ x) ≤ c*(32^t+32^t*(codeLength t)^8+(4^t)^2*codeLength t) := by
  classical
  obtain ⟨c,middle⟩ := Lax552819.SATGrid.middle
  let cap := max c (128*Fintype.card Lax552819.GridLate.Shape+256)
  refine ⟨cap,?_⟩
  intro A hA t₀ h₀ x yes t
  have ht : 0<t := h₀.trans_le (le_max_left ..)
  have hH : 0<height t := by unfold height; positivity
  have hk : 0<24*t := by omega
  obtain ⟨assn,sat⟩ := (Lax552819.GridNormal.correct x).mp yes
  obtain ⟨hn,hm⟩ := sizes A t₀ hA x
  let F := normalized x
  let C := codesAt t
  let G := native (q:=64^t) hH hk C F
  let d := cap*allowance t
  have allowanceH : height t ≤ allowance t := by unfold height allowance; omega
  have eight : 8≤cap := (by omega : 8≤128*Fintype.card Lax552819.GridLate.Shape+256).trans (le_max_right ..)
  have cap1 : 6*height t+1 ≤ d := calc
    _ ≤ 8*height t := by omega
    _ ≤ d := Nat.mul_le_mul eight allowanceH
  have cap2 : c*allowance t≤d := Nat.mul_le_mul_right _ (le_max_left ..)
  have cap3 : 2*Lax552819.GridLate.cost (height t) (nvars x) (nclauses x)+1 ≤ d :=
    (finish_cost t _ _ hn hm).trans (Nat.mul_le_mul_right _ ((by omega : 128*Fintype.card Lax552819.GridLate.Shape+8 ≤ 128*Fintype.card Lax552819.GridLate.Shape+256).trans (le_max_right ..)))
  have first := bigger cap1 (Lax552819.GridBundles.initial assn hH hk C F)
  choose skip witness using sat
  have ok (z) := (witness z).symm
  have fwCap := (forward_cost t _ _ ht hn hm).trans (Nat.mul_le_mul_right _ ((by omega : 256≤128*Fintype.card Lax552819.GridLate.Shape+256).trans (le_max_right c _)))
  have forward := bigger fwCap (Lax552819.GridGateWorld.forward hH hk C F assn skip ok)
  have centre := bigger cap2 (middle t ht _ _ hn hm F (Lax552819.GridNormal.distinct x) assn skip ok)
  have late := bigger cap3 (Lax552819.GridLate.fold hH hk C F)
  have full := ((first.trans forward).trans centre).trans late
  let last := parts (@Lax552819.GridLate.tag (height t) (64^t) (nvars x) (nclauses x))
  have num : last.card ≤ Lax552819.GridLate.cost (height t) (nvars x) (nclauses x) := by
    have count := countKeys (@Lax552819.GridLate.tag (height t) (64^t) (nvars x) (nclauses x))
    simp only [Lax552819.GridLate.Label,Fintype.card_prod,Fintype.card_option,Fintype.card_fin] at count
    apply count.trans
    unfold Lax552819.GridLate.cost
    nlinarith [Nat.zero_le (Fintype.card Lax552819.GridLate.Shape * height t)]
  obtain ⟨Q,rest,one⟩ := Lax552819Proofs.GridFinish.drain G d last (num.trans (by omega))
  obtain ⟨seq⟩ := Lax552819Proofs.Restriction.of_chain (full.trans rest) one
  let e := (vertices (height t) (64^t) (nvars x) (nclauses x)).equiv
  let iso := (SimpleGraph.Iso.comap e.symm G).symm
  exact Nat.sInf_le (s:={b | HasTwinWidthAtMost (output A t₀ h₀ x).edges b})
    (by exact ⟨Lax228581Proofs.Main.mapIsoPartitionSequence iso seq⟩)

end Lax552819Proofs.GridSchedule
