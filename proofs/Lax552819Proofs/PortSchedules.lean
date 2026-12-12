import Lax552819.PortClock
import Lax552819.PortPositive
import Lax552819.PortSchedules
import Lax552819.CertificateConversion
import Lax552819Proofs.UnionTwin
import Mathlib.Tactic

set_option synthInstance.maxSize 1024
namespace Lax552819Proofs.PortSchedules
open Lax552819 Lax552819.Widths Lax552819.ProjectionGames Lax552819.PortSchedules Lax552819.PortConstruction
open Lax434930.PolynomialTime

/--
---
conclusion: Lax552819.PortSchedules.sound
---
If a test is impossible, the fixed negative graph has radius-1 width above the threshold. Otherwise the explicitly numbered formula forest provides all local witnesses from any sequence meeting the threshold.
-/
theorem sound {g : Game} {m : ℕ} (hm : 3≤m) (s : Layout g m) :
    optimum (.merge 1) (output hm s) ≤2^(m-2) → LocalTests.HasLocalWitnesses g m (labelBound m) := by
  classical
  by_cases possible : PortAssembly.Possible g m
  · simpa only [output,if_pos possible] using PortAssembly.sound hm s.order s.length s.numbering possible
  · intro small
    have big := (negative_spec m hm).2.1
    exact False.elim (big.not_ge (by simpa only [output,if_neg possible,negative] using small))

open Lax185574.ConstructionWidth
open Lax552819Proofs.DisjointUnion (measure tighten)

/-- The geometric sum counts walks of length up to the radius. -/
private theorem geom_le (d r : ℕ) : ∑ j ∈ Finset.range (r+1),d^j ≤ (d+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ',pow_succ (d+1)]
    simp only [pow_succ',pow_zero,←Finset.mul_sum]
    have h := Nat.mul_le_mul_left d ih
    have hp : 1≤(d+1)^r := Nat.one_le_pow _ _ (by omega)
    nlinarith

private theorem coarse_cap {m c d : ℕ} (r : ℕ) (hm : 0<m) (hc : c≤m) (bound : d≤c*m*2^m) :
    (∑ j ∈ Finset.range (r+1),d^j)+1 ≤ 2^((4*r+1)*m) := by
  let u : ℕ := 2^m
  have mU : m≤u := (Nat.lt_two_pow_self (n:=m)).le
  have two : 2≤u := Nat.pow_le_pow_right (n:=2) (by decide) (show 1≤m from hm)
  have de : d≤u^3 := bound.trans (by
    exact (Nat.mul_le_mul_right u (Nat.mul_le_mul (hc.trans mU) mU)).trans_eq (by ring))
  have dn : d+1 ≤ 2^(4*m) := by
    rw [Nat.mul_comm 4,pow_mul]
    change d+1≤u^4
    have pos : 1≤u^3 := Nat.one_le_pow _ _ (by omega)
    calc d+1 ≤u^3+1 := by omega
         _ ≤ u^3*2 := by omega
         _ ≤ u^3*u := Nat.mul_le_mul_left _ two
         _ = _ := by ring
  have hard := (geom_le d r).trans (Nat.pow_le_pow_left dn r)
  have p : 1≤((2:ℕ)^(4*m))^r := Nat.one_le_pow _ _ (Nat.two_pow_pos _)
  calc _ ≤ (2^(4*m))^r+1 := Nat.add_le_add_right hard 1
       _ ≤ (2^(4*m))^r*2 := by omega
       _ = 2^((4*m)*r+1) := by rw [pow_succ,←pow_mul]
       _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

/--
---
conclusion: Lax552819.PortSchedules.contractions
---
Use the verified polynomial-time coarse family for every game. On a perfect game the sharp sequence is on exactly the same numbered graph. Taking the maximum of the two absolute constants gives the common width parameter.
-/
theorem contractions : ∃ c m₀ : ℕ, 0<c ∧ ∀ r : ℕ, 0<r → ∃ a : ℕ, 0<a ∧
    ∀ m ≥ m₀, ∀ hm : 3≤m, ∀ (games : Word→Game) (alphabet : ℕ), Algorithms.Poly id Game.bits games →
    (∀x,(games x).leftAlphabet≤alphabet ∧ (games x).rightAlphabet≤alphabet) →
    ∃ (layout : ∀ x,Layout (games x) m) (s : Contractions games m r c a), ∀ x,s.family.graph x=output hm (layout x) := by
  obtain ⟨c,m₀,_,positive⟩:=Lax552819.PortPositive.perfect
  refine ⟨max 32 c,m₀,by omega,?_⟩
  intro r hr
  obtain ⟨a,ha,make⟩:=positive r hr
  refine ⟨a,ha,?_⟩
  intro m hm hm₃ games A writer limits
  obtain ⟨cat⟩:=ForestOrder.catalogues_exist m A
  let : ForestOrder.Catalogues m A:=cat
  let left x:=(limits x).1
  let right x:=(limits x).2
  let layout x:=PortNumber.layout hm₃ (left x) (right x) r
  obtain ⟨f,graph,coarse⟩:=Lax552819.PortClock.coarse_family hm₃ left right r writer
  refine ⟨layout,⟨f,fun x=>(coarse x).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left ..))),?_⟩,graph⟩
  intro x yes
  rw [graph x]
  obtain ⟨d,s,bound,balls⟩:=make m hm hm₃ A (games x) (left x) (right x) yes
  exact ⟨d,s,bound.trans (Nat.add_le_add_left (le_max_right ..) _),balls⟩

/-- Convert a contraction family at the specified radius on exactly the same graphs. -/
theorem convertAt {games : Word→Game} {m r c a : ℕ} (hm₃ : 3≤m) (hc : c≤m) (z : Contractions games m r c a) :
    ∃ s : Schedules games m r (c+2) (a+1) (4*r+1), ∀x,s.twin.graph x=z.family.graph x := by
  obtain ⟨one,same,converted⟩:=Lax552819.CertificateConversion.family z.family
  let many : Algorithms.Family (.merge r) := {
    graph := one.graph
    sequence := one.sequence
    writeGraph := one.writeGraph
    writeSequence := one.writeSequence
    writeQuery := one.writeQuery }
  let cap (x : Word) := contractionWidth (z.family.sequence x).2
  have grow (x : Word) : cap x+2 ≤ (c+2)*m*2^m := by
    have coarse : cap x≤c*m*2^m := z.coarse x
    have extra : 1≤m*2^m := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2];omega
  have balls (x : Word) (k : ℕ) : RedBallBound (z.family.sequence x).2 k (∑ j ∈ Finset.range (k+1),(cap x)^j) :=
    Widths.degree_balls (tighten (z.family.sequence x).2) k
  refine ⟨⟨z.family,one,many,same,same,fun x=>(Nat.le_add_right _ _).trans (grow x),?_,?_,?_,?_⟩,fun _=>rfl⟩
  · intro x
    have low := converted x 1 _ (balls x 1)
    apply le_trans _ (grow x)
    change constructionWidth 1 (one.sequence x).val ≤cap x+2
    simp [Finset.sum_range_succ] at low
    omega
  · intro x
    exact (converted x r _ (balls x r)).trans (coarse_cap r (by omega) hc (z.coarse x))
  · intro x yes
    obtain ⟨d,s,dx,_⟩:=z.perfect x yes
    exact (Widths.optimum_le_width _ .twin ⟨d,s⟩).trans ((measure s).trans (by omega))
  · intro x yes
    obtain ⟨_,s,_,balls⟩:=z.perfect x yes
    obtain ⟨h,low⟩:=Widths.binary_radius s balls
    exact (Widths.optimum_le_width _ (.merge r) h).trans (low.trans (by rw [Nat.add_mul];simp;omega))

/--
---
conclusion: Lax552819.PortSchedules.build
---
Convert the supplied contraction into one polynomially written binary construction and use it at every radius. A coarse red degree $d$ bounds a radius-$r$ red ball by $1+d+\cdots+d^r$. On a perfect labeling use its sharper red-ball estimate before conversion. The additive 1 and the radius-$1$ additive 2 are absorbed in the constants.
-/
theorem build : ∃ c m₀ : ℕ, 0<c ∧ ∀ r : ℕ, 0<r → ∃ a b : ℕ, 0<a ∧ 0<b ∧
    ∀ m ≥ m₀, ∀ hm : 3≤m, ∀ (games : Word→Game) (alphabet : ℕ), Algorithms.Poly id Game.bits games →
    (∀x,(games x).leftAlphabet≤alphabet ∧ (games x).rightAlphabet≤alphabet) →
    ∃ (layout : ∀ x,Layout (games x) m) (s : Schedules games m r c a b), ∀ x,s.twin.graph x=output hm (layout x) := by
  obtain ⟨c,m₀,_,all⟩:=Lax552819.PortSchedules.contractions
  refine ⟨c+2,max c m₀,by omega,?_⟩
  intro r hr
  obtain ⟨a,_,make⟩:=all r hr
  refine ⟨a+1,4*r+1,by omega,by omega,?_⟩
  intro m hm hm₃ games alphabet poly sizes
  obtain ⟨layout,z,output_eq⟩:=make m ((le_max_right ..).trans hm) hm₃ games alphabet poly sizes
  obtain ⟨s,same⟩:=convertAt hm₃ ((le_max_left ..).trans hm) z
  exact ⟨layout,s,fun x=>(same x).trans (output_eq x)⟩

/--
---
conclusion: Lax552819.PortConstruction.construct
---
Use the certificate families for the prescribed physical graph and extend their record with the proved decoding implication. Increase the lower cutoff on the number of bits to 3 to cover the fixed negative branch.
-/
theorem construct : ∃ c m₀ : ℕ, 0 < c ∧ ∀ r : ℕ, 0 < r → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
  ∀ m ≥ m₀, ∀ (games : Word → Game) (alphabet : ℕ), Algorithms.Poly id Game.bits games →
    (∀ x, (games x).leftAlphabet ≤ alphabet ∧ (games x).rightAlphabet ≤ alphabet) →
    Nonempty (PortGraphs games m r c a b) := by
  obtain ⟨c,m₀,hc,all⟩:=Lax552819.PortSchedules.build
  refine ⟨c,max m₀ 3,hc,?_⟩
  intro r hr
  obtain ⟨a,b,ha,hb,construction⟩:=all r hr
  refine ⟨a,b,ha,hb,?_⟩
  intro m hm games alphabet writer bounds
  have enough : 3≤m := (le_max_right ..).trans hm
  obtain ⟨layout,s,graph⟩:=construction m ((le_max_left ..).trans hm) enough games alphabet writer bounds
  exact ⟨{s with decode:=fun x small => Lax552819.PortSchedules.sound enough (layout x) (graph x ▸ small)}⟩

end Lax552819Proofs.PortSchedules
