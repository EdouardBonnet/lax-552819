import Lax552819.SharpCore
import Lax552819Proofs.PortSchedules

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.SharpBase
open Lax552819 Widths ProjectionGames ForestOrder Lax228581.TwinWidth
open Lax552819Proofs.DisjointUnion (measure)
open Lax552819.PortSchedules

/--
---
conclusion: Lax552819.SharpCore.base_construction
---
Use the full sharp contraction on the numbered graph at radius 1. A radius-1 red ball contains at most the center and its red neighbors. Convert the polynomial-time coarse contraction on the same graph and append the verified decoding implication.
-/
theorem base_construction (m:ℕ) (hm:88≤m) (games:Lax434930.PolynomialTime.Word→Game) (alphabet:ℕ)
    (writer:Algorithms.Poly id Game.bits games) (bounds:∀x,(games x).leftAlphabet≤alphabet ∧ (games x).rightAlphabet≤alphabet):
    Nonempty (PortConstruction.PortGraphs games m 1 90 91 5):=by
  have enough:3≤m:=by omega
  obtain ⟨cat⟩:=ForestOrder.catalogues_exist m alphabet
  let :Catalogues m alphabet:=cat
  let left x:=(bounds x).1
  let right x:=(bounds x).2
  let layout x:=PortNumber.layout enough (left x) (right x) 1
  obtain ⟨f,graph,coarse⟩:=Lax552819.PortClock.coarse_family enough left right 1 writer
  have sharp (x) (yes:Perfect (games x)):
      ∃d,∃seq:PartitionSequence (f.graph x).edges d,d≤m+88 ∧ RedBallBound seq 1 (90*m):=by
    rw [graph x]
    obtain ⟨seq⟩:=Lax552819.SharpCore.canonical enough (left x) (right x) 1 yes
    have balls:=Widths.degree_balls seq 1
    refine ⟨_,seq,le_rfl,?_⟩
    intro i hi part h
    have bound:=balls i hi part h
    simp [Finset.sum_range_succ] at bound
    omega
  let z:Contractions games m 1 88 90:=⟨f,fun x=>(coarse x).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 32≤88))),sharp⟩
  obtain ⟨s,same⟩:=PortSchedules.convertAt enough hm z
  exact ⟨{s with decode:=fun x small=>Lax552819.PortSchedules.sound enough (layout x) (((same x).trans (graph x)) ▸ small)}⟩

end Lax552819Proofs.SharpBase
