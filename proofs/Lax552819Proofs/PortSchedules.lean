import Lax552819.PortSchedules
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
    have big := (impossible_test m hm).choose_spec.2.1
    exact False.elim (big.not_ge (by simpa only [output,if_neg possible,negative] using small))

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
