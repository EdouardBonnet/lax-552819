import Lax552819Proofs.StateCollapse
import Lax552819Proofs.StateBound
import Lax552819Proofs.PrefixMerge

namespace Lax552819Proofs.StateGraph
open Lax552819.WireNetwork Lax552819.StateModel
open Lax552819.MCP Lax552819.Widths Lax552819Proofs.WireBoard Lax552819Proofs.Strands
open Lax552819Proofs.Monotone
variable {C : Circuit} {s m y : ℕ}

open Lax552819 Lax552819.GroupBalls Lax552819.GridStrips Lax552819.LabelSteps
open Lax552819.RedSupport Lax552819.ContractionStages Lax228581.TwinWidth
open Finset Vertex
variable {X : C.Choice} {r : ℕ}


def codeword (d : Scale m y) (i : Fin 3) : Label m y :=
  (labelCode m y).code.symm ⟨i.val,by
    change i.val < side m y
    have t := d.types
    have p := d.rows
    unfold side
    have : 2 * 2 * 1 ≤ 2 * m * y := by gcongr; omega
    omega⟩

theorem bit_code (d : Scale m y) (i : Fin 3) (j : Fin m) :
    bit (codeword d i) j = (i.val+1).testBit j.val := by
  change (((labelCode m y).code (codeword d i)).val+1).testBit j.val = _
  simp [codeword]

def testState (d : Scale m y) (j : Fin m) : State m y :=
  (((false,j),⟨0,d.rows⟩),codeword d 0)

def twoFields (d : Scale m y) (i : Fin 3) : State m y :=
  (codeword d i,codeword d i)

theorem test_read (d : Scale m y) (e : Seg C s) (j : Fin m) (i : Fin 3) :
    reads e (slot (testState d j)) (twoFields d i) = (i.val+1).testBit j.val := by
  simp [reads,field,twoFields,slot,testState,bit_code]

theorem complete_site {A : Finset (Vertex C s m y)} (h : A ∈ terminal C s m y)
    {u : Site C s} {a : State m y} (ha : node u a ∈ A) (b : State m y) :
    node u b ∈ A := by
  rw [tagged h ha]
  exact mem_filter.mpr ⟨mem_univ _,rfl⟩

theorem not_complete (d : Scale m y) (hs : 2 ≤ s) {A B : Finset (Vertex C s m y)}
    (ha : A ∈ terminal C s m y) (hb : B ∈ terminal C s m y)
    {v w : Vertex C s m y} (hv : v ∈ A) (hw : w ∈ B)
    (rel : relation v w) : ∃ a ∈ A, ∃ b ∈ B, ¬ (graph C s m y).Adj a b := by
  have t := d.types
  cases v with
  | node u a =>
    cases w with
    | pin => exact False.elim rel
    | node z b =>
      obtain ⟨e,rfl,rfl,_⟩ := rel
      refine ⟨_,complete_site ha hv (testState d ⟨1,t⟩),_,complete_site hb hw (twoFields d 0),?_⟩
      rw [arc hs,test_read]
      change ¬(1:ℕ).testBit 1 = true
      decide
  | pin l j =>
    cases w with
    | pin => exact False.elim rel
    | node z b =>
      have pick : ∃ i : Fin 3, (i.val+1).testBit j.val = false := by
        by_cases h : j.val = 0
        · exact ⟨1,by rw [h]; decide⟩
        exact ⟨0,Nat.testBit_eq_false_of_lt (show 1 < 2^j.val from one_lt_pow₀ (by decide) h)⟩
      obtain ⟨i,hi⟩ := pick
      refine ⟨_,hv,_,complete_site hb hw (twoFields d i),?_⟩
      simp [pins,twoFields,bit_code,hi]

theorem exposed (hs : 2 ≤ s) (d : Scale m y) :
    PrefixMerge.Exposed (graph C s m y) (terminal C s m y) := by
  intro A ha B hb v hv w hw adj
  right
  rintro (all|none)
  · rw [graph,SimpleGraph.fromRel_adj] at adj
    rcases adj.2 with rel|rel
    · obtain ⟨a,h,b,g,bad⟩ := not_complete d hs ha hb hv hw rel
      exact bad (all a h b g)
    · obtain ⟨b,g,a,h,bad⟩ := not_complete d hs hb ha hw hv rel
      exact bad (all a h b g).symm
  · exact none v hv w hw adj

namespace Printout
variable (P : Printout C s m y)

def iso : graph C s m y ≃g P.G.edges := ⟨P.name, P.edge _ _⟩

theorem merge_upper (hr : 0 < r) (gap : 2*r ≤ s) (d : Scale m y)
    (thin : Thin X) (sat : C.Accepts X) :
    optimum (.merge r) P.G ≤ radiusLimit C r m y + 1 :=
  PrefixMerge.converted P.iso (safe_prefix hr gap thin sat) (exposed (by omega) d)

end Printout
end Lax552819Proofs.StateGraph
