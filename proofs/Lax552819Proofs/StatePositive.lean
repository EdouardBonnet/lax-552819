import Lax552819Proofs.StateExposed
import Lax552819Proofs.PositivePath

namespace Lax552819Proofs.StateGraph
open Lax552819.WireNetwork Lax552819.StateModel
open Lax552819.MCP Lax552819.Widths Lax552819Proofs.WireBoard Lax552819Proofs.Strands
open Lax552819Proofs.Monotone
variable {C : Circuit} {s m y : ℕ}

open Lax552819 Lax552819.GroupBalls Lax552819.GridStrips Lax552819.LabelSteps
open Lax552819.RedSupport Lax552819.ContractionStages Lax228581.TwinWidth
open Finset Vertex
variable {X : C.Choice} {r : ℕ}

open Lax552819Proofs.PositivePath

theorem positive_four (G : Graph) (a b c d : Fin G.n)
    (ab : G.edges.Adj a b) (bc : G.edges.Adj b c) (cd : G.edges.Adj c d)
    (ac : ¬ G.edges.Adj a c) (ad : ¬ G.edges.Adj a d) (bd : ¬ G.edges.Adj b d) :
    0 < optimum .twin G := by
  have h1 : a ≠ c := by rintro rfl; contradiction
  have h2 : b ≠ d := by rintro rfl; contradiction
  have h3 : a ≠ d := by rintro rfl; exact bd ab.symm
  let f : Fin 4 → Fin G.n := ![a,b,c,d]
  have inj : Function.Injective f := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [f,h1,h2,h3,h1.symm,h2.symm,h3.symm,
      ab.ne,bc.ne,cd.ne,ab.ne.symm,bc.ne.symm,cd.ne.symm]
  let e : Fin 4 ↪ Fin G.n := ⟨f,inj⟩
  refine positive_path.trans_le (Lax552819Proofs.Restriction.twin_mono G P4 e ?_)
  ext u v
  change (_ ∨ _) ↔ G.edges.Adj (f u) (f v)
  have ca : ¬ G.edges.Adj c a := fun h => ac h.symm
  have da : ¬ G.edges.Adj d a := fun h => ad h.symm
  have db : ¬ G.edges.Adj d b := fun h => bd h.symm
  fin_cases u <;> fin_cases v <;> simp [f,ab,bc,cd,ab.symm,bc.symm,cd.symm,ac,ad,bd,ca,da,db]

theorem independent (hs : 2 ≤ s) (v : Site C s) (a b : State m y) :
    ¬ (graph C s m y).Adj (.node v a) (.node v b) := by
  rw [graph,SimpleGraph.fromRel_adj]
  rintro ⟨_,⟨d,h,g,_⟩|⟨d,h,g,_⟩⟩ <;> exact distinct hs d (h.trans g.symm)

theorem Printout.positive (P : Printout C s m y) (hs : 2 ≤ s) (d : Scale m y) :
    0 < optimum .twin P.G := by
  let i : C.I := (⟨0,C.nonempty⟩,⟨0,C.positive⟩)
  let e : Seg C s := (.exit i,0)
  have t := d.types
  let j : Fin m := ⟨0,by omega⟩
  let k : Fin m := ⟨1,t⟩
  refine positive_four P.G (P.name (.node (head e) (twoFields d 0)))
    (P.name (.node (tail e) (testState d j))) (P.name (.node (head e) (twoFields d 2)))
    (P.name (.node (tail e) (testState d k))) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rw [P.edge]
  · rw [SimpleGraph.adj_comm,arc hs,test_read]
    change (1:ℕ).testBit 0 = true
    decide
  · rw [arc hs,test_read]
    change (3:ℕ).testBit 0 = true
    decide
  · rw [SimpleGraph.adj_comm,arc hs,test_read]
    change (3:ℕ).testBit 1 = true
    decide
  · exact independent hs _ _ _
  · rw [SimpleGraph.adj_comm,arc hs,test_read]
    change ¬(1:ℕ).testBit 1 = true
    decide
  · exact independent hs _ _ _

end Lax552819Proofs.StateGraph
