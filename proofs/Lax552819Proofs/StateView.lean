import Lax552819Proofs.StateGraph
import Lax552819Proofs.PortEvents
import Lax552819Proofs.Conversion

namespace Lax552819Proofs.StateGraph
open Lax552819.WireNetwork Lax552819.StateModel
open Lax552819.MCP Lax552819.Widths Lax552819Proofs.WireBoard Lax552819Proofs.Strands
open Lax552819Proofs.Monotone
variable {C : Circuit} {s m y : ℕ}

open Lax552819.Precedence Lax552819.PortEvents Lax185574.ConstructionWidth
open Lax185574.PartialGraphs Lax185574.ConstructionSequences Vertex

structure View (C : Circuit) (s m y : ℕ) where
  color : Site C s → State m y → ℕ
  seen : Vertex C s m y → Finset ℕ
  bound : ∀ z, (seen z).card ≤ y^2
  detect : ∀ u a v b z, color u a = color v b →
    .node u a ≠ z → .node v b ≠ z →
    ¬ ((graph C s m y).Adj z (.node u a) ↔ (graph C s m y).Adj z (.node v b)) →
    color u a ∈ seen z ∧ ∀ w c, z = .node w c →
      color w c ∈ seen (.node u a) ∪ seen (.node v b)

/-- A numbering of the physical graph. -/
structure Printout (C : Circuit) (s m y : ℕ) where
  G : Graph
  name : Vertex C s m y ≃ Fin G.n
  edge : ∀ u v, G.edges.Adj (name u) (name v) ↔ (graph C s m y).Adj u v

namespace Printout
variable (P : Printout C s m y) (R : Construction P.G)

def row (u : Site C s) (a : State m y) := P.name (.node u a)

theorem inj (u : Site C s) : Function.Injective (P.row u) :=
  fun _ _ e => (Vertex.node.inj (P.name.injective e)).2

theorem disting {z u v : Vertex C s m y} (e : u ≠ z) (f : v ≠ z)
    (h : ¬ ((graph C s m y).Adj z u ↔ (graph C s m y).Adj z v)) :
    Distinguishes P.G (P.name z) (P.name u) (P.name v) := by
  refine ⟨P.name.injective.ne e,P.name.injective.ne f,?_⟩
  rw [SimpleGraph.adj_comm (v:=P.name z),SimpleGraph.adj_comm (u:=P.name v),P.edge,P.edge]
  exact h

noncomputable def view (narrow : constructionWidth 1 R.val ≤ y^2) (k : Fin R.val.length) :
    View C s m y where
  color u a := R.val[k.val].color (P.row u a)
  seen z := ((R.val[k.val].ball 1 (P.name z)).toFinite.image R.val[k.val].color).toFinset
  bound z := by
    have h := state_le_width R 1 k.val k.isLt (P.name z)
    rw [Set.ncard_eq_toFinset_card _ ((R.val[k.val].ball 1 (P.name z)).toFinite.image _)] at h
    exact h.trans narrow
  detect u a v b z e ne nf mix := by
    have h := Lax552819.Precedence.resolved_witness R k.val k.isLt e (P.disting ne nf mix)
    refine ⟨(Set.Finite.mem_toFinset _).mpr h.2,?_⟩
    rintro w c rfl
    rw [Finset.mem_union,Set.Finite.mem_toFinset,Set.Finite.mem_toFinset]
    exact h.1

theorem first_time (d : Scale m y) (u : Site C s) :
    ∃ k : Fin R.val.length, 0 < k.val ∧ Collision R k (P.row u) ∧
      ∀ j : Fin R.val.length, Collision R j (P.row u) → k.val ≤ j.val := by
  classical
  obtain ⟨hn,init,_,one,_,_⟩ := R.property
  have len := List.length_pos_iff.mpr hn
  let fail (i : ℕ) := ∃ hi : i < R.val.length, Collision R ⟨i,hi⟩ (P.row u)
  have ex : ∃ i, fail i := by
    let g : Label m y := ((false,⟨0,by have := d.types; omega⟩),⟨0,d.rows⟩)
    let b : Label m y := ((true,⟨0,by have := d.types; omega⟩),⟨0,d.rows⟩)
    refine ⟨R.val.length-1,by omega,(g,b),(b,g),by simp [g,b],?_⟩
    dsimp only
    rw [← List.getLast_eq_getElem hn]
    exact one _ _
  obtain ⟨hi,bad⟩ := Nat.find_spec ex
  refine ⟨⟨_,hi⟩,?_,bad,fun j h => Nat.find_min' ex ⟨j.isLt,h⟩⟩
  change 0 < Nat.find ex
  by_contra! h
  have eq : Nat.find ex = 0 := by omega
  obtain ⟨a,b,ne,same⟩ := bad
  dsimp only at same
  simp only [eq] at same
  rw [← List.head_eq_getElem hn] at same
  exact ne (P.inj _ (init.2.2 same))

theorem persistence {u : Site C s} {j k : Fin R.val.length} (le : j.val ≤ k.val)
    (h : Collision R j (P.row u)) : Collision R k (P.row u) := by
  obtain ⟨a,b,ne,eq⟩ := h
  refine ⟨a,b,ne,?_⟩
  obtain ⟨_,_,steps,_⟩ := R.property
  have later (i : ℕ) (hi : j.val ≤ i) (hle : i < R.val.length) :
      R.val[i].color (P.row u a) = R.val[i].color (P.row u b) := by
    induction i,hi using Nat.le_induction with
    | base => exact eq
    | succ i _ ih =>
      obtain ⟨x,z,⟨_,he⟩|he|he⟩ := steps i hle <;> rw [he]
      · simp only [merge,ih (by omega)]
      · exact ih (by omega)
      · exact ih (by omega)
  exact later k.val le k.isLt

theorem strict (hs : 2 ≤ s) (d : Scale m y) (narrow : constructionWidth 1 R.val ≤ y^2)
    (t : Site C s → Fin R.val.length)
    (hit : ∀ u, Collision R (t u) (P.row u))
    (first : ∀ u j, Collision R j (P.row u) → (t u).val ≤ j.val) :
    Strict (fun u => (t u).val) := by
  intro u h
  obtain ⟨a,b,ne,same⟩ := hit u
  obtain ⟨j,diff⟩ := varies d ne
  refine ⟨j.1,?_⟩
  rintro e rfl covers
  let port := P.row (tail e) ∘ slice (y:=y) j
  have dist (w : Fin y × Label m y) :
      Distinguishes P.G (port w) (P.row (head e) a) (P.row (head e) b) := by
    apply P.disting (node_ne _ _ (distinct hs e).symm) (node_ne _ _ (distinct hs e).symm)
    rw [arc hs,arc hs]
    change ¬(reads e j a = true ↔ reads e j b = true)
    rw [reads_of_cover a h covers,reads_of_cover b h covers]
    exact fun eq => diff (Bool.eq_iff_iff.mpr eq)
  obtain ⟨i,lt,w,z,neq,coll⟩ := Lax552819Proofs.PortEvents.distinguishers_before R (t (head e))
    ((P.inj _).ne ne) same port ((P.inj _).comp (slice_inj _)) dist
    ((Nat.add_le_add_right (Nat.mul_le_mul_left _ narrow) _).trans_lt (size_slot d))
  exact lt_of_le_of_lt (first _ i ⟨slice j w,slice j z,(slice_inj _).ne neq,coll⟩) lt

end Printout
end Lax552819Proofs.StateGraph
