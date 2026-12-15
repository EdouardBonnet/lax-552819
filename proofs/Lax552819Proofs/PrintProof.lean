import Lax552819.StatePrinting
import Lax552819Proofs.StateWriter
import Lax552819Proofs.GroupProof

namespace Lax552819Proofs.StatePrinting
open Lax552819.MCP Lax552819.Algorithms Lax552819.CircuitAccess Lax552819.Widths
open Lax552819.StateModel Lax434930.PolynomialTime
open Lax552819Proofs.StateGraph Lax552819Proofs.TableWriter Lax552819Proofs.ListTime

/--
---
conclusion: Lax552819.StatePrinting.print_graph
---
For each wire, find the preceding wire at a common endpoint by a bounded
maximum. Decode a segment and its incident sites, then test the indicated
bit. Enumerate ordered pairs of vertices for the adjacency matrix.
-/
theorem print_graph {C : Word → Circuit} {s m y : Word → ℕ} (access : Regular C)
    (hs : Time s) (hm : Time m) (hy : Time y)
    (ps : ∀ z, 0 < s z) (pm : ∀ z, 0 < m z) (py : ∀ z, 0 < y z) :
    ∃ f : Word → Graph, Poly id Graph.bits f ∧
      (∀ k : Word → ℕ, Time k → Poly id Request.bits fun z => ⟨f z,some (k z)⟩) ∧
      ∀ z, Named (C z) (s z) (m z) (y z) (f z) ∧
        (f z).n ≤ 3*(C z).size*(s z+1)*side (m z) (y z)^2 + (C z).lists*m z := by
  have d : GraphWriter.Context C s m y := ⟨Grouped.regular.mpr access,
    goodCoord (Grouped.timing.mpr hs) ps, goodCoord (Grouped.timing.mpr hm) pm,
    goodCoord (Grouped.timing.mpr hy) py⟩
  refine ⟨fun z => (d.printout z).G,Writes.poly ⟨_,d.printed,fun _ => rfl⟩,
    fun k hk => d.write (Grouped.timing.mpr hk),fun z => ⟨⟨(d.printout z).name,(d.printout z).edge⟩,?_⟩⟩
  change (vertexCode (C z) (s z) (m z) (y z)).size ≤ _
  rw [vertex_eq,sq,mul_add (3 * (C z).size),mul_one,add_comm (_*s z)]
  have := core_bound (C z)
  have := link_bound (C z)
  gcongr

end Lax552819Proofs.StatePrinting
