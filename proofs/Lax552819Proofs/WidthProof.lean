import Lax552819.StateWidths
import Lax552819Proofs.StateWires

namespace Lax552819Proofs.StateWidths
open Lax552819Proofs.StateGraph
open Lax552819.Widths Lax552819.MCP Lax552819.StateModel
variable {C : Circuit} {s m y r : ℕ} {G : Graph}

/--
---
conclusion: Lax552819.StateWidths.decode
---
Record the first collision at each site. A collision before the output
propagates back along every required wire. Immediately before the output
collision all guards are intact. Their bit tests and the markers bound
the number of selected inputs of each list.
-/
theorem decode (h : Named C s m y G) (hs : 2 ≤ s) (d : Scale m y)
    (narrow : optimum (.merge 1) G ≤ y^2) :
    ∃ X, C.Accepts X ∧ ∀ i, (X i).card ≤ side m y := by
  obtain ⟨f,adj⟩ := h
  let P : Printout C s m y := ⟨G,f,adj⟩
  obtain ⟨R,e⟩ := Conversion.optimal_construction G 1
  exact P.small_choice hs d R (by omega)

/--
---
conclusion: Lax552819.StateWidths.positive
---
At a single arc use 2 source types reading bits 0 and 1 and 2 target
states with words 1 and 3. They induce a path on 4 vertices.
-/
theorem positive (h : Named C s m y G) (hs : 2 ≤ s) (d : Scale m y) :
    0 < optimum .twin G := by
  obtain ⟨f,adj⟩ := h
  let P : Printout C s m y := ⟨G,f,adj⟩
  exact P.positive hs d

/--
---
conclusion: Lax552819.StateWidths.merge
---
Throughout the contraction of sites, project red walks to the network
with one extra vertex per list. Local balls meet at most 1 such vertex.
Once every site has become a single part, all edges have been resolved.
Merge the remaining colors and resolve the outstanding nonedges.
-/
theorem merge (h : Named C s m y G) (hr : 0 < r) (gap : 2*r ≤ s)
    (d : Scale m y) {X : C.Choice} (thin : Thin X) (sat : C.Accepts X) :
    optimum (.merge r) G ≤ radiusLimit C r m y + 1 := by
  obtain ⟨f,adj⟩ := h
  let P : Printout C s m y := ⟨G,f,adj⟩
  exact P.merge_upper hr gap d thin sat

/--
---
conclusion: Lax552819.StateWidths.twin
---
Use the same initial sequence of contractions. Map the ends of each wire
to a tree of height at most $H$, with one address per input list and one
per ordinary core site. Route the wires one at a time, absorb the core
sites and fold the tree toward its root.
-/
theorem twin (h : Named C s m y G) (hr : 0 < r) (gap : 2*r ≤ s)
    {M H k : ℕ} (base : 2 ≤ M) (len : 2*H+2 ≤ s) (space : 4*C.size ≤ M^H)
    (kr : radiusLimit C r m y ≤ k) (kt : budget C m M ≤ k)
    {X : C.Choice} (thin : Thin X) (sat : C.Accepts X) :
    optimum .twin G ≤ k := by
  obtain ⟨f,adj⟩ := h
  let P : Printout C s m y := ⟨G,f,adj⟩
  have enough : (estate C).size ≤ M^H := by
    change (coreCode C).size + C.lists ≤ M^H
    have := core_bound C
    have := lists_le C
    omega
  exact P.twin_upper (M:=M) (H:=H) ⟨base,len,enough⟩ hr gap thin sat kr kt

end Lax552819Proofs.StateWidths
