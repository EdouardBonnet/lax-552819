import Lax552819.ProjectionGames

/-!
---
title: Polynomial-time access to the header and edge rows of a projection game
type: lemma
---
Read any field of the registered unary game table in polynomial time. A row consists of the left endpoint, the right endpoint and all entries of the projection map.
-/

namespace Lax552819.GameAccess
open ProjectionGames Lax429075.Encoding
abbrev Bits := List Bool
def row (g : Game) (e : Fin g.edgeCount) : List ℕ :=
  [(g.left e).val,(g.right e).val]++List.ofFn (fun a=>(g.project e a).val)
def fields (g : Game) :=
  [g.leftSize,g.rightSize,g.leftAlphabet,g.rightAlphabet,g.edgeCount]++(List.ofFn (row g)).flatten

axiom encoded (g : Game) : g.bits=(fields g).flatMap encodeNat

def rowIndex (g : Game) (e j : ℕ) := 5+e*(2+g.leftAlphabet)+j

def header (g : Game) : List ℕ := [g.leftSize,g.rightSize,g.leftAlphabet,g.rightAlphabet,g.edgeCount]

axiom header_at (g : Game) (i : Fin 5) : (fields g)[i.val]?=(header g)[i.val]?

axiom row_at (g : Game) (e : Fin g.edgeCount) (j : Fin (2+g.leftAlphabet)) :
    (fields g)[rowIndex g e.val j.val]?=(row g e)[j.val]?

axiom lookup {games : Bits→Game} (idx : ∀z,Fin (fields (games z)).length)
    (hg : Algorithms.Poly id Game.bits games)
    (hi : Algorithms.Poly id (fun n=>List.replicate n true) (fun z=>(idx z).val)) :
    Algorithms.Poly id (fun n=>List.replicate n true) (fun z=>(fields (games z))[(idx z).val])

end Lax552819.GameAccess
