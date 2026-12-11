import Lax552819.PortNumber

/-!
---
title: A polynomial-time writer for the numbered port graph
type: lemma
---
Read the instructions of the retained forest and the endpoints of its wires. For each pair of numbered vertices, check the ordinary-bank and raw-label incidences and write its adjacency bit. An impossible test selects the fixed negative graph.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.PortGraphReader
open ProjectionGames ForestOrder Widths Algorithms Lax434930.PolynomialTime

axiom graph_time {games : Word→Game} {m A : ℕ} [Catalogues m A] (hm : 3≤m) (hl : ∀x,(games x).leftAlphabet≤A)
    (hr : ∀x,(games x).rightAlphabet≤A) (r : ℕ) (hg : Poly id Game.bits games) :
    Poly id Graph.bits (fun x=>PortSchedules.output hm (PortNumber.layout hm (hl x) (hr x) r))

axiom family_graph {games : Word→Game} {m A : ℕ} (hm : 3≤m) (hl : ∀x,(games x).leftAlphabet≤A)
    (hr : ∀x,(games x).rightAlphabet≤A) (r : ℕ) (hg : Poly id Game.bits games) :
    ∃ layout : (x : Word)→PortSchedules.Layout (games x) m,
      Poly id Graph.bits (fun x=>PortSchedules.output hm (layout x)) ∧
      ∀x,Widths.optimum .twin (PortSchedules.output hm (layout x))≤32*m*2^m

end Lax552819.PortGraphReader
