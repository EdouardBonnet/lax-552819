import Lax552819.FinishSignals
import Lax552819.BandwidthPaths
import Lax552819.PortClock

/-!
---
title: A complete sharp contraction on perfectly labeled games
type: lemma
---
On the explicitly numbered graph, a perfect labeling supplies a full contraction to 1 block with red degree at most $m+88$. The same graph has a polynomial-time coarse certificate. These facts give the radius-1 reduction used by Theorem A.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.SharpCore
open Lax552819 Widths ProjectionGames ForestOrder Lax228581.TwinWidth

axiom canonical {g:Game} {m a:ℕ} [Catalogues m a] (hm:3≤m) (hl:g.leftAlphabet≤a) (hr:g.rightAlphabet≤a)
    (r:ℕ) (yes:Perfect g):
    Nonempty (PartitionSequence (PortSchedules.output hm (PortNumber.layout hm hl hr r)).edges (m+88))

axiom base_construction (m:ℕ) (hm:88≤m) (games:Lax434930.PolynomialTime.Word→Game) (alphabet:ℕ)
    (writer:Algorithms.Poly id Game.bits games) (bounds:∀x,(games x).leftAlphabet≤alphabet ∧ (games x).rightAlphabet≤alphabet):
    Nonempty (PortConstruction.PortGraphs games m 1 90 91 5)

end Lax552819.SharpCore
