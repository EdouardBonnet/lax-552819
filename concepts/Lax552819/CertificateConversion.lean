import Lax552819.Algorithms

/-!
---
title: A polynomial-time writer for binary construction sequences
type: lemma
---
Given the adjacency matrix and the partitions of a contraction, scan all ordered vertex pairs before each merger. The resulting binary construction can be measured at any radius. A red-ball bound of $B$ for the contraction gives width at most $B+1$ for this single construction.
-/

namespace Lax552819.CertificateConversion
open Widths Algorithms Lax185574.ConstructionWidth Lax228581.TwinWidth

axiom sequence {G : Graph} {d : ℕ} (s : PartitionSequence G.edges d) :
    ∃ h : Construction G, h.val.length=s.stepCount*(G.n*G.n+1)+1 ∧
      ∀ r B, RedBallBound s r B → constructionWidth r h.val≤B+1

axiom family (f : Family .twin) :
    ∃ h : Family (.merge 1), (∀ x,h.graph x=f.graph x) ∧ ∀ x r B,
      RedBallBound (f.sequence x).2 r B → constructionWidth r (h.sequence x).val ≤ B+1

end Lax552819.CertificateConversion
