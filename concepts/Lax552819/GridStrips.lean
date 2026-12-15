import Lax552819.ContractionStages

/-!
---
title: Partitions defined by labels
type: definition
---
Vertices with equal labels form a part. Only nonempty parts are counted.
-/

namespace Lax552819.GridStrips

def bag {U X : Type} [Fintype U] [DecidableEq X] (c : U → X) (v : U) := Finset.univ.filter (fun w => c w=c v)
def parts {U X : Type} [Fintype U] [DecidableEq U] [DecidableEq X] (c : U → X) := Finset.univ.image (bag c)

end Lax552819.GridStrips
