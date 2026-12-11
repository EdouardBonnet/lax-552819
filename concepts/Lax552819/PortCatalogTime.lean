import Lax552819.PortLocal
import Lax552819.PortIndex

/-!
---
title: Polynomial-time enumeration of the sizes of the formula forest
type: lemma
---
For fixed parameters there are only finitely many local test shapes. Read the fields of each test, look up its root and vertex counts in the finite catalogue, and add these counts over the indexed tests.
-/

namespace Lax552819.PortCatalogTime
open ProjectionGames PortAssembly PortLocal Algorithms Lax429075.Encoding Lax434930.PolynomialTime

inductive Field (m A : ℕ)
  | endpoints | left | right | owner (i : Fin m) | projection (i : Fin m) (a : Fin A)
  deriving Fintype,DecidableEq

def value {m A : ℕ} (s : Shape m A) : Field m A→ℕ
  | .endpoints=>s.vertices.val
  | .left=>s.leftA.val
  | .right=>s.rightA.val
  | .owner i=>(s.owner i).val
  | .projection i a=>if ok : a.val<s.leftA.val then (s.label i ⟨a.val,ok⟩).val else 0

axiom identify {m A : ℕ} {s t : Shape m A} : s=t ↔ ∀j,value s j=value t j

axiom forest_time {games : Word→Game} (m A L : ℕ) (hm : 0<m) (hl : ∀x,(games x).leftAlphabet≤A)
    (hr : ∀x,(games x).rightAlphabet≤A) (hg : Poly id Game.bits games) :
    Poly id encodeNat (fun x=>nroot (games x) m L) ∧ Poly id encodeNat (fun x=>nsite (games x) m L)

end Lax552819.PortCatalogTime
