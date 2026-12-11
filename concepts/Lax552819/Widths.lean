import Lax185574.ConstructionSequences
import Lax185574.ConstructionWidth
import Lax228581.TwinWidth
import Lax429075.Encoding

/-!
---
title: Widths and their certificates
type: definition
---
Twin-width counts red neighbors. Radius-$r$ merge-width counts the parts reached
from one vertex by at most $r$ resolved pairs, including pairs resolved to
nonedges. A certificate records a contraction sequence or a binary construction
sequence on the numbered vertices. Its width is measured on the sequence itself.
-/

namespace Lax552819.Widths

open Lax185574.PartialGraphs Lax185574.ConstructionSequences Lax185574.ConstructionWidth
open Lax228581.TwinWidth Lax429075.Encoding Lax434930.PolynomialTime

structure Graph where
  n : ℕ
  nonempty : 0 < n
  edges : SimpleGraph (Fin n)

noncomputable def matrix (n : ℕ) (R : Fin n → Fin n → Prop) : Word := by
  classical
  exact (List.ofFn fun i => List.ofFn fun j => decide (R i j)).flatten

noncomputable def Graph.bits (G : Graph) : Word :=
  encodeNat G.n ++ matrix G.n G.edges.Adj

inductive Parameter
  | twin
  | merge (radius : ℕ)
  deriving DecidableEq

/-- The two parameters to which exact-width padding applies. -/
inductive Base
  | twin
  | mergeOne
  deriving DecidableEq

def Base.parameter : Base → Parameter
  | .twin => .twin
  | .mergeOne => .merge 1

abbrev Construction (G : Graph) :=
  {s : List (PartialGraph (Fin G.n)) // IsConstructionSequence G.edges s}

def Certificate : Parameter → Graph → Type
  | .twin, G => (d : ℕ) × PartitionSequence G.edges d
  | .merge _, G => Construction G

noncomputable def contractionWidth {G : Graph} {d : ℕ} (s : PartitionSequence G.edges d) : ℕ :=
  (Finset.range (s.stepCount + 1)).sup fun i => (s.partition i).sup (redDegree G.edges (s.partition i))

noncomputable def width {G : Graph} : (p : Parameter) → Certificate p G → ℕ
  | .twin, s => contractionWidth s.2
  | .merge r, s => constructionWidth r s.val

noncomputable def optimum (p : Parameter) (G : Graph) : ℕ :=
  match p with
  | .twin => twinWidth G.edges
  | .merge r => sInf (Set.range (fun s : Construction G => constructionWidth r s.val))

noncomputable def certificateBits {G : Graph} : (p : Parameter) → Certificate p G → Word
  | .twin, ⟨_, s⟩ => encodeNat s.stepCount ++ (List.range (s.stepCount+1)).flatMap fun i =>
      matrix G.n fun u v => ∃ B ∈ s.partition i, u ∈ B ∧ v ∈ B
  | .merge _, s => encodeNat s.val.length ++ s.val.flatMap fun h =>
      matrix G.n (fun u v => h.color u = h.color v) ++ matrix G.n h.edge.Adj ++
        matrix G.n h.nonEdge.Adj

axiom optimum_le_width (G : Graph) (p : Parameter) (s : Certificate p G) :
  optimum p G ≤ width p s

axiom state_le_width {G : Graph} (s : Construction G) (r i : ℕ) (hi : i < s.val.length)
    (v : Fin G.n) : (s.val[i].color '' s.val[i].ball r v).ncard ≤ constructionWidth r s.val

axiom merge_radius_mono (G : Graph) {r t : ℕ} (h : r ≤ t) :
  optimum (.merge r) G ≤ optimum (.merge t) G

axiom merge_positive (G : Graph) (r : ℕ) (s : Construction G) : 0 < optimum (.merge r) G

/-- The red graph on the blocks of the indicated partition. -/
def redGraph {G : Graph} (P : Finset (Finset (Fin G.n))) : SimpleGraph (Finset (Fin G.n)) :=
  SimpleGraph.fromRel (fun A B => A ∈ P ∧ B ∈ P ∧ ¬Homogeneous G.edges A B)

def RedBallBound {G : Graph} {d : ℕ} (s : PartitionSequence G.edges d) (r B : ℕ) : Prop :=
  ∀ i ≤ s.stepCount, ∀ A ∈ s.partition i,
    {K | ∃ w : (redGraph (G := G) (s.partition i)).Walk A K, w.length ≤ r}.ncard ≤ B

axiom degree_balls {G : Graph} {d : ℕ} (s : PartitionSequence G.edges d) (r : ℕ) :
    RedBallBound s r (∑ j ∈ Finset.range (r+1),d^j)

/-- The radius bound charges at most one extra block during the resolves
that immediately precede a merger. -/
axiom binary_radius {G : Graph} {d r B : ℕ} (s : PartitionSequence G.edges d) (h : RedBallBound s r B) :
    ∃ seq : Construction G, constructionWidth r seq.val ≤ B+1

/-- The binary sequence conversion charges at most one extra pre-merge part
beyond the radius-one red ball, which itself includes its center. -/
axiom conversion (G : Graph) : optimum (.merge 1) G ≤ optimum .twin G + 2

end Lax552819.Widths
