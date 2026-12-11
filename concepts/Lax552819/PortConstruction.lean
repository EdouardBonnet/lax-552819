import Lax552819.LocalTests
import Lax552819.Precedence
import Mathlib.Data.ZMod.Basic

/-!
---
title: Port graphs for bounded-alphabet games
type: lemma
---
Take $q=2^m$, $D=2^{m-2}$, $\ell=m-1$, $L=m(D+1)$, and $B=\ell L$.
The variable, bank, and formula gadgets of Sections 3–5 produce one graph.
A perfect game gives a width-$m+O(1)$ contraction and radius-$r$ width
$O_r(m)$. A radius-one solution of width at most $D$ gives intersecting
projected lists of sizes $B$ and $\ell B$. The unconditional schedules are
part of the polynomial-time output.
-/

namespace Lax552819.PortConstruction

open Widths Algorithms ProjectionGames Lax434930.PolynomialTime

def labelBound (m : ℕ) : ℕ := m*(2^(m-2)+1)

def listSize (m : ℕ) : ℕ := (m-1)*labelBound m

structure Schedules (games : Word → Game) (m r c a b : ℕ) where
  twin : Family .twin
  one : Family (.merge 1)
  radius : Family (.merge r)
  sameOne : ∀ x, one.graph x = twin.graph x
  sameRadius : ∀ x, radius.graph x = twin.graph x
  coarseTwin : ∀ x, width .twin (twin.sequence x) ≤ c*m*2^m
  coarseOne : ∀ x, width (.merge 1) (one.sequence x) ≤ c*m*2^m
  coarseRadius : ∀ x, width (.merge r) (radius.sequence x) ≤ 2^(b*m)
  perfectTwin : ∀ x, Perfect (games x) → optimum .twin (twin.graph x) ≤ m+c
  perfectRadius : ∀ x, Perfect (games x) → optimum (.merge r) (twin.graph x) ≤ a*m

structure PortGraphs (games : Word → Game) (m r c a b : ℕ) extends Schedules games m r c a b where
  decode : ∀ x, optimum (.merge 1) (twin.graph x) ≤ 2^(m-2) →
    LocalTests.HasLocalWitnesses (games x) m (labelBound m)

/-- Distinct binary vectors are adjacent when their dot product is 1. -/
abbrev BinarySpace (n : ℕ) := Fin n → ZMod 2

noncomputable def numberVectors (n : ℕ) : BinarySpace n ≃ Fin (2^n) :=
  Fintype.equivFinOfCardEq (by simp [BinarySpace, ZMod.card])

def dot {n : ℕ} (x y : BinarySpace n) := ∑ i, x i * y i

noncomputable def dotGraph (n : ℕ) : Graph where
  n := 2^n
  nonempty := Nat.two_pow_pos _
  edges := {
    Adj x y := x ≠ y ∧ dot ((numberVectors n).symm x) ((numberVectors n).symm y) = 1
    symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa only [dot, mul_comm] using h.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }

axiom negative_spec (m : ℕ) (hm : 3 ≤ m) :
    let G := dotGraph (m+1)
    G.n = 2*2^m ∧ 2^(m-2) < optimum (.merge 1) G ∧
      ∀ p : Parameter, ∃ f : Family p, (∀ x, f.graph x = G) ∧
        ∀ x, width p (f.sequence x) ≤ G.n

/-- A fixed negative output for an empty compatibility test, with a certificate of each kind. -/
axiom impossible_test (m : ℕ) (hm : 3 ≤ m) :
    ∃ G : Graph, G.n = 2*2^m ∧ 2^(m-2) < optimum (.merge 1) G ∧
      ∀ p : Parameter, ∃ f : Family p, (∀ x, f.graph x = G) ∧
        ∀ x, width p (f.sequence x) ≤ G.n

/-- Games for which a local test has no compatible tuple use the fixed negative graph. -/
axiom construct : ∃ c m₀ : ℕ, 0 < c ∧ ∀ r : ℕ, 0 < r → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
  ∀ m ≥ m₀, ∀ (games : Word → Game) (alphabet : ℕ), Poly id Game.bits games →
    (∀ x, (games x).leftAlphabet ≤ alphabet ∧ (games x).rightAlphabet ≤ alphabet) →
    Nonempty (PortGraphs games m r c a b)

end Lax552819.PortConstruction
