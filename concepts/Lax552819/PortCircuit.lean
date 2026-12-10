import Lax552819.PortCatalog
import Lax552819.PortEvents

/-!
---
title: Extracting local projection witnesses from a wired port graph
type: lemma
---
A raw threshold, an ordinary path and a formula gate specify actual vertex
maps and adjacency laws. At the first output collision trace each root
back to a raw bank. The output paths keep the private guards untouched up
to this common snapshot. The selected bank labels give local witnesses for
every test in the projection game.
-/

namespace Lax552819.PortCircuit

open Widths ProjectionGames PortEvents PortFormulas PortCatalog

abbrev Port (G : Graph) (q : ℕ) := Fin q → Fin G.n
abbrev Signal (G : Graph) (m q : ℕ) := Fin m → Port G q

def Feeds {G : Graph} {m q : ℕ} (A B : Signal G m q) : Prop :=
  ∀ j, ∃ c : Connection G m q, c.target = B j ∧ ∀ i, c.input i = A i

structure RawLink {G : Graph} {m q l h : ℕ} (v : RawVariable G m q l h) (b : Fin l)
    (A : Signal G m q) where
  group : Fin m → Fin q → Fin h
  injective : ∀ i, Function.Injective (A i)
  separate : ∀ i u j w, A i u ≠ v.bank b (group i j) w
  threshold : ∀ i u j w, G.edges.Adj (A i u) (v.bank b (group i j) w) ↔ j ≤ u

/-- Each child first drives a private, single-port input. The internal
connection uses all these different private inputs to drive its output. -/
inductive Realizes {G : Graph} {m q : ℕ} {A : Type} (src : A → Signal G m q) :
    Formula m A → Signal G m q → Prop
  | leaf (a : A) (B : Signal G m q) (path : Relation.ReflTransGen Feeds (src a) B) :
      Realizes src (.leaf a) B
  | gate (f : Fin m → Formula m A) (children : Fin m → Signal G m q) (pins : Fin m → Port G q)
      (B : Signal G m q) (subtree : ∀ i, Realizes src (f i) (children i))
      (paths : ∀ i, Relation.TransGen Feeds (children i) (fun _ => pins i))
      (inside : Feeds pins B) : Realizes src (.gate f) B

noncomputable def tuples (g : Game) (E : Finset (Fin g.edgeCount)) : Finset (Tuple g E) := by
  classical
  exact Finset.univ.filter (Compatible g E)

structure Wiring (G : Graph) (g : Game) (m q L : ℕ) where
  banks : ℕ
  raw : Fin g.leftSize → (Fin g.leftAlphabet → Fin (L+1)) → RawVariable G m q (L+1) banks
  source : Fin g.leftSize → (Fin g.leftAlphabet → Fin (L+1)) → Fin (L+1) → Signal G m q
  rawLink : ∀ x f b, RawLink (raw x f) b (source x f b)
  output : Signal G m q
  distinct : ∀ i, Function.Injective (output i)
  guardPath : ∀ x f b, Relation.TransGen Feeds output (fun _ => (raw x f).guard b)
  tests : ∀ y (E : Finset (Fin g.edgeCount)), E.card = m → (∀ e∈E, g.right e=y) →
    (tuples g E).Nonempty ∧ ∀ B : Trees m (Atom g E L) (tuples g E).card,
      (∀ t∈tuples g E, Strong (Carries t) (formula (tuples g E).card B)) →
      ∃ root : Signal G m q, Realizes (fun a : Atom g E L => source a.1.val a.2.1 a.2.2)
        (formula (tuples g E).card B) root ∧ Relation.TransGen Feeds root output

axiom decode {G : Graph} {g : Game} {m q L D : ℕ} (w : Wiring G g m q L) (hm : 2 ≤ m)
    (nq : 2*D+1 < q) (nb : 2*D+1 < 2^m) (capacity : m*D ≤ L) (small : optimum (.merge 1) G ≤ D) :
    LocalTests.HasLocalWitnesses g m L

end Lax552819.PortCircuit
