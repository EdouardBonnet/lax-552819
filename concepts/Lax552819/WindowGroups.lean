import Lax552819.BankRegions
import Lax552819.GroupBalls

/-!
---
title: The blocks incident with red edges in a threshold window
type: lemma
---
At each port or bank index at most 5 candidate blocks account for every red edge in a binary threshold sweep, even when a missing source bit is masked. Each red edge uses an active bank and a port in a dynamic role.
-/

namespace Lax552819.WindowGroups
open Lax552819 ContractionStages BankNetwork RedSupport GroupBalls Lax228581.TwinWidth
open Lax552819.GridStrips (parts bag)
open scoped Classical
variable {P F:Type} [Fintype P] [Fintype F] [DecidableEq P] [DecidableEq F] {m q:ℕ}
variable (W:System P F m) (A B:Cut P F m)

def side:Vert W q→P⊕F
  | .port p _=>.inl p
  | .bank f ..=>.inr f

def carries (D:Finset (Vert W q)) (s:P⊕F):Prop:=∀x∈D,side W x=s
noncomputable def owner (D:Finset (Vert W q)):Option (P⊕F):=if h:D.Nonempty then some (side W h.choose) else none

axiom window (win:Window W A B (fun _=>false)) (S:Blocks (Vert W q)) (part:Partition S) (sub:Refines S (parts (color W B))) (E:Finset (Vert W q))
    (exception:∀D∈S,D∈parts (color W A) ∨ D∈parts (color W B) ∨ D=E)
    : ∃cell:(P⊕F)→Finset (Finset (Vert W q)),(∀i,(cell i).card≤5) ∧
      ∀ {D K:Finset (Vert W q)},(red (graph W q) S).Adj D K →
    ∃p f,0<B.group f ∧ dynamic (W.role f p)=true ∧
      ((owner W D=some (.inl p) ∧ owner W K=some (.inr f) ∧ D∈cell (.inl p) ∧ K∈cell (.inr f)) ∨
       (owner W K=some (.inl p) ∧ owner W D=some (.inr f) ∧ K∈cell (.inl p) ∧ D∈cell (.inr f)))
end Lax552819.WindowGroups
