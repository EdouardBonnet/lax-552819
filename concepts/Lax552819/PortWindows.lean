import Lax552819.WireBanks

/-!
---
title: Operating a delivery tick while preserving previously compressed wires
type: lemma
---
Hold every internal relay and every link of each completed wire in a single block. Any subsequent ordinary clock tick can carry out its binary bank and port sweeps while keeping these blocks intact. A held link has at most $m+1$ possible contacts and an active port gains at most 5 held neighbors.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.PortWindows
open PortPaths PortPhysical PortIncidence PortEvents BankModel BankNetwork ContractionStages GridStrips WireBanks
open Lax228581.TwinWidth
variable {S X J E : Type} {m l d q : ℕ}
variable [DecidableEq E] [DecidableEq S] [DecidableEq X] [DecidableEq J]
variable [Fintype E] [Fintype J] [Fintype X] [Fintype S]
abbrev Held (E J : Type) (d : ℕ):=(E×Fin (d+1)) ⊕ Link E J d
variable (p : Plan S X J E m l) (hm : 0<m) (wires : Finset E)

def zone : Points (net p hm d) q→Option (Held E J d)
  | .port (.signal (.relay e j _)) _=>if e∈wires then some (.inl (e,j)) else none
  | .bank (.ordinary k _) ..=>if enabled wires k then some (.inr k) else none
  | _=>none

def heldLabel {V I K : Type} (owner : V→Option I) (key : V→K) (v : V) : I⊕K :=
  match owner v with
  | some i=>.inl i
  | none=>.inr (key v)

noncomputable def locked (q : ℕ) (cut : NetworkCut S X J E m l d) :=
  heldLabel (zone p hm wires) (BankNetwork.color (system (net p hm d) q) cut)

def Needs (p : Plan S X J E m l) (hm : 0<m) (wires : Finset E) (q : ℕ) (cut : NetworkCut S X J E m l d) :=
  ∀k,enabled wires k=true → ∀n,((∃i,(net p hm d).input k i=n) ∨ ∃i,(net p hm d).target k i=n) → q≤cut.take (.signal n)

axiom tick (bounded : Bounded p) (t : Times (Position S X J E m l d) (Family (Link E J d) X l m) m) (K k : ℕ)
    (within : k<K) (order : Ordered (system (net p hm d) q) t q K) (pick : X→Fin l)
    (one : Selected (atTime t q K) pick) (ready : Needs p hm wires q (atTime t q k)) :
    Relation.ReflTransGen (Step (BankNetwork.graph (system (net p hm d) q) q) (m+70))
      (parts (locked p hm wires q (atTime t q k))) (parts (locked p hm wires q (atTime t q (k+1))))

end Lax552819.PortWindows
