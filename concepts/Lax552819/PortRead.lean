import Lax552819.GameAccess
import Lax552819.PortCore

/-!
---
title: Polynomial-time decisions and dimensions for the port reduction
type: lemma
---
Read both endpoints and any projection entry. For each fixed positive test size, decide in polynomial time whether every test has a compatible tuple. The same game encoding yields the relay count for the full coarse contraction.
-/

namespace Lax552819.PortRead
open ProjectionGames PortFormulas PortAssembly PortCore Algorithms Lax429075.Encoding

def unary (k : ℕ) := List.replicate k true

def Eligible {g : Game} {m : ℕ} (es : Fin m→Fin g.edgeCount) :=
  Function.Injective es ∧ ∀i j,g.right (es i)=g.right (es j)

def Succeeds {g : Game} {m : ℕ} (es : Fin m→Fin g.edgeCount) (answer : Fin m→Fin g.leftAlphabet) :=
  (∀i j,g.left (es i)=g.left (es j) → answer i=answer j) ∧
  ∀i j,g.project (es i) (answer i)=g.project (es j) (answer j)

noncomputable def possibleBit (g : Game) (m : ℕ) : List Bool := by classical exact [decide (Possible g m)]

axiom edges_time {games : List Bool→Game} (e : ∀x,Fin (games x).edgeCount) (a : ∀x,Fin (games x).leftAlphabet)
    (hg : Poly id Game.bits games) (he : Poly id unary fun x=>(e x).val) (ha : Poly id unary fun x=>(a x).val) :
    Poly id encodeNat (fun x=>((games x).left (e x)).val) ∧ Poly id encodeNat (fun x=>((games x).right (e x)).val) ∧
    Poly id encodeNat (fun x=>((games x).project (e x) (a x)).val)

axiom relays_time {games : List Bool→Game} (m A r : ℕ) (hg : Poly id Game.bits games) :
    Poly id encodeNat fun z=>relayCount m A r (games z).leftSize (games z).rightSize (games z).edgeCount

axiom possible_iff (g : Game) (m : ℕ) (hm : 0<m) :
    Possible g m ↔ ∀ es : Fin m→Fin g.edgeCount,Eligible es → ∃ans,Succeeds es ans

axiom possible_time {games : List Bool→Game} (m : ℕ) (hm : 0<m) (hg : Poly id Game.bits games) :
    Poly id id fun x=>possibleBit (games x) m

end Lax552819.PortRead
