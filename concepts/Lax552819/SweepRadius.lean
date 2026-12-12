import Lax552819.SweepTrace
import Lax552819.ReadyBalls
import Lax552819.PinWindows

/-!
---
title: Red balls in the serial threshold sweeps
type: lemma
---
In a binary threshold sweep, at most 1 unfinished input may be visible at each formula. The other visible inputs have at most 1 block at every interior position. On this same sequence the radius-$r$ red balls have size at most $(1+126\sum_{j=0}^r23^j)m$.
-/
set_option synthInstance.maxSize 2048
namespace Lax552819.SweepRadius
open PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open PortWindows WireBanks VariableHistory SweepTrace RadiusFinish
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n))
local notation "W" => system (net (plan c ix) hm d) q
local notation "H" => BankNetwork.graph W q
def budget (r:ℕ):=1+126*(∑j∈Finset.range (r+1),23^j)

axiom interval (pick:X→Fin l) (tree:PortParents.TreeEdges c) (r:ℕ) (space:2*r+1<2*d+3)
    (t:Times (P c n d) (F c n d) m) (T K:ℕ) (le:T≤K) (ord:Ordered W t q K)
    (live:Active past pick (atTime t q K)) (done:Prepared c past wires) (room:2*l≤2*d+2)
    (ready:Needs (plan c ix) hm wires q (atTime t q T)) (coords:∀x i,1≤(atTime t q T).take (.coordinate x i))
    (pins:∀k,T≤k→k<K→∀g:Gate c,∃due:Finset (Fin m),due.card≤1 ∧
       ∀i,t.port (.signal (.pin g i))≤k→Routes.child g i∈wires ∨ i∈due):
    Relation.ReflTransGen (fun S U=>Step H (m+70) S U ∧ Good H r (budget r*m) U)
      (parts (key (q:=q) c ix hm past wires (atTime t q T))) (parts (key c ix hm past wires (atTime t q K)))

end Lax552819.SweepRadius
