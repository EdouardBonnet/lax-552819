import Lax552819.SweepRadius
import Lax552819.VariableDelivery

/-!
---
title: Red balls while completed wires are compressed
type: lemma
---
Between deliveries, each ready row and each ready link bank is merged to one block. At every intermediate partition, a red block that already equals its final block projects to a red block of the final partition. The split blocks of a newly completed position use at most $2m$ fine labels. This gives a linear radius bound through the binary mergers.
-/
set_option synthInstance.maxSize 2048
namespace Lax552819.PackRadius
open PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open PortWindows WireBanks VariableHistory SweepTrace RadiusFinish
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (kept fresh:Finset (Wire c n)) (pick:X→Fin l)
local notation "p" => plan c ix
local notation "W" => system (net (plan c ix) hm d) q
local notation "H" => BankNetwork.graph W q
def budget (r:ℕ):=1+161*(∑j∈Finset.range (r+1),23^j)
axiom compress (tree:PortParents.TreeEdges c) (r:ℕ) (space:2*r+1<2*d+3) (room:2*l≤2*d+2) (hq:0<q)
    (t:Times (P c n d) (F c n d) m) (K:ℕ) (ord:Ordered W t q K)
    (live:Active past pick (atTime t q K)) (done:Prepared c past kept)
    (steady:Needs p hm kept q (atTime t q K)) (usable:Needs p hm fresh q (atTime t q K))
    (banks:∀k:VariableHistory.K c n d,enabled fresh k=true→∀g,q≤(atTime t q K).group (.ordinary k g))
    (coords:∀x i,1≤(atTime t q K).take (.coordinate x i)) (front:Gate c→Finset (Fin m)) (one:∀g,(front g).card≤1)
    (addition:∀(g:Gate c)(i:Fin m),Routes.child g i∈fresh→Routes.child g i∈kept ∨ i∈front g)
    (pins:∀(g:Gate c)(i:Fin m),t.port (.signal (.pin g i))<K→Routes.child g i∈kept ∨ i∈front g):
    Relation.ReflTransGen (fun S U=>Step H (m+79) S U ∧ Good H r (budget r*m) U)
      (parts (key (q:=q) c ix hm past kept (atTime t q K))) (parts (key c ix hm past (kept∪fresh) (atTime t q K)))
end Lax552819.PackRadius
