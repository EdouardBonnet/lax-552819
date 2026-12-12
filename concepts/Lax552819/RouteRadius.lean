import Lax552819.PackRadius
import Lax552819.VariableJoin

/-!
---
title: Red balls while routing a fresh label at each variable
type: lemma
---
Group the selected endpoints and absorb their 2 local paths in order. Each intermediate partition has red degree at most $m+88$ and a radius-$r$ red ball contains at most $a_r m$ parts.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.RouteRadius
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.VariableSpine
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
local notation "sys" => system (net (plan c ix) hm d) q

axiom route (past:Finset (Atom X l)) (wires:Finset (Wire c n)) (tree:PortParents.TreeEdges c) (r:ℕ) (space:2*r+1<2*d+3) (pick:X→Fin l)
    (t:Times (P c n d) (F c n d) m) (K:ℕ) (ord:Ordered sys t q K)
    (fresh:∀x:X,(x,pick x)∉past) (active:Active past pick (atTime t q K)) (room:2*l≤2*d+2)
    (done:Prepared c (nextLabels past pick) wires) (ready:Needs (plan c ix) hm wires q (atTime t q K))
    (coords:∀x i,1≤(atTime t q K).take (.coordinate x i))
    (banks:∀x g,q≤(atTime t q K).group (.raw x (pick x) g))
    (guards:∀x,q≤(atTime t q K).take (.signal (.guard x (pick x))))
    (pins:∀g i,t.port (.signal (.pin g i))<K→Routes.child g i∈wires):
    Relation.ReflTransGen (fun S U=>Step (BankNetwork.graph sys q) (m+88) S U ∧ RadiusFinish.Good (BankNetwork.graph sys q) r (PackRadius.budget r*m) U)
      (parts (key (q:=q) c ix hm past wires (atTime t q K)))
      (parts (key c ix hm (nextLabels past pick) wires (atTime t q K)))

end Lax552819.RouteRadius
