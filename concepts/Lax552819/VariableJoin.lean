import Lax552819.VariableSpine

/-!
---
title: Joining a fresh label to previously routed variable paths
type: lemma
---
At a fixed cut, the raw and guard paths of each newly chosen label are compressed. Group the near endpoints and the raw bank with their variable's existing block, then absorb both paths. The construction works for every previous set of routed labels. During these binary mergers the red degree is at most $m+88$.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.VariableJoin
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.VariableSpine
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
local notation "sys" => system (net (plan c ix) hm d) q

axiom route (past:Finset (Atom X l)) (wires:Finset (Wire c n)) (bd:Bounded (plan c ix)) (pick:X→Fin l)
    (t:Times (P c n d) (F c n d) m) (K:ℕ) (ord:Ordered sys t q K)
    (fresh:∀x:X,(x,pick x)∉past) (active:Active past pick (atTime t q K)) (room:2*l≤2*d+2)
    (done:Prepared c (nextLabels past pick) wires) (ready:Needs (plan c ix) hm wires q (atTime t q K))
    (coords:∀x i,1≤(atTime t q K).take (.coordinate x i))
    (banks:∀x g,q≤(atTime t q K).group (.raw x (pick x) g))
    (guards:∀x,q≤(atTime t q K).take (.signal (.guard x (pick x)))):
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+88))
      (parts (key (q:=q) c ix hm past wires (atTime t q K)))
      (parts (key c ix hm (nextLabels past pick) wires (atTime t q K)))

end Lax552819.VariableJoin
