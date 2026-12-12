import Lax552819.RouteRadius
import Lax552819Proofs.PrefixRadius.Hub
import Lax552819Proofs.PrefixRadius.First
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.RouteRadius
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.VariableSpine
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
local notation "sys" => system (net (plan c ix) hm d) q

/--
---
conclusion: Lax552819.RouteRadius.route
---
When the endpoint blocks merge, count the preimages of the new hub and entry blocks. A hub contains at most 1 old hub, 1 guard, $m$ raw ports and $2m$ bank labels. During absorption each path has a routed prefix and an unabsorbed suffix. Their sole contact across the cut adds 1 local edge. The same binary steps therefore satisfy the radius bound throughout both operations.
-/
theorem route (past:Finset (Atom X l)) (wires:Finset (Wire c n)) (tree:PortParents.TreeEdges c) (r:ℕ) (space:2*r+1<2*d+3) (pick:X→Fin l)
    (t:Times (P c n d) (F c n d) m) (K:ℕ) (ord:Ordered sys t q K)
    (fresh:∀x:X,(x,pick x)∉past) (active:Active past pick (atTime t q K)) (room:2*l≤2*d+2)
    (done:Prepared c (nextLabels past pick) wires) (ready:Needs (plan c ix) hm wires q (atTime t q K))
    (coords:∀x i,1≤(atTime t q K).take (.coordinate x i))
    (banks:∀x g,q≤(atTime t q K).group (.raw x (pick x) g))
    (guards:∀x,q≤(atTime t q K).take (.signal (.guard x (pick x))))
    (pins:∀g i,t.port (.signal (.pin g i))<K→Routes.child g i∈wires):
    Relation.ReflTransGen (fun S U=>Step (BankNetwork.graph sys q) (m+88) S U ∧ RadiusFinish.Good (BankNetwork.graph sys q) r (PackRadius.budget r*m) U)
      (parts (key (q:=q) c ix hm past wires (atTime t q K)))
      (parts (key c ix hm (nextLabels past pick) wires (atTime t q K))):=by
  let A:=atTime t q K
  let H:=BankNetwork.graph sys q
  let labels:=nextLabels past pick
  let test:=RadiusFinish.Good H r (Lax552819.PackRadius.budget r*m)
  have bd:=Lax552819.PortIncidence.program_bounded c ix tree
  have w:=RawHistory.window (net (plan c ix) hm d) labels A A (fun _=>false) q (RelayCompression.known t q K sys ord)
  have live:Active labels pick A:=fun x b g h=>(active x b g h).imp_left (Finset.mem_union_left _)
  have chosen (x:X):(x,pick x)∈labels:=Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have safe (g:Gate c) (i:Fin m) (b:Fin (groups m)) (on:0<A.group (.ordinary (.leave (.child g i)) b))
      (target:(sys).role (.ordinary (.leave (.child g i)) b) (.signal (.pin g i))=.target):Routes.child g i∈wires:=by
    have same:=ord.target _ _ target
    apply pins g i
    change 0<(if t.bank _<K then q else 0) at on
    split at on <;> omega
  have beginRoute:=VariableJoin.gather c ix hm past wires bd pick t K ord fresh active room done ready coords banks guards
  have gathered:=Between.check H (m+88) _ _ test (GridStrips.partition_parts _)
    (HubRadius.gatherBetween c ix hm past wires pick A tree r space room w live done ready coords banks guards safe) beginRoute
  have last:=VariableSpine.walkChecked c ix hm past wires bd pick t K ord live room done ready coords test
    (fun seen old now k=>RouteStage.good c ix hm labels wires seen now k pick A tree r space room chosen old done ready coords w live safe)
  exact gathered.trans (RadiusFirst.grow H r m (by omega:m+70≤m+88) le_rfl (VariableSpine.checkedRetype H _ test _ _ last))
end Lax552819Proofs.RouteRadius
