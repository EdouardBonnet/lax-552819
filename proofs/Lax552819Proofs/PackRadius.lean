import Lax552819.PackRadius
import Lax552819Proofs.PrefixRadius.Pack
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.PackRadius
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.SweepTrace Lax552819.RadiusFinish
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (kept fresh:Finset (Wire c n)) (pick:X→Fin l)
local notation "p" => plan c ix
local notation "W" => system (net (plan c ix) hm d) q
local notation "H" => BankNetwork.graph W q
/--
---
conclusion: Lax552819.PackRadius.compress
---
Enclose an intermediate partition between the ready fine blocks and the compressed blocks. Red adjacency projects to the latter whenever its endpoints lie in different compressed blocks. The new block at a wire interior contains at most $m$ ready port labels or $2m$ ready bank labels. A wire already compressed retains just 1 possible block per position. Apply the ordinary-group and formula-arm counts to each binary merger.
-/
theorem compress (tree:PortParents.TreeEdges c) (r:ℕ) (space:2*r+1<2*d+3) (room:2*l≤2*d+2) (hq:0<q)
    (t:Times (P c n d) (F c n d) m) (K:ℕ) (ord:Ordered W t q K)
    (live:Active past pick (atTime t q K)) (done:Prepared c past kept)
    (steady:Needs p hm kept q (atTime t q K)) (usable:Needs p hm fresh q (atTime t q K))
    (banks:∀k:VariableHistory.K c n d,enabled fresh k=true→∀g,q≤(atTime t q K).group (.ordinary k g))
    (coords:∀x i,1≤(atTime t q K).take (.coordinate x i)) (front:Gate c→Finset (Fin m)) (one:∀g,(front g).card≤1)
    (addition:∀(g:Gate c)(i:Fin m),Routes.child g i∈fresh→Routes.child g i∈kept ∨ i∈front g)
    (pins:∀(g:Gate c)(i:Fin m),t.port (.signal (.pin g i))<K→Routes.child g i∈kept ∨ i∈front g):
    Relation.ReflTransGen (fun S U=>Step H (m+79) S U ∧ Good H r (Lax552819.PackRadius.budget r*m) U)
      (parts (key (q:=q) c ix hm past kept (atTime t q K))) (parts (key c ix hm past (kept∪fresh) (atTime t q K))):=by
  let A:=atTime t q K
  have known:=RelayCompression.known t q K W ord
  have w:=RawHistory.window (net (plan c ix) hm d) past A A (fun _=>false) q known
  apply Between.check H (m+79) _ _ _ (GridStrips.partition_parts _)
  · intro S part lo hi
    apply between c ix hm past kept fresh pick A tree r space room w live done steady usable banks coords front one addition _ S part lo hi
    intro g i b nonzero target
    have same:=ord.target _ _ target
    apply pins g i
    change 0<(if t.bank _<K then q else 0) at nonzero
    split at nonzero <;> omega
  · exact Lax552819.VariableDelivery.compress c ix hm past kept fresh hq (Lax552819.PortIncidence.program_bounded c ix tree)
      pick t K ord live done room steady usable coords banks
end Lax552819Proofs.PackRadius
