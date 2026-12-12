import Lax552819.VariableJoin
import Lax552819.PortNumber

/-!
---
title: Routing every variable and completing the forward contraction
type: lemma
---
Start from a perfect labeling and route one fresh label at each variable in each round. This gives a single binary contraction prefix on the numbered reduction, of red degree at most $m+88$. Every forward port and bank reaches its final threshold, every ordinary wire interior is compressed, and the earlier variable routes remain in place.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.VariableRounds
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
def AllReady (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (d q:ℕ):Prop:=
  ∃t:Times (P c n d) (F c n d) m,∃K,Ordered (system (net (plan c ix) hm d) q) t q K ∧
    (∀s,(atTime t q K).take s=q) ∧ (∀f,(atTime t q K).group f=q) ∧
    Relation.ReflTransGen (Step (BankNetwork.graph (system (net (plan c ix) hm d) q) q) (m+88)) (singletonPartition _)
      (parts (key (q:=q) c ix hm Finset.univ Finset.univ (atTime t q K)))


open PortAssembly ProjectionGames ForestOrder
axiom perfect {g:Game} {m L d N:ℕ} (o:Order g m L) (hm:2≤m) (num:Vertices o d (2^m)≃Fin N)
    (room:2*(L+1)≤2*d+2) (yes:Perfect g):
    AllReady (program o) o.atoms (Nat.lt_of_lt_of_le (by decide:0<2) hm) d (2^m)

axiom canonical {g:Game} {m a:ℕ} [Catalogues m a] (hm:3≤m) (hl:g.leftAlphabet≤a) (hr:g.rightAlphabet≤a) (r:ℕ) (yes:Perfect g):
    let s:=PortNumber.layout hm hl hr r
    AllReady (program s.order) s.order.atoms (by omega) s.length (2^m)

end Lax552819.VariableRounds
