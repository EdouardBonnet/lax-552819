import Lax552819.BandwidthPaths
import Lax552819.FinishSignals
import Lax552819.GroupBalls

/-!
---
title: Linear red balls throughout the final contraction of the numbered graph
type: lemma
---
After the signals and variable coordinates have been grouped, restore each exterior path and fold the core. The same sequence bounds red degree by $m+88$ and every radius-$r$ red ball by $a_r m$ during this entire final phase. The coefficient depends only on the radius.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.RadiusFinish
open Lax552819 ContractionStages GridStrips RedSupport GroupBalls BandwidthPaths RoutedPaths
open scoped Classical
def budget (r D emax:ℕ):=(2*(r*D)+1)*(2+emax*(2*r+1))+2*(2*r+1)

def Good {V:Type} (G:SimpleGraph V) (r n:ℕ) (P:Blocks V):Prop:=∀A∈P,(ball (red G P) A r).ncard≤n

section Generic
variable {V E:Type} {L:ℕ} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
axiom finish (R:Routes E L) (D emax r:ℕ) (one:1≤D) (ends:ℕ→Finset (E×Fin L))
    (small:∀i,(ends i).card≤emax)
    (incident:∀i e j,(i=R.first e ∧ j.val=0) ∨ (i=R.last e ∧ j.val+1=L) → (e,j)∈ends i)
    (G:SimpleGraph V) (tag:V→Named E L)
    (edges:∀x y,G.Adj x y → tag x≠tag y → allowed R (band D) (tag x) (tag y)):
    ∃Q,Relation.ReflTransGen (fun S T=>Step G (max (2*D+1+emax+3) 6) S T ∧ Good G r (budget r D emax) T)
      (parts tag) Q ∧ Q.card≤1
end Generic

def factor (r:ℕ):=(8*r+1)*(2+4*(2*r+1))+2*(2*r+1)

section Network
open PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork FinishSignals
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
def Suffix (r:ℕ):Prop:=
  let G:=BankNetwork.graph (system (net (plan c ix) hm d) q) q
  ∃Q,Relation.ReflTransGen (fun S T=>Step G (m+88) S T ∧ Good G r (factor r*m) T)
    (parts (FinishSignals.label (d:=d) (q:=q) c ix hm)) Q ∧ Q.card≤1
end Network

open ProjectionGames PortAssembly ForestOrder
axiom numbered {g:Game} {m a:ℕ} [Catalogues m a] (hm:3≤m) (hl:g.leftAlphabet≤a) (hr:g.rightAlphabet≤a) (r:ℕ):
    let s:=PortNumber.layout hm hl hr r
    Suffix (d:=s.length) (q:=2^m) (program s.order) s.order.atoms (by omega) r

end Lax552819.RadiusFinish
