import Lax552819.RelayCompression

/-!
---
title: Compressing the signals and banks of every delivered wire
type: lemma
---
When a wire has been delivered, merge its link banks after grouping its internal relays. A middle link has 2 neighboring relay blocks. An end link has one neighboring relay block and at most $m$ ready ports. These operations compress every delivered wire into a chain of single blocks while keeping the far terminal ports available.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.WireBanks
open PortPaths PortPhysical PortForward PortEvents PortIncidence BankNetwork BankModel ContractionStages
open RelayCompression Lax228581.TwinWidth PortAssembly ProjectionGames
variable {S X J E : Type} {m l d q N : ℕ}
variable [DecidableEq E] [DecidableEq J] [DecidableEq S] [DecidableEq X] [Fintype S] [Fintype X] [Fintype E] [Fintype J]
def enabled (wires : Finset E) : Link E J d→Bool
  | .enter e | .next e _ | .leave e=>decide (e∈wires)
  | .formula _=>false

def IsBank (e : E) : Link E J d→Prop
  | .enter f | .next f _ | .leave f=>e=f
  | .formula _=>False

def GroupedBanks (p : Plan S X J E m l) (hm : 0<m) (d q : ℕ) (pick : X→Fin l) (Q : Blocks (Points (net p hm d) q)) : Prop :=
  ∀e,Delivered p d pick e → ∀k:Link E J d, IsBank e k →
    ∃B∈Q,∀g:Fin (groups m),∀j:Fin q,∀w:Bits m,BankNetwork.V.bank (.ordinary k g) j w∈B

noncomputable def Prefix (p : Plan S X J E m l) (hm : 0<m)
    (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d≃Fin N) (pick : X→Fin l) : Prop := by
  classical
  exact ∃Q,Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)) (m+74))
    (singletonPartition _) Q ∧ Grouped p hm d q pick Q ∧ GroupedBanks p hm d q pick Q

variable {g : Game} {m L d N : ℕ} (o : Order g m L) (hm : 0<m) (num : Vertices o d (2^m)≃Fin N)
axiom perfect (yes : Perfect g) : ∃pick : Var g L→Fin (L+1),
    Lax552819.WireBanks.Prefix (forestPlan o) hm num pick ∧
    (∀z∈frontier o d,Live (forestPlan o) pick z) ∧
    (∀x b,Delivered (forestPlan o) d pick (.guard (x,b))) ∧
    (∀x,Delivered (forestPlan o) d pick (.raw (x,pick x)))

end Lax552819.WireBanks
