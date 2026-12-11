import Lax552819.PortForward

/-!
---
title: Compressing the internal signals of delivered wires
type: lemma
---
After the forward pass, the ports of an internal relay can be combined when both incident link banks have been operated. The resulting partition has a single block at each relay of every delivered wire. On a perfect game this includes all private guard paths and all selected raw-to-occurrence paths.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.RelayCompression
open PortPhysical PortPaths PortIncidence PortForward BankNetwork BankModel ContractionStages Lax228581.TwinWidth
variable {S X J E : Type} {m l d q N : ℕ}
variable [DecidableEq E] [DecidableEq J] [DecidableEq S] [DecidableEq X]
variable [Fintype S] [Fintype X] [Fintype E] [Fintype J]
def Delivered (p : Plan S X J E m l) (d : ℕ) (pick : X→Fin l) (e : E) :=
  Live (d:=d) p pick (Full (p.start e)) ∧ Live (d:=d) p pick (.inl (p.stop e))

def Grouped (p : Plan S X J E m l) (hm : 0<m) (d q : ℕ) (pick : X→Fin l) (Q : Blocks (Points (net p hm d) q)) : Prop :=
  (∀n:Name S X J E m l d,Live p pick (site n) → ∃B∈Q,∀u:Fin q,BankNetwork.V.port (.signal n) u∈B) ∧
  (∀e,Delivered p d pick e → ∀j:Fin (d+1),∃B∈Q,∀i:Fin m,∀u:Fin q,BankNetwork.V.port (.signal (.relay e j i)) u∈B)

noncomputable def Prefix (p : Plan S X J E m l) (hm : 0<m)
    (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d≃Fin N) (pick : X→Fin l) : Prop := by
  classical
  exact ∃ Q,Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)) (m+67))
    (singletonPartition _) Q ∧ Grouped p hm d q pick Q

variable (p : Plan S X J E m l) (hm : 0<m)
axiom live (bounded : Bounded p) (hq : 0<q)
    (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d≃Fin N) (pick : X→Fin l) :
    ∃ Q,Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)) (m+67))
      (singletonPartition _) Q ∧ Grouped p hm d q pick Q

open PortAssembly ProjectionGames
variable {g : Game} {m L d N : ℕ} (o : Order g m L) (hm : 0<m) (num : Vertices o d (2^m)≃Fin N)
axiom perfect (yes : Perfect g) : ∃pick : Var g L→Fin (L+1),
    Prefix (forestPlan o) hm num pick ∧
    (∀z∈frontier o d,Live (forestPlan o) pick z) ∧
    (∀x b,Delivered (forestPlan o) d pick (.guard (x,b))) ∧
    (∀x,Delivered (forestPlan o) d pick (.raw (x,pick x)))

end Lax552819.RelayCompression
