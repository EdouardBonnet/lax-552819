import Lax552819.PortWindows
import Lax552819.SerialDelivery

/-!
---
title: Compressing each delivered wire during the forward contraction
type: lemma
---
On a perfectly labelable game, the forward contraction can advance from each serial delivery deadline to the next while keeping earlier deliveries compressed. After each deadline it groups every newly delivered relay row and link bank. Every binary merger has width at most $m+79$, up to and including the activation of all formula roots, the collector output and every private guard.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.InterleavedDelivery
open PortPaths PortPhysical PortIncidence PortEvents BankModel BankNetwork ContractionStages GridStrips
open Lax228581.TwinWidth PortWindows PortForward SerialDelivery
section Network
variable {S X J E : Type} {m l d q N : ℕ}
variable [DecidableEq E] [DecidableEq S] [DecidableEq X] [DecidableEq J]
variable [Fintype E] [Fintype J] [Fintype X] [Fintype S]
variable (p : Plan S X J E m l) (hm : 0<m)
noncomputable def delivered (d q : ℕ) (pick : X→Fin l) (z : Delivery p hm d q pick) (k : ℕ) : Finset E:=by
  classical
  exact Finset.univ.filter (fun e=>Live (d:=d) p pick (.inl (p.stop e)) ∧ z.finish (p.stop e)<k)

noncomputable def Run (p : Plan S X J E m l) (hm : 0<m)
    (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d≃Fin N) (pick : X→Fin l) : Prop := by
  classical
  let H:=(PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)
  exact ∃z : Delivery p hm d q pick,
    let wires:=delivered p hm d q pick z
    let state (active : Finset E) (time : ℕ):=parts (locked p hm active q (atTime z.schedule q time))
    (∀k≤z.cutoff,Relation.ReflTransGen (Step H (m+79)) (singletonPartition _) (state (wires k) k)) ∧
    ∀k<z.cutoff,Relation.ReflTransGen (Step H (m+70)) (state (wires k) k) (state (wires k) (k+1)) ∧
       Relation.ReflTransGen (Step H (m+79)) (state (wires k) (k+1)) (state (wires (k+1)) (k+1))

end Network

section Forest
open PortAssembly ProjectionGames PortProgram
variable {g : Game} {m L d N : ℕ} (o : Order g m L) (hm : 2≤m) (num : Vertices o d (2^m)≃Fin N)
axiom perfect (yes : Perfect g) : ∃pick : Var g L→Fin (L+1),
    Run (forestPlan o) (by omega) num pick ∧
    (∀z∈frontier o d,Live (forestPlan o) pick z) ∧
    (∀x b,Lax552819.RelayCompression.Delivered (forestPlan o) d pick (.guard (x,b))) ∧
    (∀x,Lax552819.RelayCompression.Delivered (forestPlan o) d pick (.raw (x,pick x)))

end Forest
end Lax552819.InterleavedDelivery
