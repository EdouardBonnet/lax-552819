import Lax552819.LabelRelease

/-!
---
title: Delivering and compressing the local path of an additional raw label
type: lemma
---
On a perfectly labeled game, retain the entire forward contraction through the private guards. Choose another label at every variable. The same prefix can be continued to prepare each new raw output, traverse its entire local path, and compress every internal relay row and link, while keeping all earlier deliveries compressed. The far endpoint has all its ports ready and every binary step has red degree at most $m+79$.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.RawRoutes
open Lax552819 PortProgram PortIncidence PortPaths PortEvents BankNetwork PortForward PortPhysical BankModel ContractionStages GridStrips
open Lax552819.WireBanks
open Lax552819.SerialDelivery Lax552819.InterleavedDelivery Lax552819.PortWindows Lax228581.TwinWidth
variable {X : Type} {m l v f n d q N : ℕ}
section Intervals
variable {S X J E : Type}
variable [DecidableEq E] [DecidableEq S] [DecidableEq X] [DecidableEq J]
variable [Fintype E] [Fintype J] [Fintype X] [Fintype S]
variable (p:Plan S X J E m l) (hm:0<m) (wires:Finset E) 
noncomputable def atCut (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d ≃ Fin N)
    (A:NetworkCut S X J E m l d) : Prop:=by
  classical
  exact Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)) (m+79))
    (singletonPartition _) (parts (locked p hm wires q A))

end Intervals

section Program
variable [Fintype X] [DecidableEq X] (c:Program X m l v f) (ix:Atom X l≃Fin n)
variable (fresh:X→Fin l)
def freshW : Finset (Wire c n):=Finset.univ.image (fun x:X=>Routes.raw (x,fresh x))
noncomputable def Reached (hm:0<m) (num:PortProgram.V c n d q≃Fin N) (old:X→Fin l) : Prop:=by
  classical
  let p:=plan c ix
  exact ∃z:Delivery p hm d q old, ∀fresh:X→Fin l,
    ∃B:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d,
    let A:=atTime z.schedule q z.cutoff
    (∀n,A.take n≤B.take n) ∧ (∀f,A.group f≤B.group f) ∧
    (∀x, (∀i,B.take (.signal (.full (.raw (x,fresh x)) i))=q) ∧
         (∀g,B.group (.raw x (fresh x) g)=q) ∧
         (∀i,B.take (.signal (.full (.copy (x,fresh x) 0) i))=q) ∧
         (∀j i,B.take (.signal (.relay (.raw (x,fresh x)) j i))=q) ∧
         ∀k:Link (Wire c n) (Gate c) d,enabled ({.raw (x,fresh x)}:Finset (Wire c n)) k=true → ∀g,B.group (.ordinary k g)=q) ∧
    atCut p hm ((delivered p hm d q old z z.cutoff)∪freshW c fresh) num B
end Program

section Forest
open PortAssembly ProjectionGames
variable {g:Game} {m L d N : ℕ} (o:Order g m L) (hm:2≤m) (num:Vertices o d (2^m)≃Fin N)
axiom perfect (yes:Perfect g) : ∃pick:Var g L→Fin (L+1),
    Reached (program o) o.atoms (by omega) num pick ∧ ∀u∈frontier o d,Live (forestPlan o) pick u
end Forest
end Lax552819.RawRoutes
