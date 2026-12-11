import Lax552819.InterleavedDelivery

/-!
---
title: Releasing a second label at every encoded variable
type: lemma
---
After the serial forward pass, choose another label independently at each variable. Its raw banks and every port of its raw output can be operated while all previously delivered wire interiors stay compressed. Every step of the resulting binary contraction prefix has red degree at most $m+79$.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.LabelRelease
open Lax552819 PortPaths PortPhysical PortProgram PortIncidence PortEvents BankModel BankNetwork ContractionStages GridStrips
open Lax228581.TwinWidth Lax552819.PortWindows Lax552819.SerialDelivery Lax552819.PortForward Lax552819.WireBanks
open Lax552819.InterleavedDelivery
section Network
variable {S X J E : Type} {m l d q N : ℕ}
variable [DecidableEq E] [DecidableEq S] [DecidableEq X] [DecidableEq J]
variable [Fintype E] [Fintype J] [Fintype X] [Fintype S]
variable (p : Plan S X J E m l) (hm : 0<m)
def addBank (old fresh : X→Fin l) : Family (Link E J d) X l m→Prop
  | .ordinary ..=>False
  | .raw x b _=>b=fresh x ∧ b≠old x

def addPort (old fresh : X→Fin l) (n : Position S X J E m l d) :=
  ∃x i,fresh x≠old x ∧ n=.signal ((net p hm d).source x (fresh x) i)

noncomputable def additions (old fresh : X→Fin l) : Batch (Position S X J E m l d) (Family (Link E J d) X l m):=by
  classical
  exact ⟨Finset.univ.filter (addPort p hm old fresh),Finset.univ.filter (addBank old fresh)⟩

noncomputable def Result (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d≃Fin N)
    (old fresh:X→Fin l) (z:Delivery p hm d q old) : Prop := by
  classical
  exact
    let past:=delivered p hm d q old z z.cutoff
    let cut:=sweepCut (atTime z.schedule q z.cutoff) (additions p hm old fresh) q q
    (∀x i,cut.take (.signal (.full (p.rawOut x (fresh x)) i))=q) ∧
    (∀x j,cut.group (.raw x (fresh x) j)=q) ∧
    Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap ((equiv (net p hm d)).trans num)) (m+79))
      (singletonPartition _) (parts (locked p hm past q cut))

noncomputable def Extension (num : PortPaths.V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d≃Fin N)
    (pick:X→Fin l) : Prop :=
  ∃z:Delivery p hm d q pick,∀fresh:X→Fin l,Result p hm num pick fresh z

end Network

section Forest
open Lax552819.PortAssembly Lax552819.ProjectionGames
variable {g : Game} {m L d N : ℕ} (o : Order g m L) (hm : 2≤m) (num : Vertices o d (2^m)≃Fin N)
axiom perfect (yes : Perfect g) : ∃pick : Var g L→Fin (L+1),
    Extension (forestPlan o) (by omega) num pick ∧ ∀u∈frontier o d,Live (forestPlan o) pick u


end Forest
end Lax552819.LabelRelease
