import Lax552819Proofs.SharpCore.Physical
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.SharpCore
open Lax552819 PortProgram PortPhysical PortPaths PortEvents BankModel BankNetwork GridStrips ContractionStages Lax228581.TwinWidth
open Lax552819.VariableHistory Lax552819.FinishSignals Lax552819.RoutedPaths Lax552819.BandwidthPaths
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)

variable (space:2*Lax552819.PortCore.length X l v f n m≤2*d+2)
local notation "chart" => tag (d:=d) c ∘ label (q:=q) c ix hm
local notation "R" => pathMap (d:=d) c ix space
local notation "W" => system (net (plan c ix) hm d) q
theorem inlets (edges:PortParents.TreeEdges c):
    ∃ends:ℕ→Finset (Wire c n×Fin (len d)),(∀i,(ends i).card≤4) ∧
      ∀i e j,(i=(pathMap c ix space).first e ∧ j.val=0) ∨ (i=(pathMap c ix space).last e ∧ j.val+1=len d) →
        (e,j)∈ends i:=by
  classical
  let first:=fun e:Wire c n=>number c (signalLoc c ((plan c ix).start e))
  let last:=fun e:Wire c n=>number c (sinkLoc c ((plan c ix).stop e))
  let low (i:ℕ):=(Finset.univ.filter (fun e=>first e=i)).image (fun e=>(e,(0:Fin (len d))))
  let high (i:ℕ):=(Finset.univ.filter (fun e=>last e=i)).image (fun e=>(e,Fin.last (2*d+2)))
  have si:Function.Injective (fun s:SignalName X l v f n=>number c (signalLoc c s)):=by
    intro a b same;exact signalUnique c (unique c _ _ (signalPossible c a) (signalPossible c b) same)
  have ti:Function.Injective (fun s:Sink (SignalName X l v f n) X (Gate c) m l=>number c (sinkLoc c s)):=by
    intro a b same;exact sinkUnique c (unique c _ _ (sinkPossible c a) (sinkPossible c b) same)
  have small (i:ℕ):(low i∪high i).card≤4:=
    (Finset.card_union_le ..).trans (Nat.add_le_add (Finset.card_image_le.trans
      (PortCore.small_fiber (start c ix) _ si (PortParents.starts_bound c ix edges) i))
      (Finset.card_image_le.trans (PortCore.small_fiber (plan c ix).stop _ ti (PortParents.stops_bound c ix) i)))
  have incident (i:ℕ) (e:Wire c n) (j:Fin (len d)) (ends:(i=(pathMap c ix space).first e ∧ j.val=0) ∨ (i=(pathMap c ix space).last e ∧ j.val+1=len d)):
      (e,j)∈low i∪high i:=by
    rcases ends with ⟨rfl,h⟩|⟨rfl,h⟩
    · obtain rfl:j=0:=Fin.ext h
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩)
    · obtain rfl:j=Fin.last (2*d+2):=Fin.ext (by dsimp [len] at h;change j.val=2*d+2;omega)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩)
  exact ⟨fun i=>low i∪high i,small,incident⟩

include space in
theorem closed (edges:PortParents.TreeEdges c) (room:2*l≤2*d+2) (initial:Compact c ix hm d q):
    ∃Q,Relation.ReflTransGen (Step (BankNetwork.graph W q) (m+88)) (singletonPartition _) Q ∧ Q.card≤1:=by
  classical
  obtain ⟨ends,small,incident⟩:=inlets c ix space edges
  obtain ⟨Q,tail,one⟩:=Lax552819.BandwidthPaths.finish R (span m) 4 ends small incident
      (BankNetwork.graph W q) chart (fun x y h _=>physical c ix hm space room x y h)
  have width:max (2*span m+1+4+3) 6≤m+88:=by dsimp [span];omega
  have final:Relation.ReflTransGen (Step (BankNetwork.graph W q) (m+88)) (parts chart) Q:=by
    apply Relation.ReflTransGen.mono _ _ _ tail
    rintro _ _ ⟨merge,red⟩;exact ⟨merge,fun part mem=>(red part mem).trans width⟩
  rw [←charts c ix hm] at final
  exact ⟨Q,initial.trans final,one⟩

theorem numberChain {U T:Type} {fu:Fintype U} {du:DecidableEq U} [Fintype T] [DecidableEq T]
    (e:U≃T) (G:SimpleGraph T) (b:ℕ) {Q:Finset (Finset U)}
    (run:Relation.ReflTransGen (@Step U du (G.comap e) b) (@singletonPartition U fu du) Q)
    (one:Q.card≤1):Nonempty (PartitionSequence G b):=by
  letI:Fintype U:=fu
  letI:DecidableEq U:=du
  obtain ⟨seq⟩:=Restriction.of_chain run one
  exact ⟨Lax228581Proofs.Main.mapIsoPartitionSequence (SimpleGraph.Iso.comap e G) seq⟩

section Numbered
open ProjectionGames PortAssembly ForestOrder PortConstruction PortFormulas
theorem possible {g:Game} {m:ℕ} (yes:Perfect g):Possible g m:=by
  classical
  obtain ⟨left,right,all⟩:=yes
  intro t
  let row:Tuple g t.val.2:=(fun x=>left x.val,right t.val.1)
  have wins:Compatible g t.val.2 row:=by
    intro e he
    have good:=all e
    change g.project e (left (g.left e))=right (g.right e) at good
    exact good.trans (congrArg right (t.property.2 e he))
  exact ⟨row,by simpa [PortCircuit.tuples] using wins⟩

theorem layoutSpace {g:Game} {m a:ℕ} [Catalogues m a] (hm:3≤m) (hl:g.leftAlphabet≤a) (hr:g.rightAlphabet≤a) (r:ℕ):
    2*Lax552819.PortCore.relayLength g m≤2*(PortNumber.layout hm hl hr r).length+2:=by
  let s:=PortNumber.layout hm hl hr r
  have bound:=Lax552819.PortCore.relay_bound g m a hl hr
  have enough:Lax552819.PortCore.relayLength g m≤s.length:=by
    dsimp only [s,PortNumber.layout,Lax552819.PortCore.relayCount]
    dsimp only at bound
    omega
  have space:2*Lax552819.PortCore.relayLength g m≤2*s.length+2:=by omega
  exact space

/--
---
conclusion: Lax552819.SharpCore.canonical
---
Order the pins of each formula around its bank and interleave the two kinds of local ends with their variable path. Core edges now span at most $\lceil m/2\rceil+3$ positions and each core position receives at most 4 exterior path ends. Restore the paths and concatenate this contraction with the verified prefix on the same numbered graph.
-/
theorem canonical {g:Game} {m a:ℕ} [Catalogues m a] (hm:3≤m) (hl:g.leftAlphabet≤a) (hr:g.rightAlphabet≤a)
    (r:ℕ) (yes:Perfect g):
    Nonempty (PartitionSequence (PortSchedules.output hm (PortNumber.layout hm hl hr r)).edges (m+88)):=by
  let s:=PortNumber.layout hm hl hr r
  have room:=VariableRounds.layoutRoom hm hl hr r
  have space:=layoutSpace hm hl hr r
  have positive:0<m:=by omega
  let D:=net (plan (program s.order) s.order.atoms) positive s.length
  let G:=(PortAssembly.output s.order positive s.length (2^m) s.numbering).edges
  have eq:G.comap ((BankModel.equiv D).trans s.numbering)=BankNetwork.graph (system D (2^m)) (2^m):=
    Lax552819.BankModel.numbered D s.numbering
  obtain ⟨Q,run,one⟩:=closed (program s.order) s.order.atoms positive space (PortParents.forest_edges _) room
    (Lax552819.FinishSignals.canonical hm hl hr r yes)
  rw [←eq] at run
  have result:=numberChain ((BankModel.equiv D).trans s.numbering) G (m+88) run one
  change Nonempty (PartitionSequence (PortSchedules.output hm s).edges (m+88))
  rw [PortSchedules.output,if_pos (possible yes)]
  exact result

end Numbered

end Lax552819Proofs.SharpCore
