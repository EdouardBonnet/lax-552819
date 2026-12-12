import Lax552819.EarlyRadius
import Lax552819Proofs.RadiusFinish
import Lax552819Proofs.Restriction
import Lax552819Proofs.RedSupport

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.RadiusNumber
open Lax552819 ContractionStages Widths RadiusFinish Lax228581.TwinWidth

variable {U V:Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
theorem singletonGood (G:SimpleGraph U) (r b:ℕ) (pos:0<b):Good G r b (singletonPartition U):=by
  classical
  have empty (A B:Finset U):¬(RedSupport.red G (singletonPartition U)).Adj A B:=by
    intro e;obtain ⟨a,b,h⟩:=RedSupport.edge_mixed e
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp a
    obtain ⟨y,_,rfl⟩:=Finset.mem_image.mp b
    by_cases adj:G.Adj x y
    · exact h (.inl (by simpa using adj))
    · exact h (.inr (by simpa using adj))
  intro A _
  have cover:GroupBalls.ball (RedSupport.red G (singletonPartition U)) A r⊆{A}:=by
    rintro B ⟨w,_⟩
    cases w with | nil=>rfl | cons e _=>exact False.elim (empty _ _ e)
  exact (Set.ncard_le_ncard cover).trans (by simp;omega)

omit [Fintype U] [Fintype V] [DecidableEq U] in
theorem edgeIff {G:SimpleGraph U} {G':SimpleGraph V} (e:G ≃g G') (P:Blocks U) (A B:Finset U):
    (RedSupport.red G' (P.image (Finset.image e.toEquiv))).Adj (A.image e.toEquiv) (B.image e.toEquiv) ↔
    (RedSupport.red G P).Adj A B:=by
  classical
  have inj:Function.Injective (Finset.image (e.toEquiv:U→V)):=Finset.image_injective e.toEquiv.injective
  have below (a:Finset U): a.image e.toEquiv∈P.image (Finset.image e.toEquiv) ↔ a∈P:=by
    constructor
    · rintro h;obtain ⟨c,hc,eq⟩:=Finset.mem_image.mp h;exact (inj eq) ▸ hc
    · exact Finset.mem_image_of_mem _
  simp only [RedSupport.red,SimpleGraph.fromRel_adj,inj.ne_iff,below,Lax228581Proofs.Main.homogeneous_image]

theorem transfer {G:SimpleGraph U} {G':SimpleGraph V} (e:G ≃g G') (P:Blocks U) (r b:ℕ)
    (ok:Good G r b P):Good G' r b (P.image (Finset.image e.toEquiv)):=by
  classical
  let f:=Finset.image e.toEquiv
  let back:=Finset.image e.symm.toEquiv
  have inv (a:Finset U):back (f a)=a:=by ext x;simp [f,back]
  have reverse (a:Finset V):f (back a)=a:=by ext x;simp [f,back]
  let H:=RedSupport.red G P
  let K:=RedSupport.red G' (P.image f)
  let hom:K →g H:=⟨back,fun {a b} edge=>(edgeIff e P _ _).mp (by change K.Adj (f (back a)) (f (back b));simpa only [reverse] using edge)⟩
  rintro _ he
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp he
  have sub:GroupBalls.ball K (f a) r⊆f '' GroupBalls.ball H a r:=by
    rintro k ⟨w,within⟩
    refine ⟨back k,?_,reverse k⟩
    let v:=w.map hom
    have length:v.length≤r:=by simpa [v] using within
    exact (inv a) ▸ (show back k∈GroupBalls.ball H (back (f a)) r from ⟨v,length⟩)
  exact ((Set.ncard_le_ncard sub).trans_eq (Set.ncard_image_of_injective _ (Finset.image_injective e.toEquiv.injective))).trans (ok a ha)

theorem numbered {Y:Type} {fy:Fintype Y} {dy:DecidableEq Y} (F:Widths.Graph) (e:Y≃Fin F.n) (r b d:ℕ) (pos:0<b) {Q:Blocks Y}
    (path:Relation.ReflTransGen (fun S T=>@Step Y dy (F.edges.comap e) d S T ∧ Good (F.edges.comap e) r b T) (@singletonPartition Y fy dy) Q)
    (one:Q.card≤1):∃s:PartitionSequence F.edges d,RedBallBound s r b:=by
  letI:Fintype Y:=fy
  letI:DecidableEq Y:=dy
  obtain ⟨s,check⟩:=Restriction.of_checked_chain _ d _ (singletonGood _ r b pos) path one
  let iso:=SimpleGraph.Iso.comap e F.edges
  refine ⟨Lax228581Proofs.Main.mapIsoPartitionSequence iso s,fun i h=>?_⟩
  exact transfer iso _ _ _ (check i h)
section Network
open Lax552819.EarlyRadius PortAssembly PortProgram PortPhysical PortPaths BankModel BankNetwork FinishSignals
open ProjectionGames ForestOrder
open scoped Classical
theorem widen {Y:Type} {dy:DecidableEq Y} (H:SimpleGraph Y) (d r small large:ℕ) (le:small≤large) {S T:Blocks Y}
    (path:Relation.ReflTransGen (fun P Q=>@Step Y dy H d P Q ∧ Good H r small Q) S T):
    Relation.ReflTransGen (fun P Q=>@Step Y dy H d P Q ∧ Good H r large Q) S T:=by
  apply Relation.ReflTransGen.mono _ _ _ path
  rintro _ _ ⟨step,good⟩;exact ⟨step,fun A h=>(good A h).trans le⟩

set_option maxHeartbeats 2200000 in
/--
---
conclusion: Lax552819.EarlyRadius.conclude
---
Append the checked path-restoration steps to the given prefix with their common width bound. A graph isomorphism maps each red walk to a red walk of the same length. The complete numbered sequence therefore retains the larger of the two radius coefficients.
-/
theorem conclude {g:Game} {m A:ℕ} [Catalogues m A] (hm:3≤m) (hl:g.leftAlphabet≤A) (hr:g.rightAlphabet≤A)
    (r a:ℕ) (positive:0<a) (yes:Perfect g):
    let s:=PortNumber.layout hm hl hr r
    Prefix (program s.order) s.order.atoms (by omega) s.length (2^m) r a →
    ∃seq:PartitionSequence (PortSchedules.output hm s).edges (m+88),RedBallBound seq r (max a (factor r)*m):=by
  classical
  intro s initial
  have hp:0<m:=by omega
  let D:=net (plan (program s.order) s.order.atoms) hp s.length
  let H:=BankNetwork.graph (system D (2^m)) (2^m)
  let F:=PortAssembly.output s.order hp s.length (2^m) s.numbering
  let e:Points D (2^m)≃Fin F.n:=(BankModel.equiv D).trans s.numbering
  have graph:F.edges.comap e=H:=Lax552819.BankModel.numbered D s.numbering
  obtain ⟨Q,tail,one⟩:=Lax552819.RadiusFinish.numbered hm hl hr r
  dsimp only [Lax552819.EarlyRadius.Prefix] at initial
  let cap:=max a (factor r)*m
  have run:=Relation.ReflTransGen.trans
    (widen H (m+88) r (a*m) cap (Nat.mul_le_mul_right _ (le_max_left ..)) initial)
    (widen H (m+88) r (factor r*m) cap (Nat.mul_le_mul_right _ (le_max_right ..)) tail)
  rw [←graph] at run
  have pos:0<cap:=Nat.mul_pos (lt_of_lt_of_le positive (le_max_left ..)) hp
  obtain ⟨seq,balls⟩:=numbered F e r cap (m+88) pos run one
  rw [PortSchedules.output,if_pos (SharpCore.possible yes)]
  exact ⟨seq,balls⟩

end Network
end Lax552819Proofs.RadiusNumber
