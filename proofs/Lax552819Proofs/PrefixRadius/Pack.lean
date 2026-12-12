import Lax552819Proofs.PrefixRadius.Growth
import Lax552819Proofs.PrefixRadius.WirePalette
import Lax552819Proofs.CompletionWindows
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.PackRadius
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.SweepTrace Lax552819.RadiusFinish
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (kept fresh:Finset (Wire c n)) (pick:X→Fin l)
variable (A:CutOf c n d)
local notation "p" => plan c ix
local notation "W" => system (net (plan c ix) hm d) q
local notation "R" => RawHistory.remaining (net (plan c ix) hm d) q past
local notation "H" => BankNetwork.graph W q
local notation "old" => key (q:=q) c ix hm past kept A
local notation "big" => key (q:=q) c ix hm past (kept∪fresh) A
local notation "tag" => SweepCells.tag (q:=q) c ix hm past (kept∪fresh) pick

theorem between (tree:PortParents.TreeEdges c) (r:ℕ) (space:2*r+1<2*d+3) (room:2*l≤2*d+2)
    (win:Window R A A (fun _=>false)) (live:Active past pick A) (done:Prepared c past kept)
    (steady:Needs p hm kept q A) (usable:Needs p hm fresh q A) (banks:∀k:K c n d,enabled fresh k=true→∀g,q≤A.group (.ordinary k g))
    (coords:∀x i,1≤A.take (.coordinate x i)) (front:Gate c→Finset (Fin m)) (one:∀g,(front g).card≤1)
    (addition:∀(g:Gate c)(i:Fin m),Routes.child g i∈fresh→Routes.child g i∈kept ∨ i∈front g)
    (pins:∀(g:Gate c)(i:Fin m)(b:Fin (groups m)),0<A.group (.ordinary (.leave (.child g i)) b) →
      (W).role (.ordinary (.leave (.child g i)) b) (.signal (.pin g i))=.target→Routes.child g i∈kept ∨ i∈front g)
    (S:Blocks (VariableHistory.V c ix hm d q)) (part:Partition S) (lo:Refines (parts old) S) (hi:Refines S (parts big)):
    Good H r (PackingGrowth.budget r*m) S:=by
  let base:VariableHistory.V c ix hm d q:=.port .spare (0:Fin 1)
  let K:=SweepBalls.projection (RedSupport.red H (parts big)) tag
  let label:=tag∘PackingBounds.host base big
  have prep:Prepared c past (kept∪fresh):=by
    intro a ha;obtain ⟨h,j,k⟩:=done a ha
    exact ⟨Finset.mem_union_left _ h,Finset.mem_union_left _ j,Finset.mem_union_left _ k⟩
  have ready:=CompletionWindows.unionReady p hm kept fresh A steady usable
  have bound (i:SweepGroups.Group c n d):(PackingBounds.mixedAt H S label i).card≤
      (PackingBounds.mixedAt H (parts big) tag i).card+(WirePalette.pool (q:=q) c ix hm kept i).card:=
    PackingBounds.bound base H old big tag part lo hi i _ (WirePalette.covers c ix hm past kept fresh pick A done usable banks i)
  apply PackingGrowth.balls c ix hm H S label pick none K tree r space kept front
    (Settled.edges c ix hm past (kept∪fresh) pick A room prep win live)
    (fun _ _ e=>PackingBounds.project base H big tag part hi e) one
  · intro g i ed
    by_cases on:Routes.child g i∈kept∪fresh
    · exact (Finset.mem_union.mp on).elim Or.inl (addition g i)
    · obtain ⟨b,active,dest⟩:=Settled.pin c ix hm past (kept∪fresh) pick A prep win g i on ed
      exact pins g i b active dest
  · intro i
    have large:=Settled.mass c ix hm past (kept∪fresh) pick A prep ready room coords win live i
    exact (bound i).trans ((Nat.add_le_add large (WirePalette.cap (q:=q) c ix hm kept i)).trans (by omega))
  · intro e on j
    have small:=Settled.thin (q:=q) c ix hm past (kept∪fresh) pick A e j (Finset.mem_union_left _ on)
    simpa only [WirePalette.empty c ix hm kept e j on,Finset.card_empty,Nat.add_zero] using
      (bound (.inr (e,j))).trans (Nat.add_le_add_right small _)

end Lax552819Proofs.PackRadius
