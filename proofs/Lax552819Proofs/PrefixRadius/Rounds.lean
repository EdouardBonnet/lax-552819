import Lax552819.RouteRadius
import Lax552819Proofs.PrefixRadius.Last
import Lax552819Proofs.VariableRounds
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.RadiusRounds
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.VariableRounds
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.VariableSpine
open Lax552819.PortForward Lax552819.InterleavedDelivery Lax552819.SerialDelivery
open scoped Classical
section Network
variable {X:Type} {m l v f n d q N:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
local notation "sys" => system (net (plan c ix) hm d) q
local notation "H" => BankNetwork.graph sys q
local notation "cost" => Lax552819.PackRadius.budget
open Lax552819.RadiusFinish
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n))
variable (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)

abbrev Round (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (d q radius:ℕ) (past:Finset (Atom X l)):=
  let graph:=BankNetwork.graph (system (net (plan c ix) hm d) q) q
  VariableRounds.History c ix hm d q past (fun S U=>Step graph (m+88) S U ∧ Good graph radius (cost radius*m) U)

theorem start (tree:PortParents.TreeEdges c) (radius:ℕ) (space:2*radius+1<2*d+3) (room:2*l≤2*d+2) (pick:X→Fin l)
    (z:Delivery (plan c ix) hm d q pick) (out:PortForward.Active (d:=d) c ix pick (.full .output))
    (raw:∀x,Lax552819.RelayCompression.Delivered (plan c ix) d pick (.raw (x,pick x)))
    (hq:0<q) (startup:SerialDelivery.Startup (plan c ix) pick hm z):
    Nonempty (Round c ix hm d q radius (nextLabels ∅ pick)):=by
  classical
  let t:=z.schedule
  let T:=z.cutoff
  let A:=atTime t q T
  let W:=delivered (plan c ix) hm d q pick z T
  have openEnds (a:Atom X l):Routes.guard a∈W ∧ Routes.entry a∈W:=
    ⟨VariableEnds.finishedBefore c ix hm pick z _ (PortForward.guard pick c ix out a.1 a.2),
      VariableEnds.finishedBefore c ix hm pick z _ (PortForward.entry pick c ix out a)⟩
  have prepared:Prepared c (nextLabels ∅ pick) W:=by
    intro a mem
    have sel:a.2=pick a.1:=by simpa using (VariableJoin.pickedIff ∅ pick a).mp mem
    exact ⟨VariableEnds.finishedBefore c ix hm pick z _ (by simpa only [←sel,Prod.mk.eta] using (raw a.1).2),openEnds a⟩
  have ready:Needs (plan c ix) hm W q A:=InterleavedDelivery.portsReady (plan c ix) hm pick z T
  have guards (x:X) (b:Fin l):q≤A.take (.signal (.guard x b)):=by
    have early: t.port (.signal (.guard x b))<T:=(z.liveEnd _ _ rfl).mpr (PortForward.guard pick c ix out x b)
    simp [A,atTime,early]
  have banks (x:X) (g:Fin (groups m)):q≤A.group (.raw x (pick x) g):=by
    let i:Fin m:=⟨0,hm⟩
    have early:t.port (.signal (.full (.raw (x,pick x)) i))<T:=(z.liveEnd _ _ rfl).mpr (raw x).1
    have when:t.bank (.raw x (pick x) g)=t.port (.signal (.full (.raw (x,pick x)) i)):=z.rawTime x (pick x) g i
    simp [A,atTime,when,early]
  have one:VariableHistory.Active ∅ pick A:=fun x b g live=>.inr (z.selected x b g live)
  have pins (g:Gate c) (i:Fin m) (early:t.port (.signal (.pin g i))<T):Routes.child g i∈W:=by
    have live:PortForward.Live (d:=d) (plan c ix) pick (.inl (.pin g i)):=
      (z.liveEnd (.pin g i) (.pin g i) rfl).mp early
    exact VariableEnds.finishedBefore c ix hm pick z (.child g i) live
  have route:=Lax552819.RouteRadius.route c ix hm ∅ W tree radius space pick t T z.ordered (by simp) one room prepared ready z.coordinates banks (fun x=>guards x (pick x)) pins
  have run:=RadiusFirst.follow c ix hm pick z tree radius space room hq startup z.cutoff le_rfl
  refine ⟨⟨W,t,T,z.ordered,prepared,openEnds,ready,z.coordinates,guards,?_,pins,?_⟩⟩
  · intro x b g pos
    exact (VariableJoin.pickedIff ∅ pick _).mpr (.inr (z.selected x b g pos))
  · exact (RadiusFirst.grow H radius m (by omega) le_rfl run).trans route

theorem append (hq:0<q) (tree:PortParents.TreeEdges c) (radius:ℕ) (space:2*radius+1<2*d+3) (room:2*l≤2*d+2) (r:Round c ix hm d q radius past)
    (pick:X→Fin l) (fresh:∀x,(x,pick x)∉past):
    Nonempty (Round c ix hm d q radius (nextLabels past pick)):=by
  classical
  let F:=RawRoutes.freshW (n:=n) c pick
  let W:=r.wires∪F
  have bd:=Lax552819.PortIncidence.program_bounded c ix tree
  obtain ⟨t,K,ord,larger,equal,full,active,pins,_⟩:=Lax552819.VariableHistory.release c ix hm past r.wires hq bd pick r.t r.K
    r.ordered r.active r.routed room r.ready r.coords
  let A:=atTime t q K
  have mono (s:P c n d):(atTime r.t q r.K).take s≤A.take s:=by
    rw [←equal];dsimp only [A,atTime];split_ifs <;> omega
  have coords (x:X) (i:Fin m):1≤A.take (.coordinate x i):=(r.coords x i).trans (mono _)
  have guards (x:X) (b:Fin l):q≤A.take (.signal (.guard x b)):=(r.guards x b).trans (mono _)
  have openEnds (a:Atom X l):Routes.guard a∈W ∧ Routes.entry a∈W:=
    ⟨Finset.mem_union_left _ (r.openEnds a).1,Finset.mem_union_left _ (r.openEnds a).2⟩
  have prepared:Prepared c (nextLabels past pick) W:=by
    intro a mem
    refine ⟨?_,openEnds a⟩
    rcases (VariableJoin.pickedIff past pick a).mp mem with already|sel
    · exact Finset.mem_union_left _ (r.routed a already).1
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a.1,Finset.mem_univ _,by simp only [←sel,Prod.mk.eta]⟩)
  have ready:Needs (plan c ix) hm W q A:=VariableRounds.bothReady c ix hm A r.wires F
    (fun k h s z=>(r.ready k h s z).trans (mono _)) (VariableDelivery.readyPaths c ix hm A pick full).1
  have already (g:Gate c) (i:Fin m) (early:t.port (.signal (.pin g i))<K):Routes.child g i∈r.wires:=r.pins g i (pins g i early)
  have move:=Lax552819.SweepRadius.interval c ix hm past r.wires pick tree radius space t r.K K larger ord active r.routed room
    (equal.symm ▸ r.ready) (equal.symm ▸ r.coords) (fun k _ hk g=>SweepClocks.quietPins c r.wires t K already k hk g)
  rw [equal] at move
  obtain ⟨newReady,bankReady⟩:=VariableDelivery.readyPaths c ix hm A pick full
  have pack:=Lax552819.PackRadius.compress c ix hm past r.wires F pick tree radius space room hq t K ord active r.routed
    (fun k h s z=>(r.ready k h s z).trans (mono _)) newReady bankReady coords (fun _=>∅) (by simp)
    (by intro g i mem;obtain ⟨x,_,bad⟩:=Finset.mem_image.mp mem;contradiction) (fun g i h=>.inl (already g i h))
  have route:=Lax552819.RouteRadius.route c ix hm past W tree radius space pick t K ord fresh active room prepared ready coords
    (fun x g=>((full x).2.1 g).symm.le) (fun x=>guards x (pick x)) (fun g i h=>Finset.mem_union_left _ (already g i h))
  refine ⟨⟨W,t,K,ord,prepared,openEnds,ready,coords,guards,?_,?_,?_⟩⟩
  · intro x b g positive
    exact (VariableJoin.pickedIff past pick _).mpr (active x b g positive)
  · intro g i early;exact Finset.mem_union_left _ (r.pins g i (pins g i early))
  · exact (((r.chain.trans (RadiusFirst.grow H radius m (by omega) (RadiusFirst.bigger radius) move)).trans
      (RadiusFirst.grow H radius m (by omega) le_rfl pack)).trans route)

theorem enumerate (hq:0<q) (tree:PortParents.TreeEdges c) (radius:ℕ) (space:2*radius+1<2*d+3) (room:2*l≤2*d+2) (first:Fin l) (pick:X→Fin l)
    (init:Nonempty (Round c ix hm d q radius (nextLabels ∅ pick))):
    Nonempty (Round c ix hm d q radius Finset.univ):=
  VariableRounds.allLabels (fun past=>Nonempty (Round c ix hm d q radius past)) first pick init
    (fun past ih choose fresh=>append c ix hm past hq tree radius space room ih.some choose fresh)

end Network
end Lax552819Proofs.RadiusRounds
