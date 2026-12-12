import Lax552819Proofs.VariableJoin
import Lax552819Proofs.ForwardCompletion
import Lax552819.VariableRounds
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.VariableRounds
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.VariableRounds
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.VariableSpine
open Lax552819.PortForward Lax552819.InterleavedDelivery Lax552819.SerialDelivery
open scoped Classical
section Network
variable {X:Type} {m l v f n d q N:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
local notation "sys" => system (net (plan c ix) hm d) q
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n))
variable (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)

structure History (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (d q:ℕ) (past:Finset (Atom X l))
    (step:Blocks (VariableHistory.V c ix hm d q)→Blocks (VariableHistory.V c ix hm d q)→Prop) where
  wires:Finset (Wire c n)
  t:Times (P c n d) (F c n d) m
  K:ℕ
  ordered:Ordered (system (net (plan c ix) hm d) q) t q K
  routed:Prepared c past wires
  openEnds:∀a:Atom X l,Routes.guard a∈wires ∧ Routes.entry a∈wires
  ready:Needs (plan c ix) hm wires q (atTime t q K)
  coords:∀x i,1≤(atTime t q K).take (.coordinate x i)
  guards:∀x b,q≤(atTime t q K).take (.signal (.guard x b))
  active:∀x b g,0<(atTime t q K).group (.raw x b g) → (x,b)∈past
  pins:∀g i,t.port (.signal (.pin g i))<K → Routes.child g i∈wires
  chain:Relation.ReflTransGen step (singletonPartition _)
    (parts (key c ix hm past wires (atTime t q K)))

abbrev Round (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (d q:ℕ) (past:Finset (Atom X l)):=
  History c ix hm d q past (Step (BankNetwork.graph (system (net (plan c ix) hm d) q) q) (m+88))

theorem emptyBag:
    parts (locked (plan c ix) hm wires q A)=parts (key (q:=q) c ix hm ∅ wires A):=by
  classical
  have left (k:VariableJoin.Old₀ c ix hm d q):VariableJoin.decode₀ c ix hm (VariableJoin.map₀ c ix hm ∅ k)=some k:=by
    cases k with
    | inl h=>
      have r:route c ∅ h=.wire h:=by
        cases eq:info c h with
        | none=>simp [route,eq]
        | some s=>obtain ⟨e,j⟩:=s;cases e <;> simp [route,eq]
      simp [VariableJoin.map₀,VariableJoin.decode₀,r]
    | inr k=>
      have off:VariableDelivery.nearKey c ix hm ∅ k=none:=by
        cases k with
        | bank f j=>cases f <;> simp [VariableDelivery.nearKey]
        | port p u=>cases p with
          | spare|coordinate=>rfl
          | signal s=>cases s with
            | full s i=>cases s <;> simp [VariableDelivery.nearKey,endpoint]
            | _=>simp [VariableDelivery.nearKey,endpoint]
      simp [VariableJoin.map₀,VariableJoin.decode₀,heldLabel,off]
  apply Finset.image_congr
  intro u _;ext v
  simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and,VariableJoin.reading]
  refine ⟨congrArg _,fun eq=>?_⟩
  exact Option.some.inj ((left _).symm.trans ((congrArg (VariableJoin.decode₀ c ix hm) eq).trans (left _)))

theorem start (bd:Bounded (plan c ix)) (room:2*l≤2*d+2) (pick:X→Fin l)
    (z:Delivery (plan c ix) hm d q pick) (out:PortForward.Active (d:=d) c ix pick (.full .output))
    (raw:∀x,Lax552819.RelayCompression.Delivered (plan c ix) d pick (.raw (x,pick x)))
    (initialRun:Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+79)) (singletonPartition _)
      (parts (locked (plan c ix) hm (delivered (plan c ix) hm d q pick z z.cutoff) q (atTime z.schedule q z.cutoff)))):
    Nonempty (Round c ix hm d q (nextLabels ∅ pick)):=by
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
  have route:=Lax552819.VariableJoin.route c ix hm ∅ W bd pick t T z.ordered (by simp) one room prepared ready z.coordinates banks (fun x=>guards x (pick x))
  have run:Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+79)) (singletonPartition _)
      (parts (key (q:=q) c ix hm ∅ W A)):=by
    rw [←emptyBag c ix hm W A];exact VariableEnds.changeInstances _ _ _ initialRun
  refine ⟨⟨W,t,T,z.ordered,prepared,openEnds,ready,z.coordinates,guards,?_,?_,?_⟩⟩
  · intro x b g pos
    exact (VariableJoin.pickedIff ∅ pick _).mpr (.inr (z.selected x b g pos))
  · intro g i early
    have live:PortForward.Live (d:=d) (plan c ix) pick (.inl (.pin g i)):=
      (z.liveEnd (.pin g i) (.pin g i) rfl).mp early
    exact VariableEnds.finishedBefore c ix hm pick z (.child g i) live
  · exact (VariableJoin.liftCap (by omega) run).trans (VariableHistory.retype _ _ _ _ route)

theorem bothReady (W F:Finset (Wire c n)) (left:Needs (plan c ix) hm W q A) (right:Needs (plan c ix) hm F q A):
    Needs (plan c ix) hm (W∪F) q A:=by
  intro k yes s atEnd
  have either:enabled W k=true ∨ enabled F k=true:=by
    cases k <;> simpa [enabled] using yes
  rcases either with yes|yes
  · exact left k yes s atEnd
  · exact right k yes s atEnd

theorem append (hq:0<q) (bd:Bounded (plan c ix)) (room:2*l≤2*d+2) (r:Round c ix hm d q past)
    (pick:X→Fin l) (fresh:∀x,(x,pick x)∉past):
    Nonempty (Round c ix hm d q (nextLabels past pick)):=by
  classical
  let F:=RawRoutes.freshW (n:=n) c pick
  let W:=r.wires∪F
  obtain ⟨t,K,larger,ord,equal,full,active,pins,walk⟩:=Lax552819.VariableDelivery.deliver c ix hm past r.wires hq bd pick r.t r.K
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
  have ready:Needs (plan c ix) hm W q A:=bothReady c ix hm A r.wires F
    (fun k h s z=>(r.ready k h s z).trans (mono _)) (VariableDelivery.readyPaths c ix hm A pick full).1
  have route:=Lax552819.VariableJoin.route c ix hm past W bd pick t K ord fresh active room prepared ready coords
    (fun x g=>((full x).2.1 g).symm.le) (fun x=>guards x (pick x))
  refine ⟨⟨W,t,K,ord,prepared,openEnds,ready,coords,guards,?_,?_,?_⟩⟩
  · intro x b g positive
    exact (VariableJoin.pickedIff past pick _).mpr (active x b g positive)
  · intro g i early;exact Finset.mem_union_left _ (r.pins g i (pins g i early))
  · apply r.chain.trans
    exact Relation.ReflTransGen.trans (b:=parts (key (q:=q) c ix hm past W A))
      (VariableJoin.liftCap (by omega) (VariableHistory.retype _ _ _ _ walk)) (VariableHistory.retype _ _ _ _ route)



end Network
end Lax552819Proofs.VariableRounds
