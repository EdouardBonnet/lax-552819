import Lax552819Proofs.FinishSignals.Coordinates
import Lax552819Proofs.VariableRounds
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.FinishSignals
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.FinishSignals
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.VariableSpine
open scoped Classical
section Network
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)
local notation "sys" => system (net (plan c ix) hm d) q
local notation "old" => key (q:=q) c ix hm Finset.univ Finset.univ A
def encode : NameIn c n d→X ⊕ GKey c ix hm d q
  | .routed (.hub x)=>.inl x
  | .routed h=>.inr (.inr (.inr (.inl h)))
  | .full s=>.inr (.inr (.inl s))
  | .pin j i=>.inr (.inr (pinKey c ix hm j i))
  | .formula j=>.inr (.inl j)
  | .spare=>.inr (.inr (.inr (.inr (.port .spare none))))

def decode : X ⊕ GKey c ix hm d q→Option (NameIn c n d)
  | .inl x=>some (.routed (.hub x))
  | .inr (.inr (.inr (.inl h)))=>some (.routed h)
  | .inr (.inr (.inl s))=>some (.full s)
  | .inr (.inr (.inr (.inr (.port (.signal (.pin j i)) _))))=>some (.pin j i)
  | .inr (.inl j)=>some (.formula j)
  | .inr (.inr (.inr (.inr (.port .spare _))))=>some .spare
  | _=>none

theorem inject:Function.Injective (encode (d:=d) (q:=q) c ix hm):=by
  have undo (k:NameIn c n d):decode (q:=q) c ix hm (encode c ix hm k)=some k:=by
    cases k with | routed h=>cases h <;> rfl | _=>rfl
  intro k s eq;exact Option.some.inj ((undo k).symm.trans ((congrArg _ eq).trans (undo s)))

theorem visible (hq:0<q) (ports:∀s,A.take s=q) (banks:∀f,A.group f=q) (u:V c ix hm d q):
    compactKey c ix hm A u=encode c ix hm (label c ix hm u):=by
  have held (h:H c n d) (u:V c ix hm d q) (was:frozen c ix hm Finset.univ Finset.univ u=some (route c Finset.univ h)):
      compactKey c ix hm A u=encode c ix hm (.routed (route c Finset.univ h)):=by
    have value:=fixedValue c ix hm A u _ was
    rcases VariableJoin.routeKind c (Finset.univ:Finset (Atom X l)) h with e|⟨x,j,e⟩ <;>
      simp only [compactKey,Function.comp_apply,value,e,encode,SiteCompression.pack,coordHub,atHub]
  cases u with
  | bank f j w=>cases f with
    | raw x b g=>
      simp [compactKey,formulaKey,signalKey,label,encode,SiteCompression.pack,coordHub,atHub,formula,owner,
        key,frozen,bankCell,heldLabel]
    | ordinary k g=>cases k with
      | enter|leave|next=>apply held;simp [frozen,bankCell,enabled]
      | formula f=>
        simp [compactKey,formulaKey,signalKey,label,encode,SiteCompression.pack,coordHub,formula,owner,
          key,frozen,bankCell,heldLabel,enabled,BankNetwork.color,atHub]
  | port p u=>cases p with
    | coordinate x i=>
      have hx:1≤A.take (.coordinate x i):=(ports _).symm ▸ hq
      simp only [compactKey,Function.comp_apply,coordinateValue c ix hm A x i u hx,label,encode,coord,SiteCompression.pack,coordHub,atHub]
    | spare=>
      have hx:1≤A.take .spare:=(ports _).symm ▸ hq
      have ux:u.val<1:=u.isLt
      simp [compactKey,formulaKey,signalKey,label,encode,SiteCompression.pack,coordHub,formula,owner,key,frozen,
        portCell,endpoint,heldLabel,atHub,BankNetwork.color] <;> omega
    | signal s=>cases s with
      | relay e j i=>apply held;simp [frozen,portCell]
      | pin j i=>simp only [compactKey,formulaKey,Function.comp_apply,inputValue c ix hm A ports j i u,label,encode,
          pinKey,SiteCompression.pack,coordHub,formula,atHub]
      | guard x b=>simp [compactKey,formulaKey,signalKey,label,encode,SiteCompression.pack,coordHub,formula,owner,key,frozen,
          portCell,endpoint,heldLabel,atHub]
      | full s i=>cases s <;> simp [compactKey,formulaKey,signalKey,label,encode,SiteCompression.pack,coordHub,formula,owner,key,
          frozen,portCell,endpoint,heldLabel,atHub,BankNetwork.color]

theorem finalParts (hq:0<q) (ports:∀s,A.take s=q) (banks:∀f,A.group f=q):
    parts (compactKey (q:=q) c ix hm A)=parts (label (d:=d) (q:=q) c ix hm):=by
  apply Finset.image_congr
  intro u _;ext y
  simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and,visible c ix hm A hq ports banks,(inject (q:=q) c ix hm).eq_iff]

theorem finishReady (bd:Bounded (plan c ix)) (room:2*l≤2*d+2) (hq:0<q) (pick:X→Fin l)
    (t:Times (P c n d) (F c n d) m) (K:ℕ) (ord:Ordered sys t q K)
    (ports:∀p,(atTime t q K).take p=q) (banks:∀f,(atTime t q K).group f=q):
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+88))
      (parts (key (q:=q) c ix hm Finset.univ Finset.univ (atTime t q K))) (parts (label (d:=d) (q:=q) c ix hm)):=by
  classical
  let A:=atTime t q K
  let H:=BankNetwork.graph sys q
  let initial:=key (q:=q) c ix hm Finset.univ Finset.univ A
  let signals:=signalKey (q:=q) c ix hm A
  let gates:=formulaKey (q:=q) c ix hm A
  have act:VariableHistory.Active Finset.univ pick A:=fun _ _ _ _=>.inl (Finset.mem_univ _)
  have w₀:∀B∈parts initial,redDegree H (parts initial) B≤m+70:=VariableJoin.settledWidth c ix hm Finset.univ Finset.univ pick bd t K ord act room
    (fun _ _=>⟨Finset.mem_univ _,Finset.mem_univ _,Finset.mem_univ _⟩) (fun _ _ s _=>(ports (.signal s)).symm.le)
    (fun x i=>(ports (.coordinate x i)).symm ▸ hq)
  have s₁:Relation.ReflTransGen (Step H (m+73)) (parts initial) (parts signals):=groupSignals c ix hm A bd room banks w₀
  have w₁:=VariableJoin.finalBound H (m+73) s₁ (fun b h=>(w₀ b h).trans (by omega))
  have s₂:Relation.ReflTransGen (Step H (m+76)) (parts signals) (parts gates):=groupFormula c ix hm A ports w₁
  have w₂:=VariableJoin.finalBound H (m+76) s₂ (fun b h=>(w₁ b h).trans (by omega))
  have s₃:=groupCoordinates c ix hm A room hq ports w₂
  rw [finalParts c ix hm A hq ports banks] at s₃
  exact ((VariableJoin.liftCap (by omega:m+73≤m+88) s₁).trans (VariableJoin.liftCap (by omega) s₂)).trans
    (VariableJoin.liftCap (by omega) s₃)

theorem fromRounds (bd:Bounded (plan c ix)) (room:2*l≤2*d+2) (hq:0<q) (pick:X→Fin l)
    (all:Lax552819.VariableRounds.AllReady c ix hm d q):
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+88)) (singletonPartition _) (parts (label (d:=d) (q:=q) c ix hm)):=by
  classical
  obtain ⟨t,K,ord,ports,banks,run⟩:=all
  let A:=atTime t q K
  let H:=BankNetwork.graph sys q
  let initial:=key (q:=q) c ix hm Finset.univ Finset.univ A
  have start:Relation.ReflTransGen (Step H (m+88)) (singletonPartition _) (parts initial):=
    VariableEnds.changeInstances H _ initial run
  exact start.trans (finishReady c ix hm bd room hq pick t K ord ports banks)

end Network

section Numbered
open PortAssembly ProjectionGames ForestOrder PortConstruction

/--
---
conclusion: Lax552819.FinishSignals.canonical
---
At the end of the checked forward prefix every signal is ready. Group the full ports of each remaining signal and then the internal banks of each formula node. A signal sees only banks on its incident links, and a formula bank sees its $m$ pins and one grouped output. A variable's coordinates see only its combined raw block; join them to that block. The partition now consists of the supporting paths, the separated exterior path interiors and the core signals and gates.
-/
theorem canonical {g:Game} {m a:ℕ} [Catalogues m a] (hm:3≤m) (hl:g.leftAlphabet≤a) (hr:g.rightAlphabet≤a)
    (r:ℕ) (yes:Perfect g):
    let s:=PortNumber.layout hm hl hr r
    Compact (program s.order) s.order.atoms (by omega) s.length (2^m):=by
  intro s
  have ready:=Lax552819.VariableRounds.canonical hm hl hr r yes
  have room:=VariableRounds.layoutRoom hm hl hr r
  exact fromRounds (program s.order) s.order.atoms (by omega) (Lax552819.PortIncidence.program_bounded _ _ (PortParents.forest_edges _))
    room (Nat.two_pow_pos _) (fun _=>0) ready

end Numbered

end Lax552819Proofs.FinishSignals
