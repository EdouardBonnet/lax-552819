import Lax552819Proofs.FinishSignals.Signals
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
abbrev FKey (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (d q:ℕ):=Sig X l v f n ⊕ K c ix hm d q

def formula : FKey c ix hm d q→Option (Gate c)
  | .inr (.inr (.bank (.ordinary (.formula j) _) _))=>some j
  | _=>none

def pinKey (j:Gate c) (i:Fin m):FKey c ix hm d q:=.inr (.inr (.port (.signal (.pin j i)) none))
def exprKey (j:Gate c):FKey c ix hm d q:=.inl (.expr j.val.1)
noncomputable def pins (j:Gate c):Finset (FKey c ix hm d q):=insert (exprKey c ix hm j)
  (Finset.univ.image (pinKey c ix hm j))

noncomputable def gateAt (j:Fin v):Option (Gate c):=if e:∃g:Gate c,g.val.1=j then some e.choose else none

theorem ownGate (j:Gate c):gateAt c j.val.1=some j:=by
  have yes:∃g:Gate c,g.val.1=j.val.1:=⟨j,rfl⟩
  simp only [gateAt,dif_pos yes,Option.some.injEq]
  exact Subtype.ext (Prod.ext yes.choose_spec (PortTrees.Op.node.inj (yes.choose.property.symm.trans ((congrArg c.op yes.choose_spec).trans j.property))))

noncomputable def gateOwner : FKey c ix hm d q→Option (Gate c)
  | .inr (.inr (.port (.signal (.pin j _)) _))=>some j
  | .inl (.expr v)=>gateAt c v
  | _=>none

theorem inputValue (ports:∀s,A.take s=q) (j:Gate c) (i:Fin m) (u:Fin q):
    signalKey c ix hm A (.port (.signal (.pin j i)) u)=pinKey c ix hm j i:=by
  have lt:u.val<A.take (.signal (.pin j i)):=(ports _).symm ▸ u.isLt
  simp [signalKey,SiteCompression.pack,owner,key,heldLabel,frozen,portCell,endpoint,BankNetwork.color,pinKey,lt]

theorem outputValue (j:Gate c) (i:Fin m) (u:Fin q):
    signalKey c ix hm A (.port (.signal (.full (.expr j.val.1) i)) u)=exprKey c ix hm j:=by
  rfl

theorem readFormula (u:V c ix hm d q) (j:Gate c) (own:formula c ix hm (signalKey c ix hm A u)=some j):
    ∃g s w,u=.bank (.ordinary (.formula j) g) s w:=by
  cases u with
  | bank f b w=>cases f with
    | raw=>simp [signalKey,SiteCompression.pack,owner,key,heldLabel,frozen,bankCell,formula] at own
    | ordinary k g=>cases k with
      | enter|next|leave=>simp [signalKey,SiteCompression.pack,owner,key,heldLabel,frozen,bankCell,enabled,formula] at own
      | formula k=>
        obtain rfl:k=j:=by simpa [signalKey,SiteCompression.pack,owner,key,heldLabel,frozen,bankCell,enabled,formula,BankNetwork.color] using own
        exact ⟨g,b,w,rfl⟩
  | port p u=>cases p with
    | coordinate|spare=>contradiction
    | signal s=>cases s with
      | full s i=>cases s <;> simp [signalKey,SiteCompression.pack,owner,key,heldLabel,frozen,portCell,endpoint,formula,BankNetwork.color] at own
      | guard|pin|relay=>simp [signalKey,SiteCompression.pack,owner,key,heldLabel,frozen,portCell,endpoint,formula,BankNetwork.color] at own

theorem formulaEdges (ports:∀s,A.take s=q) (u y:V c ix hm d q) (j:Gate c)
    (own:formula c ix hm (signalKey c ix hm A u)=some j) (edge:(BankNetwork.graph sys q).Adj u y):
    formula c ix hm (signalKey c ix hm A y)=none ∧ signalKey c ix hm A y∈pins c ix hm j ∧
    gateOwner c ix hm (signalKey c ix hm A y)=some j:=by
  obtain ⟨g,b,w,rfl⟩:=readFormula c ix hm A u j own
  cases y with
  | bank=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at edge
  | port p u=>
    obtain ⟨s,rfl,hit⟩:=WireBanks.fromPort (plan c ix) hm edge.symm
    rcases hit with ⟨i,rfl⟩|⟨i,rfl⟩
    · have equal:signalKey c ix hm A (.port (.signal ((net (plan c ix) hm d).input (.formula j) i)) u)=pinKey c ix hm j i:=inputValue c ix hm A ports j i u
      rw [equal]
      exact ⟨rfl,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)),rfl⟩
    · have equal:signalKey c ix hm A (.port (.signal ((net (plan c ix) hm d).target (.formula j) i)) u)=exprKey c ix hm j:=outputValue c ix hm A j i u
      rw [equal]
      exact ⟨rfl,Finset.mem_insert_self ..,ownGate c j⟩

noncomputable def formulaKey:=SiteCompression.pack (formula (d:=d) (q:=q) c ix hm) ∘ signalKey c ix hm A

theorem groupFormula (ports:∀s,A.take s=q)
    (base:∀B∈parts (signalKey (q:=q) c ix hm A),
      redDegree (BankNetwork.graph sys q) (parts (signalKey c ix hm A)) B≤m+73):
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+76)) (parts (signalKey c ix hm A))
      (parts (formulaKey c ix hm A)):=by
  classical
  let key:=signalKey (q:=q) c ix hm A
  apply SiteCompression.compress (BankNetwork.graph sys q) key (formula c ix hm) (pins c ix hm) (fun k=>(gateOwner c ix hm k).toFinset)
  · intro u y j own e
    have h:=formulaEdges c ix hm A ports u y j own e
    exact ⟨h.1,h.2.1⟩
  · intro u y j _ e own
    have h:=formulaEdges c ix hm A ports y u j own e.symm
    change j∈(gateOwner c ix hm (signalKey c ix hm A u)).toFinset
    rw [h.2.2];simp
  · intro j
    have cap:((Finset.univ:Finset (Fin m)).image (pinKey (d:=d) (q:=q) c ix hm j)).card≤m:=Finset.card_image_le.trans (by simp)
    have a: (pins (d:=d) (q:=q) c ix hm j).card≤_:=Finset.card_insert_le ..
    omega
  · intro u _
    have high:=base _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
    have more:=WireBanks.mass (G:=BankNetwork.graph sys q) (C:=bag key u) (P:=parts key)
    change redDegree _ (parts key) (bag key u)≤m+73 at high
    cases h:gateOwner c ix hm (key u) <;> simp <;> omega


end Network
end Lax552819Proofs.FinishSignals
