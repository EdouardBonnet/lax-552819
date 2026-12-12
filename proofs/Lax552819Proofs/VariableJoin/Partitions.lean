import Lax552819Proofs.VariableJoin.Hubs
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.VariableJoin
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.VariableSpine
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n)) (pick:X→Fin l)
variable (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)
local notation "sys" => system (net (plan c ix) hm d) q

def afterMap : Old₀ c ix hm d q→K₀ c ix hm d q
  | .inl h=>.inl (route c past h)
  | .inr z=>heldLabel (VariableDelivery.nearKey c ix hm (nextLabels past pick)) id z

theorem pendingReading (u:V c ix hm d q):pendingKey c ix hm past wires pick A u=
    afterMap c ix hm past pick (locked (plan c ix) hm wires q A u):=by
  cases u with
  | bank f j w=>cases f with
    | raw x b g=>by_cases mem:(x,b)∈nextLabels past pick <;>
      simp [pendingKey,frozen,bankCell,locked,heldLabel,zone,afterMap,VariableDelivery.nearKey,BankNetwork.color,mem]
    | ordinary k g=>by_cases on:enabled wires k=true <;>
      simp [pendingKey,frozen,bankCell,locked,heldLabel,zone,afterMap,VariableDelivery.nearKey,BankNetwork.color,on]
  | port p i=>cases p with
    | coordinate|spare=>rfl
    | signal s=>cases s with
      | full|guard|pin=>rfl
      | relay e j i=>by_cases mem:e∈wires <;>
        simp [pendingKey,frozen,portCell,endpoint,locked,heldLabel,zone,afterMap,VariableDelivery.nearKey,BankNetwork.color,mem]

def dropTag : X⊕K₂ c ix hm d q→K₀ c ix hm d q
  | .inl x=>.inl (.hub x)
  | .inr (.inl a)=>.inl (.hub a.1)
  | .inr (.inr (.inl (a,k)))=>if k then .inl (.entry a) else .inl (.hub a.1)
  | .inr (.inr (.inr k))=>k

def addTag : K₀ c ix hm d q→X⊕K₂ c ix hm d q
  | .inl (.hub x)=>.inl x
  | .inl (.entry a)=>if a.2=pick a.1 then .inr (.inr (.inl (a,true))) else .inr (.inr (.inr (.inl (.entry a))))
  | k=>.inr (.inr (.inr k))

def packAll (z:K₀ c ix hm d q):X⊕K₂ c ix hm d q:=
  SiteCompression.pack (hubs c ix hm pick) (SiteCompression.pack (bank c ix hm pick)
    (SiteCompression.pack (ends c ix hm pick) z))

theorem pickedIff (a:Atom X l):a∈nextLabels past pick ↔ a∈past ∨ a.2=pick a.1:=by
  obtain ⟨x,b⟩:=a
  simp [nextLabels,Prod.ext_iff,eq_comm]

theorem routeKind (h:H c n d):route c past h=.wire h ∨ ∃x k,route c past h=.spine x k:=by
  cases eq:info c h with
  | none=>exact .inl (by simp [route,eq])
  | some z=>obtain ⟨e,j⟩:=z
            cases e with
            | raw a|guard a=>by_cases mem:a∈past <;> simp [route,eq,mem]
            | _=>exact .inl (by simp [route,eq])

theorem labelsAgree (fresh:Fresh past pick) (k:Old₀ c ix hm d q):
    dropTag c ix hm (packAll c ix hm pick (map₀ c ix hm past k))=afterMap c ix hm past pick k ∧
    addTag c ix hm pick (afterMap c ix hm past pick k)=packAll c ix hm pick (map₀ c ix hm past k):=by
  have apart (a:Atom X l) (old:a∈past):a.2≠pick a.1:=by
    intro sel;apply fresh a.1;simpa only [←sel,Prod.mk.eta] using old
  cases k with
  | inl h=>
    rcases routeKind c past h with e|⟨x,i,e⟩ <;>
      simp only [map₀,afterMap,e,dropTag,addTag,packAll,SiteCompression.pack,ends,bank,hubs] <;> trivial
  | inr k=>cases k with
    | bank f j=>cases f with
      | ordinary=>exact ⟨rfl,rfl⟩
      | raw x b g=>
        by_cases old:(x,b)∈past <;> by_cases sel:b=pick x <;>
          simp [map₀,afterMap,VariableDelivery.nearKey,pickedIff,old,sel,fresh x,dropTag,addTag,packAll,SiteCompression.pack,
            ends,Lax552819.VariableEnds.localColor,heldLabel,bank,hubs] <;> exact (apart (x,b) old sel).elim
    | port p j=>cases p with
      | coordinate|spare=>exact ⟨rfl,rfl⟩
      | signal s=>cases s with
        | pin|relay=>exact ⟨rfl,rfl⟩
        | guard x b=>
          by_cases old:(x,b)∈past <;> by_cases sel:b=pick x <;>
            simp [map₀,afterMap,VariableDelivery.nearKey,endpoint,pickedIff,old,sel,fresh x,dropTag,addTag,packAll,
              SiteCompression.pack,ends,Lax552819.VariableEnds.localColor,Lax552819.VariableEnds.portOwner,
              heldLabel,bank,hubs] <;> exact (apart (x,b) old sel).elim
        | full s i=>cases s with
          | raw a|entry a=>
            by_cases old:a∈past <;> by_cases sel:a.2=pick a.1 <;>
              simp [map₀,afterMap,VariableDelivery.nearKey,endpoint,pickedIff,old,sel,dropTag,addTag,packAll,
                SiteCompression.pack,ends,Lax552819.VariableEnds.localColor,Lax552819.VariableEnds.portOwner,
                heldLabel,bank,hubs] <;> exact (apart a old sel).elim
          | _=>exact ⟨rfl,rfl⟩

theorem joinedParts (fresh:Fresh past pick):
    parts (SiteCompression.pack (hubs (d:=d) (q:=q) c ix hm pick) ∘ bankKey c ix hm past wires pick A)=
      parts (pendingKey c ix hm past wires pick A):=by
  let f:=SiteCompression.pack (hubs (d:=d) (q:=q) c ix hm pick) ∘ bankKey c ix hm past wires pick A
  let g:=pendingKey (q:=q) c ix hm past wires pick A
  have both (u:V c ix hm d q):dropTag c ix hm (f u)=g u ∧ addTag c ix hm pick (g u)=f u:=by
    change dropTag c ix hm (packAll c ix hm pick (key c ix hm past wires A u))=g u ∧
      addTag c ix hm pick (g u)=packAll c ix hm pick (key c ix hm past wires A u)
    simp only [g,reading,pendingReading];exact labelsAgree c ix hm past pick fresh _
  apply Finset.image_congr
  intro u _;ext v
  simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun eq=>(both v).1.symm.trans ((congrArg _ eq).trans (both u).1),
    fun eq=>(both v).2.symm.trans ((congrArg _ eq).trans (both u).2)⟩

end Lax552819Proofs.VariableJoin
