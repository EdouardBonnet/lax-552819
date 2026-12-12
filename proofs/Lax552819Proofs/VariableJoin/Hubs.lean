import Lax552819Proofs.VariableJoin.Groups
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

def oldHub (x:X):K₂ c ix hm d q:=.inr (.inr (.inl (.hub x)))
def rootKey (x:X):K₂ c ix hm d q:=.inr (.inr (.inl (.spine x 0)))
def fromOld:=extend (I:=Atom X l) (extend (I:=Atom X l×Bool) (map₀ (d:=d) (q:=q) c ix hm past))

def hubs : K₂ c ix hm d q→Option X
  | .inr (.inr (.inl (.hub x)))=>some x
  | .inl a | .inr (.inl (a,false))=>if a.2=pick a.1 then some a.1 else none
  | .inr (.inr (.inr (.port (.signal (.guard x b)) _)))=>if b=pick x then some x else none
  | _=>none

def impacted (k:K₂ c ix hm d q):Option X:=
  match k with
  | .inr (.inr (.inl (.spine x 0)))=>some x
  | .inr (.inr (.inr (.port (.coordinate x _) _)))=>some x
  | .inr (.inr (.inl (.wire (.inr (.enter (.raw a)))))) |
    .inr (.inr (.inl (.wire (.inr (.leave (.guard a))))))=>some a.1
  | _=>hubs c ix hm pick k

noncomputable def hubSupport (x:X):Finset (K₂ c ix hm d q):=by
  classical
  exact insert (oldHub c ix hm x) (insert (rootKey c ix hm x)
    ((VariableHubs.support c ix hm pick x).image (fromOld c ix hm past)))

theorem belongs (fresh:Fresh past pick) (x:X) (k:K₂ c ix hm d q) (inS:k∈hubSupport c ix hm past pick x):
    impacted c ix hm pick k=some x ∧ ∀y,hubs c ix hm pick k=some y → y=x:=by
  classical
  have outside: (x,pick x)∉past:=fresh x
  simp only [hubSupport,Finset.mem_insert,Finset.mem_image] at inS
  rcases inS with rfl|rfl|⟨u,hu,rfl⟩
  · simp [oldHub,impacted,hubs]
  · simp [rootKey,impacted,hubs]
  · simp only [VariableHubs.support,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|⟨i,rfl⟩ <;>
      simp [fromOld,extend,map₀,impacted,hubs,VariableHubs.atomKey,VariableHubs.signalKey,VariableHubs.guardKey,
        VariableHubs.firstKey,VariableHubs.lastKey,VariableHubs.coordinates,VariableDelivery.nearKey,endpoint,
        heldLabel,route,info,outside]

theorem hubCount (x:X):(hubSupport (d:=d) (q:=q) c ix hm past pick x).card≤m+7:=by
  classical
  let N:=(VariableHubs.support (d:=d) (q:=q) c ix hm pick x).image (fromOld c ix hm past)
  have count:N.card≤m+5:=Finset.card_image_le.trans (VariableHubs.supportSize c ix hm pick x)
  have h: (insert (rootKey c ix hm x) N).card≤N.card+1:=Finset.card_insert_le ..
  have l: (hubSupport c ix hm past pick x).card≤(insert (rootKey c ix hm x) N).card+1:=Finset.card_insert_le ..
  omega

theorem hubOrigins (k:Lax552819.VariableHubs.K c ix hm d q) (x:X)
    (hit:hubs c ix hm pick (fromOld c ix hm past k)=some x):
    fromOld c ix hm past k=oldHub c ix hm x ∨ Lax552819.VariableHubs.hub c ix hm pick k=some x:=by
  cases k with
  | inl a=>exact .inr hit
  | inr k=>cases k with
    | inl a=>cases a with | mk a bit=>cases bit <;> exact .inr hit
    | inr k=>cases k with
      | inl h=>
        cases eq:route c past h with
        | hub y=>left;simpa [fromOld,extend,map₀,eq,oldHub,hubs] using hit
        | entry|spine|wire=>simp [fromOld,extend,map₀,eq,hubs] at hit
      | inr z=>
        cases e:VariableDelivery.nearKey c ix hm past z with
        | some h=>cases h with
          | hub y=>left;simpa [fromOld,extend,map₀,heldLabel,e,oldHub,hubs] using hit
          | entry|spine|wire=>simp [fromOld,extend,map₀,heldLabel,e,hubs] at hit
        | none=>
          right
          have eq:hubs c ix hm pick (.inr (.inr (.inr z)))=Lax552819.VariableHubs.hub c ix hm pick (.inr (.inr (.inr z))):=by
            cases z with
            | bank=>rfl
            | port p u=>cases p with | signal s=>cases s <;> rfl | coordinate|spare=>rfl
          simpa only [←eq,fromOld,extend,Sum.map_inr,map₀,heldLabel,e,id_eq] using hit

theorem unpackRight {I K:Type} (which:K→Option I) (k z:K) (h:SiteCompression.pack which k=.inr z):k=z:=by
  cases e:which k <;> simp [SiteCompression.pack,e] at h
  exact h

theorem oldMember (u:V c ix hm d q) (x:X) (mem:bankKey c ix hm past wires pick A u=oldHub c ix hm x):
    frozen c ix hm past wires u=some (.hub x):=by
  have h₁:=unpackRight _ _ _ mem
  have h₂:key c ix hm past wires A u=.inl (.hub x):=unpackRight _ _ _ h₁
  cases e:frozen c ix hm past wires u with
  | none=>simp [key,heldLabel,e] at h₂
  | some h=>simpa [key,heldLabel,e] using h₂

theorem keepHeld (u:V c ix hm d q) (h:C c n d) (mem:frozen c ix hm past wires u=some h):
    bankKey c ix hm past wires pick A u=.inr (.inr (.inl h)):=by
  simp only [bankKey,endsKey,Function.comp_apply,key,heldLabel,mem];rfl

theorem oldCover (room:2*l≤2*d+2) (done:Prepared c past wires) (ready:Needs (plan c ix) hm wires q A)
    (coords:∀x i,1≤A.take (.coordinate x i)) (u v:V c ix hm d q) (x:X)
    (mem:bankKey c ix hm past wires pick A u=oldHub c ix hm x) (edge:(BankNetwork.graph sys q).Adj u v):
    bankKey c ix hm past wires pick A v∈hubSupport c ix hm past pick x:=by
  classical
  obtain ⟨k,mk,hv,rv⟩:=VariableHistory.coverage c ix hm past wires A room done ready coords u v (.hub x)
    (oldMember c ix hm past wires pick A u x mem) edge
  simp only [VariableHistory.contacts,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at mk
  rcases mk with rfl|rfl|⟨i,rfl⟩
  · rw [keepHeld c ix hm past wires pick A _ _ hv]
    exact Finset.mem_insert_self ..
  · rw [keepHeld c ix hm past wires pick A _ _ hv]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  · obtain ⟨j,rfl,_⟩:=hv
    have small:j.val<A.take (.coordinate x i):=j.isLt.trans_le (coords x i)
    have k:bankKey c ix hm past wires pick A (.port (.coordinate x i) j)=
        fromOld c ix hm past (VariableHubs.coordinates c ix hm x i):=by
      simp [bankKey,endsKey,key,frozen,portCell,endpoint,heldLabel,BankNetwork.color,small,ends,
        Lax552819.VariableEnds.localColor,SiteCompression.pack,bank,fromOld,extend,VariableHubs.coordinates,
        map₀,VariableDelivery.nearKey]
    rw [k]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simp [VariableHubs.support])))

theorem nextHub (fresh:Fresh past pick) (room:2*l≤2*d+2) (done:Prepared c past wires)
    (ready:Needs (plan c ix) hm wires q A) (held:VariableEnds.prepared c pick wires)
    (coords:∀x i,1≤A.take (.coordinate x i)) (guards:∀x,q≤A.take (.signal (.guard x (pick x))))
    (deg:∀u,(mixed (BankNetwork.graph sys q) (bag (bankKey c ix hm past wires pick A) u)
      (parts (bankKey c ix hm past wires pick A))).ncard≤m+86):
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+88)) (parts (bankKey c ix hm past wires pick A))
      (parts (SiteCompression.pack (hubs c ix hm pick) ∘ bankKey c ix hm past wires pick A)):=by
  classical
  let label:=bankKey (q:=q) c ix hm past wires pick A
  have cover (u v:V c ix hm d q) (x:X) (own:hubs c ix hm pick (label u)=some x) (edge:(BankNetwork.graph sys q).Adj u v):
      label v∈hubSupport c ix hm past pick x:=by
    have read (v:V c ix hm d q):label v=fromOld c ix hm past (Lax552819.VariableEnds.complete c ix hm A wires pick v):=
      readBank c ix hm past wires pick A fresh v
    rw [read] at own
    rcases hubOrigins c ix hm past pick _ x own with old|new
    · exact oldCover c ix hm past wires pick A room done ready coords u v x ((read u).trans old) edge
    · have retained:=VariableHubs.covers c ix hm A wires pick held coords guards u v x new edge
      rw [read];exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ retained))
  apply SiteCompression.clusters (BankNetwork.graph sys q) label (hubs c ix hm pick) (hubSupport c ix hm past pick)
    (fun x=>{x}) (fun k=>(impacted c ix hm pick k).toFinset)
  · intro u v x own adj
    have mem:=cover u v x own adj
    exact ⟨mem,fun y hy=>Finset.mem_singleton.mpr ((belongs c ix hm past pick fresh x _ mem).2 y hy)⟩
  · intro u v x _ adj own
    rw [(belongs c ix hm past pick fresh x _ (cover v u x own adj.symm)).1]
    exact Finset.mem_singleton_self _
  · intro x
    have cap:=hubCount (d:=d) (q:=q) c ix hm past pick x
    simp only [Finset.card_singleton];omega
  · intro u _
    have high:=deg u
    change (mixed _ (bag label u) (parts label)).ncard≤m+86 at high
    cases e:impacted c ix hm pick (label u) <;> simp <;> omega

end Lax552819Proofs.VariableJoin
