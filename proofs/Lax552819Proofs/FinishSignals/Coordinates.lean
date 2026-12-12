import Lax552819Proofs.FinishSignals.Formula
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
abbrev GKey (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (d q:ℕ):=Gate c ⊕ FKey c ix hm d q

def two (k:K c ix hm d q):GKey c ix hm d q:=
  SiteCompression.pack (formula c ix hm) (SiteCompression.pack (owner c ix hm) k)

def atHub : K c ix hm d q→Option X
  | .inl (.hub x) | .inr (.port (.coordinate x _) _)=>some x
  | _=>none

def coordHub : GKey c ix hm d q→Option X
  | .inr (.inr k)=>atHub c ix hm k
  | _=>none

def neighborhood (k:GKey c ix hm d q):Option X:=match k with
  | .inr (.inr (.inl (.spine x 0)))=>some x
  | _=>coordHub c ix hm k

theorem readsHub (k:K c ix hm d q):coordHub c ix hm (two c ix hm k)=atHub c ix hm k:=by
  cases k with
  | inl h=>rfl
  | inr b=>cases b with
    | bank e j=>cases e with
      | raw=>rfl
      | ordinary k g=>cases k <;> rfl
    | port p j=>cases p with
      | spare|coordinate=>rfl
      | signal s=>cases s <;> rfl

theorem whereHub (u:V c ix hm d q) (x:X) (h:coordHub c ix hm (formulaKey c ix hm A u)=some x):
    frozen (q:=q) c ix hm Finset.univ Finset.univ u=some (.hub x) ∨ ∃i:Fin m,∃j:Fin 1,u=.port (.coordinate x i) j:=by
  change coordHub c ix hm (two c ix hm (old u))=some x at h
  rw [readsHub] at h
  cases was:frozen (q:=q) c ix hm Finset.univ Finset.univ u with
  | some v=>
    cases v with
    | hub s=>left;simpa [key,heldLabel,was,atHub] using h
    | _=>simp [key,heldLabel,was,atHub] at h
  | none=>
    right
    cases u with
    | bank f j w=>simp [key,heldLabel,was,BankNetwork.color,atHub] at h
    | port p j=>cases p with
      | spare|signal=>simp [key,heldLabel,was,BankNetwork.color,atHub] at h
      | coordinate y i=>
        obtain rfl:y=x:=by simpa [key,heldLabel,was,BankNetwork.color,atHub] using h
        exact ⟨i,j,rfl⟩

def cluster (x:X):GKey c ix hm d q:=.inr (.inr (.inl (.hub x)))
def root (x:X):GKey c ix hm d q:=.inr (.inr (.inl (.spine x 0)))
def coord (x:X) (i:Fin m):GKey c ix hm d q:=.inr (.inr (.inr (.port (.coordinate x i) none)))
noncomputable def closed (x:X):Finset (GKey c ix hm d q):=
  insert (cluster c ix hm x) (insert (root c ix hm x) (Finset.univ.image (coord c ix hm x)))

theorem clusterBound (x:X):(closed (d:=d) (q:=q) c ix hm x).card≤m+2:=by
  classical
  let S:=(Finset.univ:Finset (Fin m)).image (coord (d:=d) (q:=q) c ix hm x)
  have cap:S.card≤m:=Finset.card_image_le.trans (by simp)
  have first:(insert (root c ix hm x) S).card≤S.card+1:=Finset.card_insert_le ..
  have second:(closed (d:=d) (q:=q) c ix hm x).card≤(insert (root c ix hm x) S).card+1:=Finset.card_insert_le ..
  omega

theorem affectedHub (x:X) (k:GKey c ix hm d q) (mem:k∈closed c ix hm x):
    neighborhood c ix hm k=some x ∧ ∀y,coordHub c ix hm k=some y → y=x:=by
  simp only [closed,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at mem
  rcases mem with rfl|rfl|⟨i,rfl⟩ <;> simp [cluster,root,coord,neighborhood,coordHub,atHub]

theorem fixedValue (u:V c ix hm d q) (h:C c n d) (was:frozen c ix hm Finset.univ Finset.univ u=some h):
    formulaKey c ix hm A u=.inr (.inr (.inl h)):=by
  change two c ix hm (old u)=_
  simp only [key,heldLabel,was];rfl

theorem coordinateValue (x:X) (i:Fin m) (j:Fin 1) (isReady:1≤A.take (.coordinate x i)):
    formulaKey (q:=q) c ix hm A (.port (.coordinate x i) j)=coord c ix hm x i:=by
  have lt:j.val<A.take (.coordinate x i):=j.isLt.trans_le isReady
  simp [formulaKey,signalKey,key,heldLabel,frozen,portCell,endpoint,BankNetwork.color,coord,SiteCompression.pack,owner,formula] <;> omega

theorem hubEdges (room:2*l≤2*d+2) (hq:0<q) (ports:∀s,A.take s=q)
    (u y:V c ix hm d q) (x:X) (mem:coordHub c ix hm (formulaKey c ix hm A u)=some x) (edge:(BankNetwork.graph sys q).Adj u y):
    formulaKey c ix hm A y∈closed c ix hm x:=by
  classical
  have hC (x:X) (i:Fin m):1≤A.take (.coordinate x i):=(ports _).symm ▸ hq
  have inside (v:V c ix hm d q) (h:frozen c ix hm Finset.univ Finset.univ v=some (.hub x)):formulaKey c ix hm A v∈closed c ix hm x:=by
    rw [fixedValue c ix hm A _ _ h];exact Finset.mem_insert_self ..
  rcases whereHub c ix hm A u x mem with was|⟨i,j,rfl⟩
  · have done:Prepared c (n:=n) Finset.univ Finset.univ:=fun _ _=>⟨Finset.mem_univ _,Finset.mem_univ _,Finset.mem_univ _⟩
    have ready:Needs (plan c ix) hm Finset.univ q A:=fun _ _ s _=>(ports (.signal s)).symm.le
    obtain ⟨a,allowed,place,_⟩:=VariableHistory.coverage c ix hm Finset.univ Finset.univ A room done ready hC u y _ was edge
    simp only [VariableHistory.contacts,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at allowed
    rcases allowed with rfl|rfl|⟨i,rfl⟩
    · exact inside y place
    · rw [fixedValue c ix hm A _ _ place];exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    · obtain ⟨j,rfl,_⟩:=place
      rw [coordinateValue c ix hm A x i j (hC x i)]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · cases y with
    | port=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at edge
    | bank f s w=>cases f with
      | ordinary k g=>obtain ⟨n,e,_⟩:=WireBanks.fromPort (plan c ix) hm edge;contradiction
      | raw y b g=>
        rcases VariableEnds.rawEnds c ix hm edge with ⟨i,e⟩|⟨i,e⟩|e
        · obtain ⟨rfl,rfl⟩:=Place.coordinate.inj e
          apply inside;simp [frozen,bankCell]
        · contradiction
        · contradiction

noncomputable def compactKey:=SiteCompression.pack (coordHub (d:=d) (q:=q) c ix hm) ∘ formulaKey c ix hm A

theorem groupCoordinates (room:2*l≤2*d+2) (hq:0<q) (ports:∀s,A.take s=q)
    (base:∀B∈parts (formulaKey (q:=q) c ix hm A),
      redDegree (BankNetwork.graph sys q) (parts (formulaKey c ix hm A)) B≤m+76):
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+79)) (parts (formulaKey c ix hm A))
      (parts (compactKey c ix hm A)):=by
  classical
  let key:=formulaKey (q:=q) c ix hm A
  apply SiteCompression.clusters (BankNetwork.graph sys q) key (coordHub c ix hm) (closed c ix hm) (fun x=>{x})
    (fun k=>(neighborhood c ix hm k).toFinset)
  · intro u y x own e
    have h:=hubEdges c ix hm A room hq ports u y x own e
    exact ⟨h,fun z t=>Finset.mem_singleton.mpr ((affectedHub c ix hm x _ h).2 z t)⟩
  · intro u y x _ e own
    have h:=hubEdges c ix hm A room hq ports y u x own e.symm
    change x∈(neighborhood c ix hm (formulaKey c ix hm A u)).toFinset
    rw [(affectedHub c ix hm x _ h).1];simp
  · intro x
    have cap:=clusterBound (d:=d) (q:=q) c ix hm x
    simp only [Finset.card_singleton];omega
  · intro u _
    have high:=base _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
    have more:=WireBanks.mass (G:=BankNetwork.graph sys q) (C:=bag key u) (P:=parts key)
    change redDegree _ (parts key) (bag key u)≤m+76 at high
    cases h:neighborhood c ix hm (key u) <;> simp <;> omega


end Network
end Lax552819Proofs.FinishSignals
