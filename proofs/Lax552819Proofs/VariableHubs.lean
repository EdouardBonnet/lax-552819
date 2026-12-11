import Lax552819.VariableHubs
import Lax552819Proofs.VariableEnds
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.VariableHubs
open Lax552819.VariableHubs
open Lax552819 PortProgram PortPhysical PortPaths PortForward PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableEnds Lax228581.TwinWidth
section Network
variable {X : Type} {m l v f n d q N:ℕ}
variable [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
def affected (pick:X→Fin l) (k:K c ix hm d q):Option X:=
  match k with
  | .inr (.inr (.inr (.port (.coordinate x _) _)))=>some x
  | .inr (.inr (.inl (.inr (.enter (.raw a))))) | .inr (.inr (.inl (.inr (.leave (.guard a)))))=>some a.1
  | _=>hub c ix hm pick k

def coordinates (x:X) (i:Fin m) : K c ix hm d q:=.inr (.inr (.inr (.port (.coordinate x i) none)))
def atomKey (a:Atom X l) : K c ix hm d q:=.inl a
def signalKey (a:Atom X l) : K c ix hm d q:=.inr (.inl (a,false))
def guardKey (a:Atom X l) : K c ix hm d q:=.inr (.inr (.inr (.port (.signal (.guard a.1 a.2)) none)))
def firstKey (a:Atom X l) : K c ix hm d q:=.inr (.inr (.inl (.inr (.enter (.raw a)))))
def lastKey (a:Atom X l) : K c ix hm d q:=.inr (.inr (.inl (.inr (.leave (.guard a)))))

noncomputable def support (pick:X→Fin l) (x:X) : Finset (K c ix hm d q):=by
  classical
  let a:Atom X l:=(x,pick x)
  exact insert (atomKey c ix hm a) (insert (signalKey c ix hm a) (insert (guardKey c ix hm a)
    (insert (firstKey c ix hm a) (insert (lastKey c ix hm a) (Finset.univ.image (coordinates c ix hm x))))))

theorem supportSize (pick:X→Fin l) (x:X) : (support (d:=d) (q:=q) c ix hm pick x).card≤m+5:=by
  classical
  let a:Atom X l:=(x,pick x)
  let N:=Finset.univ.image (coordinates (d:=d) (q:=q) c ix hm x)
  have size:N.card≤m:=Finset.card_image_le.trans (by simp)
  let M:=insert (lastKey c ix hm a) N
  let J:=insert (firstKey c ix hm a) M
  let U:=insert (guardKey c ix hm a) J
  let S:=insert (signalKey c ix hm a) U
  have h0:M.card≤N.card+1:=Finset.card_insert_le ..
  have h1:J.card≤M.card+1:=Finset.card_insert_le ..
  have h2:U.card≤J.card+1:=Finset.card_insert_le ..
  have h3:S.card≤U.card+1:=Finset.card_insert_le ..
  have h4:(support (d:=d) (q:=q) c ix hm pick x).card≤S.card+1:=Finset.card_insert_le ..
  omega

theorem owned (pick:X→Fin l) (x:X) (k:K c ix hm d q) (member:k∈support c ix hm pick x) :
    affected c ix hm pick k=some x ∧ ∀y,hub c ix hm pick k=some y → y=x:=by
  classical
  simp only [support,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|⟨i,rfl⟩ <;>
    simp [affected,hub,coordinates,atomKey,signalKey,guardKey,firstKey,lastKey] <;> aesop

variable (cut:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d) (wires:Finset (Wire c n)) (pick:X→Fin l)
local notation "val" => Lax552819.VariableEnds.complete (q:=q) c ix hm cut wires pick
local notation "W" => system (net (plan c ix) hm d) q

theorem members (u:Points (net (plan c ix) hm d) q) (x:X) (owner:hub c ix hm pick (val u)=some x) :
    (∃g j w,u=.bank (.raw x (pick x) g) j w) ∨
    (∃i z,u=.port (.signal (.full (.raw (x,pick x)) i)) z) ∨ ∃z,u=.port (.signal (.guard x (pick x))) z:=by
  cases u with
  | bank f j w=>cases f with
    | raw y b g=>
      by_cases eq:b=pick y
      · subst b
        have name:y=x:=by simpa [Lax552819.VariableEnds.complete,rawOf,heldLabel,locked,zone,BankNetwork.color,localColor,hub] using owner
        subst x;exact .inl ⟨g,j,w,rfl⟩
      · simp [Lax552819.VariableEnds.complete,rawOf,heldLabel,locked,zone,BankNetwork.color,localColor,hub,eq] at owner
    | ordinary k g=>by_cases en:enabled wires k=true <;>
      simp [Lax552819.VariableEnds.complete,rawOf,heldLabel,locked,zone,BankNetwork.color,localColor,hub,en] at owner
  | port p u=>cases p with
    | coordinate|spare=>contradiction
    | signal n=>cases n with
      | pin=>contradiction
      | relay e j i=>by_cases en:e∈wires <;>
        simp [Lax552819.VariableEnds.complete,rawOf,heldLabel,locked,zone,BankNetwork.color,localColor,hub,portOwner,en] at owner
      | guard y b=>
        by_cases eq:b=pick y
        · subst b
          have name:y=x:=by simpa [Lax552819.VariableEnds.complete,rawOf,heldLabel,locked,zone,BankNetwork.color,localColor,hub,portOwner] using owner
          subst x;exact .inr (.inr ⟨u,rfl⟩)
        · simp [Lax552819.VariableEnds.complete,rawOf,heldLabel,locked,zone,BankNetwork.color,localColor,hub,portOwner,eq] at owner
      | full s i=>cases s with
        | raw a=>
          obtain ⟨y,b⟩:=a
          by_cases eq:b=pick y
          · subst b
            have name:y=x:=by simpa [Lax552819.VariableEnds.complete,rawOf,heldLabel,locked,zone,BankNetwork.color,localColor,hub,portOwner] using owner
            subst x;exact .inr (.inl ⟨i,u,rfl⟩)
          · simp [Lax552819.VariableEnds.complete,rawOf,heldLabel,locked,zone,BankNetwork.color,localColor,hub,portOwner,eq] at owner
        | entry a=>
          by_cases eq:a.2=pick a.1 <;>
            simp [Lax552819.VariableEnds.complete,rawOf,heldLabel,locked,zone,BankNetwork.color,localColor,hub,portOwner,eq] at owner
        | copy|expr|collect|output|send=>contradiction

private theorem valueRaw (x:X) (g:Fin (groups m)) (j:Fin q) (w:Bits m) :
    val (.bank (.raw x (pick x) g) j w)=atomKey c ix hm (x,pick x):=by
  simp [Lax552819.VariableEnds.complete,rawOf,localColor,heldLabel,locked,zone,BankNetwork.color,atomKey]
private theorem valueS (x:X) (i:Fin m) (u:Fin q) :
    val (.port (.signal (.full (.raw (x,pick x)) i)) u)=signalKey c ix hm (x,pick x):=by
  simp [Lax552819.VariableEnds.complete,rawOf,localColor,heldLabel,locked,zone,BankNetwork.color,portOwner,signalKey]
private theorem valueH (x:X) (u:Fin q) (ready:q≤cut.take (.signal (.guard x (pick x)))) :
    val (.port (.signal (.guard x (pick x))) u)=guardKey c ix hm (x,pick x):=by
  have less:=u.isLt.trans_le ready
  simp [Lax552819.VariableEnds.complete,rawOf,localColor,heldLabel,locked,zone,BankNetwork.color,portOwner,guardKey,less]
private theorem valueC (x:X) (i:Fin m) (u:Fin 1) (ready:1≤cut.take (.coordinate x i)) :
    val (.port (.coordinate x i) u)=coordinates c ix hm x i:=by
  simp [Lax552819.VariableEnds.complete,rawOf,localColor,heldLabel,locked,zone,BankNetwork.color,coordinates] <;> omega
private theorem valueL (k:Link (Wire c n) (Gate c) d) (on:enabled wires k=true) (g:Fin (groups m)) (j:Fin q) (w:Bits m) :
    val (.bank (.ordinary k g) j w)=.inr (.inr (.inl (.inr k))):=by
  simp [Lax552819.VariableEnds.complete,rawOf,localColor,heldLabel,locked,zone,BankNetwork.color,on]

private theorem guardAt (x:X) (b:Fin l) (k:Link (Wire c n) (Gate c) d)
    (which:(∃i,(net (plan c ix) hm d).input k i=.guard x b) ∨ ∃i,(net (plan c ix) hm d).target k i=.guard x b) :
    k=.leave (.guard (x,b)):=by
  rcases which with ⟨i,h⟩|⟨i,h⟩
  · cases k <;> contradiction
  · cases k with
    | enter|next|formula=>contradiction
    | leave e=>
      cases e <;> simp [net,plan,terminal] at h ⊢
      exact Prod.ext h.1 h.2

private theorem guardBank (x:X) (b:Fin l) (u:Fin q) (f:VariableEnds.FName c n d) (j:Fin q) (w:Bits m)
    (adj:(BankNetwork.graph W q).Adj (.port (.signal (.guard x b)) u) (.bank f j w)) :
    (∃g,f=.ordinary (.leave (.guard (x,b))) g) ∨ ∃g,f=.raw x b g:=by
  cases f with
  | ordinary k g=>
    obtain ⟨s,eq,ends⟩:=WireBanks.fromPort (plan c ix) hm adj
    obtain rfl:=Place.signal.inj eq
    exact .inl ⟨g,by rw [guardAt c ix hm x b k ends]⟩
  | raw y z g=>
    have hit:=(BankNetwork.incidence _ _ _ _ _ _).mp adj
    change reads (role (net (plan c ix) hm d) (.raw y z g) (.signal (.guard x b))) _ _ _ at hit
    dsimp only [role] at hit
    split_ifs at hit with same target
    · obtain ⟨rfl,rfl⟩:=Name.guard.inj same
      exact .inr ⟨g,rfl⟩
    · obtain ⟨i,eq,_⟩:=target;contradiction
    · contradiction

theorem covers (done:VariableEnds.prepared c pick wires) (coords:∀x i,1≤cut.take (.coordinate x i))
    (guards:∀x,q≤cut.take (.signal (.guard x (pick x)))) (u v:Points (net (plan c ix) hm d) q) (x:X)
    (own:hub c ix hm pick (val u)=some x) (edge:(BankNetwork.graph W q).Adj u v) :
    val v∈support c ix hm pick x:=by
  classical
  have insideC (i:Fin m) : coordinates (d:=d) (q:=q) c ix hm x i∈support c ix hm pick x:=by simp [support]
  have insideA : atomKey (d:=d) (q:=q) c ix hm (x,pick x)∈support c ix hm pick x:=Finset.mem_insert_self ..
  have insideS : signalKey (d:=d) (q:=q) c ix hm (x,pick x)∈support c ix hm pick x:=by simp [support]
  have insideH : guardKey (d:=d) (q:=q) c ix hm (x,pick x)∈support c ix hm pick x:=by simp [support]
  have insideF : firstKey (d:=d) (q:=q) c ix hm (x,pick x)∈support c ix hm pick x:=by simp [support]
  have insideL : lastKey (d:=d) (q:=q) c ix hm (x,pick x)∈support c ix hm pick x:=by simp [support]
  rcases members c ix hm cut wires pick u x own with ⟨g,j,w,rfl⟩|⟨i,z,rfl⟩|⟨z,rfl⟩
  · cases v with
    | bank f j w=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at edge
    | port s u=>
      rcases VariableEnds.rawEnds c ix hm edge.symm with ⟨i,rfl⟩|⟨i,rfl⟩|rfl
      · exact valueC c ix hm cut wires pick x i u (coords x i) ▸ insideC i
      · exact valueS c ix hm cut wires pick x i u ▸ insideS
      · exact valueH c ix hm cut wires pick x u (guards x) ▸ insideH
  · cases v with
    | port s u=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at edge
    | bank f j w=>
      have hit:=VariableEnds.hits c ix hm (.full (.raw (x,pick x)) i) z f j w ((x,pick x),false) rfl edge
      cases f with
      | raw y b g=>
        have eq:(y,b)=(x,pick x):=congrArg Prod.fst (Option.some.inj hit)
        obtain ⟨hy,hb⟩:=Prod.mk.inj eq
        subst y;subst b
        exact valueRaw c ix hm cut wires pick x g j w ▸ insideA
      | ordinary k g=>
        have unique:k=.enter (.raw (x,pick x)):=by
          cases k with
          | enter e=>cases e <;> simp [VariableEnds.family,VariableEnds.names] at hit ⊢ <;> aesop
          | leave e=>cases e <;> simp [VariableEnds.family,VariableEnds.names] at hit
          | next|formula=>contradiction
        subst k
        have on:enabled (d:=d) (J:=Gate c) wires (.enter (.raw (x,pick x)))=true:=by simpa [enabled] using (done x).1
        rw [valueL c ix hm cut wires pick _ on g j w]
        exact insideF
  · cases v with
    | port s u=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at edge
    | bank f j w=>
      rcases guardBank c ix hm x (pick x) z f j w edge with ⟨g,rfl⟩|⟨g,rfl⟩
      · have on:enabled (d:=d) (J:=Gate c) wires (.leave (.guard (x,pick x)))=true:=by simpa [enabled] using (done x).2.1
        rw [valueL c ix hm cut wires pick _ on g j w];exact insideL
      · exact valueRaw c ix hm cut wires pick x g j w ▸ insideA


open scoped Classical in
theorem combine (done:VariableEnds.prepared c pick wires) (coords:∀x i,1≤cut.take (.coordinate x i))
    (guards:∀x,q≤cut.take (.signal (.guard x (pick x))))
    (degree:∀x,(mixed (BankNetwork.graph W q) (bag val x) (parts val)).ncard ≤ m+86) :
    Relation.ReflTransGen (Step (BankNetwork.graph W q) (m+88)) (parts val)
      (parts (SiteCompression.pack (hub c ix hm pick) ∘ val)):=by
  classical
  apply SiteCompression.clusters _ val (hub c ix hm pick) (support c ix hm pick) (fun x=>{x})
    (fun k=>(affected c ix hm pick k).toFinset)
  · intro u v x own adj
    have below:=covers c ix hm cut wires pick done coords guards u v x own adj
    exact ⟨below,fun y mem=>Finset.mem_singleton.mpr ((owned c ix hm pick x _ below).2 y mem)⟩
  · intro u v x _ adj own
    have below:=covers c ix hm cut wires pick done coords guards v u x own adj.symm
    rw [(owned c ix hm pick x _ below).1]
    exact Finset.mem_singleton_self _
  · intro x
    have cap:=supportSize (d:=d) (q:=q) c ix hm pick x
    simp only [Finset.card_singleton]
    omega
  · intro u _
    have deg:=degree u
    cases eq:affected c ix hm pick (val u) <;> simp <;> omega

variable (num:PortProgram.V c n d q≃Fin N)
open scoped Classical in
theorem gather (prior:Lax552819.RawRoutes.atCut (plan c ix) hm wires num cut) (done:VariableEnds.prepared c pick wires)
    (banks:∀x g,q≤cut.group (.raw x (pick x) g)) (coords:∀x i,1≤cut.take (.coordinate x i))
    (guards:∀x,q≤cut.take (.signal (.guard x (pick x)))) :
    Relation.ReflTransGen (Step ((PortPhysical.graph (net (plan c ix) hm d) num).edges.comap ((equiv (net (plan c ix) hm d)).trans num)) (m+88))
      (singletonPartition _) (parts (SiteCompression.pack (hub c ix hm pick) ∘ val)):=by
  classical
  let H:=BankNetwork.graph W q
  have old:=VariableEnds.assemble c ix hm cut wires pick num prior done banks coords guards
  rw [Lax552819.BankModel.numbered] at old ⊢
  have first:Relation.ReflTransGen (Step H (m+85)) (singletonPartition _) (parts val):=
    VariableEnds.changeInstances H _ val old
  have high (x:Points (net (plan c ix) hm d) q):(mixed H (bag val x) (parts val)).ncard≤m+86:=by
    have rank:=WireBanks.endDegree H first _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    exact (WireBanks.mass (G:=H) (C:=bag val x) (P:=parts val)).trans (by omega)
  have long:Relation.ReflTransGen (Step H (m+88)) (singletonPartition _) (parts val):=
    Relation.ReflTransGen.mono (fun U V (s:Step H (m+85) U V)=>show Step H (m+88) U V from
      ⟨s.1,fun a ha=>(s.2 a ha).trans (by omega)⟩) _ _ first
  exact long.trans (combine c ix hm cut wires pick done coords guards high)

open Lax552819.SerialDelivery Lax552819.InterleavedDelivery Lax552819.RawRoutes

theorem realize (old:X→Fin l) (seen:Reached c ix hm num old) (out:Live (d:=d) (plan c ix) old (Full .output)) :
    Settled c ix hm num old:=by
  classical
  obtain ⟨z,all⟩:=seen
  refine ⟨z,fun fresh=>?_⟩
  obtain ⟨A,mono,group,activated,chain⟩:=all fresh
  refine ⟨A,mono,group,fun x=>(activated x).2.2.1,fun x=>(activated x).2.1,?_⟩
  let past:=delivered (plan c ix) hm d q old z z.cutoff∪freshW c fresh
  have guards (x:X):q≤A.take (.signal (.guard x (fresh x))):=by
    have arrived:=PortForward.guard (d:=d) old c ix out x (fresh x)
    have early:=(z.liveEnd (.guard x (fresh x)) _ rfl).mpr arrived
    exact (show q≤(atTime z.schedule q z.cutoff).take (.signal (.guard x (fresh x))) by simp only [atTime,if_pos early,le_refl]).trans (mono _)
  exact gather c ix hm A past fresh num chain (VariableEnds.readySet c ix hm old fresh z out)
    (fun x g=>((activated x).2.1 g).symm.le) (fun x i=>(z.coordinates x i).trans (mono _)) guards

end Network

section Forest
open PortAssembly ProjectionGames
variable {g:Game} {m L d N : ℕ} (o:Order g m L) (hm:2≤m) (num:Vertices o d (2^m)≃Fin N)

/--
---
conclusion: Lax552819.VariableHubs.perfect
---
An edge leaving the raw bank, raw output or private guard meets another of those three parts, one of the variable's coordinates, or one of its two incident compressed link banks. These parts touch at most one newly combined variable. Interpolating the coarsening into binary mergers preserves the width bound.
-/
theorem perfect (yes:Perfect g) : ∃pick:Var g L→Fin (L+1),
    Settled (program o) o.atoms (by omega) num pick ∧ ∀u∈frontier o d,Live (forestPlan o) pick u :=by
  classical
  obtain ⟨old,seen,front⟩:=Lax552819.RawRoutes.perfect o hm num yes
  have out:Live (d:=d) (forestPlan o) old (Full .output):=front _ (Finset.mem_insert_self ..)
  exact ⟨old,realize (program o) o.atoms (by omega) num old seen out,front⟩
end Forest
end Lax552819Proofs.VariableHubs
