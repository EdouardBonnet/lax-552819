import Lax552819Proofs.VariableJoin
import Lax552819.FinishSignals
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.FinishSignals
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.FinishSignals
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.VariableSpine
open scoped Classical
section Network
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
abbrev Sig (X:Type) (l v f n:ℕ):=SignalName X l v f n
abbrev K (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (d q:ℕ):=VariableJoin.K₀ c ix hm d q
variable (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)
local notation "sys" => system (net (plan c ix) hm d) q
local notation "old" => key (q:=q) c ix hm Finset.univ Finset.univ A

def freeS : Sig X l v f n→Bool
  | .raw _ | .entry _=>false
  | _=>true

def owner : K c ix hm d q→Option (Sig X l v f n)
  | .inr (.port (.signal (.full s _)) _)=>some s
  | _=>none

def sinkSignal : Sink (Sig X l v f n) X (Gate c) m l→Option (Sig X l v f n)
  | .full s=>some s
  | _=>none

def labelOf : Link (Wire c n) (Gate c) d→Option (Sig X l v f n)
  | .enter e=>some ((plan c ix).start e)
  | .leave e=>sinkSignal c ((plan c ix).stop e)
  | .formula j=>some ((plan c ix).formulaOut j)
  | .next ..=>none

def leafSignal (x:X) (k:ℕ):Option (Sig X l v f n):=
  if h:(k-1)/2<l then some (.copy (x,⟨(k-1)/2,h⟩) 0) else none

def seen : K c ix hm d q→Option (Sig X l v f n)
  | .inl (.wire (.inr k))=>labelOf c ix k
  | .inl (.spine x k)=>leafSignal x k
  | .inr (.bank (.ordinary k _) _)=>labelOf c ix k
  | _=>none

def bankLabel (g:Fin (groups m)) (bit:Bool) (k:Link (Wire c n) (Gate c) d):K c ix hm d q:=
  if enabled (Finset.univ:Finset (Wire c n)) k then .inl (route c Finset.univ (.inr k))
  else .inr (.bank (.ordinary k g) (.inl bit))

theorem bankValue (banks:∀f,A.group f=q) (k:Link (Wire c n) (Gate c) d) (g:Fin (groups m)) (j:Fin q) (w:Bits m):
    old (.bank (.ordinary k g) j w)=bankLabel c ix hm g (A.mask (.ordinary k g) w) k:=by
  have lt:j.val<A.group (.ordinary k g):=(banks _).symm ▸ j.isLt
  by_cases en:enabled (Finset.univ:Finset (Wire c n)) k=true <;>
    simp [key,heldLabel,frozen,bankCell,bankLabel,en,BankNetwork.color,lt]

theorem groupedAt (u:V c ix hm d q) (s:Sig X l v f n) (h:owner c ix hm (old u)=some s):
    ∃i:Fin m,∃j:Fin q,u=.port (.signal (.full s i)) j ∧ freeS s=true:=by
  cases u with
  | bank f j w=>cases f with
    | raw x b g=>simp [key,frozen,bankCell,heldLabel,owner] at h
    | ordinary k g=>cases k <;> simp [key,frozen,bankCell,heldLabel,owner,enabled,BankNetwork.color] at h
  | port p j=>cases p with
    | spare|coordinate=>contradiction
    | signal z=>cases z with
      | guard x b=>simp [key,frozen,portCell,endpoint,heldLabel,owner] at h
      | pin=>contradiction
      | relay e j i=>simp [key,frozen,portCell,heldLabel,owner] at h
      | full s' i=>
        cases s' <;> simp [key,frozen,portCell,endpoint,heldLabel,owner,BankNetwork.color] at h <;>
          subst s <;> exact ⟨i,j,rfl,rfl⟩

noncomputable def variants (k:Link (Wire c n) (Gate c) d):Finset (K c ix hm d q):=
  (Finset.univ:Finset (Fin (groups m)×Bool)).image (fun z=>bankLabel c ix hm z.1 z.2 k)

variable (bd:Bounded (plan c ix))
noncomputable def support (s:Sig X l v f n):Finset (K c ix hm d q):=
  (WireBanks.incidence (d:=d) (plan c ix) hm bd (.full s ⟨0,hm⟩)).biUnion (variants c ix hm)

theorem small (s:Sig X l v f n):(support (d:=d) (q:=q) c ix hm bd s).card≤m+10:=by
  let L:=WireBanks.incidence (d:=d) (plan c ix) hm bd (.full s ⟨0,hm⟩)
  have cap:L.card≤5:=(Lax552819.PortIncidence.neighbors (d:=d) (plan c ix) bd hm (.full s ⟨0,hm⟩)).choose_spec.1
  have block (k:Link (Wire c n) (Gate c) d):(variants (q:=q) c ix hm k).card≤2*groups m:=by
    apply Finset.card_image_le.trans
    simp [Nat.mul_comm]
  have many:=Finset.card_biUnion_le_card_mul L (variants (q:=q) c ix hm) (2*groups m) (fun k _=>block k)
  have prod:=Nat.mul_le_mul_right (2*groups m) cap
  change (L.biUnion (variants c ix hm)).card≤_
  apply many.trans (prod.trans _)
  unfold groups;omega

theorem terminalFull {s:Sig X l v f n} (t:Sink (Sig X l v f n) X (Gate c) m l) (j:Fin (slots t)) (i:Fin m)
    (e:terminal (E:=Wire c n) d t j=.full s i):
    sinkSignal c t=some s ∧ ∃j':Fin (slots t),terminal (E:=Wire c n) d t j'=.full s ⟨0,hm⟩:=by
  cases t with
  | full a=>obtain ⟨rfl,rfl⟩:=Name.full.inj e;exact ⟨rfl,⟨⟨0,hm⟩,rfl⟩⟩
  | pin|guard=>contradiction

theorem knows (s:Sig X l v f n) (i:Fin m) (k:Link (Wire c n) (Gate c) d)
    (hit:(∃j,(net (plan c ix) hm d).input k j=.full s i) ∨ ∃j,(net (plan c ix) hm d).target k j=.full s i):
    labelOf c ix k=some s ∧ k∈WireBanks.incidence (plan c ix) hm bd (.full s ⟨0,hm⟩):=by
  let has:=(Lax552819.PortIncidence.neighbors (d:=d) (plan c ix) bd hm (.full s ⟨0,hm⟩)).choose_spec
  cases k with
  | next=>rcases hit with ⟨j,e⟩|⟨j,e⟩ <;> contradiction
  | enter e=>
    rcases hit with ⟨j,h⟩|⟨j,h⟩
    · obtain rfl:= (Name.full.inj h).1
      exact ⟨rfl,has.2.1 (.enter e) ⟨0,hm⟩ rfl⟩
    · contradiction
  | formula f=>
    rcases hit with ⟨j,h⟩|⟨j,h⟩
    · contradiction
    · obtain rfl:=(Name.full.inj h).1
      exact ⟨rfl,has.2.2 (.formula f) ⟨0,hm⟩ rfl⟩
  | leave e=>
    rcases hit with ⟨j,h⟩|⟨j,h⟩
    · contradiction
    · obtain ⟨label,j',eq⟩:=terminalFull c hm ((plan c ix).stop e) j i h
      exact ⟨label,has.2.2 (.leave e) j' eq⟩

theorem leafReads (a:Atom X l):leafSignal (v:=v) (f:=f) (n:=n) a.1 (far a false)=some (.copy a 0):=by
  obtain ⟨x,b⟩:=a
  have idVal:(2*b.val+1-1)/2=b.val:=by omega
  simp [leafSignal,far,idVal,b.isLt]

theorem bankReads (room:2*l≤2*d+2) (k:Link (Wire c n) (Gate c) d) (g:Fin (groups m)) (bit:Bool) (s:Sig X l v f n)
    (name:labelOf c ix k=some s) (free:freeS s=true):seen c ix hm (bankLabel (q:=q) c ix hm g bit k)=some s:=by
  cases k with
  | formula j=>exact name
  | next e j=>contradiction
  | enter e=>
    obtain rfl:=Option.some.inj name
    cases e with
    | raw|guard=>contradiction
    | _=>simp [bankLabel,enabled,route,info,seen,labelOf]
  | leave e=>
    cases e with
    | raw a=>
      obtain rfl:=Option.some.inj name
      have bound:far a false≤2*d+2:=by have z:=a.2.isLt;unfold far;simp;omega
      simpa [bankLabel,enabled,route,info,seen,position,min_eq_left bound] using (leafReads (v:=v) (f:=f) (n:=n) a)
    | guard=>contradiction
    | _=>simpa [bankLabel,enabled,route,info,seen] using name

theorem edgeToBank (room:2*l≤2*d+2) (banks:∀f,A.group f=q) (u y:V c ix hm d q) (s:Sig X l v f n)
    (own:owner c ix hm (old u)=some s) (edge:(BankNetwork.graph sys q).Adj u y):
    owner c ix hm (old y)=none ∧ old y∈support c ix hm bd s ∧ seen c ix hm (old y)=some s:=by
  obtain ⟨i,j,rfl,free⟩:=groupedAt c ix hm A u s own
  cases y with
  | port=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at edge
  | bank f j' w=>cases f with
    | raw x b g=>
      rcases VariableEnds.rawEnds c ix hm edge with ⟨j,e⟩|⟨k,e⟩|e
      · contradiction
      · obtain ⟨rfl,rfl⟩:=Name.full.inj (Place.signal.inj e);contradiction
      · cases Place.signal.inj e
    | ordinary k g=>
      obtain ⟨p,e,atEnd⟩:=WireBanks.fromPort (plan c ix) hm edge
      obtain rfl:=Place.signal.inj e
      obtain ⟨name,inside⟩:=knows c ix hm bd s i k atEnd
      rw [bankValue c ix hm A banks k g j' w]
      refine ⟨?_,Finset.mem_biUnion.mpr ⟨k,inside,Finset.mem_image_of_mem _ (Finset.mem_univ (g,A.mask (.ordinary k g) w))⟩,bankReads c ix hm room k _ _ s name free⟩
      unfold bankLabel;split <;> rfl


noncomputable def signalKey:=SiteCompression.pack (owner (d:=d) (q:=q) c ix hm) ∘ old

include bd in
theorem groupSignals (room:2*l≤2*d+2) (banks:∀f,A.group f=q)
    (base:∀B∈parts old,redDegree (BankNetwork.graph sys q) (parts old) B≤m+70):
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+73)) (parts old)
      (parts (signalKey (q:=q) c ix hm A)):=by
  classical
  apply SiteCompression.compress (BankNetwork.graph sys q) old (owner c ix hm)
    (support c ix hm bd) (fun k=>(seen c ix hm k).toFinset)
  · intro u y s own e
    have h:=edgeToBank c ix hm A bd room banks u y s own e
    exact ⟨h.1,h.2.1⟩
  · intro u y s _ e own
    rw [(edgeToBank c ix hm A bd room banks y u s own e.symm).2.2];simp
  · intro s;have cap:=small (d:=d) (q:=q) c ix hm bd s;omega
  · intro u _
    have high:=base _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
    have more:=WireBanks.mass (G:=BankNetwork.graph sys q) (C:=bag old u) (P:=parts old)
    cases h:seen c ix hm (old u) <;> simp <;> omega


end Network
end Lax552819Proofs.FinishSignals
