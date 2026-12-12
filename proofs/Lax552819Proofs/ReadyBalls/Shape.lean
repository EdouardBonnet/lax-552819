import Lax552819Proofs.ReadyBalls.Sites
import Lax552819Proofs.SharpCore
import Lax552819Proofs.RestorationBalls

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.ReadyShape
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.VariableHistory Lax552819.PortWindows Lax552819.WireBanks Lax552819.FinishSignals
open Lax552819.RestorationBalls
open SweepGroups (Site Core Group capPos)
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
local notation "W" => system (net (plan c ix) hm d) q
abbrev Fine (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (d q:ℕ):=C c n d ⊕ Key (P c n d) (F c n d) m q (system (net (plan c ix) hm d) q).size

def group : NameIn c n d→Group c n d
  | .routed h=>SweepGroups.cellGroup c h
  | .full s=>.inl (.signal s)
  | .formula g|.pin g _=>.inl (.signal (.expr g.val.1))
  | .spare=>.inl .spare

def atWire (e:Wire c n) (j:Fin (2*d+3)):Group c n d:=match e with
  | .raw a=>.inl (.spine a.1 (capPos (m:=m) (l:=l) (position a false j.val)))
  | .guard a=>.inl (.spine a.1 (capPos (m:=m) (l:=l) (position a true j.val)))
  | _=>.inr (e,j)

theorem wired (h:H c n d) (e:Wire c n) (j:Fin (2*d+3)) (atJ:SharpCore.pos c h=some (e,j)):
    SweepGroups.cellGroup c (route c Finset.univ h)=atWire c e j:=by
  cases h with
  | inl b=>
    obtain ⟨u,i⟩:=b;obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj atJ)
    cases u <;> simp [route,info,SweepGroups.cellGroup,SweepGroups.point,atWire,SharpCore.rowIx,SharpCore.pos]
  | inr k=>cases k with
    | enter u|next u i|leave u=>
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj atJ)
      cases u <;> simp [route,info,SweepGroups.cellGroup,SweepGroups.point,SweepGroups.toLink,atWire,SharpCore.linkIx,SharpCore.pos]
    | formula=>contradiction

def full (s:SignalName X l v f n):Core X l v f n d:=match s with
  | .raw a=>.hub a.1
  | s=>.signal s

def target (z:Sink (SignalName X l v f n) X (Gate c) m l):Core X l v f n d:=match z with
  | .full s=>full s
  | .pin g _=>.signal (.expr g.val.1)
  | .guard x _=>.hub x

def src (e:Wire c n):Core X l v f n d:=.signal ((plan c ix).start e)
def dst (e:Wire c n):Core X l v f n d:=match (plan c ix).stop e with
  | .full s=>.signal s
  | .pin g _=>.signal (.expr g.val.1)
  | .guard x b=>.guard (x,b)

local notation "chart" => group (d:=d) c ∘ label (q:=q) c ix hm

theorem fullVal (s:SignalName X l v f n) (i:Fin m) (z:Fin q):chart (.port (.signal (.full s i)) z)=.inl (full s):=by cases s <;> rfl
theorem targetVal (s:Sink (SignalName X l v f n) X (Gate c) m l) (i:Fin (slots s)) (z:Fin q):
    chart (.port (.signal (terminal d s i)) z)=.inl (target c s):=by cases s with | full s=>exact fullVal c ix hm s i z | pin|guard=>rfl
theorem rowVal (e:Wire c n) (j:Fin (d+1)) (i:Fin m) (z:Fin q):
    chart (.port (.signal (.relay e j i)) z)=atWire c e (SharpCore.rowIx j):=wired c _ e (SharpCore.rowIx j) rfl

def link : Link (Wire c n) (Gate c) d→Group c n d
  | .enter e=>atWire c e 0
  | .next e j=>atWire c e (SharpCore.linkIx j)
  | .leave e=>atWire c e (Fin.last (2*d+2))
  | .formula g=>.inl (.signal (.expr g.val.1))
theorem linkVal (k:Link (Wire c n) (Gate c) d) (b:Fin (groups m)) (j:Fin q) (w:Bits m):
    chart (.bank (.ordinary k b) j w)=link c k:=by
  cases k with
  | enter e=>exact wired c _ e 0 rfl
  | next e j=>exact wired c _ e (SharpCore.linkIx j) rfl
  | leave e=>exact wired c _ e (Fin.last _) rfl
  | formula=>rfl

variable (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)
local notation "old" => key (q:=q) c ix hm Finset.univ Finset.univ A
noncomputable def signalPool (s:SignalName X l v f n):Finset (Fine c ix hm d q):=
  Finset.univ.image (fun i:Fin m=>Sum.inr (Key.port (.signal (.full s i)) none))
noncomputable def gatePool (g:Gate c):Finset (Fine c ix hm d q):=
  (Finset.univ.image (fun i:Fin m=>Sum.inr (Key.port (.signal (.pin g i)) none))) ∪
  ((Finset.univ:Finset (Fin (groups m)×Bool)).image (fun z=>Sum.inr (Key.bank (.ordinary (.formula g) z.1) (.inl z.2))))

noncomputable def optionalGate (j:Fin v):Finset (Fine c ix hm d q):=match FinishSignals.gateAt c j with
  | some g=>gatePool c ix hm g | none=>∅
noncomputable def pool : Group c n d→Finset (Fine c ix hm d q)
  | .inr (e,j)=>{.inl (.wire (VariableSpine.interior c e j))}
  | .inl (.spine x j)=>{.inl (.spine x j.val)}
  | .inl (.hub x)=>insert (.inl (.hub x)) (Finset.univ.image (fun i:Fin m=>.inr (.port (.coordinate x i) none)))
  | .inl (.signal (.entry a))=>{.inl (.entry a)}
  | .inl (.signal (.expr j))=>signalPool c ix hm (.expr j) ∪ optionalGate c ix hm j
  | .inl (.signal s)=>signalPool c ix hm s
  | .inl .spare=>{.inr (.port .spare none)}
  | _=>∅

theorem proper (e:Wire c n) (j:Fin (2*d+3)):(pool (q:=q) c ix hm (.inr (e,j))).card≤1:=by simp [pool]

theorem mass (g:Group c n d):(pool (q:=q) c ix hm g).card≤4*m:=by
  have small (s:SignalName X l v f n):(signalPool (d:=d) (q:=q) c ix hm s).card≤m:=Finset.card_image_le.trans_eq (Finset.card_fin _)
  have high (g:Gate c):(gatePool (d:=d) (q:=q) c ix hm g).card≤3*m:=by
    unfold gatePool
    apply (Finset.card_union_le ..).trans
    apply (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans
    simp only [Finset.card_univ,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool];unfold groups;omega
  have maybe (j:Fin v):(optionalGate (d:=d) (q:=q) c ix hm j).card≤3*m:=by unfold optionalGate;split <;> first | exact high _ | simp
  cases g with
  | inr e=>obtain ⟨e,j⟩:=e;exact (proper c ix hm e j).trans (by omega)
  | inl k=>cases k with
    | hub x=>
      unfold pool
      apply (Finset.card_insert_le ..).trans
      have s:=@Finset.card_image_le (Fin m) (Fine c ix hm d q) _ (s:=Finset.univ) (f:=fun i=>Sum.inr (Key.port (.coordinate x i) none))
      simp only [Finset.card_univ,Fintype.card_fin] at s;omega
    | signal s=>cases s with
      | expr j=>exact (Finset.card_union_le ..).trans ((Nat.add_le_add (small _) (maybe j)).trans (by omega))
      | entry a=>simp [pool];omega
      | _=>exact (small _).trans (by omega)
    | _=>simp [pool] <;> omega

theorem wirePool (h:H c n d) (e:Wire c n) (j:Fin (2*d+3)) (atJ:SharpCore.pos c h=some (e,j)):
    Sum.inl (route c Finset.univ h)∈pool (q:=q) c ix hm (atWire c e j):=by
  have atH:info c h=some (e,j.val):=by rw [←SharpCore.restorePos c h e j atJ]; exact VariableSpine.location c e j
  have oldH:=SharpCore.restorePos c h e j atJ
  cases e with
  | raw a|guard a=>simp [atWire,route,atH,pool,capPos,Nat.min_eq_left (SharpCore.dose a _ _)]
  | _=>simp [atWire,pool,route,atH,oldH]

theorem signalMem (s:SignalName X l v f n) (i:Fin m):
    Sum.inr (Key.port (.signal (.full s i)) none)∈signalPool (d:=d) (q:=q) c ix hm s:=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)
theorem pinMem (g:Gate c) (i:Fin m):
    Sum.inr (Key.port (.signal (.pin g i)) none)∈optionalGate (d:=d) (q:=q) c ix hm g.val.1:=by
  simp only [optionalGate,FinishSignals.ownGate]
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
theorem bankMem (g:Gate c) (b:Fin (groups m)) (bit:Bool):
    Sum.inr (Key.bank (.ordinary (.formula g) b) (.inl bit))∈optionalGate (d:=d) (q:=q) c ix hm g.val.1:=by
  simp only [optionalGate,FinishSignals.ownGate]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (b,bit)))

theorem palette (hq:0<q) (ports:∀p,A.take p=q) (banks:∀f,A.group f=q) (u:V c ix hm d q):
    old u∈pool c ix hm (chart u):=by
  cases u with
  | bank f j w=>cases f with
    | raw x b g=>
      simp [key,frozen,bankCell,heldLabel,label,group,SweepGroups.cellGroup,pool]
    | ordinary k b=>
      rw [FinishSignals.bankValue c ix hm A banks,linkVal]
      cases k with
      | enter e=>simpa [FinishSignals.bankLabel,enabled,link] using wirePool (q:=q) c ix hm (.inr (.enter e)) e (0:Fin (2*d+3)) rfl
      | next e j=>simpa [FinishSignals.bankLabel,enabled,link] using wirePool (q:=q) c ix hm (.inr (.next e j)) e (SharpCore.linkIx j) rfl
      | leave e=>simpa [FinishSignals.bankLabel,enabled,link] using wirePool (q:=q) c ix hm (.inr (.leave e)) e (Fin.last (2*d+2)) rfl
      | formula g=>
        apply Finset.mem_union_right
        exact bankMem c ix hm g b _
  | port p z=>cases p with
    | coordinate x i=>
      have iz:z.val<A.take (.coordinate x i):=by have h:z.val<1:=z.isLt;rw [ports];omega
      apply Finset.mem_insert_of_mem
      simpa [key,frozen,portCell,endpoint,heldLabel,BankNetwork.color,iz] using
        (Finset.mem_image_of_mem (fun i:Fin m=>(Sum.inr (Key.port (.coordinate x i) none):Fine c ix hm d q)) (Finset.mem_univ i))
    | spare=>
      have iz:z.val<A.take .spare:=by have h:z.val<1:=z.isLt;rw [ports];omega
      simp [key,frozen,portCell,endpoint,heldLabel,BankNetwork.color,iz,label,group,pool]
    | signal s=>cases s with
      | relay e j i=>
        change _∈pool c ix hm (SweepGroups.cellGroup c (route c Finset.univ (.inl (e,j))))
        rw [wired c _ e (SharpCore.rowIx j) rfl]
        simpa [key,frozen,portCell,heldLabel] using wirePool (q:=q) c ix hm (.inl (e,j)) e (SharpCore.rowIx j) rfl
      | pin g i=>
        have iz:z.val<A.take (.signal (.pin g i)):=(ports _).symm ▸ z.isLt
        apply Finset.mem_union_right
        simpa [key,frozen,portCell,endpoint,heldLabel,BankNetwork.color,iz] using pinMem c ix hm g i
      | guard x b=>simp [key,frozen,portCell,endpoint,heldLabel,label,group,SweepGroups.cellGroup,pool]
      | full s i=>
        have iz:z.val<A.take (.signal (.full s i)):=(ports _).symm ▸ z.isLt
        cases s with
        | raw|entry=>simp [Function.comp_apply,group,label,SweepGroups.cellGroup,key,frozen,portCell,endpoint,heldLabel,pool]
        | expr j=>
          apply Finset.mem_union_left
          simpa [key,frozen,portCell,endpoint,heldLabel,BankNetwork.color,iz] using signalMem (q:=q) (d:=d) c ix hm (.expr j) i
        | _=>simpa [Function.comp_apply,group,label,pool,key,frozen,portCell,endpoint,heldLabel,BankNetwork.color,iz] using signalMem (q:=q) (d:=d) c ix hm _ i

end Lax552819Proofs.ReadyShape
