import Lax552819Proofs.VariableHistory.Geometry
import Lax552819Proofs.VariableHistory.Masked
import Lax552819Proofs.RawRoutes
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.VariableHistory
open Lax552819.VariableHistory
open Lax552819 PortProgram PortPhysical PortPaths PortForward PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.RoutedPaths
variable {X : Type} {m l v f n d q : ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n))

variable (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)

variable (bd:Bounded (plan c ix))

local notation "sys" => system (net (plan c ix) hm d) q
local notation "reduced" => RawHistory.remaining (net (plan c ix) hm d) q past
local notation "hold" => frozen (q:=q) c ix hm past wires

theorem agree (x y:V c ix hm d q) (free:hold x=none) (free':hold y=none) :
    (BankNetwork.graph sys q).Adj x y ↔ (BankNetwork.graph reduced q).Adj x y:=by
  have freeBank (z:V c ix hm d q) (off:hold z=none) (f:F c n d) (j:Fin q) (w:Bits m):
      z≠.bank f j w ∨ RawHistory.silent past f=false:=by
    by_cases eq:z=.bank f j w
    · right;subst z
      cases f with
      | ordinary=>rfl
      | raw x b g=>by_cases mem:(x,b)∈past <;> simp_all [frozen,bankCell,RawHistory.silent]
    · exact .inl eq
  exact RawHistory.agree _ past x y (freeBank x free) (freeBank y free')

private theorem sameHold (x y:V c ix hm d q) (eq:color (q:=q) reduced A x=color (q:=q) reduced A y) :
    hold x=hold y:=by
  cases x with
  | bank f j w=>cases y with
    | port=>contradiction
    | bank e k z=>obtain rfl:f=e:=(Key.bank.inj eq).1;rfl
  | port p i=>cases y with
    | bank=>contradiction
    | port n j=>obtain rfl:p=n:=(Key.port.inj eq).1;rfl

theorem uniform : HoldChain.uniform hold (parts (color (q:=q) reduced A)):=by
  intro C yes x hx y hy
  obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp yes
  simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and] at hx hy
  exact sameHold c ix hm past wires A x y (hx.trans hy.symm)

private theorem cellOrFree {U I:Type} [Fintype U] [DecidableEq U] [DecidableEq I] (held:U→Option I) (S:Blocks U)
    (C:Finset U) (mem:C∈HoldChain.keep held S) (y:U) (inside:y∈C) :
    (C∈S ∧ HoldChain.free held C) ∨ ∃i,C=FrozenSweep.cell held i ∧ held y=some i:=by
  rcases Finset.mem_union.mp mem with active|fixed
  · exact .inl (Finset.mem_filter.mp active)
  · obtain ⟨z,on,rfl⟩:=Finset.mem_image.mp fixed
    have eq:held y=held z:=(Finset.mem_filter.mp inside).2
    cases hz:held z with
    | none=>simp [hz] at on
    | some i=>
      exact .inr ⟨i,by ext w;simp [bag,FrozenSweep.cell,hz],eq.trans hz⟩

noncomputable def box : Mark c n d→Finset (V c ix hm d q)
  | .inl h=>FrozenSweep.cell hold h
  | .inr p=>BankNetwork.full (q:=q) sys p

private theorem fullAt (B:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d) (p:P c n d)
    (u:Fin ((sys).size p)) (full:(sys).size p≤B.take p) :
    BankNetwork.full (q:=q) sys p∈parts (color (q:=q) reduced B):=by
  have ok:bag (color (q:=q) reduced B) (.port p u)=BankNetwork.full (q:=q) sys p:=BankNetwork.complete (q:=q) reduced B p full u
  exact ok ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem boxAt (B:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d) (mon:∀p,A.take p≤B.take p)
    (S:Blocks (V c ix hm d q)) (part:Partition S)
    (lo:Refines (parts (color (q:=q) reduced A)) S) (hi:Refines S (parts (color (q:=q) reduced B))) (C:Finset (V c ix hm d q))
    (mem:C∈HoldChain.keep hold S) (y:V c ix hm d q) (yx:y∈C) (z:Mark c n d) (atY:pointTo c ix hm past wires z y)
    (full:isReady (q:=q) c ix hm A z) : box (q:=q) c ix hm past wires z=C:=by
  classical
  have split:=cellOrFree hold S C mem y yx
  cases z with
  | inl h=>
    change hold y=some h at atY
    rcases split with ⟨_,free⟩|⟨h',eq,own⟩
    · have same:=free y yx;simp [atY] at same
    · obtain rfl:=Option.some.inj (atY.symm.trans own);exact eq.symm
  | inr p=>
    obtain ⟨u,rfl,free⟩:=atY
    rcases split with ⟨inside,_⟩|⟨_,_,bad⟩
    · have first:=fullAt (q:=q) c ix hm past A p u full
      have last:=fullAt (q:=q) c ix hm past B p u (le_trans full (mon p))
      have stable:=HoldChain.stable (GridStrips.partition_parts _) (GridStrips.partition_parts _) lo hi first last
      have touch:BankNetwork.V.port p u∈BankNetwork.full (q:=q) sys p:=Finset.mem_image_of_mem _ (Finset.mem_univ _)
      by_contra ne
      exact Finset.disjoint_left.mp (part.2.1 stable inside ne) touch yx
    · change portCell c past wires p=some _ at bad;rw [free] at bad;contradiction

theorem retype {U K L:Type} {F₁ F₂:Fintype U} {D₁ D₂:DecidableEq U} {K₁ K₂:DecidableEq K} {L₁ L₂:DecidableEq L}
    (G:SimpleGraph U) (b:ℕ) (f:U→K) (g:U→L)
    (run:Relation.ReflTransGen (@Step U D₁ G b) (@parts U K F₁ D₁ K₁ f) (@parts U L F₁ D₁ L₁ g)) :
    Relation.ReflTransGen (@Step U D₂ G b) (@parts U K F₂ D₂ K₂ f) (@parts U L F₂ D₂ L₂ g):=by
  obtain rfl:F₁=F₂:=Subsingleton.elim _ _
  obtain rfl:D₁=D₂:=Subsingleton.elim _ _
  obtain rfl:K₁=K₂:=Subsingleton.elim _ _
  obtain rfl:L₁=L₂:=Subsingleton.elim _ _
  exact run

open scoped Classical in
/--
---
conclusion: Lax552819.VariableHistory.transport
---
Suppress the old raw-bank incidences during the active part of the sweep. The original and suppressed graphs agree on pairs of active vertices. Each active block touches at most 5 held cells. At a position of a variable's supporting path, only its neighboring positions and the terminal assigned there can be touched. A raw hub meets the coordinates and the initial position. These contacts remain fixed at every intermediate partition because their exposed ports were already ready. Lift the active binary sequence with all routed cells held in place.
-/
theorem transport (bd:Bounded (plan c ix)) (pick:X→Fin l) (t:Times (P c n d) (F c n d) m) (T K:ℕ) (le:T≤K)
    (ord:Ordered sys t q K) (live:RawHistory.Active past pick (atTime t q K)) (done:Prepared c past wires)
    (room:2*l≤2*d+2) (ready:Needs (plan c ix) hm wires q (atTime t q T))
    (coords:∀x i,1≤(atTime t q T).take (.coordinate x i)) :
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+70))
      (parts (key (q:=q) c ix hm past wires (atTime t q T))) (parts (key c ix hm past wires (atTime t q K))):=by
  classical
  let A:=atTime t q T
  let B:=atTime t q K
  have mon (s):A.take s≤B.take s:=by dsimp only [A,B,atTime];split_ifs <;> omega
  have original:=RawHistory.interval (d:=d) (plan c ix) hm bd q past pick t T K le ord live
  have first:=uniform (q:=q) c ix hm past wires A
  have last:=uniform (q:=q) c ix hm past wires B
  have colorEq (cut:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d) :
      (color (q:=q) reduced cut)=(color (q:=q) sys cut):=by funext x;cases x <;> rfl
  have run:Relation.ReflTransGen (Step (BankNetwork.graph sys q) (max (m+65+5) (m+3)))
      (HoldChain.keep hold (parts (color (q:=q) reduced A))) (HoldChain.keep hold (parts (color (q:=q) reduced B))):=by
    apply HoldChain.lift hold (BankNetwork.graph sys q) (BankNetwork.graph reduced q) (m+65) 5 (m+3)
      (GridStrips.partition_parts _) last (agree c ix hm past wires) _ _ original
    · intro C mem free
      obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp mem
      refine ⟨possible c ix hm past bd (color (q:=q) reduced B x),possibleBound c ix hm past bd _,?_⟩
      intro u hu v i adj own
      have matchKey:color (q:=q) reduced B u=color (q:=q) reduced B x:=by simpa only [bag,Finset.mem_filter,Finset.mem_univ,true_and] using hu
      rw [←matchKey,colorEq B]
      exact boundary c ix hm past wires bd done B u v i (free u hu) own adj
    · intro S part lo hi h
      let M:=(contacts c ix past wires h).image (box (q:=q) c ix hm past wires)
      have sub:mixed (BankNetwork.graph sys q) (FrozenSweep.cell hold h) (HoldChain.keep hold S)⊆(M:Set _):=by
        rintro C ⟨inside,bad⟩
        obtain ⟨x,hx,y,hy,adj⟩:=ContractionStages.touches _ bad
        have owned:hold x=some h:=by simpa only [FrozenSweep.cell,Finset.mem_filter,Finset.mem_univ,true_and] using hx
        obtain ⟨z,zmem,covered,full⟩:=coverage c ix hm past wires A room done ready coords x y h owned adj
        exact Finset.mem_image.mpr ⟨z,zmem,boxAt c ix hm past wires A B mon S part lo hi C inside y hy z covered full⟩
      have mass:=(Set.ncard_le_ncard sub).trans_eq (Set.ncard_coe_finset _)
      exact (mass.trans Finset.card_image_le).trans (contactBound c ix hm past wires h)
  rw [HoldChain.represents hold _ first,HoldChain.represents hold _ last] at run
  rw [colorEq A,colorEq B] at run
  rw [show max (m+65+5) (m+3)=m+70 by omega] at run
  exact retype (BankNetwork.graph sys q) (m+70) (key c ix hm past wires A) (key c ix hm past wires B) run

end Lax552819Proofs.VariableHistory

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.VariableHistory
open Lax552819.VariableHistory
open Lax552819 PortProgram PortPhysical PortPaths PortForward PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (hq:0<q)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n)) (bd:Bounded (plan c ix))
local notation "sys" => system (net (plan c ix) hm d) q

/--
---
conclusion: Lax552819.VariableHistory.release
---
Append the clock for a chosen label at every variable. The only raw families active by the new deadline belong to previously routed labels or to the current choice. Lift all sweeps on the full physical graph. The current raw banks, the output, every local relay and link, and the occurrence-chain input meet the full threshold.
-/
theorem release (hq:0<q) (bd:Bounded (plan c ix)) (pick:X→Fin l) (old:Times (P c n d) (F c n d) m) (T:ℕ)
    (ord:Ordered sys old q T) (prior:∀x b g,0<(atTime old q T).group (.raw x b g) → (x,b)∈past)
    (done:Prepared c past wires) (room:2*l≤2*d+2) (ready:Needs (plan c ix) hm wires q (atTime old q T))
    (coords:∀x i,1≤(atTime old q T).take (.coordinate x i)) : Released (q:=q) c ix hm past wires pick old T:=by
  classical
  let fut:=RawRoutes.future (d:=d) c ix pick
  let t:=RawRoutes.join old fut T
  let K:=T+(d+4)
  have nextOrd:=PortForward.ordered (plan c ix) hm hq (RawRoutes.suffix (d:=d) c ix pick) (d+4) pick (RawRoutes.legal c ix pick)
  have ok:=RawRoutes.ordered sys old fut T (d+4) ord nextOrd (RawRoutes.strict c ix pick hm hq)
  have atT:atTime t q T=atTime old q T:=RawRoutes.atStart q old fut T
  have act:RawHistory.Active past pick (atTime t q K):=by
    intro x b g on
    let f:F c n d:=.raw x b g
    have live:t.bank f<K:=by by_contra outside;change 0<(if t.bank f<K then q else 0) at on;rw [if_neg outside] at on;omega
    by_cases used:old.bank f<T
    · exact .inl (prior x b g (show 0<(if old.bank f<T then q else 0) by rw [if_pos used];exact hq))
    · change RawRoutes.joinTime T (old.bank f) (fut.bank f)<T+(d+4) at live
      rw [RawRoutes.joinTime,if_neg used] at live
      have new:fut.bank f<d+4:=by omega
      change (if b=pick x then 1 else d+4)<d+4 at new
      split at new <;> first | (right;assumption) | omega
  have start:Needs (plan c ix) hm wires q (atTime t q T):=atT.symm ▸ ready
  have startC:∀x i,1≤(atTime t q T).take (.coordinate x i):=atT.symm ▸ coords
  have run:=transport c ix hm past wires bd pick t T K (by dsimp [K];omega) ok act done room start startC
  rw [atT] at run
  have pins (g:Gate c) (i:Fin m) (early:t.port (.signal (.pin g i))<K):old.port (.signal (.pin g i))<T:=by
    change RawRoutes.joinTime T (old.port (.signal (.pin g i))) (d+4)<T+(d+4) at early
    unfold RawRoutes.joinTime at early
    split at early <;> omega
  exact ⟨t,K,ok,by dsimp [K];omega,atT,fun x=>RawRoutes.readyAfter c ix pick old T x,act,pins,run⟩

/--
---
conclusion: Lax552819.VariableHistory.completeAfter
---
When all labels have been routed, every raw family is included in the fixed history. Append the completion timetable and lift its active sweeps while retaining the completed coordinate hubs, path positions, entries and earlier wire interiors.
-/
theorem completeAfter (bd:Bounded (plan c ix)) (fresh:ForwardCompletion.Continued (plan c ix) hm d q) (pick:X→Fin l) (old:Times (P c n d) (F c n d) m) (T:ℕ)
    (ord:Ordered sys old q T) (done:Prepared c Finset.univ wires) (room:2*l≤2*d+2)
    (ready:Needs (plan c ix) hm wires q (atTime old q T)) (coords:∀x i,1≤(atTime old q T).take (.coordinate x i)) :
    Completed (q:=q) c ix hm wires old T:=by
  classical
  obtain ⟨z,ok⟩:=fresh
  obtain ⟨t,good,eq,ports,banks,_⟩:=ok old T ord
  have active:RawHistory.Active Finset.univ pick (atTime t q (T+z.cutoff)):=fun _ _ _ _=>.inl (Finset.mem_univ _)
  have start:Needs (plan c ix) hm wires q (atTime t q T):=eq.symm ▸ ready
  have startC:∀x i,1≤(atTime t q T).take (.coordinate x i):=eq.symm ▸ coords
  have run:=transport c ix hm Finset.univ wires bd pick t T (T+z.cutoff) (by omega) good active done room start startC
  rw [eq] at run
  exact ⟨t,T+z.cutoff,good,eq,ports,banks,run⟩
end Lax552819Proofs.VariableHistory
