import Lax552819Proofs.PrefixRadius.First
import Lax552819Proofs.SweepTrace.Clocks
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.RadiusLast
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.ForwardCompletion Lax552819.RadiusFinish
open Lax552819.CompletionWindows
open scoped Classical
section Program
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
local notation "p" => plan c ix
local notation "sys" => system (net (plan c ix) hm d) q
variable (z:FullSchedule (plan c ix) hm d q) (times:LinkTimes (plan c ix) hm z)
variable (old t:Times (P c n d) (F c n d) m) (T:ℕ)
variable (kept:Finset (Wire c n))
variable (ports:∀s,t.port s=if old.port s<T then old.port s else T+z.t.port s)
variable (banks:∀f,t.bank f=if old.bank f<T then old.bank f else T+z.t.bank f)

local notation "H" => BankNetwork.graph sys q
local notation "cost" => Lax552819.PackRadius.budget
theorem follow (tree:PortParents.TreeEdges c) (r:ℕ) (space:2*r+1<2*d+3) (room:2*l≤2*d+2) (hq:0<q) (pick:X→Fin l)
    (ord:Ordered sys t q (T+z.cutoff)) (done:Prepared c Finset.univ kept)
    (ready:Needs p hm kept q (atTime t q T)) (coords:∀x i,1≤(atTime t q T).take (.coordinate x i))
    (times:LinkTimes p hm z) (ports:∀s,t.port s=if old.port s<T then old.port s else T+z.t.port s)
    (banks:∀f,t.bank f=if old.bank f<T then old.bank f else T+z.t.bank f)
    (past:∀g i,old.port (.signal (.pin g i))<T→Routes.child g i∈kept):
    Relation.ReflTransGen (fun S U=>Step H (m+79) S U ∧ Good H r (cost r*m) U)
      (parts (key (q:=q) c ix hm Finset.univ kept (atTime t q T)))
      (parts (key c ix hm Finset.univ Finset.univ (atTime t q (T+z.cutoff)))):=by
  let state (w:Finset (Wire c n)) (k:ℕ):=parts (key (q:=q) c ix hm Finset.univ w (atTime t q (T+k)))
  have readyKept (k):Needs p hm kept q (atTime t q (T+k)):=fun u on s endAt=>(ready u on s endAt).trans (CompletionWindows.later c t (by omega) _)
  have readyAt (k):Needs p hm (wiresAt c ix hm z kept k) q (atTime t q (T+k)):=
    CompletionWindows.unionReady p hm _ _ _ (readyKept k) (CompletionWindows.usable c ix hm z times old t T ports banks k).1
  have prepared (k):Prepared c Finset.univ (wiresAt c ix hm z kept k):=by
    intro a mem;obtain ⟨u,v,w⟩:=done a mem;exact ⟨Finset.mem_union_left _ u,Finset.mem_union_left _ v,Finset.mem_union_left _ w⟩
  have mark (k)(x)(i):1≤(atTime t q (T+k)).take (.coordinate x i):=(coords x i).trans (CompletionWindows.later c t (by omega) _)
  have run (k:ℕ) (within:k≤z.cutoff):Relation.ReflTransGen (fun S U=>Step H (m+79) S U ∧ Good H r (cost r*m) U)
      (state kept 0) (state (wiresAt c ix hm z kept k) k):=by
    induction k with
    | zero=>rw [wiresAt,CompletionWindows.first,Finset.union_empty]
    | succ k ih=>
      let wires:=wiresAt c ix hm z kept k
      let newW:=finished p hm z (k+1)
      let front:=fun g=>SweepClocks.duePins c z.finish g k
      have ordered:Ordered sys t q (T+(k+1)):=⟨ord.size,ord.target,fun f s i role before=>ord.source f s i role (by omega)⟩
      have act:Active (Finset.univ:Finset (Atom X l)) pick (atTime t q (T+(k+1))):=fun _ _ _ _=>.inl (Finset.mem_univ _)
      have sweep:=Lax552819.SweepRadius.interval c ix hm Finset.univ wires pick tree r space t (T+k) (T+(k+1))
        (by omega) ordered act (prepared k) room (readyAt k) (mark k) (by
          intro j lo hi g
          rw [show j=T+k by omega]
          exact SweepClocks.lastPins c ix hm old t T kept z k ports past g)
      have steady:Needs p hm wires q (atTime t q (T+(k+1))):=fun u on s endAt=>
        (readyAt k u on s endAt).trans (CompletionWindows.later c t (by omega) _)
      have next:=CompletionWindows.usable c ix hm z times old t T ports banks (k+1)
      have sz (g:Gate c):(front g).card≤1:=SweepClocks.unique c ix z.finish (fun e=>z.relay e 0) z.destinations (fun e=>z.beforeEnd e 0) g k
      have fresh (g:Gate c) (i:Fin m) (inside:Routes.child g i∈newW):Routes.child g i∈wires ∨ i∈front g:=by
        have early:z.finish (.pin g i)<k+1:=(Finset.mem_filter.mp inside).2
        by_cases earlier:z.finish (.pin g i)<k
        · exact .inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,earlier⟩))
        · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
      have add:=Lax552819.PackRadius.compress c ix hm Finset.univ wires newW pick tree r space room hq t (T+(k+1)) ordered
        act (prepared k) steady next.1 next.2 (mark (k+1)) front sz fresh (by
          intro g i h;exact (Lax552819.PinWindows.lastPass c ix hm old t T kept z k ports past g i (by omega)).imp_right
            (fun eq=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩))
      have step:wires∪newW=wiresAt c ix hm z kept (k+1):=by
        unfold wires newW wiresAt;rw [Finset.union_assoc,Finset.union_eq_right.mpr (CompletionWindows.increasing p hm z (Nat.le_succ k))]
      rw [step] at add
      exact ((ih (by omega)).trans (RadiusFirst.grow H r m (by omega) (RadiusFirst.bigger r) sweep)).trans add
  simpa only [state,Nat.add_zero,wiresAt,CompletionWindows.full,Finset.union_eq_right.mpr (Finset.subset_univ _)] using run z.cutoff le_rfl
end Program
end Lax552819Proofs.RadiusLast
