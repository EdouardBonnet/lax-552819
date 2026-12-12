import Lax552819Proofs.SweepRadius
import Lax552819Proofs.CompletionWindows
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.SweepClocks
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.SweepTrace Lax552819.RadiusFinish
open Lax552819.PortForward Lax552819.SerialDelivery Lax552819.InterleavedDelivery Lax552819.ForwardCompletion Lax552819.CompletionWindows
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
local notation "p" => plan c ix
local notation "W" => system (net (plan c ix) hm d) q
local notation "H" => BankNetwork.graph W q
local notation "cost" => Lax552819.SweepRadius.budget
noncomputable def duePins (finish:Sink (SignalName X l v f n) X (Gate c) m l→ℕ) (g:Gate c) (k:ℕ):Finset (Fin m):=
  Finset.univ.filter (fun i=>finish (.pin g i)=k)
theorem unique (finish:Sink (SignalName X l v f n) X (Gate c) m l→ℕ) (first:Wire c n→ℕ)
    (ordered:∀e h,(p).stop e≠(p).stop h→finish ((p).stop e)<first h ∨ finish ((p).stop h)<first e)
    (lower:∀e,first e<finish ((p).stop e)) (g:Gate c) (k:ℕ):(duePins c finish g k).card≤1:=by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have a:= (Finset.mem_filter.mp hi).2
  have b:= (Finset.mem_filter.mp hj).2
  by_contra diff
  have neq:(p).stop (Routes.child g i)≠(p).stop (Routes.child g j):=fun eq=>diff (Sink.pin.inj eq).2
  have ai:first (.child g i)<finish (.pin g i):=lower (.child g i)
  have bj:first (.child g j)<finish (.pin g j):=lower (.child g j)
  have comp:finish (.pin g i)<first (.child g j) ∨ finish (.pin g j)<first (.child g i):=ordered _ _ neq
  rcases comp with l|r <;> omega

theorem firstPins (pick:X→Fin l) (z:Delivery p hm d q pick) (k:ℕ) (hk:k<z.cutoff) (g:Gate c):
    ∃due:Finset (Fin m),due.card≤1 ∧ ∀i,z.schedule.port (.signal (.pin g i))≤k→
      Routes.child g i∈delivered p hm d q pick z k ∨ i∈due:=by
  refine ⟨duePins c z.finish g k,unique c ix z.finish (fun e=>z.relay e 0) z.destinations (fun e=>z.beforeFinish e 0) g k,?_⟩
  intro i openPin
  exact (Lax552819.PinWindows.first c ix hm pick z k hk g i openPin).imp_right (fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem lastPins (old t:Times (P c n d) (F c n d) m) (T:ℕ) (kept:Finset (Wire c n))
    (z:FullSchedule p hm d q) (k:ℕ)
    (ports:∀s,t.port s=if old.port s<T then old.port s else T+z.t.port s)
    (past:∀g i,old.port (.signal (.pin g i))<T→Routes.child g i∈kept) (g:Gate c):
    ∃due:Finset (Fin m),due.card≤1 ∧ ∀i,t.port (.signal (.pin g i))≤T+k→
      Routes.child g i∈wiresAt c ix hm z kept k ∨ i∈due:=by
  refine ⟨duePins c z.finish g k,unique c ix z.finish (fun e=>z.relay e 0) z.destinations (fun e=>z.beforeEnd e 0) g k,?_⟩
  intro i openPin
  exact (Lax552819.PinWindows.lastPass c ix hm old t T kept z k ports past g i openPin).imp_right (fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem quietPins (kept:Finset (Wire c n)) (t:Times (P c n d) (F c n d) m) (K:ℕ)
    (past:∀g i,t.port (.signal (.pin g i))<K→Routes.child g i∈kept) (k:ℕ) (hk:k<K) (g:Gate c):
    ∃due:Finset (Fin m),due.card≤1 ∧ ∀i,t.port (.signal (.pin g i))≤k→Routes.child g i∈kept ∨ i∈due:=
    ⟨∅,by simp,fun i h=>.inl (past g i (h.trans_lt hk))⟩
end Lax552819Proofs.SweepClocks
