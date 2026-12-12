import Lax552819.PinWindows
import Lax552819Proofs.FormulaFan

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.PinWindows
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork
open Lax552819.PortForward Lax552819.SerialDelivery Lax552819.InterleavedDelivery
open Lax552819.CompletionWindows Lax552819.ForwardCompletion Lax552819.VariableHistory
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
local notation "p" => plan c ix
local notation "sys" => system (net (plan c ix) hm d) q

omit [Fintype X] [DecidableEq X] in
/--
---
conclusion: Lax552819.PinWindows.targeted
---
A mixed last bank incident to a formula pin must target that pin. Its input ports are all on the preceding relay row. The physical wire entering the pin is therefore its unique child.
-/
theorem targeted (g:Gate c) (i:Fin m) (b:Fin (groups m)) (e:Wire c n)
    (relevant:dynamic ((sys).role (.ordinary (.leave e) b) (.signal (.pin g i)))=true):
    e=.child g i ∧ (sys).role (.ordinary (.leave e) b) (.signal (.pin g i))=.target:=by
  classical
  change dynamic (role (net p hm d) (.ordinary (.leave e) b) (.signal (.pin g i)))=true at relevant
  change _ ∧ role (net p hm d) (.ordinary (.leave e) b) (.signal (.pin g i))=.target
  dsimp only [role] at *
  split_ifs at * with hit input
  · obtain ⟨j,h,_⟩:=hit
    have terminalPin (z:Sink (SignalName X l v f n) X (Gate c) m l) (u:Fin (slots z))
        (eq:(Name.pin g i)=terminal (E:=Wire c n) d z u):z=.pin g i:=by
      cases z with
      | full|guard=>cases eq
      | pin h j=>obtain ⟨rfl,rfl⟩:=Name.pin.inj eq;rfl
    have atEnd:=terminalPin ((p).stop e) j h
    refine ⟨?_,rfl⟩
    cases e <;> simp_all [plan]
  · obtain ⟨j,h⟩:=input.2;cases h
  · contradiction

/--
---
conclusion: Lax552819.PinWindows.first
---
At the first forward pass a pin visible before the cutoff is live. Its physical timestamp equals the destination deadline. Every earlier deadline is already in the compressed set.
-/
theorem first (pick:X→Fin l) (z:Delivery p hm d q pick) (k:ℕ) (before:k<z.cutoff) (g:Gate c) (i:Fin m)
    (exposed:z.schedule.port (.signal (.pin g i))≤k):
    Routes.child g i∈delivered p hm d q pick z k ∨ z.finish (.pin g i)=k:=by
  have live:Live (d:=d) p pick (.inl (.pin g i)):=(z.liveEnd _ _ rfl).mp (exposed.trans_lt before)
  have time:=z.atTerminal (.pin g i) live (0:Fin 1)
  change z.schedule.port (.signal (.pin g i))=z.finish (.pin g i) at time
  by_cases early:z.finish (.pin g i)<k
  · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,live,early⟩)
  · exact .inr (by omega)

/--
---
conclusion: Lax552819.PinWindows.lastPass
---
The raw-label rounds preserve the set of opened formula pins. Under the appended clock a pin opened earlier belongs to an already compressed child. A newly visible pin is compressed or has its deadline at the current tick.
-/
theorem lastPass (old t:Times (P c n d) (F c n d) m) (T:ℕ) (kept:Finset (Wire c n))
    (z:FullSchedule p hm d q) (k:ℕ)
    (ports:∀s,t.port s=if old.port s<T then old.port s else T+z.t.port s)
    (past:∀g i,old.port (.signal (.pin g i))<T → Routes.child g i∈kept)
    (g:Gate c) (i:Fin m) (exposed:t.port (.signal (.pin g i))≤T+k):
    Routes.child g i∈wiresAt c ix hm z kept k ∨ z.finish (.pin g i)=k:=by
  by_cases used:old.port (.signal (.pin g i))<T
  · exact .inl (Finset.mem_union_left _ (past g i used))
  · have time:=z.endTime (.pin g i) (0:Fin 1)
    change z.t.port (.signal (.pin g i))=z.finish (.pin g i) at time
    rw [ports,if_neg used,time] at exposed
    by_cases early:z.finish (.pin g i)<k
    · exact .inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,early⟩))
    · exact .inr (by omega)
end Lax552819Proofs.PinWindows
