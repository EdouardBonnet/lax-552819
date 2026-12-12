import Lax552819.CompletionWindows
import Lax552819.InterleavedDelivery
/-!
---
title: When a formula input can meet an unfinished wire
type: lemma
---
In a threshold sweep the last bank of a wire can meet a formula pin only as its target. If that pin has opened during either forward pass, its child is already compressed or the current tick is its exact deadline. The intermediate raw-label rounds open no formula pins.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.PinWindows
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork
open Lax552819.PortForward Lax552819.SerialDelivery Lax552819.InterleavedDelivery
open Lax552819.CompletionWindows Lax552819.ForwardCompletion Lax552819.VariableHistory
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
local notation "p" => plan c ix
local notation "sys" => system (net (plan c ix) hm d) q

axiom targeted (g:Gate c) (i:Fin m) (b:Fin (groups m)) (e:Wire c n)
    (relevant:dynamic ((sys).role (.ordinary (.leave e) b) (.signal (.pin g i)))=true):
    e=.child g i ∧ (sys).role (.ordinary (.leave e) b) (.signal (.pin g i))=.target

axiom first (pick:X→Fin l) (z:Delivery p hm d q pick) (k:ℕ) (before:k<z.cutoff) (g:Gate c) (i:Fin m)
    (exposed:z.schedule.port (.signal (.pin g i))≤k):
    Routes.child g i∈delivered p hm d q pick z k ∨ z.finish (.pin g i)=k

axiom lastPass (old t:Times (P c n d) (F c n d) m) (T:ℕ) (kept:Finset (Wire c n))
    (z:FullSchedule p hm d q) (k:ℕ)
    (ports:∀s,t.port s=if old.port s<T then old.port s else T+z.t.port s)
    (past:∀g i,old.port (.signal (.pin g i))<T → Routes.child g i∈kept)
    (g:Gate c) (i:Fin m) (exposed:t.port (.signal (.pin g i))≤T+k):
    Routes.child g i∈wiresAt c ix hm z kept k ∨ z.finish (.pin g i)=k

end Lax552819.PinWindows
