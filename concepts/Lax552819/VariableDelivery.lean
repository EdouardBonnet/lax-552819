import Lax552819.VariableHistory
import Lax552819.RawRoutes

/-!
---
title: Compressing each newly delivered path with earlier variable routes in place
type: lemma
---
After the sweep for a new choice of labels, compress every internal relay row and link of its raw paths. All earlier routed blocks retain their vertices and each occurrence input retains its separate ready ports. The combined sweep and compression have red degree at most $m+79$.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.VariableDelivery
open Lax552819 PortProgram PortPhysical PortPaths PortForward PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (kept fresh:Finset (Wire c n))
local notation "sys" => system (net (plan c ix) hm d) q

noncomputable def Delivered (pick:X→Fin l) (old:Times (P c n d) (F c n d) m) (T:ℕ):Prop:=by
  classical
  exact ∃t:Times (P c n d) (F c n d) m,∃K,T≤K ∧ Ordered sys t q K ∧ atTime t q T=atTime old q T ∧
    PreparedLabel c pick (atTime t q K) q ∧ Active past pick (atTime t q K) ∧
    (∀g i,t.port (.signal (.pin g i))<K → old.port (.signal (.pin g i))<T) ∧
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+79)) (parts (key (q:=q) c ix hm past kept (atTime old q T)))
      (parts (key c ix hm past (kept∪RawRoutes.freshW c pick) (atTime t q K)))

open scoped Classical in
axiom compress (hq:0<q) (bd:Bounded (plan c ix)) (pick:X→Fin l) (t:Times (P c n d) (F c n d) m) (K:ℕ)
    (ord:Ordered sys t q K) (act:Active past pick (atTime t q K)) (done:Prepared c past kept) (room:2*l≤2*d+2)
    (oldReady:Needs (plan c ix) hm kept q (atTime t q K)) (freshReady:Needs (plan c ix) hm fresh q (atTime t q K))
    (coords:∀x i,1≤(atTime t q K).take (.coordinate x i))
    (banks:∀k:Link (Wire c n) (Gate c) d,enabled fresh k=true → ∀g,q≤(atTime t q K).group (.ordinary k g)):
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+79)) (parts (key (q:=q) c ix hm past kept (atTime t q K)))
      (parts (key c ix hm past (kept∪fresh) (atTime t q K)))

axiom deliver (hq:0<q) (bd:Bounded (plan c ix)) (pick:X→Fin l) (old:Times (P c n d) (F c n d) m) (T:ℕ)
    (ord:Ordered sys old q T) (prior:∀x b g,0<(atTime old q T).group (.raw x b g) → (x,b)∈past)
    (done:Prepared c past kept) (room:2*l≤2*d+2) (ready:Needs (plan c ix) hm kept q (atTime old q T))
    (coords:∀x i,1≤(atTime old q T).take (.coordinate x i)) : Delivered (q:=q) c ix hm past kept pick old T

end Lax552819.VariableDelivery
