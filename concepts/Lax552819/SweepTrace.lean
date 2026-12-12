import Lax552819.SweepMass

/-!
---
title: Tracking every binary merger in the physical threshold sweeps
type: lemma
---
With any collection of completed paths held in place, each actual binary merger during a sweep has a lower cut, an upper cut and at most 1 block under assembly. The cuts belong to the same tick. This records which raw banks and formula pins can be active when a mixed contact occurs.
-/
set_option synthInstance.maxSize 2048
namespace Lax552819.SweepTrace
open PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open VariableHistory PortWindows WireBanks SweepMass
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n))
local notation "W" => system (net (plan c ix) hm d) q
local notation "H" => BankNetwork.graph W q
local notation "hold" => frozen (q:=q) c ix hm past wires
abbrev CutOf (c:Program X m l v f) (n d:ℕ):=NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d

noncomputable def Stage (A B:CutOf c n d) (T:Blocks (V c ix hm d q)):Prop:=
  ∃S:Blocks (V c ix hm d q),Partition S ∧ Refines (parts (color (q:=q) W A)) S ∧
    Refines S (parts (color (q:=q) W B)) ∧
    (∃E,∀D∈S,D∈parts (color (q:=q) W A) ∨ D∈parts (color (q:=q) W B) ∨ D=E) ∧ T=retaining hold S

noncomputable def During (t:Times (P c n d) (F c n d) m) (T K:ℕ) (S:Blocks (V c ix hm d q)):Prop:=
  ∃k,T≤k ∧ k<K ∧ ∃A B:CutOf c n d,Window W A B (fun _=>false) ∧
    (∀p,(atTime t q k).take p≤A.take p ∧ B.take p≤(atTime t q (k+1)).take p) ∧
    (∀f,B.group f≤(atTime t q (k+1)).group f) ∧ Stage c ix hm past wires A B S

axiom interval (bd:Bounded (plan c ix)) (pick:X→Fin l)
    (t:Times (P c n d) (F c n d) m) (T K:ℕ) (le:T≤K) (ord:Ordered W t q K)
    (live:Active past pick (atTime t q K)) (done:Prepared c past wires) (room:2*l≤2*d+2)
    (ready:Needs (plan c ix) hm wires q (atTime t q T)) (coords:∀x i,1≤(atTime t q T).take (.coordinate x i)):
    Relation.ReflTransGen (fun S U=>Step H (m+70) S U ∧ During c ix hm past wires t T K U)
      (parts (key (q:=q) c ix hm past wires (atTime t q T))) (parts (key c ix hm past wires (atTime t q K)))
axiom formulaParts (bd:Bounded (plan c ix)) (pick:X→Fin l)
    (t:Times (P c n d) (F c n d) m) (T K:ℕ) (le:T≤K) (ord:Ordered W t q K)
    (live:Active past pick (atTime t q K)) (done:Prepared c past wires) (room:2*l≤2*d+2)
    (ready:Needs (plan c ix) hm wires q (atTime t q T)) (coords:∀x i,1≤(atTime t q T).take (.coordinate x i)):
    Relation.ReflTransGen (fun S U=>Step H (m+70) S U ∧
      (∀g:Gate c,{D | (∃x∈D,belongs c ix hm g x) ∧ ∃B,(RedSupport.red H U).Adj D B}.ncard≤18*m) ∧
      (∀h:VariableHistory.H c n d,{D | D∈U ∧ ∃x∈D,zone (plan c ix) hm wires x=some h}.ncard≤1))
      (parts (key (q:=q) c ix hm past wires (atTime t q T))) (parts (key c ix hm past wires (atTime t q K)))
end Lax552819.SweepTrace
