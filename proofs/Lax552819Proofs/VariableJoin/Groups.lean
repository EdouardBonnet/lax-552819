import Lax552819Proofs.VariableJoin.Palette
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.VariableJoin
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.VariableSpine
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n)) (pick:X→Fin l)
variable (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)
local notation "sys" => system (net (plan c ix) hm d) q

theorem transportGroups {U I S K:Type} [Fintype U] [DecidableEq U] [DecidableEq I]
    [DecidableEq S] [DecidableEq K] (G:SimpleGraph U) (base:U→S) (f:U→K) (lift:S→K)
    (undo:K→Option S) (source:S→Option I) (zone:K→Option I)
    (support:I→Finset S) (aff:S→Finset I) (b:ℕ)
    (read:∀u,f u=lift (base u)) (same:∀s,zone (lift s)=source s)
    (edges:∀u v i,source (base u)=some i → G.Adj u v →
      source (base v)=none ∧ base v∈support i ∧ i∈aff (base v) ∧ undo (lift (base v))=some (base v))
    (size:∀i,(support i).card+1≤b+2) (unique:∀s,(aff s).card≤1)
    (red:∀u,(mixed G (bag f u) (parts f)).ncard≤b):
    Relation.ReflTransGen (Step G (b+2)) (parts f) (parts (SiteCompression.pack zone ∘ f)):=by
  let touched:K→Finset I:=fun k=>match undo k with
    | some s=>aff s
    | none=>∅
  have bound (k:K):(touched k).card≤1:=by
    cases eq:undo k with
    | none=>simp [touched,eq]
    | some s=>simpa [touched,eq] using unique s
  apply SiteCompression.compress G f zone (fun i=>(support i).image lift) touched (b+2)
  · intro u v i own adj
    rw [read,same] at own
    have hit:=edges u v i own adj
    rw [read,same]
    exact ⟨hit.1,Finset.mem_image_of_mem _ hit.2.1⟩
  · intro u v i _ adj own
    rw [read,same] at own
    have hit:=edges v u i own adj.symm
    simpa only [read,touched,hit.2.2.2] using hit.2.2.1
  · intro i
    exact (Nat.add_le_add_right Finset.card_image_le 1).trans (size i)
  · intro u _
    have h:=red u
    have e:=bound (f u)
    omega

theorem nextEnds (fresh:Fresh past pick) (held:VariableEnds.prepared c pick wires)
    (banks:∀x g,q≤A.group (.raw x (pick x) g))
    (deg:∀u,(mixed (BankNetwork.graph sys q) (bag (key c ix hm past wires A) u) (parts (key c ix hm past wires A))).ncard≤m+80):
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+82)) (parts (key c ix hm past wires A))
      (parts (endsKey (q:=q) c ix hm past wires pick A)):=by
  apply transportGroups (BankNetwork.graph sys q) (locked (plan c ix) hm wires q A) (key c ix hm past wires A)
    (map₀ c ix hm past) (decode₀ c ix hm) (Lax552819.VariableEnds.localColor c ix hm pick)
    (ends c ix hm pick) (VariableEnds.neighbors c ix hm) (VariableEnds.witness c ix hm) (m+80)
    (reading c ix hm past wires A) (endsMap c ix hm past pick fresh) _ _ (VariableEnds.witnessCap c ix hm) deg
  · intro u v i own adj
    have hit:=VariableEnds.supported c ix hm A wires pick held banks u v i own adj
    have sel:=isPick c ix hm pick _ _ own
    have out:i.1∉past:=by simpa only [←sel,Prod.mk.eta] using fresh i.1.1
    exact ⟨hit.1,hit.2,VariableEnds.touching c ix hm A wires pick v u i own adj.symm,recoverEnds c ix hm past i out _ hit.2⟩
  · intro i
    have cap:=VariableEnds.nearCap (d:=d) (q:=q) c ix hm i
    unfold groups at cap
    omega

theorem nextRaw (fresh:Fresh past pick) (coords:∀x i,1≤A.take (.coordinate x i))
    (guards:∀x,q≤A.take (.signal (.guard x (pick x))))
    (deg:∀u,(mixed (BankNetwork.graph sys q) (bag (endsKey c ix hm past wires pick A) u) (parts (endsKey c ix hm past wires pick A))).ncard≤m+83):
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+85)) (parts (endsKey c ix hm past wires pick A))
      (parts (bankKey (q:=q) c ix hm past wires pick A)):=by
  apply transportGroups (BankNetwork.graph sys q)
    (SiteCompression.pack (Lax552819.VariableEnds.localColor c ix hm pick) ∘ locked (plan c ix) hm wires q A)
    (endsKey c ix hm past wires pick A)
    (extend (map₀ c ix hm past)) (recover (decode₀ c ix hm)) (Lax552819.VariableEnds.rawOf c ix hm pick)
    (bank c ix hm pick) (VariableEnds.rawSupport c ix hm) (VariableEnds.incident c ix hm pick) (m+83)
    (readingEnds c ix hm past wires pick A fresh) (rawMap c ix hm past pick fresh) _ _ (VariableEnds.oneTouch c ix hm pick) deg
  · intro u v i own adj
    have hit:=VariableEnds.rawChecks c ix hm A wires pick coords guards u v i own adj
    have sel:=pickedRaw c ix hm pick _ _ own
    have out:i∉past:=by simpa only [←sel,Prod.mk.eta] using fresh i.1
    exact ⟨hit.1,hit.2.1,hit.2.2,recoverRaw c ix hm past i out _ hit.2.1⟩
  · intro i
    have cap:=VariableEnds.rawCap (d:=d) (q:=q) c ix hm i
    omega

end Lax552819Proofs.VariableJoin
