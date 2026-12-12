import Lax552819.SweepTrace
import Lax552819Proofs.SweepMass

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.SweepTrace
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.VariableHistory Lax552819.PortWindows Lax552819.WireBanks Lax552819.SweepMass Lax552819.SweepTrace
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n))
local notation "W" => system (net (plan c ix) hm d) q
local notation "R" => RawHistory.remaining (net (plan c ix) hm d) q past
local notation "H" => BankNetwork.graph W q
local notation "hold" => frozen (q:=q) c ix hm past wires

private theorem retype {U J:Type} {f₁ f₂:Fintype U} {d₁ d₂:DecidableEq U} {j₁ j₂:DecidableEq J}
    (G:SimpleGraph U) (b:ℕ) (test:Blocks U→Prop) (a z:U→J)
    (run:Relation.ReflTransGen (fun S T=>@Step U d₁ G b S T ∧ test T) (@parts U J f₁ d₁ j₁ a) (@parts U J f₁ d₁ j₁ z)):
    Relation.ReflTransGen (fun S T=>@Step U d₂ G b S T ∧ test T) (@parts U J f₂ d₂ j₂ a) (@parts U J f₂ d₂ j₂ z):=by
  obtain rfl:f₁=f₂:=Subsingleton.elim _ _
  obtain rfl:d₁=d₂:=Subsingleton.elim _ _
  obtain rfl:j₁=j₂:=Subsingleton.elim _ _
  exact run

set_option maxHeartbeats 1200000 in
theorem window (A B:CutOf c n d) (bd:Bounded (plan c ix)) (pick:X→Fin l)
    (live:Active past pick B) (done:Prepared c past wires) (room:2*l≤2*d+2)
    (ready:Needs (plan c ix) hm wires q A) (coords:∀x i,1≤A.take (.coordinate x i))
    (win:Window W A B (fun _=>false)):
    Relation.ReflTransGen (fun S U=>Step H (m+70) S U ∧ Stage c ix hm past wires A B U)
      (parts (key (q:=q) c ix hm past wires A)) (parts (key (q:=q) c ix hm past wires B)):=by
  classical
  let G:=BankNetwork.graph R q
  let loose (S:Blocks (VariableHistory.V c ix hm d q)):=∃E,∀D∈S,D∈parts (color (q:=q) R A) ∨ D∈parts (color (q:=q) R B) ∨ D=E
  let test:=Stage (q:=q) c ix hm past wires A B
  have w:=RawHistory.window (net (plan c ix) hm d) past A B (fun _=>false) q win
  have eq (V:CutOf c n d):color (q:=q) R V=color (q:=q) W V:=by funext u;cases u <;> rfl
  have same (V:CutOf c n d):parts (color (q:=q) R V)=parts (color (q:=q) W V):=GateWindow.sameParts _ _ (eq V)
  have raw:Relation.ReflTransGen (fun S T=>Step G (m+65) S T ∧ loose T) (parts (color R A)) (parts (color R B)):=by
    apply Lax552819.ContractionStages.tracked G _ _ _ (GridStrips.partition_parts _) (GridStrips.partition_parts _)
        (BankNetwork.refine_colors R A B _ w) _ loose (fun _ _ _ witness=>witness)
    apply BankNetwork.mixedBudget R A B (fun _=>false) w
    · intro p
      have h:=RawHistory.budget (d:=d) (plan c ix) hm bd q past pick B live p
      unfold groups at h;omega
    · intro f
      have sets:=RawHistory.inputs (net (plan c ix) hm d) past f q
      have left:=(Finset.card_le_card sets.1).trans (Lax552819.BankModel.source_size _ q f)
      have right:=(Finset.card_le_card sets.2).trans (Lax552819.BankModel.target_size _ q f)
      simp only [Bool.false_eq_true,if_false];omega
  have first:=VariableHistory.uniform (q:=q) c ix hm past wires A
  have last:=VariableHistory.uniform (q:=q) c ix hm past wires B
  have run:Relation.ReflTransGen (fun S U=>Step H (max (m+65+5) (m+3)) S U ∧ test U)
      (HoldChain.keep hold (parts (color (q:=q) R A))) (HoldChain.keep hold (parts (color (q:=q) R B))):=by
    apply HoldChain.liftChecked hold H G (m+65) 5 (m+3) (GridStrips.partition_parts _) last (VariableHistory.agree c ix hm past wires) _ _ loose test _ raw
    · intro C mem free
      obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp mem
      refine ⟨VariableHistory.possible c ix hm past bd (color (q:=q) R B x),VariableHistory.possibleBound c ix hm past bd _,?_⟩
      intro u hu v i adj own
      have id:color (q:=q) R B u=color (q:=q) R B x:=by simpa only [bag,Finset.mem_filter,Finset.mem_univ,true_and] using hu
      rw [←id,eq B]
      exact VariableHistory.boundary c ix hm past wires bd done B u v i (free u hu) own adj
    · intro S part lo hi h
      let M:=(VariableHistory.contacts c ix past wires h).image (VariableHistory.box (q:=q) c ix hm past wires)
      have sub:mixed H (FrozenSweep.cell hold h) (HoldChain.keep hold S)⊆(M:Set _):=by
        rintro C ⟨inside,bad⟩
        obtain ⟨x,hx,y,hy,adj⟩:=ContractionStages.touches _ bad
        have owned:hold x=some h:=by simpa only [FrozenSweep.cell,Finset.mem_filter,Finset.mem_univ,true_and] using hx
        obtain ⟨z,zmem,covered,full⟩:=VariableHistory.coverage c ix hm past wires A room done ready coords x y h owned adj
        exact Finset.mem_image.mpr ⟨z,zmem,VariableHistory.boxAt c ix hm past wires A B win.ports S part lo hi C inside y hy z covered full⟩
      exact (((Set.ncard_le_ncard sub).trans_eq (Set.ncard_coe_finset _)).trans Finset.card_image_le).trans (VariableHistory.contactBound c ix hm past wires h)
    · intro S part lo hi narrow
      obtain ⟨E,exc⟩:=narrow
      refine ⟨S,part,?_,?_,⟨E,?_⟩,(GateWindow.keeps c ix hm past wires S).symm⟩
      · rw [←same A];exact lo
      · rw [←same B];exact hi
      · rw [←same A,←same B];exact exc
  rw [HoldChain.represents hold _ first,HoldChain.represents hold _ last] at run
  rw [eq A,eq B,show max (m+65+5) (m+3)=m+70 by omega] at run
  exact retype H _ test (key c ix hm past wires A) (key c ix hm past wires B) run
end Lax552819Proofs.SweepTrace
