import Lax552819Proofs.VariableHistory
import Lax552819Proofs.WindowGroups

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.HeldWindows
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n))
variable (A B:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)
local notation "R" => RawHistory.remaining (net (plan c ix) hm d) q past
local notation "H" => BankNetwork.graph (system (net (plan c ix) hm d) q) q
local notation "held" => frozen (q:=q) c ix hm past wires

def boundary (D K:Finset (V c ix hm d q)):Prop:=
    ∃h:C c n d,∃z∈VariableHistory.contacts c ix past wires h,
      D=FrozenSweep.cell held h ∧ K=VariableHistory.box c ix hm past wires z

def freePair (cell:((P c n d)⊕(F c n d))→Finset (Finset (V c ix hm d q))) (D K:Finset (V c ix hm d q)):Prop:=
  ∃p f,0<B.group f ∧ dynamic ((R).role f p)=true ∧
      Lax552819.WindowGroups.owner R D=some (.inl p) ∧ Lax552819.WindowGroups.owner R K=some (.inr f) ∧
      D∈cell (.inl p) ∧ K∈cell (.inr f)

private theorem seenHeld {U I:Type} [Fintype U] [DecidableEq U] [DecidableEq I] (hold:U→Option I)
    (D:Finset U) (inside:D∈HoldChain.allHeld hold):∃i,D=FrozenSweep.cell hold i:=by
  obtain ⟨x,on,rfl⟩:=Finset.mem_image.mp inside
  cases hx:hold x with
  | none=>simp [hx] at on
  | some i=>refine ⟨i,?_⟩;ext y;simp [bag,FrozenSweep.cell,hx]

theorem classify (room:2*l≤2*d+2) (done:Prepared c past wires) (ready:Needs (plan c ix) hm wires q A)
    (coords:∀x i,1≤A.take (.coordinate x i)) (win:Window R A B (fun _=>false))
    (S:Blocks (V c ix hm d q)) (part:Partition S) (lo:Refines (parts (color (q:=q) R A)) S)
    (hi:Refines S (parts (color (q:=q) R B))) (E:Finset (V c ix hm d q))
    (exception:∀D∈S,D∈parts (color (q:=q) R A) ∨ D∈parts (color (q:=q) R B) ∨ D=E):
    ∃cell:((P c n d)⊕(F c n d))→Finset (Finset (V c ix hm d q)),(∀i,(cell i).card≤5) ∧
      ∀ {D K:Finset (V c ix hm d q)},(RedSupport.red H (HoldChain.keep held S)).Adj D K →
      (freePair c ix hm past B cell D K ∨ freePair c ix hm past B cell K D) ∨
      boundary c ix hm past wires D K ∨ boundary c ix hm past wires K D:=by
  classical
  obtain ⟨cells,small,cover⟩:=Lax552819.WindowGroups.window (q:=q) R A B win S part hi E exception
  have far {D K:Finset (V c ix hm d q)} (inside:D∈HoldChain.allHeld held) (mem:K∈HoldChain.keep held S)
      (bad:¬Homogeneous H D K):boundary c ix hm past wires D K:=by
    obtain ⟨h,rfl⟩:=seenHeld _ _ inside
    obtain ⟨x,hx,y,hy,edge⟩:=ContractionStages.touches H bad
    have old:held x=some h:=by simpa only [FrozenSweep.cell,Finset.mem_filter,Finset.mem_univ,true_and] using hx
    obtain ⟨z,near,owned,full⟩:=VariableHistory.coverage c ix hm past wires A room done ready coords x y h old edge
    exact ⟨h,z,near,rfl,(VariableHistory.boxAt c ix hm past wires A B win.ports S part lo hi K mem y hy z owned full).symm⟩
  refine ⟨cells,small,?_⟩
  intro D K edge
  obtain ⟨sd,sk,bad⟩:=RedSupport.edge_mixed edge
  rcases Finset.mem_union.mp sd with freeD|heldD
  · rcases Finset.mem_union.mp sk with freeK|heldK
    · obtain ⟨ds,df⟩:=Finset.mem_filter.mp freeD
      obtain ⟨ks,kf⟩:=Finset.mem_filter.mp freeK
      have bad':¬Homogeneous (BankNetwork.graph R q) D K:=by
        rintro (yes|no)
        · exact bad (.inl fun x hx y hy=>(VariableHistory.agree c ix hm past wires x y (df x hx) (kf y hy)).mpr (yes x hx y hy))
        · exact bad (.inr fun x hx y hy e=>no x hx y hy ((VariableHistory.agree c ix hm past wires x y (df x hx) (kf y hy)).mp e))
      have old:(RedSupport.red (BankNetwork.graph R q) S).Adj D K:=⟨edge.1,.inl ⟨ds,ks,bad'⟩⟩
      obtain ⟨p,f,on,role,left|right⟩:=cover old
      · exact .inl (.inl ⟨p,f,on,role,left⟩)
      · exact .inl (.inr ⟨p,f,on,role,right⟩)
    · exact .inr (.inr (far heldK sd (RedSupport.edge_mixed edge.symm).2.2))
  · exact .inr (.inl (far heldD sk bad))

end Lax552819Proofs.HeldWindows
