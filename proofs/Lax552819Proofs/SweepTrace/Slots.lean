import Lax552819Proofs.ReadyBalls.Shape
import Lax552819Proofs.SweepMass
namespace Lax552819Proofs.SweepSlots
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork
open Lax552819.VariableHistory Lax552819.PortWindows Lax552819.WireBanks Lax552819.SweepMass
open SweepGroups (Core Site Group Slot slot point)
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (past:Finset (Atom X l)) (pick:X→Fin l)
local notation "near" => Lax552819.VariableSpine.nextLabels past pick

def active : Slot c n d→Prop
  | .inl (.signal (.full (.raw a) _))=>a∉past
  | .inl (.signal (.guard x b))=>(x,b)∉past
  | .inr (.raw x b _)=>b=pick x
  | _=>True

noncomputable def ports (s:SignalName X l v f n):Finset (Slot c n d):=Finset.univ.image (fun i:Fin m=>.inl (.signal (.full s i)))
noncomputable def interior : H c n d→Finset (Slot c n d)
  | .inl (e,j)=>Finset.univ.image (fun i:Fin m=>.inl (.signal (.relay e j i)))
  | .inr k=>Finset.univ.image (fun b:Fin (groups m)=>.inr (.ordinary k b))
noncomputable def around (x:X):Finset (Slot c n d):=
  ((ports c (.raw (x,pick x)) ∪ (Finset.univ.image (fun i:Fin m=>.inl (.coordinate x i)))) ∪
    (Finset.univ.image (fun b:Fin (groups m)=>.inr (.raw x (pick x) b)))) ∪ {.inl (.signal (.guard x (pick x)))}
noncomputable def formula (j:Fin v):Finset (Slot c n d):=match FinishSignals.gateAt c j with
  | some g=>gates c g
  | none=>∅
noncomputable def candidates : Group c n d→Finset (Slot c n d)
  | .inr (e,j)=>interior c (VariableSpine.interior c e j)
  | .inl (.localPath a b j)=>interior c (VariableSpine.interior c (if b then .guard a else .raw a) j)
  | .inl (.signal (.expr j))=>ports c (.expr j) ∪ formula c j
  | .inl (.signal s)=>ports c s
  | .inl (.guard a)=>{.inl (.signal (.guard a.1 a.2))}
  | .inl (.hub x)=>around c pick x
  | .inl .spare=>{.inl .spare}
  | _=>∅

theorem poolAt (h:H c n d) (e:Wire c n) (j:Fin (2*d+3)) (atJ:SharpCore.pos c h=some (e,j)):
    candidates c pick (point c e j)=interior c h:=by
  have recover:=SharpCore.restorePos c h e j atJ
  cases e <;> simp [candidates,point,recover]

theorem cap (hm:0<m) (i:Group c n d):(candidates c pick i).card≤4*m:=by
  have small (s:SignalName X l v f n):(ports (d:=d) c s).card≤m:=Finset.card_image_le.trans_eq (Finset.card_fin _)
  have groupsSmall:groups m≤m:=by unfold groups;omega
  have count (h:H c n d):(interior c h).card≤m:=by
    cases h with
    | inl b=>obtain ⟨e,j⟩:=b;exact Finset.card_image_le.trans_eq (Finset.card_fin _)
    | inr k=>exact Finset.card_image_le.trans ((Finset.card_fin _).le.trans groupsSmall)
  have gate (j:Fin v):(formula (n:=n) (d:=d) c j).card≤3*m:=by
    unfold formula;split <;> first | exact GateWindow.gateBound c _ | simp
  cases i with
  | inr e=>exact (count _).trans (by omega)
  | inl k=>cases k with
    | localPath a b j=>exact (count _).trans (by omega)
    | spare|guard|spine=>simp [candidates] <;> omega
    | signal s=>cases s with
      | expr j=>exact (Finset.card_union_le ..).trans ((Nat.add_le_add (small _) (gate j)).trans (by omega))
      | _=>exact (small _).trans (by omega)
    | hub x=>
      unfold candidates around
      apply (Finset.card_union_le ..).trans
      apply (Nat.add_le_add (Finset.card_union_le ..) (le_refl _)).trans
      apply (Nat.add_le_add_right (Nat.add_le_add (Finset.card_union_le ..) Finset.card_image_le) _).trans
      apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (small _) Finset.card_image_le) _) _).trans
      simp only [Finset.card_univ,Fintype.card_fin,Finset.card_singleton];omega

theorem fresh (a:Atom X l) (isNew:a∉past) (seen:a∈near):a.2=pick a.1:=by
  exact (VariableJoin.pickedIff past pick a).mp seen |>.resolve_left isNew

theorem portMem (s:SignalName X l v f n) (i:Fin m):Sum.inl (.signal (.full s i))∈ports (d:=d) c s:=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)
theorem useful (k:Slot c n d) (act:active c past pick k):k∈candidates c pick (slot c near k):=by
  cases k with
  | inl p=>cases p with
    | spare=>simp [slot,SweepGroups.toPort,candidates]
    | coordinate x i=>exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    | signal z=>cases z with
      | relay e j i=>
        change _∈candidates c pick (point c e (SharpCore.rowIx j))
        rw [poolAt c pick (.inl (e,j)) e (SharpCore.rowIx j) rfl]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      | guard x b=>
        by_cases good:(x,b)∈near
        · obtain rfl:b=pick x:=fresh past pick _ act good
          simp [slot,SweepGroups.toPort,SweepGroups.guardName,good,candidates,around]
        · simp [slot,SweepGroups.toPort,SweepGroups.guardName,good,candidates]
      | pin g i=>
        apply Finset.mem_union_right
        simp only [formula,FinishSignals.ownGate,gates,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
        exact .inl (.inl ⟨i,rfl⟩)
      | full s i=>cases s with
        | raw a=>
          obtain ⟨x,b⟩:=a
          by_cases good:(x,b)∈near
          · obtain rfl:b=pick x:=fresh past pick _ act good
            simp only [slot,SweepGroups.toPort,SweepGroups.nearName,if_pos good,candidates]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (portMem c _ i)))
          · simpa only [slot,SweepGroups.toPort,SweepGroups.nearName,if_neg good,candidates] using portMem (d:=d) c (.raw (x,b)) i
        | expr j=>exact Finset.mem_union_left _ (portMem c _ i)
        | _=>exact portMem c _ i
  | inr f=>cases f with
    | raw x b g=>
      obtain rfl:b=pick x:=act
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ g)))
    | ordinary k g=>cases k with
      | enter e=>
        change _∈candidates c pick (point c e 0)
        rw [poolAt c pick (.inr (.enter e)) e (0:Fin (2*d+3)) rfl]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ g)
      | next e j=>
        change _∈candidates c pick (point c e (SharpCore.linkIx j))
        rw [poolAt c pick (.inr (.next e j)) e (SharpCore.linkIx j) rfl]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ g)
      | leave e=>
        change _∈candidates c pick (point c e (Fin.last (2*d+2)))
        rw [poolAt c pick (.inr (.leave e)) e (Fin.last (2*d+2)) rfl]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ g)
      | formula h=>
        apply Finset.mem_union_right
        simp only [formula,FinishSignals.ownGate,gates,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
        exact .inr ⟨g,rfl⟩

end Lax552819Proofs.SweepSlots
