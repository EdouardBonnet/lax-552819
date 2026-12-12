import Lax552819.SweepMass
import Lax552819Proofs.SweepMass.Held

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.GateWindow
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory
open Lax552819.SweepMass
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n))
variable (A B:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)
local notation "R" => RawHistory.remaining (net (plan c ix) hm d) q past
local notation "W" => system (net (plan c ix) hm d) q
local notation "H" => BankNetwork.graph (system (net (plan c ix) hm d) q) q
local notation "hold" => frozen (q:=q) c ix hm past wires
open Lax552819.WindowGroups (side owner)

theorem gateBound (g:Gate c):(gates (n:=n) (d:=d) c g).card≤3*m:=by
  unfold gates;apply (Finset.card_union_le ..).trans
  apply (Nat.add_le_add (Finset.card_union_le ..) Finset.card_image_le).trans
  apply (Nat.add_le_add_right (Nat.add_le_add Finset.card_image_le Finset.card_image_le) _).trans
  simp only [Finset.card_univ,Fintype.card_fin];unfold groups;omega

theorem gateMass {U:Type} [DecidableEq U] (cell:((P c n d)⊕(F c n d))→Finset U) (g:Gate c) (bound:ℕ)
    (size:∀i,(cell i).card≤bound):((gates c g).biUnion cell).card≤3*m*bound:=by
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun j _=>size j)).trans
    (by simpa using Nat.mul_le_mul_right bound (gateBound (n:=n) (d:=d) c g)))

theorem unheld (g:Gate c) (u:V c ix hm d q) (atG:belongs c ix hm g u):hold u=none:=by
  rcases Finset.mem_union.mp atG with left|banks
  · rcases Finset.mem_union.mp left with pins|outputs
    · obtain ⟨i,_,whereAt⟩:=Finset.mem_image.mp pins
      cases u with
      | bank=>contradiction
      | port p j=>obtain rfl:=Sum.inl.inj whereAt;rfl
    · obtain ⟨i,_,whereAt⟩:=Finset.mem_image.mp outputs
      cases u with
      | bank=>contradiction
      | port p j=>obtain rfl:=Sum.inl.inj whereAt;rfl
  · obtain ⟨b,_,whereAt⟩:=Finset.mem_image.mp banks
    cases u with
    | port=>contradiction
    | bank f j w=>obtain rfl:=Sum.inr.inj whereAt;rfl

theorem coordinatesAgree {P F:Type} [DecidableEq P] [DecidableEq F] (sys:System P F m) (cut:Cut P F m)
    (x y:Vert sys q) (eq:color sys cut x=color sys cut y):side sys x=side sys y:=by
  cases x with
  | port p a=>cases y with | bank=>contradiction | port z b=>exact congrArg Sum.inl (Key.port.inj eq).1
  | bank f i w=>cases y with | port=>contradiction | bank z j v=>exact congrArg Sum.inr (Key.bank.inj eq).1

theorem ownerAt (S:Blocks (V c ix hm d q)) (hi:Refines S (parts (color (q:=q) R B))) (D:Finset (V c ix hm d q)) (h:D∈S)
    (x:V c ix hm d q) (mem:x∈D):owner R D=some (side W x):=by
  obtain ⟨C,hC,de⟩:=hi D h
  obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp hC
  have colorEq (y) (hy:y∈D):color R B y=color R B z:=by simpa only [bag,Finset.mem_filter,Finset.mem_univ,true_and] using de hy
  apply WindowGroups.owned R ⟨x,mem⟩
  intro y hy
  exact (coordinatesAgree R B y x ((colorEq y hy).trans (colorEq x mem).symm)).trans (by cases x <;> rfl)

noncomputable def extra : ((P c n d)⊕(F c n d))→Finset (Finset (V c ix hm d q))
  | .inl p=>{BankNetwork.full (q:=q) W p}
  | .inr _=>∅

theorem many (room:2*l≤2*d+2) (done:Prepared c past wires) (ready:Needs (plan c ix) hm wires q A)
    (coords:∀x i,1≤A.take (.coordinate x i)) (win:Window R A B (fun _=>false))
    (S:Blocks (V c ix hm d q)) (part:Partition S) (lo:Refines (parts (color (q:=q) R A)) S)
    (hi:Refines S (parts (color (q:=q) R B))) (E:Finset (V c ix hm d q))
    (exception:∀D∈S,D∈parts (color (q:=q) R A) ∨ D∈parts (color (q:=q) R B) ∨ D=E)
    (g:Gate c):
    {D | (∃u∈D,belongs c ix hm g u) ∧ ∃K,(RedSupport.red H (HoldChain.keep hold S)).Adj D K}.ncard≤18*m:=by
  obtain ⟨cells,size,cover⟩:=HeldWindows.classify c ix hm past wires A B room done ready coords win S part lo hi E exception
  let all (i:((P c n d)⊕(F c n d))):=cells i∪extra (q:=q) c ix hm i
  have bound (i:((P c n d)⊕(F c n d))):(all i).card≤6:=by
    have one:(extra (q:=q) c ix hm i).card≤1:=by cases i <;> simp [extra]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add (size i) one)
  let coverSet:=(gates c g).biUnion all
  have sub: {D | (∃u∈D,belongs c ix hm g u) ∧ ∃K,(RedSupport.red H (HoldChain.keep hold S)).Adj D K} ⊆ (coverSet:Set _):=by
    rintro D ⟨⟨u,hu,gate⟩,K,edge⟩
    have off:=unheld c ix hm past wires g u gate
    have dIn:D∈S:=by
      rcases Finset.mem_union.mp (RedSupport.edge_mixed edge).1 with mem|fixed
      · exact (Finset.mem_filter.mp mem).1
      · obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp fixed
        have matchHold:hold u=hold x:=by simpa only [bag,Finset.mem_filter,Finset.mem_univ,true_and] using hu
        have:=Finset.mem_filter.mp hx
        simp [←matchHold,off] at this
    have witness:=ownerAt c ix hm past B S hi D dIn u hu
    apply Finset.mem_biUnion.mpr
    refine ⟨side W u,gate,?_⟩
    rcases cover edge with (active|active)|border|border
    · obtain ⟨p,f,_,_,eq,_,mem,_⟩:=active
      exact Finset.mem_union_left _ ((Option.some.inj (eq.symm.trans witness)) ▸ mem)
    · obtain ⟨p,f,_,_,_,eq,_,mem⟩:=active
      exact Finset.mem_union_left _ ((Option.some.inj (eq.symm.trans witness)) ▸ mem)
    · obtain ⟨h,z,_,eq,_⟩:=border
      rw [eq] at hu
      have some:hold u=some h:=by simpa only [FrozenSweep.cell,Finset.mem_filter,Finset.mem_univ,true_and] using hu
      simp [off] at some
    · obtain ⟨h,z,_,_,eq⟩:=border
      cases z with
      | inl h=>
        rw [eq] at hu
        have some:hold u=some h:=by simpa only [VariableHistory.box,FrozenSweep.cell,Finset.mem_filter,Finset.mem_univ,true_and] using hu
        simp [off] at some
      | inr p=>
        have full:D=BankNetwork.full (q:=q) W p:=eq
        rw [full] at hu ⊢
        obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hu
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  exact ((Set.ncard_le_ncard sub coverSet.finite_toSet).trans_eq (Set.ncard_coe_finset _)).trans
    ((gateMass c all g 6 bound).trans_eq (by ring))
theorem keeps (S:Blocks (V c ix hm d q)):
    retaining hold S=HoldChain.keep hold S:=by
  ext D
  simp only [retaining,HoldChain.keep,HoldChain.allHeld,HoldChain.free,Finset.mem_union,Finset.mem_filter]

private theorem sameParts {U K:Type} {F₁ F₂:Fintype U} {D₁ D₂:DecidableEq U} {K₁ K₂:DecidableEq K}
    (f g:U→K) (eq:f=g):@parts U K F₁ D₁ K₁ f=@parts U K F₂ D₂ K₂ g:=by
  obtain rfl:F₁=F₂:=Subsingleton.elim _ _
  obtain rfl:D₁=D₂:=Subsingleton.elim _ _
  obtain rfl:K₁=K₂:=Subsingleton.elim _ _
  cases eq
  rfl

set_option maxHeartbeats 900000 in
/--
---
conclusion: Lax552819.SweepMass.gate
---
A gate uses $m$ private pins, $m$ output ports and at most $m$ internal bank indices. Each index has at most 5 mixed blocks from the window. A port can also meet a held block through its one ready fiber. The union therefore has at most $18m$ blocks.
-/
theorem gate (room:2*l≤2*d+2) (done:Prepared c past wires) (ready:Needs (plan c ix) hm wires q A)
    (coords:∀x i,1≤A.take (.coordinate x i)) (win:Window W A B (fun _=>false))
    (S:Blocks (V c ix hm d q)) (part:Partition S) (lo:Refines (parts (color (q:=q) W A)) S)
    (hi:Refines S (parts (color (q:=q) W B))) (E:Finset (V c ix hm d q))
    (exception:∀D∈S,D∈parts (color (q:=q) W A) ∨ D∈parts (color (q:=q) W B) ∨ D=E)
    (g:Gate c):
    {D | (∃u∈D,belongs c ix hm g u) ∧ ∃K,(RedSupport.red H (retaining hold S)).Adj D K}.ncard≤18*m:=by
  rw [keeps]
  have same (T:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d):
      parts (color (q:=q) R T)=parts (color (q:=q) W T):=by
    have e:color (q:=q) R T=color (q:=q) W T:=by funext u;cases u <;> rfl
    exact sameParts _ _ e
  have lower:Refines (parts (color (q:=q) R A)) S:=(same A).symm ▸ lo
  have upper:Refines S (parts (color (q:=q) R B)):=(same B).symm ▸ hi
  have choices:∀D∈S,D∈parts (color (q:=q) R A) ∨ D∈parts (color (q:=q) R B) ∨ D=E:=by
    rw [same A,same B];exact exception
  have legal:Window R A B (fun _=>false):=RawHistory.window (net (plan c ix) hm d) past A B _ q win
  exact many c ix hm past wires A B room done ready coords legal S part lower upper E choices g

/--
---
conclusion: Lax552819.SweepMass.compressed
---
All vertices of a previously delivered row or link have the same held label. The partition retains its full fiber and every remaining free block is disjoint from that fiber. Thus at most 1 part can meet the row or link.
-/
theorem compressed (S:Blocks (V c ix hm d q)) (h:VariableHistory.H c n d):
    {D | D∈retaining hold S ∧ ∃u∈D,zone (plan c ix) hm wires u=some h}.ncard≤1:=by
  classical
  rw [keeps]
  let k:=route c past h
  let fixed:=FrozenSweep.cell hold k
  have sub:{D | D∈HoldChain.keep hold S ∧ ∃u∈D,zone (plan c ix) hm wires u=some h}⊆{fixed}:=by
    rintro D ⟨mem,u,hu,atRow⟩
    have old:hold u=some k:=VariableHistory.fromWire c ix hm past wires u h atRow
    rcases Finset.mem_union.mp mem with free|kept
    · have off:hold u=none:=(Finset.mem_filter.mp free).2 u hu
      simp [old] at off
    · obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp kept
      have eq:hold u=hold x:=by simpa only [bag,Finset.mem_filter,Finset.mem_univ,true_and] using hu
      apply Set.mem_singleton_iff.mpr
      ext y;simp only [fixed,FrozenSweep.cell,bag,Finset.mem_filter,Finset.mem_univ,true_and,←eq,old]
  exact (Set.ncard_le_ncard sub).trans (by simp)
end Lax552819Proofs.GateWindow
