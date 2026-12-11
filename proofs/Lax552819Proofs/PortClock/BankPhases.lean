import Lax552819Proofs.BankCoarse
import Lax552819Proofs.PortClock.LabelTape

namespace Lax552819Proofs.PortClock
open Lax552819 ContractionStages GridStrips Lax228581.TwinWidth Lax552819.OrderedStage
open Lax552819Proofs.LabelTape
variable {V B P : Type} [Fintype V] [DecidableEq V] [DecidableEq B] [DecidableEq P]
def firstKey (label : V→B⊕P) (rank owner : V→ℕ) (v : V) :=
  match label v with | .inl _=>2*owner v | .inr _=>2*rank v+1

private theorem firstEq (label : V→B⊕P) (rank owner : V→ℕ) (inj : Function.Injective rank)
    (same : ∀x y,owner x=owner y ↔ label x=label y) (x y : V) :
    firstKey label rank owner x=firstKey label rank owner y ↔ BankCoarse.first label x=BankCoarse.first label y := by
  have ownerEq:=same x y
  cases ex:label x <;> cases ey:label y <;> simp only [firstKey,BankCoarse.first,ex,ey,Sum.inl.injEq,
    Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at ownerEq ⊢
  · simpa using ownerEq
  · change (2*owner x=2*rank y+1) ↔ False
    constructor
    · intro e;have parity:=congrArg (fun z : ℕ=>z%2) e;simpa using parity
    · exact False.elim
  · change (2*rank x+1=2*owner y) ↔ False
    constructor
    · intro e;have parity:=congrArg (fun z : ℕ=>z%2) e;simpa using parity
    · exact False.elim
  · simpa using inj.eq_iff (a:=x) (b:=y)

private theorem singleton_id (rank : V→ℕ) (inj : Function.Injective rank) : parts rank=singletonPartition V := by
  apply Finset.image_congr
  intro v _;ext w
  simp [bag,inj.eq_iff]

def coarsen (f g : V→ℕ) (F C : ℕ) : Phase V := ⟨C*F,fun t v=>digits (key f g F t v)⟩

private theorem coarsenState (f g : V→ℕ) (F C t : ℕ) : parts ((coarsen f g F C).key t)=state f g F t := by
  apply partsBy
  intro x y
  change digits _=digits _ ↔ _
  have inject : Function.Injective digits:=by
    intro a b h;cases a <;> cases b <;> simp [digits] at h ⊢ <;> omega
  exact inject.eq_iff

theorem coarsenStart (f g : V→ℕ) (F C : ℕ) : parts ((coarsen f g F C).key 0)=parts f :=
  (coarsenState ..).trans (OrderedStage.starts ..)

theorem coarsenEnd (f g : V→ℕ) (F C : ℕ) (hf : ∀v,f v<F) (hc : ∀v,g v<C) :
    parts ((coarsen f g F C).key (C*F))=parts g :=
  (coarsenState ..).trans (OrderedStage.ends f g hf hc)

theorem coarsenLegal (G : SimpleGraph V) {d F C : ℕ} (f g : V→ℕ) (compatible : ∀v w,f v=f w → g v=g w)
    (hf : ∀v,f v<F) (pos : 0<F)
    (budget : ∀A∈parts g,(mixed G A (parts f)∪mixed G A (parts g)).ncard+1≤d) :
    (coarsen f g F C).Legal G d := by
  intro t _
  rw [coarsenState,coarsenState]
  exact OrderedStage.binary f g compatible hf pos G d budget t

def banks (rank middle owner : V→ℕ) (F B C : ℕ) := (coarsen rank middle F B).append (coarsen middle owner B C)

theorem banks_main {G : SimpleGraph V} {d F Bsize C : ℕ} (label : V→B⊕P) (rank owner : V→ℕ)
    (inj : Function.Injective rank) (same : ∀x y,owner x=owner y ↔ label x=label y) (bd : Lax552819.BankCoarse.Bounds G label d)
    (rf : ∀v,rank v<F) (rm : ∀v,firstKey label rank owner v<Bsize) (rc : ∀v,owner v<C) (pf : 0<F) (pb : 0<Bsize) :
    let p:=banks rank (firstKey label rank owner) owner F Bsize C
    parts (p.key 0)=singletonPartition V ∧ parts (p.key p.ticks)=parts label ∧ p.Legal G (2*d+1) := by
  intro p
  let mid:=firstKey label rank owner
  let p₁:=coarsen rank mid F Bsize
  let p₂:=coarsen mid owner Bsize C
  have first:parts rank=singletonPartition V:=singleton_id rank inj
  have second:parts mid=parts (BankCoarse.first label):=partsBy _ _ (firstEq label rank owner inj same)
  have last:parts owner=parts label:=partsBy _ _ same
  have seam:parts (p₁.key p₁.ticks)=parts (p₂.key 0):=(coarsenEnd _ _ _ _ rf rm).trans (coarsenStart ..).symm
  have beginP:parts (p.key 0)=parts rank:=(p₁.append_pre p₂ seam (Nat.zero_le _)).trans (coarsenStart ..)
  have endP:parts (p.key p.ticks)=parts owner:=by
    change parts ((p₁.append p₂).key (p₁.ticks+p₂.ticks))=parts owner
    rw [p₁.append_post]
    exact coarsenEnd _ _ _ _ rm rc
  refine ⟨beginP.trans first,endP.trans last,p₁.append_legal p₂ G ?_ ?_ seam⟩
  · apply coarsenLegal G rank mid (fun _ _ eq=>congrArg _ (inj eq)) rf pf
    rw [second,first]
    intro z hz
    exact (Nat.add_le_add_right (Set.ncard_union_le ..) 1).trans (BankCoarse.firstBudget G label bd z hz)
  · apply coarsenLegal G mid owner (fun v w e=>(same v w).mpr (BankCoarse.first_refines label ((firstEq label rank owner inj same v w).mp e))) rm pb
    rw [last,second]
    intro z hz
    exact (Nat.add_le_add_right (Set.ncard_union_le ..) 1).trans (BankCoarse.secondBudget G label bd z hz)
end Lax552819Proofs.PortClock
