import Lax552819.OrderedStage
import Lax552819Proofs.ContractionStages
import Lax552819Proofs.LabelSteps
import Lax552819Proofs.GridStrips
import Lax552819Proofs.CertificateWriter
import Lax552819Proofs.PortCatalogTime
import Mathlib.Tactic

namespace Lax552819Proofs.OrderedStage
open Lax552819 OrderedStage ContractionStages Lax228581.TwinWidth GridStrips Lax552819.LabelSteps
open Lax552819Proofs.LabelSteps
variable {V : Type} [Fintype V] [DecidableEq V] (fine coarse : V→ℕ)
   (compatible : ∀v w,fine v=fine w → coarse v=coarse w)
   {F C : ℕ} (hf : ∀v,fine v<F) (hc : ∀v,coarse v<C)

private theorem partsBy {K T : Type} [DecidableEq K] [DecidableEq T] (k : V→K) (g : V→T)
    (same : ∀v w,k v=k w ↔ g v=g w) : parts k=parts g := by
  apply Finset.image_congr
  intro v _;ext x
  simp [bag,same]

/--
---
conclusion: Lax552819.OrderedStage.starts
---
At tick zero every vertex retains its fine label.
-/
theorem starts (F : ℕ) : state fine coarse F 0=parts fine := by
  apply partsBy;intro v w;simp [key]

include hc hf in
/--
---
conclusion: Lax552819.OrderedStage.ends
---
The largest possible pair index is less than the number of ticks. In the final partition all vertices carry their coarse labels.
-/
theorem ends : state fine coarse F (C*F)=parts coarse := by
  have less (v) : coarse v*F+fine v<C*F:=(Nat.add_lt_add_left (hf v) _).trans_le (by
    rw [←Nat.succ_mul];exact Nat.mul_le_mul_right F (hc v))
  apply partsBy;intro v w;simp [key,less]

include compatible in
private theorem key_projects (F t : ℕ) {v w : V} (e : key fine coarse F t v=key fine coarse F t w) : coarse v=coarse w := by
  unfold key at e
  split at e <;> split at e <;> simp_all
  exact compatible _ _ e

include compatible in
theorem refines (F t : ℕ) : Refines (state fine coarse F t) (parts coarse) := by
  rintro A h
  obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp h
  refine ⟨bag coarse v,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩,?_⟩
  intro w hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,key_projects fine coarse compatible _ _ (Finset.mem_filter.mp hw).2⟩

include compatible hf in
/--
---
conclusion: Lax552819.OrderedStage.one_growing
---
Each unprocessed fine label still describes its full original block. Every coarse label strictly below the current quotient is complete. Only the block carrying the quotient itself can be incomplete.
-/
theorem one_growing (Fpos : 0<F) (t : ℕ) :
    ∃E,∀A∈state fine coarse F t,A∈parts fine ∨ A∈parts coarse ∨ A=E := by
  let k:=key fine coarse F t
  refine ⟨fiber k (.inr (t/F)),?_⟩
  intro A h
  obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp h
  by_cases hit : coarse v*F+fine v<t
  · have on : k v=.inr (coarse v):=if_pos hit
    by_cases same : coarse v=t/F
    · right;right
      change fiber k (k v)=_
      rw [on,same]
    · right;left
      have earlier : coarse v<t/F:=by
        by_contra! h
        have lt : t<(coarse v)*F:= (Nat.div_lt_iff_lt_mul Fpos).mp (lt_of_le_of_ne h (Ne.symm same))
        omega
      have filled {w : V} (eq : coarse w=coarse v) : coarse w*F+fine w<t:=by
        have le : (coarse v+1)*F≤t:= (Nat.le_div_iff_mul_le Fpos).mp earlier
        rw [Nat.succ_mul] at le
        have h0:=hf w
        rw [eq];omega
      have eq : bag k v=bag coarse v:=by
        ext w
        simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and]
        constructor
        · exact key_projects fine coarse compatible F t
        · intro e;change key fine coarse F t w=k v;rw [on];unfold key;rw [if_pos (filled e),e]
      exact eq ▸ Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩
  · left
    have off : k v=.inl (fine v):=if_neg hit
    have eq : bag k v=bag fine v:=by
      ext w
      simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and]
      rw [off]
      change (if coarse w*F+fine w<t then Sum.inr (coarse w) else .inl (fine w))=Sum.inl (fine v) ↔ _
      split_ifs with yes
      · simp only [Sum.inr_ne_inl,false_iff]
        intro e
        have c:=compatible _ _ e
        rw [c,e] at yes
        exact hit yes
      · simp
    exact eq ▸ Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩

private theorem step_lt {G : SimpleGraph V} {d : ℕ} {P Q : Blocks V} (h : Step G d P Q) : Q.card<P.card := by
  classical
  obtain ⟨⟨A,ha,B,hb,ne,rfl⟩,_⟩:=h
  have a:=Finset.card_erase_add_one ha
  have b:=Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ne.symm,hb⟩ : B∈P.erase A)
  have c:=Finset.card_insert_le (A∪B) ((P.erase A).erase B)
  omega

private theorem short_chain {G : SimpleGraph V} {d : ℕ} {P Q : Blocks V}
    (path : Relation.ReflTransGen (Step G d) P Q) (low : P.card≤Q.card+1) : P=Q ∨ Step G d P Q := by
  have drops {S T : Blocks V} (p : Relation.ReflTransGen (Step G d) S T) : S=T ∨ T.card<S.card := by
    induction p with
    | refl=>exact .inl rfl
    | tail p h ih=>
      right
      rcases ih with rfl|h0
      · exact step_lt h
      · exact lt_trans (step_lt h) h0
  cases path with
  | refl=>exact .inl rfl
  | tail p step=>
    rcases drops p with rfl|lower
    · exact .inr step
    · have less:=step_lt step;omega

theorem card_labels {K : Type} [DecidableEq K] (k : V→K) : (parts k).card=(Finset.univ.image k).card := by
  classical
  let active:=Finset.univ.image k
  have eq:parts k=active.image (fiber k):=by simp only [parts,active,Finset.image_image];rfl
  rw [eq]
  apply Finset.card_image_of_injOn
  intro a ha b _ same
  obtain ⟨v,_,hv⟩:=Finset.mem_image.mp ha
  have inB : v∈fiber k b:=same ▸ ((fiber_mem k).mpr hv)
  exact hv.symm.trans ((fiber_mem k).mp inB)

theorem move_once {K : Type} [DecidableEq K] (k : V→K) (G : SimpleGraph V) (a b : K) (d : ℕ)
    (checked : ∀Z∈parts (changeKey a b ∘ k),redDegree G (parts (changeKey a b ∘ k)) Z≤d) :
    parts k=parts (changeKey a b ∘ k) ∨ Step G d (parts k) (parts (changeKey a b ∘ k)) := by
  classical
  apply short_chain (Lax552819.LabelSteps.move k G a b d checked)
  rw [card_labels,card_labels]
  let old:=Finset.univ.image k
  let new:=Finset.univ.image (changeKey a b ∘ k)
  have sub : old.erase a⊆new:=by
    intro z hz
    obtain ⟨ne,mem⟩:=Finset.mem_erase.mp hz
    obtain ⟨v,_,hv⟩:=Finset.mem_image.mp mem
    exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,by simp [Function.comp_apply,hv,changeKey,ne]⟩
  have le:=Finset.card_le_card sub
  by_cases mem:a∈old
  · have:=Finset.card_erase_add_one mem;change old.card≤new.card+1;omega
  · rw [Finset.erase_eq_of_notMem mem] at le;exact le.trans (Nat.le_succ _)

include compatible hf in
theorem next (Fpos : 0<F) (t : ℕ) :
    key fine coarse F (t+1)=key fine coarse F t ∨
    key fine coarse F (t+1)=changeKey (.inl (t%F)) (.inr (t/F)) ∘ key fine coarse F t := by
  by_cases found : ∃u,coarse u*F+fine u=t
  · right
    obtain ⟨u,hu⟩:=found
    have modEq {v : V} (e : coarse v*F+fine v=t) : t%F=fine v:=by
      rw [←e,Nat.mul_comm (coarse v) F,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (hf v)]
    have divEq {v : V} (e : coarse v*F+fine v=t) : t/F=coarse v:=by
      rw [←e,Nat.mul_comm (coarse v) F,Nat.mul_add_div Fpos,Nat.div_eq_of_lt (hf v),Nat.add_zero]
    funext v
    change (if coarse v*F+fine v<t+1 then Sum.inr (coarse v) else .inl (fine v))=
      changeKey (.inl (t%F)) (.inr (t/F)) (key fine coarse F t v)
    by_cases earlier : coarse v*F+fine v<t
    · simp [key,earlier,Nat.lt_succ_of_lt earlier,changeKey]
    · by_cases isNow:coarse v*F+fine v=t
      · simp [key,isNow,changeKey,modEq isNow,divEq isNow]
      · have after : ¬coarse v*F+fine v<t+1:=by omega
        have different : fine v≠t%F:=by
          intro e
          have fe:=e.trans (modEq hu)
          have co:=compatible _ _ fe
          exact isNow (by rw [co,fe,hu])
        simp [key,after,earlier,changeKey,different]
  · left;funext v
    have eq : coarse v*F+fine v<t+1 ↔ coarse v*F+fine v<t:=by have n : coarse v*F+fine v≠t:=fun h=>found ⟨v,h⟩;omega
    simp only [key,eq]

include compatible hf in
/--
---
conclusion: Lax552819.OrderedStage.binary
---
A tick changes at most one fine label to one coarse label. Counting the labels shows that this changes the number of blocks by at most 1. The intermediate state refines the coarse partition and has at most 1 growing block, so the endpoint mixed contacts bound its red degree.
-/
theorem binary (Fpos : 0<F) (G : SimpleGraph V) (d : ℕ)
    (budget : ∀A∈parts coarse,(mixed G A (parts fine)∪mixed G A (parts coarse)).ncard+1≤d) (t : ℕ) :
    state fine coarse F t=state fine coarse F (t+1) ∨ Step G d (state fine coarse F t) (state fine coarse F (t+1)) := by
  have safe:=Lax552819Proofs.ContractionStages.stage_bound G (parts fine) (parts coarse) (state fine coarse F (t+1)) budget
    (refines fine coarse compatible F (t+1)) (one_growing fine coarse compatible hf Fpos (t+1))
  rcases next fine coarse compatible hf Fpos t with eq|move
  · left;unfold state;rw [eq]
  · unfold state at safe ⊢
    rw [move] at safe ⊢
    exact move_once _ _ _ _ _ safe

theorem together {K : Type} [DecidableEq K] (k : V→K) (v w : V) :
    (∃A∈parts k,v∈A ∧ w∈A) ↔ k v=k w := by
  constructor
  · rintro ⟨A,ha,hv,hw⟩
    obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm
  · intro eq
    exact ⟨bag k w,Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩,by simpa [bag] using eq,by simp [bag]⟩

include compatible hf in
/--
---
conclusion: Lax552819.OrderedStage.changed_iff
---
A genuine merge can be detected by two vertices that had different labels and now have equal labels. A tick cannot separate a pair previously together.
-/
theorem changed_iff (Fpos : 0<F) (t : ℕ) :
    (∃v w,key fine coarse F t v≠key fine coarse F t w ∧ key fine coarse F (t+1) v=key fine coarse F (t+1) w) ↔
      state fine coarse F t≠state fine coarse F (t+1) := by
  classical
  constructor
  · rintro ⟨v,w,ne,joined⟩ eq
    have h:=(together _ v w).mpr joined
    change ∃A∈state fine coarse F (t+1),v∈A ∧ w∈A at h
    rw [←eq] at h
    exact ne ((together _ v w).mp h)
  · intro neq
    by_contra! no
    apply neq
    apply partsBy
    intro v w
    constructor
    · rcases next fine coarse compatible hf Fpos t with same|move
      · rw [same];exact id
      · intro h;rw [move];simp only [Function.comp_apply,h]
    · intro eq;by_contra bad;exact no v w bad eq

end Lax552819Proofs.OrderedStage

namespace Lax552819Proofs.OrderedStage
open Lax552819 OrderedStage Widths Algorithms Lax429075.Encoding Lax434930.PolynomialTime
open Lax552819Proofs.TableWriter Lax552819Proofs.CertificateConversion.Checks Lax552819Proofs.PortCatalogTime Lax552819Proofs.Directory Lax552819Proofs.PortRead
variable {X Y : Type} {enc : X→Word} {src : Y→Word} {n : X→ℕ}
  {fine coarse : (x : X)→Fin (n x)→ℕ} {F : X→ℕ}
private theorem digits_inj : Function.Injective digits := by
  intro a b h;cases a <;> cases b <;> simp [digits] at h ⊢ <;> omega

private theorem lookup {a : (x : X)→Fin (n x)→ℕ} (h : Counts (indexed enc n) (fun p=>a p.1 p.2))
    (base : Y→X) (hb : Writes src (enc ∘ base)) (u : (y : Y)→Fin (n (base y))) (hu : Counts src (fun y=>(u y).val)) :
    Counts src (fun y=>a (base y) (u y)) :=
  Counts.comp (other:=indexed enc n) (p:=fun y : Y=>(⟨base y,u y⟩ : (x : X)×Fin (n x))) (pairWrites hb (hu.rep true)) h

variable (hf : Counts (indexed enc n) (fun p=>fine p.1 p.2)) (hc : Counts (indexed enc n) (fun p=>coarse p.1 p.2))
   (size : Counts enc F)
include hf hc size in
theorem readKey (base : Y→X) (hb : Writes src (enc ∘ base)) (time : Y→ℕ) (ht : Counts src time)
    (u : (y : Y)→Fin (n (base y))) (hu : Counts src (fun y=>(u y).val)) :
    Counts src fun y=>digits (key (fine (base y)) (coarse (base y)) (F (base y)) (time y) (u y)) := by
  let f:=lookup hf base hb u hu
  let c:=lookup hc base hb u hu
  let bound:=Counts.comp hb size
  have test:=Check.lt ((c.mul bound).add f) ht
  obtain ⟨k,t,e⟩:=chooseCount test (((Counts.const 2).mul c).add (Counts.const 1)) ((Counts.const 2).mul f)
  refine ⟨k,t,fun y=>(e y).trans ?_⟩
  dsimp only [Function.comp_apply,key]
  split <;> rfl

include hf hc size in
theorem readRound (hn : Counts enc n) (base : Y→X) (hb : Writes src (enc ∘ base)) (time : Y→ℕ) (ht : Counts src time) :
    let k y:=key (fine (base y)) (coarse (base y)) (F (base y))
    Check src (fun y=>∃i j,k y (time y) i≠k y (time y) j ∧ k y (time y+1) i=k y (time y+1) j) ∧
    Writes src (fun y=>matrix (n (base y)) (fun i j=>k y (time y) i=k y (time y) j)) := by
  intro k
  let N y:=n (base y)
  let E:=(y:Y)×Fin (N y)
  let D:=(p:E)×Fin (N p.1)
  let b (p:D):=base p.1.1
  let i (p:D):=p.1.2
  let j (p:D):=p.2
  let e:=indexed (indexed src N) (fun p:E=>N p.1)
  have input:Writes e (enc ∘ b):=hb.lift.lift
  have ri:Counts e (fun p=>(i p).val):=(index (enc:=src) (n:=N)).lift
  have rj:Counts e (fun p=>(j p).val):=index
  have equalAt (t:Y→ℕ) (read : Counts src t) : Check e (fun p=>k p.1.1 (t p.1.1) (i p)=k p.1.1 (t p.1.1) (j p)) :=
    (Check.eq (readKey hf hc size b input _ read.lift.lift i ri) (readKey hf hc size b input _ read.lift.lift j rj)).of_iff
      (fun _=>digits_inj.eq_iff)
  have old:=equalAt time ht
  have next:=equalAt (fun y=>time y+1) (ht.add (Counts.const 1))
  have dimension:Counts src N:=Counts.comp hb hn
  exact ⟨checked_exists dimension (checked_exists dimension.lift (old.not.and next)),checked_matrix dimension _ old⟩

/--
---
conclusion: Lax552819.OrderedStage.write
---
Encode the two kinds of current labels by even and odd numbers. Read and compare these integers to write the equivalence matrix at each tick. A bounded search over vertex pairs detects every changed tick. Both scans use a polynomial number of indices.
-/
theorem write {n F C : Word→ℕ} (fine coarse : (x : Word)→Fin (n x)→ℕ) (hn : Poly id PortRead.unary n)
    (hF : Poly id PortRead.unary F) (hC : Poly id PortRead.unary C) (hf : tableRead fine) (hc : tableRead coarse) :
    Poly id id (fun x=>switches (F:=F x) (C:=C x) (fine x) (coarse x)) ∧
    Poly id id (fun x=>matrices (F:=F x) (C:=C x) (fine x) (coarse x)) := by
  classical
  have fields {g : (x : Word)→Fin (n x)→ℕ} (hr : tableRead g) : Counts (indexed id n) (fun p=>g p.1 p.2) := by
    obtain ⟨r,t,e⟩:=hr
    obtain ⟨u,hu,eu⟩:=polyCount t
    exact ⟨u,hu,fun p=>(eu (address p.1 p.2.val)).trans (e _ _)⟩
  let steps (x : Word):=C x*F x
  have rs : Counts id steps:=(polyCount hC).mul (polyCount hF)
  have near (m : Word→ℕ):=readRound (fields hf) (fields hc) (polyCount hF) (polyCount hn)
    (fun p : (x : Word)×Fin (m x)=>p.1) base (fun p=>p.2.val) index
  exact ⟨Writes.poly (enumerate rs (near steps).1.flag),Writes.poly (enumerate (rs.add (Counts.const 1)) (near (fun x=>steps x+1)).2)⟩

end Lax552819Proofs.OrderedStage
