import Lax552819Proofs.GridSpatialCross
import Lax552819Proofs.GridLate

set_option synthInstance.maxSize 1024
namespace Lax552819Proofs.GridSpatial
open Lax552819.GridPhysical Lax552819.GridStrips Lax552819.GridCircuit Lax552819.GridLate Lax552819.GridGeometry Lax552819.GridSpatial
open Lax552819Proofs.ContractionInterfaces Lax552819.ContractionStages Lax552819Proofs.GridStrips
variable {H n m q k p : ℕ} (hH : 0<H) (hk : 0<k) (C : Tables k p q) (F : Formula n m) (a : Fin n→Bool)

def isLogic : Shape→Bool
  | .test .. | .aggregate .. | .clause | .output => true
  | _ => false

def filterStage (r : Fin 3) (s : Shape) := if r.val<2 ∧ isLogic s=true then footprint s else
  match s with
  | .segment b => if r.val=0 then maskAt 13 false (.segment b) else mask s
  | _ => mask s

set_option maxHeartbeats 2000000 in
theorem terminal_roles : ∀ (b : Bool) (j : Role), maskAt 13 b j=filterStage 0 (shape j) := by decide
theorem shape_inj : Function.Injective shape := by intro u v;cases u <;> cases v <;> simp [shape]
theorem logical_state (u : LP H n m q) : isLogic (tag (toState u)).2.1=true := by rcases u with ⟨l,i⟩;cases l <;> rfl
theorem logical_field (u : Local H q n) : isLogic (tag (field (m:=m) u)).2.1=false := by cases u <;> rfl
theorem gates0 (u : LP H n m q) : filterStage 0 (tag (toState u)).2.1=footprint (tag (toState u)).2.1 := by simp [filterStage,logical_state]
theorem late2 : ∀ s : Shape,filterStage 2 s=mask s := by decide

set_option maxHeartbeats 4000000 in
theorem transition : ∀ r s : Fin 3,r.val=s.val ∨ s.val=r.val+1 → ∀ x : Shape,
    filterStage s x ⊆ filterStage r x ∧ filterStage r x ⊆ footprint x ∧
    ∀ y : Shape,(permitted x y=true ∨ permitted y x=true) → (filterStage r y \ filterStage s x).card≤1 := by decide

def colored (r : Fin 3) (v : V H q n m) :=
  (tag v,fun i => if i∈filterStage r (tag v).2.1 then digits hH v i else ⟨0,hH⟩)
def source {A : Type} (r : Fin 3) (f : V H q n m→A) := ∀u v,f u=f v → tag u=tag v ∧
  ∀ i∈filterStage r (tag u).2.1,digits hH u i=digits hH v i
def target {B : Type} (r : Fin 3) (L : ℕ) (g : V H q n m→B) := ∃ aux : V H q n m→Fin L,
  ∀u v,valid u → valid v → tag u=tag v → aux u=aux v →
  (∀ i∈filterStage r (tag u).2.1,digits hH u i=digits hH v i) → g u=g v

theorem byDigits (r : Fin 3) {u v : V H q n m} (tagEq : tag u=tag v)
    (pos : ∀i∈filterStage r (tag u).2.1,digits hH u i=digits hH v i) :
    colored hH r u=colored hH r v := by
  apply Prod.ext tagEq
  funext i
  by_cases use : i∈filterStage r (tag u).2.1
  · simpa only [colored,←tagEq,if_pos use] using pos i use
  · simp only [colored,←tagEq,if_neg use]

theorem source_color (r : Fin 3) : source (q:=q) (n:=n) (m:=m) hH r (colored hH r) := by
  intro u v h
  have eq : tag u=tag v := congrArg Prod.fst h
  refine ⟨eq,?_⟩;intro i use
  simpa only [colored,←eq,if_pos use] using congrFun (congrArg Prod.snd h) i

theorem target_color (r : Fin 3) {L : ℕ} (hL : 0<L) : target (q:=q) (n:=n) (m:=m) hH r L (colored hH r) :=
  ⟨fun _=>⟨0,hL⟩,fun _ _ _ _ eq _ => byDigits hH r eq⟩

theorem src_packed (K : ℕ) : source (q:=q) (m:=m) hH 0 (packed hH a K) := by
  let e := Lax552819.GridSpatial.split H q n m
  rintro u v
  obtain ⟨x,rfl⟩ := e.symm.surjective u
  obtain ⟨y,rfl⟩ := e.symm.surjective v
  change Sum.map _ _ (e (e.symm x))=Sum.map _ _ (e (e.symm y)) → _
  rw [e.apply_symm_apply,e.apply_symm_apply]
  cases x with
  | inl x =>
    cases y with
    | inr y => simp
    | inl y =>
      intro eq;have same := same_logic (Sum.inl.inj eq)
      obtain ⟨x,i⟩ := x; obtain ⟨y,j⟩ := y; change x=y at same;subst y
      cases x <;> exact ⟨rfl,fun _ _ => rfl⟩
  | inr x =>
    cases y with
    | inl => simp
    | inr y =>
      intro eq
      have pos := code_sees hH a K 13 _ _ (Sum.inr.inj eq)
      change tag (field x)=tag (field (m:=m) y) ∧ ∀i∈filterStage 0 (tag (field (m:=m) x)).2.1, _ = _
      rw [field_tag,field_tag]
      refine ⟨congrArg (fun t : Fin n×Role => (some t.1,shape t.2,(none : Option (Fin m)))) pos.1,?_⟩
      intro i hi
      have inside : i∈maskFor a 13 (role x) := by rw [maskFor,terminal_roles];exact hi
      change digits hH (field (m:=m) x) i=digits hH (field (m:=m) y) i
      simpa only [point,field_digits hH] using pos.2 i inside

theorem tgt_packed {K : ℕ} (hK : 0<K) : target (q:=q) (m:=m) hH 0 (K^8) (packed hH a K) := by
  let e := Lax552819.GridSpatial.split H q n m
  let salt (z : V H q n m) : ℕ := (e z).elim (fun _=>0) (stamp K)
  have limit (v : Local H q n) : stamp K v<K^8 := by cases v <;> first | exact Nat.mod_lt _ (pow_pos hK _) | exact pow_pos hK _
  have bound (z) : salt z<K^8 := by dsimp only [salt];cases e z <;> first | exact limit _ | exact pow_pos hK _
  refine ⟨fun z=>⟨salt z,bound z⟩,?_⟩
  intro u v hu hv same st pos
  obtain ⟨x,rfl⟩ := e.symm.surjective u
  obtain ⟨y,rfl⟩ := e.symm.surjective v
  change Sum.map _ _ (e (e.symm x))=Sum.map _ _ (e (e.symm y))
  rw [e.apply_symm_apply,e.apply_symm_apply]
  have saltEq := congrArg Fin.val st
  change (e (e.symm x)).elim _ _ = (e (e.symm y)).elim _ _ at saltEq
  rw [e.apply_symm_apply,e.apply_symm_apply] at saltEq
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      apply congrArg Sum.inl
      apply Lax552819.GridGeometry.site hH hu hv same
      change ∀i∈footprint (tag (toState x)).2.1,digits hH (toState x) i=digits hH (toState y) i
      simpa only [gates0] using (show ∀i∈filterStage 0 (tag (toState x)).2.1,digits hH (toState x) i=digits hH (toState y) i from pos)
    | inr y =>
      have f := congrArg (fun t : Label n m => isLogic t.2.1) same
      exact False.elim (Bool.noConfusion ((logical_state x).symm.trans (f.trans (logical_field y))))
  | inr x =>
    cases y with
    | inl y =>
      have f := congrArg (fun t : Label n m => isLogic t.2.1) same
      exact False.elim (Bool.noConfusion ((logical_field x).symm.trans (f.trans (logical_state y))))
    | inr y =>
      change tag (field (m:=m) x)=tag (field y) at same
      rw [field_tag,field_tag] at same
      have roles : role x=role y := Prod.ext (Option.some.inj (congrArg Prod.fst same))
        (shape_inj (congrArg (fun t : Label n m => t.2.1) same))
      apply congrArg Sum.inr
      apply code_eq hH a K 13 roles saltEq
      intro i use
      have hi : i∈filterStage 0 (tag (field (m:=m) x)).2.1 := by
        rw [field_tag];change i∈maskFor a 13 (role x) at use; simpa only [maskFor,terminal_roles] using use
      simpa only [point,field_digits hH] using (show digits hH (field (m:=m) x) i=digits hH (field (m:=m) y) i from pos i hi)

theorem closeContacts {A B : Type} [DecidableEq B] {L : ℕ} (r s : Fin 3) (step : r.val=s.val ∨ s.val=r.val+1)
    (f : V H q n m→A) (g : V H q n m→B) (row : source hH s f) (col : target hH r L g) (u : V H q n m) :
    (varies (native hH hk C F).Adj f g u).ncard ≤ L*cost H n m := by
  classical
  obtain ⟨salt,decode⟩ := col
  let near := GridLate.nearby hH hk C F
  let M (r : Fin 3) (j : Label n m) := filterStage r j.2.1
  have shown := ChartContacts.support (native hH hk C F).Adj f g tag tag (M s) (M r) (digits hH) (digits hH) salt
    valid near row decode (fun v w hit => by
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,w,rfl,rfl,hit⟩,(Lax552819.GridGeometry.legitimate hH hk C F hit).2,?_⟩
      intro i hi hj
      exact (Lax552819.GridGeometry.across hH hk C F hit).2.2 i ((transition s s (.inl rfl) _).2.1 hi)
        ((transition r r (.inl rfl) _).2.1 hj)) u
  apply shown.trans
  have pool := GridLate.pool hH hk C F (tag u) (filterStage r) (fun j => (transition r r (.inl rfl) j).2.1)
  have total := Nat.mul_le_mul_left L pool
  rw [Finset.mul_sum] at total
  apply LE.le.trans _ total
  apply Finset.sum_le_sum
  intro b hb
  obtain ⟨v,w,vt,wt,hit⟩ := (Finset.mem_filter.mp hb).2
  have shapes := (Lax552819.GridGeometry.across hH hk C F hit).1
  rw [vt,wt] at shapes
  apply Nat.mul_le_mul_left
  split_ifs with filled
  · exact (Nat.pow_le_pow_right hH ((transition r s step (tag u).2.1).2.2 _ shapes)).trans_eq (pow_one H)
  · have empty : M r b=∅ := Finset.not_nonempty_iff_eq_empty.mp filled
    simp [empty]

/--
---
conclusion: Lax552819.GridSpatial.coarse
---
Drop the third line digit and tuple on segments while the logical gates still have their individual names. Next drop the third digit on tests and aggregates. The old segment colors with a given coordinate have at most $K^8$ tuple indices. On each of these two transitions a neighboring old mask has at most 1 free digit. The counting bound and binary interpolation give the full path to the final coarse partition.
-/
theorem coarse :
    Relation.ReflTransGen (Step (native hH hk C F) (2*((4*k)^8 * cost H n m)+1))
      (parts (packed hH a (4*k))) (parts (Lax552819.GridLate.color hH)) := by
  let K := 4*k
  have hp : 0<K := by dsimp [K];omega
  have Lpos := pow_pos hp 8
  let G := native hH hk C F
  let d := 2*(K^8*cost H n m)+1
  have interp {B : Type} [DecidableEq B] (r s : Fin 3) (step : s.val=r.val+1) (g : V H q n m→B)
      (rows : source hH r g) (cols : target hH r (K^8) g) :
      Relation.ReflTransGen (Step G d) (parts g) (parts (colored hH s)) := by
    apply Lax552819.ContractionStages.interpolate _ _ _ _ (partition_parts _) (partition_parts _)
    · apply GridGateWorld.byColor;intro u v eq
      obtain ⟨same,pos⟩:=rows u v eq
      exact byDigits hH s same (fun i hi => pos i ((transition r s (.inr step) _).1 hi))
    · intro A ha; obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp ha
      rw [ContractionInterfaces.count,ContractionInterfaces.count]
      have lo := closeContacts hH hk C F r s (.inr step) _ g (source_color hH s) cols v
      have hi := closeContacts hH hk C F s s (.inl rfl) _ _ (source_color hH s) (target_color hH s Lpos) v
      dsimp [d,G];omega
  have one := interp 0 1 rfl _ (src_packed hH a K) (tgt_packed hH a hp)
  have two := interp 1 2 rfl _ (source_color hH 1) (target_color hH 1 Lpos)
  have last : colored (q:=q) (n:=n) (m:=m) hH 2=Lax552819.GridLate.color hH := by
    funext v;simp [colored,Lax552819.GridLate.color,late2]
  rw [last] at two;exact one.trans two

end Lax552819Proofs.GridSpatial
