import Lax552819.GridSpatial
import Lax552819Proofs.ChartContacts
import Lax552819Proofs.GridGeometry
import Mathlib.Tactic

set_option synthInstance.maxSize 1024
namespace Lax552819Proofs.GridSpatial
open Lax552819.GridPhysical Lax552819.GridStrips Lax552819.GridCircuit Lax552819.GridLate Lax552819.GridGeometry Lax552819.GridSpatial
open Lax552819Proofs.ContractionInterfaces

variable {H n m q k p : ℕ} (hH : 0<H) (hk : 0<k) (C : Tables k p q) (F : Formula n m) (a : Fin n→Bool)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem maskFacts : ∀ r : Fin 14, ∀ a : Bool, ∀ s : Role,
    maskAt r.val a s ⊆ footprint (shape s) ∧
    maskAt (min 13 (r.val+1)) a s ⊆ maskAt r.val a s := by decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem freeDigits : ∀ r : Fin 14, ∀ a : Bool, ∀ s t : Role,
    (permitted (shape s) (shape t)=true ∨ permitted (shape t) (shape s)=true) →
    ((maskAt r.val a t) \ (maskAt (min 13 (r.val+1)) a s)).card ≤ 1 := by decide

set_option maxHeartbeats 1000000 in
theorem ownerShape : ∀ s t : Role, (permitted (shape s) (shape t)=true ∨ permitted (shape t) (shape s)=true) →
  ¬(footprint (shape s)=∅ ∧ footprint (shape t)=∅) := by decide

theorem field_tag (z : Local H q n) : tag (field (m:=m) z)=(some (role z).1,shape (role z).2,none) := by cases z <;> rfl

theorem field_digits (z : Local H q n) (i : Digit) :
    digits hH (field (m:=m) z) i = digits hH (field (m:=0) z) i := by cases z <;> rfl

def point (z : Local H q n) := digits hH (field (m:=0) z)

def maskFor (a : Fin n→Bool) (r : ℕ) (j : Fin n×Role) := maskAt r (a j.1) j.2

def coord (z : Local H q n) (r : ℕ) (i : Digit) :=
  if i∈maskFor a r (role z) then point hH z i else ⟨0,hH⟩

def near (j : Fin n×Role) := (Finset.univ.filter (fun t : Role =>
  permitted (shape j.2) (shape t)=true ∨ permitted (shape t) (shape j.2)=true)).image (fun t => (j.1,t))

def R (v w : Local H q n) := (native hH hk C F).Adj (field v) (field w)

theorem geometry {v w : Local H q n} (hit : R hH hk C F v w) :
    role w ∈ near (role v) ∧ valid (field (m:=m) w) ∧
    ∀ i∈footprint (shape (role v).2),i∈footprint (shape (role w).2) → point hH v i=point hH w i := by
  obtain ⟨order,owner,shared⟩ := Lax552819.GridGeometry.across hH hk C F hit
  rw [field_tag,field_tag] at order owner shared
  obtain x := Option.some.inj (owner.resolve_right (ownerShape _ _ order))
  refine ⟨Finset.mem_image.mpr ⟨(role w).2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,order⟩,Prod.ext x rfl⟩,
    (Lax552819.GridGeometry.legitimate hH hk C F hit).2,?_⟩
  intro i hi hj
  simpa only [point,field_digits hH] using shared i hi hj

def sees {A : Type} (r : ℕ) (f : Local H q n→A) := ∀ v w,f v=f w →
  role v=role w ∧ ∀ i∈maskFor a r (role v),point hH v i=point hH w i

def reads {B : Type} (r L : ℕ) (g : Local H q n→B) := ∃ salt : Local H q n→Fin L,
  ∀ v w,valid (field (m:=m) v) → valid (field (m:=m) w) → role v=role w → salt v=salt w →
  (∀ i∈maskFor a r (role v),point hH v i=point hH w i) → g v=g w

theorem space {A B : Type} [DecidableEq B] (r s : Fin 14)
    (old : r.val=s.val ∨ s.val=min 13 (r.val+1)) (L : ℕ) (f : Local H q n→A) (g : Local H q n→B)
    (rows : sees hH a s.val f) (cols : reads (m:=m) hH a r.val L g) (z : Local H q n) :
    (varies (R hH hk C F) f g z).ncard ≤ Fintype.card Role * (L*H) := by
  classical
  obtain ⟨salt,decode⟩ := cols
  have counted := ChartContacts.support (R hH hk C F) f g role role (maskFor a s.val) (maskFor a r.val)
    (point hH) (point hH) salt (fun z => valid (field (m:=m) z)) near rows decode (fun v w hit => by
      obtain ⟨allowed,live,common⟩ := geometry hH hk C F hit
      exact ⟨allowed,live,fun i hi hj => common i ((maskFacts s _ _).1 hi) ((maskFacts r _ _).1 hj)⟩) z
  apply counted.trans
  have bound (b) (hb : b∈near (role z)) :
      L*H^((maskFor a r.val b) \ (maskFor a s.val (role z))).card ≤ L*H := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
    have allowed := (Finset.mem_filter.mp ht).2
    have small := freeDigits r (a (role z).1) (role z).2 t allowed
    have diff : (maskAt r.val (a (role z).1) t \ maskAt s.val (a (role z).1) (role z).2).card ≤ 1 := by
      rcases old with eq|eq
      · rw [←eq]
        apply (Finset.card_le_card ?_).trans small
        intro i hi
        obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hi
        exact Finset.mem_sdiff.mpr ⟨hin,fun h => hout ((maskFacts r _ _).2 h)⟩
      · simpa only [eq] using small
    exact Nat.mul_le_mul_left L ((Nat.pow_le_pow_right hH diff).trans_eq (pow_one H))
  calc
    _ ≤ ∑ _b∈near (role z),L*H := Finset.sum_le_sum bound
    _ = (near (role z)).card*(L*H) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_image_le.trans (Finset.card_le_univ _))

theorem code_sees (K r : ℕ) : sees (q:=q) hH a r (code hH a K r) := by
  intro v w eq
  have same : role v=role w := congrArg Prod.fst eq
  have pos := congrArg (fun v => v.2.1) eq
  refine ⟨same,?_⟩
  intro i hi; have ok : i∈maskFor a r (role w) := same ▸ hi
  change i∈maskAt r _ _ at hi ok
  simpa only [code,if_pos hi,if_pos ok,point] using congrFun pos i

theorem code_eq (K r : ℕ) {v w : Local H q n} (same : role v=role w)
    (tag : stamp K v=stamp K w) (pos : ∀ i∈maskFor a r (role v),point hH v i=point hH w i) :
    code hH a K r v=code hH a K r w := by
  apply Prod.ext same
  apply Prod.ext _ tag
  funext i
  change (if i∈maskFor a r (role v) then point hH v i else _)=(if i∈maskFor a r (role w) then point hH w i else _)
  by_cases hi : i∈maskFor a r (role v)
  · simpa only [←same,if_pos hi] using pos i hi
  · simp only [←same,if_neg hi]

theorem code_reads {K : ℕ} (hK : 0<K) (r : ℕ) : reads (q:=q) (m:=m) hH a r (K^8) (code hH a K r) := by
  have lt (v : Local H q n) : stamp K v<K^8 := by cases v <;> first | exact pow_pos hK _ | exact Nat.mod_lt _ (pow_pos hK _)
  exact ⟨fun v => ⟨stamp K v,lt v⟩,fun _ _ _ _ same st => code_eq hH a K r same (congrArg Fin.val st)⟩

theorem coarsen (K : ℕ) {r s : ℕ} (smaller : ∀ b t,maskAt s b t ⊆ maskAt r b t)
    {v w : Local H q n} (eq : code hH a K r v=code hH a K r w) : code hH a K s v=code hH a K s w := by
  have seen := code_sees hH a K r v w eq
  exact code_eq hH a K s seen.1 (congrArg (fun z => z.2.2) eq) (fun i hi => seen.2 i (smaller _ _ hi))

end Lax552819Proofs.GridSpatial
