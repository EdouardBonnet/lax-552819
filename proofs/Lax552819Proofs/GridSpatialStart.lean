import Lax552819Proofs.GridSpatial
import Lax552819Proofs.GridGateWorld

set_option synthInstance.maxSize 1024
namespace Lax552819Proofs.GridSpatial
open Lax552819.GridPhysical Lax552819.GridStrips Lax552819.GridCircuit Lax552819.GridLate Lax552819.GridGeometry Lax552819.GridSpatial
open Lax552819.GridGateStates Lax552819.GridGateWorld
variable {H n m q k p : ℕ} (hH : 0<H) (hk : 0<k) (C : Tables k p q) (a : Fin n→Bool) (skip : Fin m→Fin 3)

theorem basic : ∀ b : Bool, ∀ s : Role, maskAt 0 b s=baseMask b s := by decide
theorem lineDigits : ∀ r : Fin 14, ∀ a b : Bool, ∀ i : Fin 3, (b,i)∈maskAt r.val a (.segment b) := by decide
theorem topRoot : ∀ r : Fin 14, ∀ a : Bool, maskAt r.val a (.tree 0)=∅ := by decide

def residue {H q n : ℕ} (K : ℕ) : Local H q n → Option (Fin n×Bool×Fin (side H)×ℕ)
  | .segment x b i r => some (x,b,i,r.val%(K^8))
  | _ => none

theorem code_residue {K : ℕ} {r : Fin 14} {u v : Local H q n} (eq : code hH a K r.val u=code hH a K r.val v) :
    residue K u=residue K v := by
  obtain ⟨same,pos⟩ := code_sees hH a K r.val _ _ eq
  have st := congrArg (fun z => z.2.2) eq
  cases u <;> cases v <;> simp only [role,Prod.mk.injEq,Role.segment.injEq,reduceCtorEq,and_false] at same <;> first | rfl | contradiction | skip
  case segment.segment x b i z y c j w =>
    obtain ⟨rfl,rfl⟩ := same
    have e : i=j := Fin.ext (GridGeometry.number hH (d:=0) (by decide) (GridGeometry.side_size i) (GridGeometry.side_size j)
      (fun t _ => by simpa [point,digits,field,address] using pos (b,t) (lineDigits r _ _ _)))
    rw [e]
    exact congrArg (fun s => some (x,b,j,s)) st

def headPos {H q n : ℕ} (a : Fin n→Bool) (v : Local H q n) (b : Bool) :=
  let d := address (field (m:=0) v) b
  d.1/H^(3-d.2-initial (a (role v).1) (role v).2 b)

theorem lowerDigits {x y d l : ℕ} (le : l≤3-d)
    (eq : x/H^(3-d-l)=y/H^(3-d-l)) (j : Fin 3) (use : j.val<l) :
    readDigit hH j (x,d)=readDigit hH j (y,d) := by
  apply Fin.ext
  have pos : 2-j.val-d=(3-d-l)+(l-1-j.val) := by omega
  have e := congrArg (fun n => (n/H^(l-1-j.val))%H) eq
  simpa only [readDigit,pos,pow_add,Nat.div_div_eq_div_mul] using e

theorem depth {v w : Local H q n} (same : role v=role w) (b : Bool) :
    (address (field (m:=0) v) b).2=(address (field (m:=0) w) b).2 := by
  cases v <;> cases w <;> simp [role] at same <;> first | contradiction | (simp_all [field,address]; try split_ifs <;> rfl)

theorem spanLen (z : Local H q n) (b : Bool) :
   initial (a (role z).1) (role z).2 b ≤ 3-(address (field (m:=0) z) b).2 := by
  cases z with
  | tree => rfl
  | marker => exact le_rfl
  | cell x i j => cases b <;> cases e : a x <;> simp [role,initial,field,address,e]
  | segment x c i r => cases b <;> cases c <;> cases e : a x <;> simp [role,initial,field,address,e]

theorem heads {u v : Local H q n} (same : role u=role v) (eq : ∀ b,headPos a u b=headPos a v b) :
    ∀ i∈maskFor a 0 (role u),point hH u i=point hH v i := by
  rintro ⟨b,j⟩ hj
  have col := eq b
  simp only [headPos,←same,←depth same b] at col
  have len := spanLen a u b
  have hj' : j.val < initial (a (role u).1) (role u).2 b := by
    rw [maskFor,basic] at hj;exact (Finset.mem_filter.mp hj).2
  change readDigit hH j ((address (field (m:=0) u) b).1,(address (field (m:=0) u) b).2)=readDigit hH j ((address (field (m:=0) v) b).1,(address (field (m:=0) v) b).2)
  rw [←depth same b]
  exact lowerDigits hH len col j hj'

theorem liveSize (z : Local H q n) (v : valid (field (m:=m) z)) (b : Bool) :
    (address (field (m:=0) z) b).1 < H^(3-(address (field (m:=0) z) b).2) := by
  cases z with
  | tree x d i j s => cases b <;> first | exact v.1 | exact v.2
  | cell x i j | marker x i j => cases b <;> exact GridGeometry.side_size _
  | segment x c i r =>
    by_cases cb : c=b
    · simpa [field,address,cb] using GridGeometry.side_size i
    · simpa [field,address,cb,groups,pow_two] using r.isLt

theorem sameHeads {u v : Local H q n} (vu : valid (field (m:=m) u)) (vv : valid (field (m:=m) v))
    (same : role u=role v) (pos : ∀ i∈maskFor a 0 (role u),point hH u i=point hH v i) (b : Bool) :
    headPos a u b=headPos a v b := by
  have e := depth same b
  have limit := spanLen a u b
  have d : (address (field (m:=0) u) b).2 ≤ 3 := by
    cases u <;> simp [field,address,shift] <;> split_ifs <;> omega
  simp only [headPos,←same,←e]
  apply GridGeometry.leading hH d limit (liveSize u vu b) (e ▸ liveSize v vv b)
  intro j hj
  have hi : (b,j)∈maskFor a 0 (role u) := by rw [maskFor,basic];exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
  have p := pos (b,j) hi
  change readDigit hH j ((address (field (m:=0) u) b).1,(address (field (m:=0) u) b).2)=readDigit hH j ((address (field (m:=0) v) b).1,(address (field (m:=0) v) b).2) at p
  rwa [←e] at p

def before (v : Local H q n) := joint hk C a skip (triggered a) (field (m:=m) v)
def oldSalt (z : Local H q n) := match z with
  | .tree _ _ _ _ s => (index hk s).val
  | _ => stamp (4*k) z

def initialTuple (v : Local H q n) := (role v,headPos a v true,headPos a v false,oldSalt hk v)

theorem before_iff (u v : Local H q n) :
    before hk C a skip u=before hk C a skip v ↔ initialTuple hk a u=initialTuple hk a v := by
  have groupVal (r : Fin (groups H)) : (Lax552819.GridBundles.largeGroup r).val=r.val/H := rfl
  have stripVal (i : Fin (side H)) : (intervalOf i).val=i.val/H := rfl
  by_cases owner : (role u).1=(role v).1 <;> cases u <;> cases v <;> simp only [role] at owner <;> (try subst_vars) <;> (try casesm* Bool) <;>
    simp [before,joint,Lax552819.GridGateWorld.split,initialTuple,headPos,role,oldSalt,stamp,field,
      outsideKey,outer,Lax552819.GridBundles.grouped,Lax552819.GridStrips.color,Lax552819.GridBundles.pack,
      key,paint,triggered,initial,shape,span,address] <;>
    (try split_ifs) <;> simp_all +decide [Fin.ext_iff,and_assoc,and_left_comm,and_comm]


theorem before_to_code {v w : Local H q n} (eq : before hk C a skip v=before hk C a skip w) :
    code hH a (4*k) 0 v=code hH a (4*k) 0 w := by
  obtain ⟨same,e⟩ := Prod.mk.inj ((before_iff hk C a skip v w).mp eq)
  obtain ⟨ht,e⟩ := Prod.mk.inj e
  obtain ⟨hf,st⟩ := Prod.mk.inj e
  apply code_eq hH a _ 0 same
  · cases v <;> cases w <;> simp [role] at same <;> first | rfl | contradiction | exact st
  · apply heads hH a same;intro b;cases b <;> assumption

theorem before_reads : reads (q:=q) (m:=m) hH a 0 ((4*k)^8) (before hk C a skip) := by
  let K := 4*k
  have k0 : 0<K := by dsimp [K];omega
  have bound (v : Local H q n) : oldSalt hk v<K^8 := by
    cases v <;> first | exact pow_pos k0 8 | exact Nat.mod_lt _ (pow_pos k0 _) |
      exact (index hk _).isLt.trans_le (by simpa only [pow_one] using Nat.pow_le_pow_right k0 (by decide : 1≤8))
  refine ⟨fun v => ⟨oldSalt hk v,bound v⟩,?_⟩
  intro u v vu vv same salt pos
  have h := sameHeads hH a vu vv same pos
  exact (before_iff hk C a skip u v).mpr (Prod.ext same (Prod.ext (h true) (Prod.ext (h false) (congrArg Fin.val salt))))

end Lax552819Proofs.GridSpatial
