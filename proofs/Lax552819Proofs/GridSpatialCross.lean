import Lax552819Proofs.GridSpatialStart

set_option synthInstance.maxSize 1024
namespace Lax552819Proofs.GridSpatial
open Lax552819.GridPhysical Lax552819.GridStrips Lax552819.GridCircuit Lax552819.GridLate Lax552819.GridGeometry Lax552819.GridSpatial
open Lax552819.GridGateStates Lax552819.TupleCycles Lax552819Proofs.ContractionInterfaces
variable {H n m q k p : ℕ} (hH : 0<H) (hk : 0<k) (C : Tables k p q) (F : Formula n m) (a : Fin n→Bool) (skip : Fin m→Fin 3)

abbrev LP (H n m q : ℕ) := Logic H n m × Fin q
def cross (s : LP H n m q) (w : Local H q n) := (native hH hk C F).Adj (.state (gate s.1) s.2) (field w)
def toState (s : LP H n m q) : V H q n m := .state (gate s.1) s.2

def canTouch (s : Logic H n m) : Local H q n→Prop :=
  match s with
  | .test x b i _ => fun w => ∃ r,w=.segment x b i r
  | .output => fun w => ∃ x i j u,w=.tree x 0 i j u
  | _ => fun _ => False

theorem cross_allowed (s : LP H n m q) (w : Local H q n) (hit : cross hH hk C F s w) : canTouch s.1 w := by
  have ok := (Lax552819.GridGeometry.across hH hk C F hit).1
  obtain ⟨g,u⟩ := s
  cases w with
  | tree x d i j v =>
    cases g <;> simp [gate,field,tag,permitted] at ok
    case output =>
      have e : d=0 := ok
      exact ⟨x,i,j,v,e ▸ rfl⟩
  | cell | marker => cases g <;> simp [gate,field,tag,permitted] at ok
  | segment y c j r =>
    have e := (GridGateWorld.formulaCross hH hk C F (gate g,u) (.segment y c j r)).mp hit
    obtain ⟨t,id,_⟩ := e
    cases g <;> simp [gate] at id
    case test x b i l =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := id
      exact ⟨r,rfl⟩

theorem test_same (x : Fin n) (b : Bool) (i : Fin (side H)) (e : Fin 8) (u : Fin q) {v w : Local H q n}
    (eq : residue (4*k) v=residue (4*k) w) :
    cross hH hk C F (.test x b i e,u) v ↔ cross hH hk C F (.test x b i e,u) w := by
  have one {v w : Local H q n} (eq : residue (4*k) v=residue (4*k) w) (hit : cross hH hk C F (.test x b i e,u) v) : cross hH hk C F (.test x b i e,u) w := by
    obtain ⟨r,rfl⟩ := cross_allowed hH hk C F _ _ hit
    cases w <;> simp [residue] at eq
    case segment y c j t =>
      obtain ⟨rfl,rfl,rfl,st⟩ := eq
      have source := (GridGateWorld.formulaCross hH hk C F (Gate.test x b i e,u) (.segment x b i r)).mp hit
      apply (GridGateWorld.formulaCross hH hk C F (Gate.test x b i e,u) (.segment x b i t)).mpr
      obtain ⟨e',id,coded⟩ := source
      have tuple : cycle (Nat.mul_pos (by decide) hk) C.order r.val=cycle (Nat.mul_pos (by decide) hk) C.order t.val :=
        congrArg C.order (Fin.ext st)
      exact ⟨e',id,tuple ▸ coded⟩
  exact ⟨one eq,one eq.symm⟩

def gateKey (P : Gate H n m→Bool) (whole : Bool) (s : LP H n m q) :=
  (gate s.1,if whole then (Bin.plain ⟨0,(by omega : 0<4*k)⟩ : Bin q (4*k) p)
            else paint hk C skip P (gate s.1) s.2)

theorem same_logic {g d : Logic H n m} (h : gate g=gate d) : g=d := by
  cases g <;> cases d <;> simp [gate] at h <;> simp_all

def nearLogic : Logic H n m → Finset (Fin n × Role)
  | .test x b .. => {(x,.segment b)}
  | .output => Finset.univ.image (fun x => (x,.tree 0))
  | _ => ∅

theorem allowedLabels (s : LP H n m q) (w : Local H q n) (hit : cross hH hk C F s w) : role w∈nearLogic s.1 := by
  have ok := cross_allowed hH hk C F s w hit
  obtain ⟨g,u⟩ := s
  cases g with
  | test => obtain ⟨_,rfl⟩:=ok;exact Finset.mem_singleton_self _
  | output => obtain ⟨x,i,j,u,rfl⟩:=ok;exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  | _ => exact ok.elim

def logicMask : Logic H n m→Finset Digit
  | .test _ c _ e => footprint (.test c e)
  | _ => ∅

theorem goodTest : ∀ r : Fin 14, ∀ a b : Bool, ∀ e : Fin 8, b=a ∨ r.val=13 →
    ((maskAt r.val a (.segment b)) \ footprint (.test b e)).card ≤ 1 := by decide

theorem logic_space {B : Type} [DecidableEq B] (r : Fin 14) {L : ℕ} (g : Local H q n→B)
    (cols : reads (m:=m) hH a r.val L g)
    (res : ∀v w,g v=g w → residue (4*k) v=residue (4*k) w)
    (P : Gate H n m→Bool) (whole : Bool)
    (sel : ∀ x b i e,whole=true ∨ P (.test x b i e)=true → b=a x ∨ r.val=13)
    (u : LP H n m q) : (varies (cross hH hk C F) (gateKey hk C skip P whole) g u).ncard ≤ (H+n)*L := by
  classical
  by_cases frozen : ∃ x b i e,u.1=.test x b i e ∧ whole=false ∧ P (.test x b i e)=false
  · obtain ⟨x,b,i,e,ug,rfl,off⟩ := frozen
    have no : varies (cross hH hk C F) (gateKey hk C skip P false) g u=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro t ⟨⟨s,v,sg,val,yes⟩,z,w,zg,wal,absent⟩
      have only (s : LP H n m q) (h : gateKey hk C skip P false s=gateKey hk C skip P false u) : s=(.test x b i e,u.2) := by
        have tag := (same_logic (congrArg Prod.fst h)).trans ug
        apply Prod.ext tag
        have value := congrArg Prod.snd h
        simpa [gateKey,tag,ug,gate,paint,off] using value
      rw [only s sg] at yes
      rw [only z zg] at absent
      exact absent ((test_same hH hk C F x b i e u.2 (res _ _ (val.trans wal.symm))).mp yes)
    simp [no]
  · obtain ⟨salt,decode⟩ := cols
    let marks (s : LP H n m q) := digits hH (toState s)
    have chart := ChartContacts.support (cross hH hk C F) (gateKey hk C skip P whole) g Prod.fst role
      logicMask (maskFor a r.val) marks (point hH) salt (fun v => valid (field (m:=m) v)) nearLogic (fun v w eq => by
        have tag : v.1=w.1 := same_logic (congrArg Prod.fst eq)
        refine ⟨tag,?_⟩
        intro i _
        change digits hH (.state (gate v.1) v.2) i=digits hH (.state (gate w.1) w.2) i
        rw [tag];cases w.1 <;> rfl) decode (fun v w edge => by
          obtain ⟨_,_,shared⟩ := Lax552819.GridGeometry.across hH hk C F edge
          refine ⟨allowedLabels hH hk C F _ _ edge,(Lax552819.GridGeometry.legitimate hH hk C F edge).2,?_⟩
          intro i hi hj
          have hs : i∈footprint (tag (toState v)).2.1 := by
            cases v with | mk l t => cases l <;> first | exact hi | exact False.elim (Finset.notMem_empty _ hi)
          unfold point
          rw [←field_digits (m:=m) hH w i]
          apply shared i hs
          rw [field_tag];exact (maskFacts r _ _).1 hj) u
    apply chart.trans
    obtain ⟨l,t⟩ := u
    cases l with
    | output =>
      have top (x : Fin n) : maskFor a r.val (x,Role.tree 0)=∅ := topRoot r _
      let S := nearLogic (Logic.output : Logic H n m)
      have Ssize : S.card≤n := Finset.card_image_le.trans (by simp)
      have lim (b) (hb : b∈S) : L*H^((maskFor a r.val b) \ logicMask (Logic.output : Logic H n m)).card ≤ L := by
        obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hb
        simp [top]
      apply (Finset.sum_le_sum lim).trans
      simpa using Nat.mul_le_mul_right L (show S.card≤H+n by omega)
    | test x b i e =>
      have ready : whole=true ∨ P (.test x b i e)=true := by
        by_contra! no; exact frozen ⟨x,b,i,e,rfl,by simpa using no.1,by simpa using no.2⟩
      have lim := goodTest r (a x) b e (sel _ _ _ _ ready)
      simp only [nearLogic,Finset.sum_singleton,maskFor,logicMask]
      calc
        _ ≤ L*H := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hH lim).trans_eq (pow_one H))
        _ ≤ _ := by nlinarith
    | aggregate | clause => simp [nearLogic]


theorem space_logic {A : Type} (f : Local H q n→A)
    (res : ∀v w,f v=f w → residue (4*k) v=residue (4*k) w)
    (P : Gate H n m→Bool) (whole : Bool) (out : P .output=true) (z : Local H q n) :
    (varies (fun w s => cross hH hk C F s w) f (gateKey hk C skip P whole) z).ncard ≤ 9*(4*k) := by
  classical
  let K := 4*k
  let tests : Finset (Gate H n m × Bin q K p) := match residue K z with
    | none => ∅
    | some (x,b,i,_) => Finset.univ.image fun e : Fin 8 × Fin K => (Gate.test x b i e.1,Bin.plain e.2)
  let outputs := Finset.univ.image (fun j : Fin K => (Gate.output,Bin.plain j) : Fin K→Gate H n m × Bin q K p)
  have tsize : tests.card ≤ 8*K := by dsimp only [tests];split <;> first | exact Nat.zero_le _ | exact Finset.card_image_le.trans (by simp)
  have osize : outputs.card≤K := Finset.card_image_le.trans (by simp)
  have included : varies (fun w s => cross hH hk C F s w) f (gateKey hk C skip P whole) z ⊆ ((tests∪outputs : Finset _) : Set _) := by
    rintro t ⟨⟨u,⟨g,s⟩,uz,pt,hit⟩,v,⟨l,d⟩,vz,qt,no⟩
    have eq := pt.trans qt.symm
    have same : g=l := same_logic (congrArg Prod.fst eq)
    subst l
    have ob := cross_allowed hH hk C F (g,s) u hit
    cases g with
    | output =>
      apply Finset.mem_union_right
      rw [←pt]
      cases whole with
      | true => exact Finset.mem_image.mpr ⟨⟨0,by dsimp [K];omega⟩,Finset.mem_univ _,rfl⟩
      | false => exact Finset.mem_image.mpr ⟨index hk s,Finset.mem_univ _,by simp [gateKey,gate,paint,out]⟩
    | test x b i e =>
      obtain ⟨r,rfl⟩ := ob
      have sig := (res _ _ uz).symm
      have rv := res _ _ (uz.trans vz.symm)
      have notSame : s≠d := by rintro rfl;exact no ((test_same hH hk C F x b i e s rv).mp hit)
      have on : whole=true ∨ P (.test x b i e)=true := by
        by_contra! off
        obtain ⟨wh,pf⟩ := off
        exact notSame (by simpa [gateKey,gate,paint,wh,pf] using congrArg Prod.snd eq)
      rw [←pt]
      apply Finset.mem_union_left
      dsimp only [tests]
      change residue K z=some (x,b,i,r.val%(K^8)) at sig
      rw [sig]
      apply Finset.mem_image.mpr
      cases whole with
      | true => exact ⟨(e,⟨0,by dsimp [K];omega⟩),Finset.mem_univ _,rfl⟩
      | false =>
        have active : P (.test x b i e)=true := on.resolve_left (by decide)
        exact ⟨(e,index hk s),Finset.mem_univ _,by simp [gateKey,gate,paint,active]⟩
    | _ => exact False.elim ob
  exact (Set.ncard_le_ncard included).trans (by rw [Set.ncard_coe_finset];exact (Finset.card_union_le ..).trans (by omega))

def internal (s t : LP H n m q) := (native hH hk C F).Adj (toState s) (toState t)

theorem live_gates (P Q : Gate H n m→Bool)
    (arcs : ∀ {x y}, Arc hH x y → Q y=true → P x=true)
    (yes : ∀ c, Q (.clause c)=true → P (root hH (F.variableAt c (skip c)) (F.sign c (skip c)))=true)
    (z : LP H n m q) :
    (varies (internal hH hk C F) (gateKey hk C skip Q false) (gateKey hk C skip P false) z).ncard ≤ gateBudget H n m (4*k) p := by
  let R := (induced hH hk C F).Adj
  let src := key hk C skip Q
  let tgt := key hk C skip P
  let v (s : LP H n m q) := (gate s.1,s.2)
  have cap := Lax552819.GridGateStates.contacts hH hk C F skip arcs yes (v z)
  rw [ContractionInterfaces.count] at cap
  have fin : (varies R src tgt (v z)).Finite := (Set.finite_range tgt).subset (fun t h => by obtain ⟨_,y,_,e,_⟩:=h.1;exact ⟨y,e⟩)
  apply (Set.ncard_le_ncard (t:=varies R src tgt (v z)) ?_ fin).trans cap
  rintro t ⟨⟨x,y,xs,yt,hit⟩,u,w,us,wt,no⟩
  exact ⟨⟨v x,v y,xs,yt,hit⟩,v u,v w,us,wt,no⟩

theorem all_gates (whole : Bool) (z : LP H n m q) :
    (varies (internal hH hk C F) (gateKey hk C skip (fun _ => true) true)
      (gateKey hk C skip (fun _ => true) whole) z).ncard ≤ gateBudget H n m (4*k) p := by
  classical
  obtain ⟨N,size,nearby⟩ := Lax552819.GridAdjacency.neighbors hH F (gate z.1)
  let K := 4*k
  let std := (N ×ˢ (Finset.univ : Finset (Fin K))).image (fun a => (a.1,(Bin.plain a.2 : Bin q K p)))
  let extra := Finset.univ.image (fun a : Fin m × Fin K × (Fin 2→Fin p) => ((Gate.clause a.1 : Gate H n m),(Bin.tuple a.2.1 a.2.2 : Bin q K p)))
  have included : varies (internal hH hk C F) (gateKey hk C skip (fun _ => true) true)
      (gateKey hk C skip (fun _ => true) whole) z ⊆ ((std∪extra : Finset _) : Set _) := by
    rintro t ⟨⟨x,y,id,rfl,hit⟩,_⟩
    have contact := GridGateStates.touch_of_edge hH hk C F (a:=gate x.1) (b:=gate y.1) (s:=x.2) (t:=y.2) hit
    have owner : gate x.1=gate z.1 := congrArg Prod.fst id
    have nb := nearby _ (owner ▸ contact)
    cases whole with
    | true => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(_,⟨0,by dsimp [K];omega⟩),Finset.mem_product.mpr ⟨nb,Finset.mem_univ _⟩,rfl⟩)
    | false =>
      obtain ⟨g,s⟩ := y
      cases g with
      | clause c => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(c,index hk s,fun j => C.triple s ((skip c).succAbove j)),Finset.mem_univ _,rfl⟩)
      | _ => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(_,index hk s),Finset.mem_product.mpr ⟨nb,Finset.mem_univ _⟩,rfl⟩)
  have small : std.card≤N.card*K := Finset.card_image_le.trans (by simp)
  have large : extra.card≤m*K*p^2 := Finset.card_image_le.trans (by simp [Nat.mul_assoc])
  apply (Set.ncard_le_ncard included).trans
  rw [Set.ncard_coe_finset]
  exact (Finset.card_union_le ..).trans ((Nat.add_le_add small large).trans (Nat.add_le_add_right (Nat.mul_le_mul_right K size) _))

end Lax552819Proofs.GridSpatial
