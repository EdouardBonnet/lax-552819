import Lax552819.GridGateWorld
import Lax552819Proofs.GridGateStates
import Lax552819Proofs.GridBundles
import Lax552819Proofs.ContractionInterfaces
import Mathlib.Tactic

set_option synthInstance.maxSize 1024

namespace Lax552819Proofs.GridGateWorld

open Lax552819.GridPhysical Lax552819.GridStrips Lax552819.GridCircuit Lax552819.GridBundles Lax552819.GridGateStates
open Lax552819.GridGateWorld Lax552819.ContractionStages Lax552819Proofs.ContractionInterfaces
open Lax552819Proofs.GridBundles Lax552819Proofs.GridStrips

variable {H n m k p q : ℕ} (hH : 0<H) (hk : 0<k) (C : Tables k p q) (F : Formula n m)
  (a : Fin n→Bool) (skip : Fin m→Fin 3)

private abbrev OKey := StripKey H q n m ⊕ SegKey H n
def cross (z : Gate H n m × Fin q) (o : Outside H n) :=
  (native hH hk C F).Adj (.state z.1 z.2) (outer o)

theorem formulaCross (z : Gate H n m × Fin q) (o : Outside H n) :
    cross hH hk C F z o ↔ match o with
    | .cell .. => False
    | .marker x i j => z.1=markerNode x (i,j) 6
    | .segment x b i r => ∃ e : Fin 8,z.1=.test x b i e ∧ C.full z.2
        (Lax552819.TupleCycles.cycle (Nat.mul_pos (by decide) hk) C.order r.val e)=true := by
  obtain ⟨g,u⟩ := z
  change (_≠_ ∧ (relation hH hk C F (.state g u) _ ∨ relation hH hk C F _ (.state g u))) ↔ _
  cases o <;> cases g <;> simp [outer,relation,and_assoc]

theorem sameOutside (z : Gate H n m × Fin q) {x y : Outside H n}
    (eq : outsideKey (q:=q) (m:=m) a (4*k) x=outsideKey a (4*k) y) :
    cross hH hk C F z x ↔ cross hH hk C F z y := by
  let f := grouped (H:=H) (q:=q) (m:=m) a (4*k)
  let A := bag f (outer y)
  have hx : outer x∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩
  have hy : outer y∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  rcases newClass a (4*k) A (Finset.mem_image.mpr ⟨outer y,Finset.mem_univ _,rfl⟩) with ⟨_,_,_,_,sub⟩|core
  · have xc := line_cell (sub hx); have yc := line_cell (sub hy)
    cases x <;> cases y <;> first | contradiction | simp [formulaCross]
  · have e := (coreFacts a hH hk C F A core).2 _ hx _ hy (.state z.1 z.2) rfl
    exact ((native hH hk C F).adj_comm _ _).trans (e.trans ((native hH hk C F).adj_comm _ _))

private theorem varyOuter {Q : Gate H n m→Bool}
    (selected : ∀ x b i e, Q (.test x b i e)=true → b=a x) (z : Gate H n m × Fin q) :
    (varies (cross hH hk C F) (key hk C skip Q) (outsideKey (q:=q) (m:=m) a (4*k)) z).ncard ≤ H*(4*k)^8 := by
  classical
  let K := 4*k
  let whereSeg (s : Gate H n m) : Finset (OKey (H:=H) (q:=q) (n:=n) (m:=m)) :=
    match s with
    | .test x b i _ => Finset.univ.image (fun t : Fin H × Fin (K^8) => Sum.inr (x,b,i,t.1,t.2.val))
    | _ => ∅
  have cap : (whereSeg z.1).card ≤ H*K^8 := by
    cases z.1 <;> first | exact Finset.card_image_le.trans (by simp) | exact Nat.zero_le _
  apply (Set.ncard_le_ncard (t:=(whereSeg z.1 : Set _)) ?_).trans (by simpa using cap)
  rintro t ⟨⟨⟨g,u⟩,x,cx,px,yes⟩,⟨h,v⟩,y,cy,py,no⟩
  obtain ⟨gx,ux⟩ := Prod.mk.inj cx; obtain ⟨gy,vy⟩ := Prod.mk.inj cy
  change g=z.1 at gx; change h=z.1 at gy; subst g; subst h
  have absent : ¬cross hH hk C F (z.1,v) x := fun e => no ((sameOutside hH hk C F a _ (px.trans py.symm)).mp e)
  have diff : u≠v := by rintro rfl; exact absent yes
  have on : Q z.1=true := by
    by_contra! neg
    have su : u=z.2 := by simpa [paint,neg] using ux
    have sv : v=z.2 := by simpa [paint,neg] using vy
    exact diff (su.trans sv.symm)
  rw [formulaCross] at yes absent
  cases x with
  | cell => exact yes.elim
  | marker => exact (absent yes).elim
  | segment x b i r =>
    obtain ⟨e,id,_⟩ := yes
    change z.1 = .test x b i e at id
    have chosen : b=a x := selected _ _ _ _ (id ▸ on)
    rw [id,←px]
    apply Finset.mem_image.mpr
    exact ⟨(largeGroup r,⟨r.val%(K^8),Nat.mod_lt _ (pow_pos (by dsimp [K];omega) _)⟩),Finset.mem_univ _,by simp [outsideKey,outer,grouped,color,pack,chosen,K]⟩

private theorem varyGate (P : Gate H n m→Bool) (z : Outside H n) :
    (varies (fun o s => cross hH hk C F s o) (outsideKey (q:=q) (m:=m) a (4*k)) (key hk C skip P) z).ncard ≤ 8*(4*k) := by
  classical
  let tests (o : Outside H n) : Finset (Gate H n m × Bin q (4*k) p) :=
    match o with
    | .segment x b i _ => Finset.univ.image (fun t : Fin 8 × Fin (4*k) => (Gate.test x b i t.1,Bin.plain t.2))
    | _ => ∅
  have cap : (tests z).card ≤ 8*(4*k) := by cases z <;> first | exact Finset.card_image_le.trans (by simp) | exact Nat.zero_le _
  apply (Set.ncard_le_ncard (t:=(tests z : Set _)) ?_).trans (by simpa using cap)
  rintro t ⟨⟨x,⟨g,u⟩,cx,px,yes⟩,y,⟨h,v⟩,cy,py,no⟩
  have hit := (sameOutside hH hk C F a (g,u) cx).mp yes
  have missing : ¬cross hH hk C F (h,v) z := fun h => no ((sameOutside hH hk C F a _ cy).mpr h)
  obtain ⟨id,expr⟩ := Prod.mk.inj (px.trans py.symm)
  change g=h at id; subst h
  have diff : u≠v := by rintro rfl; exact missing hit
  have on : P g=true := by
    by_contra! off; exact diff (by simpa [paint,off] using expr)
  rw [formulaCross] at hit missing
  cases z with
  | cell => exact hit.elim
  | marker => exact (missing hit).elim
  | segment x b i r =>
    obtain ⟨e,id,_⟩ := hit
    change g=.test x b i e at id; subst g
    rw [←px]
    exact Finset.mem_image.mpr ⟨(e,index hk u),Finset.mem_univ _,by simp [key,paint,on]⟩

theorem outerPairs (z : Outside H n) :
    (varies (fun o t => (native hH hk C F).Adj (outer o) (outer t)) (outsideKey (q:=q) (m:=m) a (4*k))
      (outsideKey (q:=q) (m:=m) a (4*k)) z).ncard ≤ 3*H := by
  let f := grouped (H:=H) (q:=q) (m:=m) a (4*k)
  let G := native hH hk C F
  have cap := budget a hH hk C F (pack a (4*k)) (newClass a (4*k)) (bag f (outer z))
    (newClass a (4*k) _ (Finset.mem_image.mpr ⟨outer z,Finset.mem_univ _,rfl⟩))
  change (mixed G (bag f (outer z)) (parts f)).ncard ≤ _ at cap
  rw [ContractionInterfaces.count] at cap
  have fin : (varies G.Adj f f (outer z)).Finite := (Set.finite_range f).subset (fun t h => by obtain ⟨_,v,_,e,_⟩ := h.1; exact ⟨v,e⟩)
  apply (Set.ncard_le_ncard (t:=varies G.Adj f f (outer z)) ?_ fin).trans cap
  rintro b ⟨⟨x,y,cx,cy,yes⟩,s,t,cs,ct,no⟩
  exact ⟨⟨outer x,outer y,cx,cy,yes⟩,outer s,outer t,cs,ct,no⟩

private def bound (H n m K p : ℕ) := gateBudget H n m K p + H*K^8 + 8*K+3*H

theorem contacts {P Q : Gate H n m →Bool}
    (arcs : ∀ {x y}, Arc hH x y → Q y=true → P x=true)
    (yes : ∀ c, Q (.clause c)=true → P (root hH (F.variableAt c (skip c)) (F.sign c (skip c)))=true)
    (sel : ∀ x b i e, Q (.test x b i e)=true → b=a x) (z : V H q n m) :
    (mixed (native hH hk C F) (bag (joint hk C a skip Q) z) (parts (joint hk C a skip P))).ncard ≤ bound H n m (4*k) p := by
  classical
  let e := split H q n m
  let G := native hH hk C F
  let X := key hk C skip P
  let Y := outsideKey (H:=H) (q:=q) (m:=m) a (4*k)
  let Z := key hk C skip Q
  rw [ContractionInterfaces.count]
  change (varies G.Adj (combine e Z Y) (combine e X Y) z).ncard ≤ _
  cases hz : e z with
  | inl u =>
    have eq : z=e.symm (.inl u) := e.injective (hz.trans (e.apply_symm_apply _).symm)
    rw [eq,ContractionInterfaces.left]
    have sum := ContractionInterfaces.split (fun s v => G.Adj (e.symm (.inl s)) v) Z e X Y u
    have gates := Lax552819.GridGateStates.contacts hH hk C F skip arcs yes u
    rw [ContractionInterfaces.count] at gates
    have right := varyOuter hH hk C F a skip sel u
    exact sum.trans ((Nat.add_le_add gates right).trans (by unfold bound; omega))
  | inr u =>
    have eq : z=e.symm (.inr u) := e.injective (hz.trans (e.apply_symm_apply _).symm)
    rw [eq,ContractionInterfaces.right]
    have sum := ContractionInterfaces.split (fun o v => G.Adj (e.symm (.inr o)) v) Y e X Y u
    have gate := varyGate hH hk C F a skip P u
    have sym : (fun o s => G.Adj (e.symm (.inr o)) (e.symm (.inl s))) = (fun o s => cross hH hk C F s o) := by
      funext o s; exact propext (G.adj_comm _ _)
    rw [sym] at sum
    exact sum.trans ((Nat.add_le_add gate (outerPairs hH hk C F a u)).trans (by unfold bound; omega))

theorem byColor {U A B : Type} [Fintype U] [DecidableEq U] [DecidableEq A] [DecidableEq B]
    (f : U→A) (g : U→B) (sub : ∀ u v, f u=f v → g u=g v) : Refines (parts f) (parts g) := by
  intro A hA; obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hA
  exact ⟨bag g v,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩,fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub u v (Finset.mem_filter.mp hu).2⟩⟩

theorem equalParts {U A B : Type} [Fintype U] [DecidableEq U] [DecidableEq A] [DecidableEq B]
    (f : U→A) (g : U→B) (eq : ∀ u v,f u=f v ↔ g u=g v) : parts f=parts g := by
  apply Finset.image_congr; intro u _
  ext v; simp [bag,eq v u]

theorem gate_mono {P Q : Gate H n m→Bool} (sub : ∀ g,P g=true → Q g=true)
    (u v : Gate H n m × Fin q) (h : key hk C skip P u=key hk C skip P v) :
    key hk C skip Q u=key hk C skip Q v := by
  obtain ⟨g,s⟩ := u; obtain ⟨j,t⟩ := v
  obtain ⟨rfl,same⟩ := Prod.mk.inj h
  by_cases on : P g=true
  · exact Prod.ext rfl (by simpa [key,paint,on,sub _ on] using same)
  · obtain rfl : s=t := by simpa [paint,on] using same
    rfl

/--
---
conclusion: Lax552819.GridGateWorld.forward
---
A test has at most $HK^8$ possible segment parts on a chosen line. Every segment part is homogeneous to an individual gate state and can see at most $8K$ processed test parts. Private markers are uniform on their leaf gate. Together with the gate count and the $3H$ contact bound for the outside parts, these estimates justify each binary rank interpolation on the entire graph.
-/
theorem forward (ok : ∀ c,F.sign c (skip c)=a (F.variableAt c (skip c))) :
    Relation.ReflTransGen (Step (native hH hk C F) (2*(gateBudget H n m (4*k) p+H*(4*k)^8+8*(4*k)+3*H)+1))
      (parts (grouped a (4*k))) (parts (joint hk C a skip (triggered a))) := by
  classical
  let f (r : ℕ) := joint (H:=H) hk C a skip (active a false r)
  let G := native hH hk C F
  let d := 2*bound H n m (4*k) p+1
  have steps (r : ℕ) : Relation.ReflTransGen (Step G d) (parts (f 0)) (parts (f r)) := by
    induction r with
    | zero => exact .refl
    | succ r ih =>
      apply ih.trans
      apply Lax552819.ContractionStages.interpolate _ _ _ _ (partition_parts _) (partition_parts _)
      · apply byColor
        let P := active (H:=H) (m:=m) a false r
        let Q := active (H:=H) (m:=m) a false (r+1)
        have sub (g) : P g=true → Q g=true := by cases flag : triggered a g <;> simp [P,Q,active,flag] <;> omega
        intro u v same
        change Sum.map (key hk C skip P) _ (split H q n m u) = Sum.map _ _ (split H q n m v) at same
        change Sum.map (key hk C skip Q) _ (split H q n m u) = Sum.map _ _ (split H q n m v)
        cases hu : split H q n m u <;> cases hv : split H q n m v <;>
          simp only [hu,hv,Sum.map_inl,Sum.map_inr,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at same ⊢ <;>
          first | exact same | exact gate_mono hk C skip sub _ _ same
      · intro A hA; obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hA
        have ar := fun {x y : Gate H n m} (e : Arc hH x y) => GridGateStates.prereq hH a false r e
        have cl := GridGateStates.clause_ready (H:=H) hH F skip a ok false r
        have inc (x : Gate H n m) : active a false r x=true → active a false (r+1) x=true := by cases flag : triggered a x <;> simp [active,flag] <;> omega
        have select (x b i e) : active a false (r+1) (.test x b i e : Gate H n m)=true → b=a x := by by_cases sign : b=a x <;> simp [active,triggered,sign]
        have lo := contacts hH hk C F a skip ar cl select v
        have hi := contacts hH hk C F a skip (fun e h => inc _ (ar e h)) (fun c h => inc _ (cl c h)) select v
        exact (Nat.add_le_add_right (Nat.add_le_add lo hi) 1).trans (by dsimp [d];omega)
  have zero : parts (f 0)=parts (grouped a (4*k)) := by
    apply equalParts; intro u v
    cases u <;> cases v <;> simp [f,joint,Lax552819.GridGateWorld.split,outsideKey,outer,grouped,Lax552819.GridStrips.color,pack,key,paint,active] <;>
      (try split_ifs) <;> simp_all
  have stop : active (H:=H) (m:=m) a false 14 = triggered a := by
    funext g
    have r : rank g <14 := by cases g <;> simp [rank] <;> omega
    simp [active,r]
  have run := steps 14
  rw [zero] at run
  change Relation.ReflTransGen (Step G d) _ (parts (joint hk C a skip (active a false 14))) at run
  rw [stop] at run
  exact run

end Lax552819Proofs.GridGateWorld
