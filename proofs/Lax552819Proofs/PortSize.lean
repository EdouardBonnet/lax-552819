import Lax552819.PortSize
import Mathlib.Tactic

set_option synthInstance.maxSize 1024
namespace Lax552819Proofs.PortSize
open Lax552819 Lax552819.PortSize
open ProjectionGames PortAssembly PortCatalog PortFormulas PortProgram PortPaths PortPhysical
variable {g : Game} {m L A : ℕ}

theorem count_tree {m : ℕ} (A : Type) [Fintype A] (h : ℕ) :
    Fintype.card (Trees m A h)=trees m (Fintype.card A) h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change Fintype.card (A⊕(Fin m→Trees m A h))=_
    simp [trees,ih]

theorem trees_mono (m : ℕ) {a b i j : ℕ} (a_le : a≤b) (ij : i≤j) : trees m a i≤trees m b j := by
  have same (k : ℕ) : trees m a k≤trees m b k := by
    induction k with
    | zero => exact a_le
    | succ _ h => exact Nat.add_le_add a_le (Nat.pow_le_pow_left h m)
  have step (k : ℕ) : trees m b k≤trees m b (k+1) := by
    induction k with
    | zero => exact Nat.le_add_right _ _
    | succ _ h => exact Nat.add_le_add_left (Nat.pow_le_pow_left h m) _
  exact (same i).trans (monotone_nat_of_le_succ step ij)

theorem tests (g : Game) (m : ℕ) : Fintype.card (Test g m) ≤ g.rightSize*g.edgeCount^m := by
  classical
  let code (s : Test g m) : Fin g.rightSize × (Fin m→Fin g.edgeCount) := (s.val.1,s.val.2.orderEmbOfFin s.property.1)
  have inj : Function.Injective code := by
    intro s t eq
    apply Subtype.ext
    have fst := congrArg (fun z : Fin g.rightSize × (Fin m→Fin g.edgeCount) => z.1) eq
    apply Prod.ext (show s.val.1=t.val.1 from fst)
    have seq := congrArg (fun p : Fin g.rightSize×(Fin m→Fin g.edgeCount) => Finset.univ.image p.2) eq
    simpa only [code,Finset.image_orderEmbOfFin_univ] using seq
  simpa using Fintype.card_le_of_injective code inj

theorem tuples_bound (left : g.leftAlphabet≤A) (right : g.rightAlphabet≤A) (t : Test g m) :
    height t ≤ tupleCap m A := by
  have ends : (t.val.2.image g.left).card≤m := Finset.card_image_le.trans_eq t.property.1
  have large : 0<A := g.left_pos.trans_le left
  apply (Finset.card_le_univ _).trans
  change Fintype.card (Tuple g t.val.2) ≤ _
  simp only [Tuple,Endpoints,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left left _).trans (Nat.pow_le_pow_right large ends)) right

theorem roots_bound (left : g.leftAlphabet≤A) (right : g.rightAlphabet≤A) :
    nroot g m L ≤ g.rightSize*g.edgeCount^m*treeCap m L A := by
  classical
  have each (t : Test g m) : Fintype.card (Retained g m L t) ≤ treeCap m L A := by
    apply (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
    rw [show Fintype.card (TreeAt g m L t)=trees m (Fintype.card (PortFormulas.Atom g t.val.2 L)) (height t) from count_tree _ _]
    apply trees_mono m _ (tuples_bound left right t)
    have ends : (t.val.2.image g.left).card ≤ m := Finset.card_image_le.trans_eq t.property.1
    simp only [PortFormulas.Atom,Endpoints,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,labelCap]
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul ends (Nat.pow_le_pow_right (by omega) left))
  unfold nroot Root
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun t _=>each t)).trans
    (by simpa using Nat.mul_le_mul_right (treeCap m L A) (tests g m))

theorem sites_bound (left : g.leftAlphabet≤A) (right : g.rightAlphabet≤A) :
    nsite g m L ≤ nroot g m L*(m+1)^(tupleCap m A) := by
  unfold nsite Site
  rw [Fintype.card_sigma]
  have bound (j : Root g m L) := (PortTrees.card_sites (height j.1) j.2.val).trans
    (Nat.pow_le_pow_right (by omega) (tuples_bound left right j.1))
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>bound j)

theorem atoms_bound (left : g.leftAlphabet≤A) :
    natom g L ≤ g.leftSize*((L+1)^A*(L+1)) := by
  simp only [natom,Global,PortProgram.Atom,Var,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun]
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) left))

theorem bound_mono {x x' a a' v v' f f' m d q : ℕ} (hx : x≤x') (ha : a≤a') (hv : v≤v') (hf : f≤f') :
    verticesBound x a v f m d q≤verticesBound x' a' v' f' m d q := by
  simp only [verticesBound,maxSignals,maxRoutes]
  gcongr

theorem typed_bound {g : Game} {m L : ℕ} (o : Order g m L) (d q : ℕ) :
    Fintype.card (Vertices o d q) ≤ verticesBound (Fintype.card (Var g L)) (natom g L) (nsite g m L) (nroot g m L) m d q := by
  classical
  let x := Fintype.card (Var g L)
  let a := natom g L
  let v := nsite g m L
  let f := nroot g m L
  let c := program o
  let SS := SignalName (Var g L) (L+1) v f a
  let EE := Wire c a
  let NN := Name SS (Var g L) (Gate c) EE m (L+1) d
  let LL := Link EE (Gate c) d
  have ax : x*(L+1)=a := by simp [x,a]
  have branch : Fintype.card (Gate c) ≤ v := by
    have inj : Function.Injective (fun u : Gate c => u.val.1) := by
      intro u w eq
      have op := u.property.symm.trans ((congrArg c.op eq).trans w.property)
      exact Subtype.ext (Prod.ext eq (PortTrees.Op.node.inj op))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj
  have leaves : Fintype.card (Leaf c) ≤ v := by
    have inj : Function.Injective (fun u : Leaf c => u.val.1) := by
      intro u w eq
      have op := u.property.symm.trans ((congrArg c.op eq).trans w.property)
      exact Subtype.ext (Prod.ext eq (PortTrees.Op.atom.inj op))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj
  have sig : Fintype.card SS=maxSignals a v f := by
    change Fintype.card (SignalName ..)=_
    rw [←Fintype.card_congr (SignalName.proxyTypeEquiv ..)]
    simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Finset.sum_const,Finset.card_univ,smul_eq_mul,
      Fintype.card_unit,maxSignals];change a+(a*(v+1)+(v+(f+1+(1+(a+1+a)))))=_
    omega
  have wires : Fintype.card EE≤maxRoutes a v f m := by
    change Fintype.card (Routes ..)≤_
    rw [←Fintype.card_congr (Routes.proxyTypeEquiv ..)]
    conv_lhs => simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_unit]
    have vc : (∑ i : Root g m L,Fintype.card (PortTrees.Nodes (height i.1) i.2.val))=v := (Fintype.card_sigma ..).symm
    have fc : (∑ i : Test g m,Fintype.card (Retained g m L i))=f := (Fintype.card_sigma ..).symm
    rw [vc,fc]
    change a+(a*v+(Fintype.card (Leaf c)+(Fintype.card (Gate c)*m+(f+(f+(1+(1+(a+(a+a)))))))))≤_
    unfold maxRoutes;nlinarith [Nat.mul_le_mul_right m branch]
  have names : Fintype.card NN≤maxSignals a v f*m+v*m+a+maxRoutes a v f m*((d+1)*m) := by
    change Fintype.card (Name ..)≤_
    rw [←Fintype.card_congr (Name.proxyTypeEquiv ..)]
    simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Finset.sum_const,Finset.card_univ,smul_eq_mul]
    change Fintype.card SS*m+(Fintype.card (Gate c)*m+(x*(L+1)+Fintype.card EE*((d+1)*m)))≤_
    rw [sig,ax];nlinarith [Nat.mul_le_mul_right m branch,Nat.mul_le_mul_right ((d+1)*m) wires]
  have links : Fintype.card LL ≤ maxRoutes a v f m+maxRoutes a v f m*d+maxRoutes a v f m+v := by
    change Fintype.card (Link ..)≤_
    rw [←Fintype.card_congr (Link.proxyTypeEquiv ..)]
    simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Finset.sum_const,Finset.card_univ,smul_eq_mul]
    nlinarith [Nat.mul_le_mul_right d wires]
  change Fintype.card (Vertex NN (Var g L) LL m q (L+1))≤_
  rw [←Fintype.card_congr (Vertex.proxyTypeEquiv ..)]
  conv_lhs => simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,Fintype.card_unit,Finset.sum_const,Finset.card_univ,smul_eq_mul,PortEvents.Bits]
  change Fintype.card NN*q+(Fintype.card LL*(groups m*(q*2^m))+(x*m+(x*((L+1)*((groups m*q)*2^m))+1)))≤_
  rw [←Nat.mul_assoc x (L+1),ax]
  change _ ≤ verticesBound x a v f m d q
  unfold verticesBound
  nlinarith only [Nat.mul_le_mul_right q names,Nat.mul_le_mul_right (groups m*(q*2^m)) links]

/--
---
conclusion: Lax552819.PortSize.order_bound
---
Encode a test by its right vertex and its ordered list of edges. Its compatible assignments, trees and addresses fit bounds depending only on the alphabet and bit count. Count the actual vertex constructors after inserting the paths and banks. For fixed bit count and alphabet, the resulting bound is polynomial in the game dimensions and relay length.
-/
theorem order_bound {g : Game} {m L A : ℕ} (o : Order g m L) (d q : ℕ)
    (left : g.leftAlphabet≤A) (right : g.rightAlphabet≤A) :
    let x := g.leftSize*(L+1)^A
    let f := g.rightSize*g.edgeCount^m*treeCap m L A
    Fintype.card (Vertices o d q) ≤ verticesBound x (x*(L+1)) (f*(m+1)^tupleCap m A) f m d q := by
  intro x f
  apply (typed_bound o d q).trans
  apply bound_mono
  · simp only [Var,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) left)
  · simpa only [x,Nat.mul_assoc] using (atoms_bound (L:=L) left)
  · exact (sites_bound left right).trans (Nat.mul_le_mul_right _ (roots_bound left right))
  · exact roots_bound left right

end Lax552819Proofs.PortSize
