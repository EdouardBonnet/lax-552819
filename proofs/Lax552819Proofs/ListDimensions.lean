import Lax552819Proofs.FastLabels
namespace Lax552819Proofs.ListTime
open Lax552819Proofs.ListCode Lax552819Proofs.TableWriter
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity
open Lax552819Proofs.Monotone

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
structure Dimensions (n m q Q : Bits → ℕ) : Prop where
  vn : UnaryFn n
  cm : UnaryFn m
  sq : UnaryFn q
  bQ : UnaryFn Q
  hp : ∀ s, 0 < n s
  mp : ∀ s, 0 < m s

variable {n m q Q : Bits → ℕ}
  (d : Dimensions n m q Q)

theorem goodThree : Good (fun _ => Labels.basic 3) :=
  goodCoord (UnaryFn.const 3) (fun _ => by decide)

include d in
theorem Dimensions.vars : Good (fun z => Labels.basic (n z)) := goodCoord d.vn d.hp

include d in
theorem Dimensions.succ : Good (fun z => Labels.basic (n z+1)) :=
  goodCoord (d.vn.add (UnaryFn.const 1)) fun _ => Nat.succ_pos _

include d in
theorem Dimensions.cls : Good (fun z => Labels.basic (m z)) := goodCoord d.cm d.mp

variable [∀ s, Fact (q s).Prime]
include d in
theorem Dimensions.small : Good (fun z => zlabel (q z)) := goodMod d.sq

variable [∀ s, Fact (Q s).Prime]
omit [∀ s, Fact (q s).Prime] in
include d in
theorem Dimensions.big : Good (fun z => zlabel (Q z)) := goodMod d.bQ

omit [∀ s, Fact (Q s).Prime] in
include d in
theorem Dimensions.inp : Good (fun z => (Labels.basic (n z)).prod
    ((zlabel (q z)).prod (zlabel (q z)))) := d.vars.prod (d.small.prod d.small)

structure SlotTime {n q : Bits → ℕ} (a : (z : Bits) → Slot (n z) (q z)) : Prop where
  i : Coord fun z => (a z).1
  x : ListTime.Mod fun z => (a z).2.1
  w : ListTime.Mod fun z => (a z).2.2

omit [∀ s, Fact (Q s).Prime] in
include d in
theorem slotFast {a : (z : Bits) → Slot (n z) (q z)} :
    Fast (fun z => (Labels.basic (n z)).prod ((zlabel (q z)).prod (zlabel (q z)))) a ↔ SlotTime a := by
  constructor
  · intro h
    have snd := h.snd (d.small.prod d.small)
    exact ⟨h.fst (d.small.prod d.small),fastMod.mp (snd.fst d.small),fastMod.mp (snd.snd d.small)⟩
  · intro h
    have hi : Fast (fun z => Labels.basic (n z)) (fun z => (a z).1) := h.i
    exact hi.prod ((fastMod.mpr h.x).prod (fastMod.mpr h.w) d.small) (d.small.prod d.small)

abbrev gOrder (n m q Q : ℕ) [Fact q.Prime] [Fact Q.Prime] :=
  gateCode n m (zlabel q) (zlabel Q)
abbrev wOrder (n m q Q : ℕ) [Fact q.Prime] [Fact Q.Prime] :=
  wireCode n m (zlabel q) (zlabel Q)

include d
theorem Dimensions.gateSize : Good (fun s => gOrder (n s) (m s) (q s) (Q s)) :=
  Good.along (fun s => (Gate.proxyTypeEquiv (n s) (m s) (ZMod (q s)) (ZMod (Q s))).symm)
    (goodUnit.plus
     (goodUnit.plus
     ((d.succ.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))).plus
     ((d.vars.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))).plus
     ((d.vars.pair (d.big.pair (d.big.pair (d.small.pair d.small)))).plus
     ((d.vars.pair (d.big.pair (d.big.pair d.small))).plus
     ((d.vars.pair (d.big.pair d.big)).plus
     ((d.big.pair (d.big.pair d.cls)).plus
     ((d.big.pair d.big).plus
     (d.big.plus
     goodUnit))))))))))

theorem gateCases {f : (s : Bits) → Gate (n s) (m s) (ZMod (q s)) (ZMod (Q s)) → ℕ}
    (hanyIn : UnaryFn fun s => f s (.anyIn))
    (hallIn : UnaryFn fun s => f s (.allIn))
    (hrow : ∀ (a : (s : Bits) → Fin (n s+1)) (z : (s : Bits) → ZMod (Q s)) (v : (s : Bits) → ZMod (Q s)) (r : (s : Bits) → Bool) (x : (s : Bits) → ZMod (q s)) (u : (s : Bits) → ZMod (q s)),
      Coord a → ListTime.Mod z → ListTime.Mod v → Flag r → ListTime.Mod x → ListTime.Mod u →
      UnaryFn fun s => f s (.row (a s) (z s) (v s) (r s) (x s) (u s)))
    (hpre : ∀ (i : (s : Bits) → Fin (n s)) (z : (s : Bits) → ZMod (Q s)) (v : (s : Bits) → ZMod (Q s)) (r : (s : Bits) → Bool) (x : (s : Bits) → ZMod (q s)) (u : (s : Bits) → ZMod (q s)),
      Coord i → ListTime.Mod z → ListTime.Mod v → Flag r → ListTime.Mod x → ListTime.Mod u →
      UnaryFn fun s => f s (.pre (i s) (z s) (v s) (r s) (x s) (u s)))
    (hhit : ∀ (i : (s : Bits) → Fin (n s)) (z : (s : Bits) → ZMod (Q s)) (v : (s : Bits) → ZMod (Q s)) (x : (s : Bits) → ZMod (q s)) (u : (s : Bits) → ZMod (q s)),
      Coord i → ListTime.Mod z → ListTime.Mod v → ListTime.Mod x → ListTime.Mod u →
      UnaryFn fun s => f s (.hit (i s) (z s) (v s) (x s) (u s)))
    (hexistsHit : ∀ (i : (s : Bits) → Fin (n s)) (z : (s : Bits) → ZMod (Q s)) (v : (s : Bits) → ZMod (Q s)) (x : (s : Bits) → ZMod (q s)),
      Coord i → ListTime.Mod z → ListTime.Mod v → ListTime.Mod x →
      UnaryFn fun s => f s (.existsHit (i s) (z s) (v s) (x s)))
    (hcheck : ∀ (i : (s : Bits) → Fin (n s)) (z : (s : Bits) → ZMod (Q s)) (v : (s : Bits) → ZMod (Q s)),
      Coord i → ListTime.Mod z → ListTime.Mod v →
      UnaryFn fun s => f s (.check (i s) (z s) (v s)))
    (hclause : ∀ (z : (s : Bits) → ZMod (Q s)) (v : (s : Bits) → ZMod (Q s)) (c : (s : Bits) → Fin (m s)),
      ListTime.Mod z → ListTime.Mod v → Coord c →
      UnaryFn fun s => f s (.clause (z s) (v s) (c s)))
    (hallClauses : ∀ (z : (s : Bits) → ZMod (Q s)) (v : (s : Bits) → ZMod (Q s)),
      ListTime.Mod z → ListTime.Mod v →
      UnaryFn fun s => f s (.allClauses (z s) (v s)))
    (hwitness : ∀ (z : (s : Bits) → ZMod (Q s)),
      ListTime.Mod z →
      UnaryFn fun s => f s (.witness (z s)))
    (hout : UnaryFn fun s => f s (.out)) :
    Easy (fun s => gOrder (n s) (m s) (q s) (Q s)) f := by
  have p0 := goodUnit
  have p1 := goodUnit
  have p2 := (d.succ.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small)))))
  have p3 := (d.vars.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small)))))
  have p4 := (d.vars.pair (d.big.pair (d.big.pair (d.small.pair d.small))))
  have p5 := (d.vars.pair (d.big.pair (d.big.pair d.small)))
  have p6 := (d.vars.pair (d.big.pair d.big))
  have p7 := (d.big.pair (d.big.pair d.cls))
  have p8 := (d.big.pair d.big)
  have p9 := d.big
  have p10 := goodUnit
  have t9 := p9.plus p10
  have t8 := p8.plus t9
  have t7 := p7.plus t8
  have t6 := p6.plus t7
  have t5 := p5.plus t6
  have t4 := p4.plus t5
  have t3 := p3.plus t4
  have t2 := p2.plus t3
  have t1 := p1.plus t2
  unfold gOrder gateCode
  apply Easy.along
  refine Easy.plus p0 t1 ?_ ?_
  · intro _ _
    exact hanyIn
  refine Easy.plus p1 t2 ?_ ?_
  · intro _ _
    exact hallIn
  refine Easy.plus p2 t3 ?_ ?_
  · intro v v0
    have h0 := v0.left (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))
    have v1 := v0.right (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))
    have h1 := v1.left (d.big.pair (goodBool.pair (d.small.pair d.small)))
    have v2 := v1.right (d.big.pair (goodBool.pair (d.small.pair d.small)))
    have h2 := v2.left (goodBool.pair (d.small.pair d.small))
    have v3 := v2.right (goodBool.pair (d.small.pair d.small))
    have h3 := v3.left (d.small.pair d.small)
    have v4 := v3.right (d.small.pair d.small)
    have h4 := v4.left d.small
    have v5 := v4.right d.small
    exact hrow _ _ _ _ _ _ (h0) (fastMod.mp h1) (fastMod.mp h2) (fastBool.mp h3) (fastMod.mp h4) (fastMod.mp v5)
  refine Easy.plus p3 t4 ?_ ?_
  · intro v v0
    have h0 := v0.left (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))
    have v1 := v0.right (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))
    have h1 := v1.left (d.big.pair (goodBool.pair (d.small.pair d.small)))
    have v2 := v1.right (d.big.pair (goodBool.pair (d.small.pair d.small)))
    have h2 := v2.left (goodBool.pair (d.small.pair d.small))
    have v3 := v2.right (goodBool.pair (d.small.pair d.small))
    have h3 := v3.left (d.small.pair d.small)
    have v4 := v3.right (d.small.pair d.small)
    have h4 := v4.left d.small
    have v5 := v4.right d.small
    exact hpre _ _ _ _ _ _ (h0) (fastMod.mp h1) (fastMod.mp h2) (fastBool.mp h3) (fastMod.mp h4) (fastMod.mp v5)
  refine Easy.plus p4 t5 ?_ ?_
  · intro v v0
    have h0 := v0.left (d.big.pair (d.big.pair (d.small.pair d.small)))
    have v1 := v0.right (d.big.pair (d.big.pair (d.small.pair d.small)))
    have h1 := v1.left (d.big.pair (d.small.pair d.small))
    have v2 := v1.right (d.big.pair (d.small.pair d.small))
    have h2 := v2.left (d.small.pair d.small)
    have v3 := v2.right (d.small.pair d.small)
    have h3 := v3.left d.small
    have v4 := v3.right d.small
    exact hhit _ _ _ _ _ (h0) (fastMod.mp h1) (fastMod.mp h2) (fastMod.mp h3) (fastMod.mp v4)
  refine Easy.plus p5 t6 ?_ ?_
  · intro v v0
    have h0 := v0.left (d.big.pair (d.big.pair d.small))
    have v1 := v0.right (d.big.pair (d.big.pair d.small))
    have h1 := v1.left (d.big.pair d.small)
    have v2 := v1.right (d.big.pair d.small)
    have h2 := v2.left d.small
    have v3 := v2.right d.small
    exact hexistsHit _ _ _ _ (h0) (fastMod.mp h1) (fastMod.mp h2) (fastMod.mp v3)
  refine Easy.plus p6 t7 ?_ ?_
  · intro v v0
    have h0 := v0.left (d.big.pair d.big)
    have v1 := v0.right (d.big.pair d.big)
    have h1 := v1.left d.big
    have v2 := v1.right d.big
    exact hcheck _ _ _ (h0) (fastMod.mp h1) (fastMod.mp v2)
  refine Easy.plus p7 t8 ?_ ?_
  · intro v v0
    have h0 := v0.left (d.big.pair d.cls)
    have v1 := v0.right (d.big.pair d.cls)
    have h1 := v1.left d.cls
    have v2 := v1.right d.cls
    exact hclause _ _ _ (fastMod.mp h0) (fastMod.mp h1) (v2)
  refine Easy.plus p8 t9 ?_ ?_
  · intro v v0
    have h0 := v0.left d.big
    have v1 := v0.right d.big
    exact hallClauses _ _ (fastMod.mp h0) (fastMod.mp v1)
  refine Easy.plus p9 p10 ?_ ?_
  · intro v v0
    exact hwitness _ (fastMod.mp v0)
  · intro _ _
    exact hout

end Lax552819Proofs.ListTime
