import Lax552819Proofs.ListDimensions
namespace Lax552819Proofs.ListTime
open Lax552819Proofs.ListCode Lax552819Proofs.TableWriter
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity
open Lax552819Proofs.Monotone

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
variable {n m q Q : Bits → ℕ} [∀ s, Fact (q s).Prime] [∀ s, Fact (Q s).Prime]
  (d : Dimensions n m q Q)

private theorem fastNat {A : Bits → Type} {l : (s : Bits) → Labels (A s)}
    {v : (s : Bits) → A s} (h : Fast l v) : UnaryFn fun s => ((l s).code (v s)).val := h

include d
theorem Dimensions.wireSize : Good (fun s => wOrder (n s) (m s) (q s) (Q s)) :=
  Good.along (fun s => (Wire.proxyTypeEquiv (n s) (m s) (ZMod (q s)) (ZMod (Q s))).symm)
    (d.inp.plus
     (d.inp.plus
     ((d.succ.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair (d.small.pair goodBool)))))).plus
     ((d.vars.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair (d.small.pair goodBool)))))).plus
     ((d.vars.pair (d.big.pair (d.big.pair (d.small.pair (d.small.pair goodBool))))).plus
     ((d.vars.pair (d.big.pair (d.big.pair (d.small.pair d.small)))).plus
     ((d.vars.pair (d.big.pair (d.big.pair d.small))).plus
     ((d.big.pair (d.big.pair (d.cls.pair goodThree))).plus
     ((d.big.pair (d.big.pair d.cls)).plus
     ((d.big.pair d.big).plus
     d.big))))))))))

theorem wireCases {f : (s : Bits) → Wire (n s) (m s) (ZMod (q s)) (ZMod (Q s)) → ℕ}
    (hanyIn : ∀ (j : (s : Bits) → Slot (n s) (q s)),
      SlotTime j →
      UnaryFn fun s => f s (.anyIn (j s)))
    (hallIn : ∀ (j : (s : Bits) → Slot (n s) (q s)),
      SlotTime j →
      UnaryFn fun s => f s (.allIn (j s)))
    (hrow : ∀ (a : (s : Bits) → Fin (n s+1)) (z : (s : Bits) → ZMod (Q s)) (v : (s : Bits) → ZMod (Q s)) (r : (s : Bits) → Bool) (x : (s : Bits) → ZMod (q s)) (u : (s : Bits) → ZMod (q s)) (j : (s : Bits) → Bool),
      Coord a → ListTime.Mod z → ListTime.Mod v → Flag r → ListTime.Mod x → ListTime.Mod u → Flag j →
      UnaryFn fun s => f s (.row (a s) (z s) (v s) (r s) (x s) (u s) (j s)))
    (hpre : ∀ (i : (s : Bits) → Fin (n s)) (z : (s : Bits) → ZMod (Q s)) (v : (s : Bits) → ZMod (Q s)) (r : (s : Bits) → Bool) (x : (s : Bits) → ZMod (q s)) (u : (s : Bits) → ZMod (q s)) (j : (s : Bits) → Bool),
      Coord i → ListTime.Mod z → ListTime.Mod v → Flag r → ListTime.Mod x → ListTime.Mod u → Flag j →
      UnaryFn fun s => f s (.pre (i s) (z s) (v s) (r s) (x s) (u s) (j s)))
    (hhit : ∀ (i : (s : Bits) → Fin (n s)) (z : (s : Bits) → ZMod (Q s)) (v : (s : Bits) → ZMod (Q s)) (x : (s : Bits) → ZMod (q s)) (u : (s : Bits) → ZMod (q s)) (j : (s : Bits) → Bool),
      Coord i → ListTime.Mod z → ListTime.Mod v → ListTime.Mod x → ListTime.Mod u → Flag j →
      UnaryFn fun s => f s (.hit (i s) (z s) (v s) (x s) (u s) (j s)))
    (hexistsHit : ∀ (i : (s : Bits) → Fin (n s)) (z : (s : Bits) → ZMod (Q s)) (v : (s : Bits) → ZMod (Q s)) (x : (s : Bits) → ZMod (q s)) (j : (s : Bits) → ZMod (q s)),
      Coord i → ListTime.Mod z → ListTime.Mod v → ListTime.Mod x → ListTime.Mod j →
      UnaryFn fun s => f s (.existsHit (i s) (z s) (v s) (x s) (j s)))
    (hcheck : ∀ (i : (s : Bits) → Fin (n s)) (z : (s : Bits) → ZMod (Q s)) (v : (s : Bits) → ZMod (Q s)) (j : (s : Bits) → ZMod (q s)),
      Coord i → ListTime.Mod z → ListTime.Mod v → ListTime.Mod j →
      UnaryFn fun s => f s (.check (i s) (z s) (v s) (j s)))
    (hclause : ∀ (z : (s : Bits) → ZMod (Q s)) (v : (s : Bits) → ZMod (Q s)) (c : (s : Bits) → Fin (m s)) (j : (s : Bits) → Fin 3),
      ListTime.Mod z → ListTime.Mod v → Coord c → Coord j →
      UnaryFn fun s => f s (.clause (z s) (v s) (c s) (j s)))
    (hallClauses : ∀ (z : (s : Bits) → ZMod (Q s)) (v : (s : Bits) → ZMod (Q s)) (j : (s : Bits) → Fin (m s)),
      ListTime.Mod z → ListTime.Mod v → Coord j →
      UnaryFn fun s => f s (.allClauses (z s) (v s) (j s)))
    (hwitness : ∀ (z : (s : Bits) → ZMod (Q s)) (j : (s : Bits) → ZMod (Q s)),
      ListTime.Mod z → ListTime.Mod j →
      UnaryFn fun s => f s (.witness (z s) (j s)))
    (hout : ∀ (j : (s : Bits) → ZMod (Q s)),
      ListTime.Mod j →
      UnaryFn fun s => f s (.out (j s))) :
    Easy (fun s => wOrder (n s) (m s) (q s) (Q s)) f := by
  have p0 := d.inp
  have p1 := d.inp
  have p2 := (d.succ.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair (d.small.pair goodBool))))))
  have p3 := (d.vars.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair (d.small.pair goodBool))))))
  have p4 := (d.vars.pair (d.big.pair (d.big.pair (d.small.pair (d.small.pair goodBool)))))
  have p5 := (d.vars.pair (d.big.pair (d.big.pair (d.small.pair d.small))))
  have p6 := (d.vars.pair (d.big.pair (d.big.pair d.small)))
  have p7 := (d.big.pair (d.big.pair (d.cls.pair goodThree)))
  have p8 := (d.big.pair (d.big.pair d.cls))
  have p9 := (d.big.pair d.big)
  have p10 := d.big
  have t9 := p9.plus p10
  have t8 := p8.plus t9
  have t7 := p7.plus t8
  have t6 := p6.plus t7
  have t5 := p5.plus t6
  have t4 := p4.plus t5
  have t3 := p3.plus t4
  have t2 := p2.plus t3
  have t1 := p1.plus t2
  unfold wOrder wireCode
  apply Easy.along
  refine Easy.plus p0 t1 ?_ ?_
  · intro v v0
    exact hanyIn _ ((slotFast d).mp v0)
  refine Easy.plus p1 t2 ?_ ?_
  · intro v v0
    exact hallIn _ ((slotFast d).mp v0)
  refine Easy.plus p2 t3 ?_ ?_
  · intro v v0
    have h0 := v0.left (d.big.pair (d.big.pair (goodBool.pair (d.small.pair (d.small.pair goodBool)))))
    have v1 := v0.right (d.big.pair (d.big.pair (goodBool.pair (d.small.pair (d.small.pair goodBool)))))
    have h1 := v1.left (d.big.pair (goodBool.pair (d.small.pair (d.small.pair goodBool))))
    have v2 := v1.right (d.big.pair (goodBool.pair (d.small.pair (d.small.pair goodBool))))
    have h2 := v2.left (goodBool.pair (d.small.pair (d.small.pair goodBool)))
    have v3 := v2.right (goodBool.pair (d.small.pair (d.small.pair goodBool)))
    have h3 := v3.left (d.small.pair (d.small.pair goodBool))
    have v4 := v3.right (d.small.pair (d.small.pair goodBool))
    have h4 := v4.left (d.small.pair goodBool)
    have v5 := v4.right (d.small.pair goodBool)
    have h5 := v5.left goodBool
    have v6 := v5.right goodBool
    exact hrow _ _ _ _ _ _ _ (h0) (fastMod.mp h1) (fastMod.mp h2) (fastBool.mp h3) (fastMod.mp h4) (fastMod.mp h5) (fastBool.mp v6)
  refine Easy.plus p3 t4 ?_ ?_
  · intro v v0
    have h0 := v0.left (d.big.pair (d.big.pair (goodBool.pair (d.small.pair (d.small.pair goodBool)))))
    have v1 := v0.right (d.big.pair (d.big.pair (goodBool.pair (d.small.pair (d.small.pair goodBool)))))
    have h1 := v1.left (d.big.pair (goodBool.pair (d.small.pair (d.small.pair goodBool))))
    have v2 := v1.right (d.big.pair (goodBool.pair (d.small.pair (d.small.pair goodBool))))
    have h2 := v2.left (goodBool.pair (d.small.pair (d.small.pair goodBool)))
    have v3 := v2.right (goodBool.pair (d.small.pair (d.small.pair goodBool)))
    have h3 := v3.left (d.small.pair (d.small.pair goodBool))
    have v4 := v3.right (d.small.pair (d.small.pair goodBool))
    have h4 := v4.left (d.small.pair goodBool)
    have v5 := v4.right (d.small.pair goodBool)
    have h5 := v5.left goodBool
    have v6 := v5.right goodBool
    exact hpre _ _ _ _ _ _ _ (h0) (fastMod.mp h1) (fastMod.mp h2) (fastBool.mp h3) (fastMod.mp h4) (fastMod.mp h5) (fastBool.mp v6)
  refine Easy.plus p4 t5 ?_ ?_
  · intro v v0
    have h0 := v0.left (d.big.pair (d.big.pair (d.small.pair (d.small.pair goodBool))))
    have v1 := v0.right (d.big.pair (d.big.pair (d.small.pair (d.small.pair goodBool))))
    have h1 := v1.left (d.big.pair (d.small.pair (d.small.pair goodBool)))
    have v2 := v1.right (d.big.pair (d.small.pair (d.small.pair goodBool)))
    have h2 := v2.left (d.small.pair (d.small.pair goodBool))
    have v3 := v2.right (d.small.pair (d.small.pair goodBool))
    have h3 := v3.left (d.small.pair goodBool)
    have v4 := v3.right (d.small.pair goodBool)
    have h4 := v4.left goodBool
    have v5 := v4.right goodBool
    exact hhit _ _ _ _ _ _ (h0) (fastMod.mp h1) (fastMod.mp h2) (fastMod.mp h3) (fastMod.mp h4) (fastBool.mp v5)
  refine Easy.plus p5 t6 ?_ ?_
  · intro v v0
    have h0 := v0.left (d.big.pair (d.big.pair (d.small.pair d.small)))
    have v1 := v0.right (d.big.pair (d.big.pair (d.small.pair d.small)))
    have h1 := v1.left (d.big.pair (d.small.pair d.small))
    have v2 := v1.right (d.big.pair (d.small.pair d.small))
    have h2 := v2.left (d.small.pair d.small)
    have v3 := v2.right (d.small.pair d.small)
    have h3 := v3.left d.small
    have v4 := v3.right d.small
    exact hexistsHit _ _ _ _ _ (h0) (fastMod.mp h1) (fastMod.mp h2) (fastMod.mp h3) (fastMod.mp v4)
  refine Easy.plus p6 t7 ?_ ?_
  · intro v v0
    have h0 := v0.left (d.big.pair (d.big.pair d.small))
    have v1 := v0.right (d.big.pair (d.big.pair d.small))
    have h1 := v1.left (d.big.pair d.small)
    have v2 := v1.right (d.big.pair d.small)
    have h2 := v2.left d.small
    have v3 := v2.right d.small
    exact hcheck _ _ _ _ (h0) (fastMod.mp h1) (fastMod.mp h2) (fastMod.mp v3)
  refine Easy.plus p7 t8 ?_ ?_
  · intro v v0
    have h0 := v0.left (d.big.pair (d.cls.pair goodThree))
    have v1 := v0.right (d.big.pair (d.cls.pair goodThree))
    have h1 := v1.left (d.cls.pair goodThree)
    have v2 := v1.right (d.cls.pair goodThree)
    have h2 := v2.left goodThree
    have v3 := v2.right goodThree
    exact hclause _ _ _ _ (fastMod.mp h0) (fastMod.mp h1) (h2) (v3)
  refine Easy.plus p8 t9 ?_ ?_
  · intro v v0
    have h0 := v0.left (d.big.pair d.cls)
    have v1 := v0.right (d.big.pair d.cls)
    have h1 := v1.left d.cls
    have v2 := v1.right d.cls
    exact hallClauses _ _ _ (fastMod.mp h0) (fastMod.mp h1) (v2)
  refine Easy.plus p9 p10 ?_ ?_
  · intro v v0
    have h0 := v0.left d.big
    have v1 := v0.right d.big
    exact hwitness _ _ (fastMod.mp h0) (fastMod.mp v1)
  · intro v v0
    exact hout _ (fastMod.mp v0)

omit d in
theorem code_anyIn :
    UnaryFn fun s => ((gOrder (n s) (m s) (q s) (Q s)).code (.anyIn)).val := by
  exact (UnaryFn.const 0)

omit d in
theorem code_allIn :
    UnaryFn fun s => ((gOrder (n s) (m s) (q s) (Q s)).code (.allIn)).val := by
  exact (goodUnit.sz.add
    (UnaryFn.const 0))

theorem code_row
    {a : (s : Bits) → Fin (n s+1)} {z : (s : Bits) → ZMod (Q s)} {v : (s : Bits) → ZMod (Q s)} {r : (s : Bits) → Bool} {x : (s : Bits) → ZMod (q s)} {u : (s : Bits) → ZMod (q s)}
    (ha : Coord a) (hz : ListTime.Mod z) (hv : ListTime.Mod v) (hr : Flag r) (hx : ListTime.Mod x) (hu : ListTime.Mod u) :
    UnaryFn fun s => ((gOrder (n s) (m s) (q s) (Q s)).code (.row (a s) (z s) (v s) (r s) (x s) (u s))).val := by
  have u0 : Fast (fun s => Labels.basic (n s+1)) a := ha
  exact (goodUnit.sz.add
    (goodUnit.sz.add
    (show UnaryFn _ from (fastNat (u0.pair ((fastMod.mpr hz).pair ((fastMod.mpr hv).pair ((fastBool.mpr hr).pair ((fastMod.mpr hx).pair (fastMod.mpr hu) d.small) (d.small.pair d.small)) (goodBool.pair (d.small.pair d.small))) (d.big.pair (goodBool.pair (d.small.pair d.small)))) (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small)))))))))

theorem code_pre
    {i : (s : Bits) → Fin (n s)} {z : (s : Bits) → ZMod (Q s)} {v : (s : Bits) → ZMod (Q s)} {r : (s : Bits) → Bool} {x : (s : Bits) → ZMod (q s)} {u : (s : Bits) → ZMod (q s)}
    (hi : Coord i) (hz : ListTime.Mod z) (hv : ListTime.Mod v) (hr : Flag r) (hx : ListTime.Mod x) (hu : ListTime.Mod u) :
    UnaryFn fun s => ((gOrder (n s) (m s) (q s) (Q s)).code (.pre (i s) (z s) (v s) (r s) (x s) (u s))).val := by
  have u0 : Fast (fun s => Labels.basic (n s)) i := hi
  exact (goodUnit.sz.add
    (goodUnit.sz.add
    ((d.succ.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))).sz.add
    (show UnaryFn _ from (fastNat (u0.pair ((fastMod.mpr hz).pair ((fastMod.mpr hv).pair ((fastBool.mpr hr).pair ((fastMod.mpr hx).pair (fastMod.mpr hu) d.small) (d.small.pair d.small)) (goodBool.pair (d.small.pair d.small))) (d.big.pair (goodBool.pair (d.small.pair d.small)))) (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))))))))

theorem code_hit
    {i : (s : Bits) → Fin (n s)} {z : (s : Bits) → ZMod (Q s)} {v : (s : Bits) → ZMod (Q s)} {x : (s : Bits) → ZMod (q s)} {u : (s : Bits) → ZMod (q s)}
    (hi : Coord i) (hz : ListTime.Mod z) (hv : ListTime.Mod v) (hx : ListTime.Mod x) (hu : ListTime.Mod u) :
    UnaryFn fun s => ((gOrder (n s) (m s) (q s) (Q s)).code (.hit (i s) (z s) (v s) (x s) (u s))).val := by
  have u0 : Fast (fun s => Labels.basic (n s)) i := hi
  exact (goodUnit.sz.add
    (goodUnit.sz.add
    ((d.succ.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))).sz.add
    ((d.vars.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))).sz.add
    (show UnaryFn _ from (fastNat (u0.pair ((fastMod.mpr hz).pair ((fastMod.mpr hv).pair ((fastMod.mpr hx).pair (fastMod.mpr hu) d.small) (d.small.pair d.small)) (d.big.pair (d.small.pair d.small))) (d.big.pair (d.big.pair (d.small.pair d.small))))))))))

theorem code_existsHit
    {i : (s : Bits) → Fin (n s)} {z : (s : Bits) → ZMod (Q s)} {v : (s : Bits) → ZMod (Q s)} {x : (s : Bits) → ZMod (q s)}
    (hi : Coord i) (hz : ListTime.Mod z) (hv : ListTime.Mod v) (hx : ListTime.Mod x) :
    UnaryFn fun s => ((gOrder (n s) (m s) (q s) (Q s)).code (.existsHit (i s) (z s) (v s) (x s))).val := by
  have u0 : Fast (fun s => Labels.basic (n s)) i := hi
  exact (goodUnit.sz.add
    (goodUnit.sz.add
    ((d.succ.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))).sz.add
    ((d.vars.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))).sz.add
    ((d.vars.pair (d.big.pair (d.big.pair (d.small.pair d.small)))).sz.add
    (show UnaryFn _ from (fastNat (u0.pair ((fastMod.mpr hz).pair ((fastMod.mpr hv).pair (fastMod.mpr hx) d.small) (d.big.pair d.small)) (d.big.pair (d.big.pair d.small))))))))))

theorem code_check
    {i : (s : Bits) → Fin (n s)} {z : (s : Bits) → ZMod (Q s)} {v : (s : Bits) → ZMod (Q s)}
    (hi : Coord i) (hz : ListTime.Mod z) (hv : ListTime.Mod v) :
    UnaryFn fun s => ((gOrder (n s) (m s) (q s) (Q s)).code (.check (i s) (z s) (v s))).val := by
  have u0 : Fast (fun s => Labels.basic (n s)) i := hi
  exact (goodUnit.sz.add
    (goodUnit.sz.add
    ((d.succ.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))).sz.add
    ((d.vars.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))).sz.add
    ((d.vars.pair (d.big.pair (d.big.pair (d.small.pair d.small)))).sz.add
    ((d.vars.pair (d.big.pair (d.big.pair d.small))).sz.add
    (show UnaryFn _ from (fastNat (u0.pair ((fastMod.mpr hz).pair (fastMod.mpr hv) d.big) (d.big.pair d.big))))))))))

theorem code_clause
    {z : (s : Bits) → ZMod (Q s)} {v : (s : Bits) → ZMod (Q s)} {c : (s : Bits) → Fin (m s)}
    (hz : ListTime.Mod z) (hv : ListTime.Mod v) (hc : Coord c) :
    UnaryFn fun s => ((gOrder (n s) (m s) (q s) (Q s)).code (.clause (z s) (v s) (c s))).val := by
  have u2 : Fast (fun s => Labels.basic (m s)) c := hc
  exact (goodUnit.sz.add
    (goodUnit.sz.add
    ((d.succ.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))).sz.add
    ((d.vars.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))).sz.add
    ((d.vars.pair (d.big.pair (d.big.pair (d.small.pair d.small)))).sz.add
    ((d.vars.pair (d.big.pair (d.big.pair d.small))).sz.add
    ((d.vars.pair (d.big.pair d.big)).sz.add
    (show UnaryFn _ from (fastNat ((fastMod.mpr hz).pair ((fastMod.mpr hv).pair u2 d.cls) (d.big.pair d.cls)))))))))))

theorem code_allClauses
    {z : (s : Bits) → ZMod (Q s)} {v : (s : Bits) → ZMod (Q s)}
    (hz : ListTime.Mod z) (hv : ListTime.Mod v) :
    UnaryFn fun s => ((gOrder (n s) (m s) (q s) (Q s)).code (.allClauses (z s) (v s))).val := by
  exact (goodUnit.sz.add
    (goodUnit.sz.add
    ((d.succ.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))).sz.add
    ((d.vars.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))).sz.add
    ((d.vars.pair (d.big.pair (d.big.pair (d.small.pair d.small)))).sz.add
    ((d.vars.pair (d.big.pair (d.big.pair d.small))).sz.add
    ((d.vars.pair (d.big.pair d.big)).sz.add
    ((d.big.pair (d.big.pair d.cls)).sz.add
    (show UnaryFn _ from (fastNat ((fastMod.mpr hz).pair (fastMod.mpr hv) d.big)))))))))))

theorem code_witness
    {z : (s : Bits) → ZMod (Q s)}
    (hz : ListTime.Mod z) :
    UnaryFn fun s => ((gOrder (n s) (m s) (q s) (Q s)).code (.witness (z s))).val := by
  exact (goodUnit.sz.add
    (goodUnit.sz.add
    ((d.succ.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))).sz.add
    ((d.vars.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))).sz.add
    ((d.vars.pair (d.big.pair (d.big.pair (d.small.pair d.small)))).sz.add
    ((d.vars.pair (d.big.pair (d.big.pair d.small))).sz.add
    ((d.vars.pair (d.big.pair d.big)).sz.add
    ((d.big.pair (d.big.pair d.cls)).sz.add
    ((d.big.pair d.big).sz.add
    (show UnaryFn _ from (fastNat (fastMod.mpr hz))))))))))))

theorem code_out
    :
    UnaryFn fun s => ((gOrder (n s) (m s) (q s) (Q s)).code (.out)).val := by
  exact (goodUnit.sz.add
    (goodUnit.sz.add
    ((d.succ.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))).sz.add
    ((d.vars.pair (d.big.pair (d.big.pair (goodBool.pair (d.small.pair d.small))))).sz.add
    ((d.vars.pair (d.big.pair (d.big.pair (d.small.pair d.small)))).sz.add
    ((d.vars.pair (d.big.pair (d.big.pair d.small))).sz.add
    ((d.vars.pair (d.big.pair d.big)).sz.add
    ((d.big.pair (d.big.pair d.cls)).sz.add
    ((d.big.pair d.big).sz.add
    (d.big.sz.add
    (UnaryFn.const 0)))))))))))

end Lax552819Proofs.ListTime
