import Lax552819Proofs.ListIndices
namespace Lax552819Proofs.ListTime
open Lax552819Proofs.ListCode Lax552819Proofs.TableWriter
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity
open Lax552819Proofs.Monotone

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
open Lax552819.GridCircuit

section
variable {n m q Q : ℕ} [Fact q.Prime] [Fact Q.Prime]
abbrev Cable (n m q Q : ℕ) := Wire n m (ZMod q) (ZMod Q)

def portNum (v : Slot n q ⊕ Node n m q Q) : ℕ :=
  match v with
  | .inl i => (finProdFinEquiv (input n q i)).val
  | .inr g => n*q*q + ((gOrder n m q Q).code g).val

noncomputable def srcNum (F : Formula n m) (w : Cable n m q Q) : ℕ :=
  portNum (source F (wireEquiv w).1 (wireEquiv w).2)

def dstNum (w : Cable n m q Q) : ℕ := ((gOrder n m q Q).code (wireEquiv w).1).val

theorem src_eq (F : Formula n m) (hn : 0 < n) (hm : 0 < m)
    (e : Fin (wOrder n m q Q).size) :
    let C := circuit F hn hm q Q
    C.number (C.source e) = srcNum F ((wOrder n m q Q).code.symm e) := by
  let w := (wOrder n m q Q).code.symm e
  let a := source F (wireEquiv w).1 (wireEquiv w).2
  change (circuit F hn hm q Q).number (Sum.map (input n q) (gOrder n m q Q).code a) = portNum a
  cases a <;> rfl
end

variable {n m q Q : Bits → ℕ} [∀ s, Fact (q s).Prime] [∀ s, Fact (Q s).Prime]
  (d : Dimensions n m q Q)

structure FormulaTime {n m : Bits → ℕ} (F : (s : Bits) → Formula (n s) (m s)) : Prop where
  index : ∀ {c : (s : Bits) → Fin (m s)} {j : Bits → Fin 3}, Coord c → UnaryFn (fun s => (j s).val) →
    Coord fun s => (F s).variableAt (c s) (j s)
  sign : ∀ {c : (s : Bits) → Fin (m s)} {j : Bits → Fin 3}, Coord c → UnaryFn (fun s => (j s).val) →
    Flag fun s => (F s).sign (c s) (j s)

include d

theorem kind_time : Easy (fun s => gOrder (n s) (m s) (q s) (Q s))
    (fun _ g => (isOr g).toNat) := by
  apply gateCases d
  · exact UnaryFn.const 1
  · exact UnaryFn.const 0
  · intro a z v r x u ha hz hv hr hx hu
    exact UnaryFn.const 0
  · intro i z v r x u hi hz hv hr hx hu
    exact UnaryFn.const 1
  · intro i z v x u hi hz hv hx hu
    exact UnaryFn.const 0
  · intro i z v x hi hz hv hx
    exact UnaryFn.const 1
  · intro i z v hi hz hv
    exact UnaryFn.const 0
  · intro z v c hz hv hc
    exact UnaryFn.const 1
  · intro z v hz hv
    exact UnaryFn.const 0
  · intro z hz
    exact UnaryFn.const 1
  · exact UnaryFn.const 0

theorem dest_time : Easy (fun s => wOrder (n s) (m s) (q s) (Q s)) (fun _ => dstNum) := by
  apply wireCases d
  · intro j hj
    exact code_anyIn
  · intro j hj
    exact code_allIn
  · intro a z v r x u j ha hz hv hr hx hu hj
    exact code_row d ha hz hv hr hx hu
  · intro i z v r x u j hi hz hv hr hx hu hj
    exact code_pre d hi hz hv hr hx hu
  · intro i z v x u j hi hz hv hx hu hj
    exact code_hit d hi hz hv hx hu
  · intro i z v x j hi hz hv hx hj
    exact code_existsHit d hi hz hv hx
  · intro i z v j hi hz hv hj
    exact code_check d hi hz hv
  · intro z v c j hz hv hc hj
    exact code_clause d hz hv hc
  · intro z v j hz hv hj
    exact code_allClauses d hz hv
  · intro z j hz hj
    exact code_witness d hz
  · intro j hj
    exact code_out d

theorem gate_time {g : (s : Bits) → Node (n s) (m s) (q s) (Q s)}
    (h : UnaryFn fun s => ((gOrder (n s) (m s) (q s) (Q s)).code (g s)).val) :
    UnaryFn fun s => portNum (.inr (g s)) :=
  ((d.vn.mul d.sq).mul d.sq).add h

omit [∀ s, Fact (Q s).Prime] in
theorem slot_time {v : (s : Bits) → Slot (n s) (q s)} (h : SlotTime v) :
    UnaryFn fun s => (finProdFinEquiv (input (n s) (q s) (v s))).val := by
  have hw : UnaryFn fun s => ((zlabel (q s)).code (v s).2.2).val := fastMod.mpr h.w
  have hx : UnaryFn fun s => ((zlabel (q s)).code (v s).2.1).val := fastMod.mpr h.x
  exact hw.add (d.sq.mul (hx.add (d.sq.mul h.i)))

theorem row_source (F : (s : Bits) → Formula (n s) (m s))
    {a : (s : Bits) → Fin (n s+1)} {z v : (s : Bits) → ZMod (Q s)}
    {r : Bits → Bool} {x u : (s : Bits) → ZMod (q s)} {j : Bits → Bool}
    (ha : Coord a) (hz : ListTime.Mod z) (hv : ListTime.Mod v) (hr : Flag r)
    (hx : ListTime.Mod x) (hu : ListTime.Mod u) (hj : Flag j) :
    UnaryFn fun s => srcNum (F s) (.row (a s) (z s) (v s) (r s) (x s) (u s) (j s)) := by
  let i : (s : Bits) → Fin (n s) := fun s => ⟨(a s).val-1,by
    have := d.hp s
    have := (a s).isLt
    omega⟩
  have hi : Coord i := UnaryFn.sub ha (UnaryFn.const 1)
  have early := UnaryFn.ite ((zero_test hv).and (zero_test hu))
    (gate_time d code_anyIn) (gate_time d code_allIn)
  have later := UnaryFn.ite hj (gate_time d (code_check d hi hz hv))
    (gate_time d (code_pre d hi hz hv hr hx hu))
  apply (UnaryFn.ite (FPPred.eq ha (UnaryFn.const 0)) early later).of_eq
  intro s
  change _ = portNum (source (F s) (.row (a s) (z s) (v s) (r s) (x s) (u s)) (j s))
  dsimp only [source]
  split_ifs <;> rfl

theorem src_time {F : (s : Bits) → Formula (n s) (m s)} (t : FormulaTime F) :
    Easy (fun s => wOrder (n s) (m s) (q s) (Q s)) (fun s => srcNum (F s)) := by
  apply wireCases d
  · intro a ha
    exact slot_time d ha
  · intro a ha
    exact slot_time d ha
  · intro a z v r x u j ha hz hv hr hx hu hj
    exact row_source d F ha hz hv hr hx hu hj
  · intro i z v r x u j hi hz hv hr hx hu hj
    have e : Flag (fun _ => false) := FPPred.const _
    have hi' : Coord (fun s => (i s).castSucc) := hi
    exact gate_time d (code_row d hi' hz (prev_time d.bQ hi hj e hz hv) hr hx
      (prev_time d.sq hi hj hr hx hu))
  · intro i z v x u j hi hz hv hx hu hj
    have f : Flag (fun _ => false) := FPPred.const _
    have inp := slot_time d (v:=fun s => (i s,x s,u s)) ⟨hi,hx,hu⟩
    have branch := gate_time d (code_pre d hi hz hv f hx hu)
    apply (UnaryFn.ite hj inp branch).of_eq
    intro s
    change _ = portNum (source (F s) (.hit (i s) (z s) (v s) (x s) (u s)) (j s))
    dsimp only [source]
    split_ifs <;> rfl
  · intro i z v x j hi hz hv hx hj
    exact gate_time d (code_hit d hi hz hv hx hj)
  · intro i z v j hi hz hv hj
    exact gate_time d (code_existsHit d hi hz hv hj)
  · intro z v c j hz hv hc hj
    have last : Coord (fun s => Fin.last (n s)) := d.vn
    have on : Flag (fun _ => true) := FPPred.const _
    have w : ListTime.Mod (q:=q) (fun s => ((F s).variableAt (c s) (j s)).val) := by
      apply ((t.index hc hj).mod d.sq).of_eq
      exact fun s => (ZMod.val_natCast _ _).symm
    exact gate_time d (code_row d last hz hv on w (zDigit (q:=q) (t.sign hc hj)))
  · intro z v j hz hv hj
    exact gate_time d (code_clause d hz hv hj)
  · intro z j hz hj
    exact gate_time d (code_allClauses d hz hj)
  · intro j hj
    exact gate_time d (code_witness d hj)

end Lax552819Proofs.ListTime
