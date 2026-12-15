import Lax552819Proofs.ListConnections

namespace Lax552819Proofs.CircuitWriter
open Lax552819.MCP Lax429075.Encoding Lax552819.Algorithms
open Lax552819Proofs.TableWriter Lax552819Proofs.ListTime Lax552819Proofs.ListCode
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity

structure Print (C : Bits → Circuit) : Prop where
  lists : UnaryFn fun x => (C x).lists
  arity : UnaryFn fun x => (C x).arity
  gates : UnaryFn fun x => (C x).gates
  wires : UnaryFn fun x => (C x).wires
  out : UnaryFn fun x => (C x).output.val
  isOr : ∀ {x : Bits → Bits} {g : (z : Bits) → (C (x z)).G}, x ∈ FP → Coord g →
    Flag fun z => (C (x z)).isOr (g z)
  src : ∀ {x : Bits → Bits} {e : (z : Bits) → (C (x z)).E}, x ∈ FP → Coord e →
    UnaryFn fun z => (C (x z)).number ((C (x z)).source (e z))
  dst : ∀ {x : Bits → Bits} {e : (z : Bits) → (C (x z)).E}, x ∈ FP → Coord e →
    Coord fun z => (C (x z)).target (e z)

theorem emitNat {f : Bits → ℕ} (h : UnaryFn f) : (fun x => encodeNat (f x)) ∈ FP :=
  (Counts.encNat (enc:=id) (f:=f) ⟨_,h,fun _ => rfl⟩).fp

theorem emitBit {b : Bits → Bool} (h : Flag b) : (fun x => [b x]) ∈ FP :=
  mem_FP_of_eq h.flag_mem_FP (fun z => by simp)

theorem concatenate {f g : Bits → Bits} (h : f ∈ FP) (k : g ∈ FP) :
    (fun x => f x ++ g x) ∈ FP := by
  exact (Writes.append (enc:=id) (f:=f) (g:=g) ⟨_,h,fun _ => rfl⟩ ⟨_,k,fun _ => rfl⟩).fp

theorem emitRows {n : Bits → ℕ} (hn : UnaryFn n) (hp : ∀ x, 0 < n x)
    {row : (x : Bits) → Fin (n x) → Bits}
    (hr : ∀ {x : Bits → Bits} {i : (z : Bits) → Fin (n (x z))}, x ∈ FP → Coord i →
      (fun z => row (x z) (i z)) ∈ FP) :
    (fun x => (List.ofFn (row x)).flatten) ∈ FP := by
  let idx : (z : Bits) → Fin (n (pairFst z)) := fun z =>
    ⟨(pairSnd z).length % n (pairFst z),Nat.mod_lt _ (hp _)⟩
  have hi : Coord idx := UnaryFn.index.mod hn.lift
  have hw := hr pairFst_mem_FP hi
  apply Writes.fp
  apply enumerate (enc:=id) (n:=n) ⟨_,hn,fun _ => rfl⟩ (row:=row)
  refine ⟨_,hw,?_⟩
  rintro ⟨x,i⟩
  dsimp only [indexed,idx,id_eq]
  rw [pairFst_pair,pairSnd_pair,List.length_replicate]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem gate_pos (C : Circuit) : 0 < C.gates := Nat.zero_lt_of_lt C.output.isLt

theorem wire_pos (C : Circuit) : 0 < C.wires := by
  obtain ⟨e,_⟩ := C.incoming C.output
  exact Nat.zero_lt_of_lt e.isLt

theorem Print.bits {C : Bits → Circuit} (h : Print C) :
    (fun x => (C x).bits) ∈ FP := by
  have kinds := emitRows h.gates (fun x => gate_pos (C x))
    (row:=fun x g => [(C x).isOr g]) (fun hx hg => emitBit (h.isOr hx hg))
  have edges := emitRows h.wires (fun x => wire_pos (C x))
    (row:=fun x e => encodeNat ((C x).number ((C x).source e)) ++ encodeNat ((C x).target e).val)
    (fun hx he => concatenate (emitNat (h.src hx he)) (emitNat (h.dst hx he)))
  exact concatenate (concatenate (concatenate (concatenate
    (concatenate (concatenate (emitNat h.lists) (emitNat h.arity))
      (emitNat h.gates)) (emitNat h.wires)) (emitNat h.out)) kinds) edges

open Lax552819.GridNormal

noncomputable def form (q Q : Bits → ℕ) [∀ x, Fact (q x).Prime] [∀ x, Fact (Q x).Prime]
    (x : Bits) : Circuit :=
  circuit (normalized x) (by unfold nvars; omega) (by unfold nclauses; omega) (q x) (Q x)

theorem dims {q Q : Bits → ℕ} (hq : UnaryFn q) (hQ : UnaryFn Q)
    {x : Bits → Bits} (hx : x ∈ FP) :
    Dimensions (fun z => nvars (x z)) (fun z => nclauses (x z)) (fun z => q (x z)) (fun z => Q (x z)) := by
  have len := UnaryFn.length hx
  exact ⟨((len.add (UnaryFn.const 1)).add (len.add (UnaryFn.const 2))).add (UnaryFn.const 3),
    (len.add (UnaryFn.const 1)).mul (UnaryFn.const 8),hq.comp hx,hQ.comp hx,
    fun _ => by unfold nvars; omega, fun _ => by unfold nclauses; omega⟩

theorem formula {x : Bits → Bits} (hx : x ∈ FP) :
    FormulaTime (fun z => normalized (x z)) := by
  constructor
  · intro c j hc hj
    exact (NormalWriter.variable_time hx hc hj).of_eq fun z =>
      (NormalWriter.eq_query (x z) (c z) (j z)).1
  · intro c j hc hj
    apply (NormalWriter.sign_time hx hc hj).of_iff
    intro z
    exact (congrArg (· = true) (NormalWriter.eq_query (x z) (c z) (j z)).2).to_iff

set_option maxHeartbeats 1500000 in
theorem uniform {q Q : Bits → ℕ} [∀ x, Fact (q x).Prime] [∀ x, Fact (Q x).Prime]
    (hq : UnaryFn q) (hQ : UnaryFn Q) : Print (form q Q) := by
  have d := dims hq hQ id_mem_FP
  refine ⟨d.vn.mul hq,hq,d.gateSize.sz,d.wireSize.sz,code_out d,?_,?_,?_⟩
  · intro x g hx hg
    let e := dims hq hQ hx
    let g' := fun z => (gOrder (nvars (x z)) (nclauses (x z)) (q (x z)) (Q (x z))).code.symm (g z)
    apply bool_flag
    apply kind_time e g'
    unfold Fast
    exact UnaryFn.of_eq hg fun z =>
      congrArg Fin.val ((gOrder (nvars (x z)) (nclauses (x z)) (q (x z)) (Q (x z))).code.apply_symm_apply (g z)).symm
  · intro x w hx hw
    let e := dims hq hQ hx
    let w' := fun z => (wOrder (nvars (x z)) (nclauses (x z)) (q (x z)) (Q (x z))).code.symm (w z)
    apply UnaryFn.of_eq (src_time e (formula hx) w' ?_)
    · intro z
      exact (src_eq _ _ _ _).symm
    · exact UnaryFn.of_eq hw fun z =>
        congrArg Fin.val ((wOrder (nvars (x z)) (nclauses (x z)) (q (x z)) (Q (x z))).code.apply_symm_apply (w z)).symm
  · intro x w hx hw
    let e := dims hq hQ hx
    let w' := fun z => (wOrder (nvars (x z)) (nclauses (x z)) (q (x z)) (Q (x z))).code.symm (w z)
    apply dest_time e w'
    exact UnaryFn.of_eq hw fun z =>
      congrArg Fin.val ((wOrder (nvars (x z)) (nclauses (x z)) (q (x z)) (Q (x z))).code.apply_symm_apply (w z)).symm

end Lax552819Proofs.CircuitWriter
