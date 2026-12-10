import Lax552819.SATGrid
import Lax552819.GridEdges
import Lax552819Proofs.GridLayout
import Lax552819Proofs.NormalWriter
import Lax253009Proofs.PCPFoundation.Classes.P.BoundedQuant
import Mathlib.Tactic

namespace Lax552819Proofs.GridEdgeTime

open Lax552819 Lax552819.GridPhysical Lax552819.GridEdges Lax552819.GridInstance Lax552819.GridNormal
open Lax552819.GridReduction Lax552819.SATGrid Lax552819.GridCircuit Lax552819.TupleCycles
open Lax552819Proofs.GridLayout Lax552819Proofs.TableWriter
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity

structure DrawTime {H q n m : Bits → ℕ} (w : (z : Bits) → Draw (H z) (q z) (n z) (m z)) : Prop where
  x : U fun z => (w z).x
  sign : BTime fun z => (w z).sign
  i : U fun z => (w z).i
  j : U fun z => (w z).j
  r : U fun z => (w z).r
  test : U fun z => (w z).test
  clause : U fun z => (w z).clause
  arg : U fun z => (w z).arg
  depth : U fun z => (w z).depth
  u : U fun z => (w z).u
  v : U fun z => (w z).v

variable {H q n m : Bits → ℕ}

theorem bound_time (d : Dims H q n m) : UnaryFn fun z => bound (H z) (q z) (n z) (m z) :=
  (((((UnaryFn.const 8).add (groupsT d)).add (sideT d)).add d.states).add d.vars).add d.clauses

def asDraw {H q n m : ℕ} (hH : 0<H) (hq : 0<q) (hn : 0<n) (hm : 0<m) (r : ℕ) : Draw H q n m :=
  let B := bound H q n m
  readDraw hH hq hn hm (fun j => residue (r/B^j.val) (show 0<B by unfold B bound; omega))

private theorem asDraw_time {r : Bits → ℕ} (d : Dims H q n m) (hq : ∀ z,0<q z)
    (hn : ∀ z,0<n z) (hm : ∀ z,0<m z) (hr : UnaryFn r) :
    DrawTime (fun z => asDraw (d.pos z) (hq z) (hn z) (hm z) (r z)) := by
  let B := fun z => bound (H z) (q z) (n z) (m z)
  have hB : UnaryFn B := bound_time d
  have dig (k : ℕ) : UnaryFn (fun z => r z / (B z)^k % B z) := (hr.div (GridCodeWriter.fixed_pow hB k)).mod hB
  exact ⟨(dig 0).mod d.vars, (FPPred.eq ((dig 1).mod (UnaryFn.const 2)) (UnaryFn.const 1)).of_iff
    (fun _ => by simp [asDraw,readDraw,residue,B]),(dig 2).mod (sideT d),(dig 3).mod (sideT d),
    (dig 4).mod (groupsT d),(dig 5).mod (UnaryFn.const 8),(dig 6).mod d.clauses,(dig 7).mod (UnaryFn.const 3),
    (dig 8).mod (UnaryFn.const 6),(dig 9).mod d.states,(dig 10).mod d.states⟩

variable {w : (z : Bits) → Draw (H z) (q z) (n z) (m z)}

private theorem agg_node (d : Dims H q n m) (hw : DrawTime w) {l : Bits → Fin 4} (hl : U l) :
    GateTime (m := m) (fun z => agg (d.pos z) (w z).x (w z).sign (w z).i (l z)) := by
  apply agg_time d hw.x hw.sign hl
  have pow := smallPow d.ht hl 4 (fun z => (l z).isLt.le) d.pos
  apply (UnaryFn.ite (FPPred.eq hl (UnaryFn.const 3)) (UnaryFn.const 0) (hw.i.div pow)).of_eq
  intro z; by_cases h : (l z).val=3 <;> simp [h,GridPhysical.first,quotient]

private theorem marker_node (d : Dims H q n m) (hw : DrawTime w) {l : Bits → Fin 7} (hl : U l) :
    GateTime (m := m) (fun z => markerNode (w z).x ((w z).i,(w z).j) (l z)) := by
  have exp (e : ℕ) : UnaryFn fun z => (e-(l z).val)/2 := ((UnaryFn.const e).sub hl).div (UnaryFn.const 2)
  exact tree_time d hw.x hl (hw.i.div (smallPow d.ht (exp 6) 6 (fun z => by omega) d.pos))
    (hw.j.div (smallPow d.ht (exp 7) 7 (fun z => by omega) d.pos))

variable {F : (z : Bits) → Formula (n z) (m z)}
private theorem endpoints (d : Dims H q n m) (hw : DrawTime w)
    (var : U fun z => (F z).variableAt (w z).clause (w z).arg)
    (sign : BTime fun z => (F z).sign (w z).clause (w z).arg) (k : Kind) :
    VertexTime (fun z => left (d.pos z) (F z) (w z) k) ∧ VertexTime (fun z => right (d.pos z) (w z) k) := by
  have arc (f g : (z : Bits) → Gate (H z) (n z) (m z)) (hf : GateTime f) (hg : GateTime g) :=
    And.intro (state_time d hf hw.u) (state_time d hg hw.v)
  have rt : GateTime (m := m) (fun z => root (d.pos z) ((F z).variableAt (w z).clause (w z).arg)
      ((F z).sign (w z).clause (w z).arg)) := agg_time d var sign (UnaryFn.const 3) (UnaryFn.const 0)
  have line : GateTime (m := m) (fun z => Gate.test (w z).x (w z).sign (w z).i (w z).test) :=
    test_time d hw.x hw.sign hw.i hw.test
  cases k with
  | test => exact arc _ _ line (agg_node d hw (l := fun _ => 0) (UnaryFn.const 0))
  | up =>
    exact arc _ _ (agg_node d hw (l := fun z => (w z).arg.castSucc) hw.arg)
      (agg_node d hw (l := fun z => (w z).arg.succ) (hw.arg.add (UnaryFn.const 1)))
  | output => exact arc _ _ (clause_time d hw.clause) (output_time d)
  | start => exact arc _ _ (output_time d) (marker_node d hw (l := fun _ => 0) (UnaryFn.const 0))
  | down =>
    exact arc _ _ (marker_node d hw (l := fun z => (w z).depth.castSucc) hw.depth)
      (marker_node d hw (l := fun z => (w z).depth.succ) (hw.depth.add (UnaryFn.const 1)))
  | literal => exact arc _ _ rt (clause_time d hw.clause)
  | segmentTest => exact ⟨state_time d line hw.v,segment_time d hw.x hw.sign hw.i hw.r⟩
  | privateMarker => exact ⟨cell_time d hw.x hw.i hw.j,marker_time d hw.x hw.i hw.j⟩
  | leaf => exact ⟨marker_time d hw.x hw.i hw.j,state_time d (marker_node d hw (l := fun _ => 6) (UnaryFn.const 6)) hw.v⟩
  | cellSegment =>
    refine ⟨cell_time d hw.x hw.i hw.j,?_⟩
    have r : U (fun z => intervalOf (w z).j) := hw.j.div d.ht
    have s : U (fun z => intervalOf (w z).i) := hw.i.div d.ht
    let row := fun z => (Vertex.segment (w z).x true (w z).i (intervalOf (w z).j) : Vertex (H z) (q z) (n z) (m z))
    let col := fun z => (Vertex.segment (w z).x false (w z).j (intervalOf (w z).i) : Vertex (H z) (q z) (n z) (m z))
    have hrow : VertexTime row := segment_time d hw.x (FPPred.const (true=true)) hw.i r
    have hcol : VertexTime col := segment_time d hw.x (FPPred.const (false=true)) hw.j s
    apply (UnaryFn.ite hw.sign hrow hcol).of_eq
    intro z; by_cases h : (w z).sign = true <;> simp [right,h,row,col]

private theorem code_at (t : ℕ) (ht : 0<t) (a : Fin (64^t)) (i : Fin (4*(24*t))) :
    bit ((GridCodes.words t).flatMap (fun w => List.ofFn w)) (a.val*(96*t)+i.val) = table a i := by
  have len := (GridCodes.distance t ht).1
  let rows := (GridCodes.words t).map (fun w => List.ofFn w)
  have ha : a.val < (GridCodes.words t).length := by rw [len]; exact a.isLt
  have hi : i.val < 96*t := by have := i.isLt; omega
  have slice := TableWriter.slice rows (n := 96*t) (by intro w hw; obtain ⟨c,_,rfl⟩ := List.mem_map.mp hw; simp)
    a.val (by simpa [rows] using ha)
  have pos := congrArg (fun row : List Bool => row[i.val]?) slice
  simp only [List.getElem?_take_of_lt hi,List.getElem?_drop] at pos
  have row_e : rows[a.val]'(by simpa [rows] using ha) = List.ofFn ((GridCodes.words t)[a.val]) := by simp [rows]
  rw [row_e,List.getElem?_eq_getElem (by simpa using hi : i.val < (List.ofFn ((GridCodes.words t)[a.val])).length)] at pos
  simp only [List.getElem_ofFn] at pos
  have flat : rows.flatten = (GridCodes.words t).flatMap (fun w => List.ofFn w) := rfl
  rw [flat] at pos
  simp only [bit,pos,Option.getD_some,table,codeIx,List.getElem?_eq_getElem ha]

private theorem lookup {x : Bits → Bits} (A t₀ : ℕ) (h₀ : 0<t₀) (hx : x ∈ FP)
    {row : (z : Bits) → Fin (64^scale A t₀ (x z))} {j : (z : Bits) → Fin (4*(24*scale A t₀ (x z)))}
    (hrow : U row) (hj : U j) : BTime fun z => table (row z) (j z) := by
  have ht := (GridCodeWriter.sizes A t₀).1.comp hx
  have tableFP := (Writes.ofPoly (GridCodes.write_table A t₀)).fp
  have data := mem_FP_comp hx tableFP
  apply (NormalWriter.getBit data ((hrow.mul ((UnaryFn.const 96).mul ht)).add hj)).of_iff
  intro z
  exact congrArg (· = true) (code_at _ (h₀.trans_le (Nat.le_max_left ..)) (row z) (j z)) |>.to_iff


section
variable (A t₀ : ℕ) (x : Bits → Bits)

private abbrev T (z : Bits) := scale A t₀ (x z)
private abbrev Ht (z : Bits) := height (T A t₀ x z)
private abbrev Q (z : Bits) := 64^T A t₀ x z
private abbrev P (z : Bits) := 4^T A t₀ x z
private abbrev K (z : Bits) := 4*(24*T A t₀ x z)
private abbrev Nv (z : Bits) := nvars (x z)
private abbrev Mc (z : Bits) := nclauses (x z)

private theorem tpos (h₀ : 0<t₀) (z : Bits) : 0 < T A t₀ x z := h₀.trans_le (Nat.le_max_left ..)
private theorem heightPos (z : Bits) : 0 < Ht A t₀ x z := by unfold Ht height; positivity
private theorem qPos (z : Bits) : 0 < Q A t₀ x z := by unfold Q; positivity
private theorem nvPos (z : Bits) : 0 < Nv x z := by unfold Nv nvars; omega
private theorem mcPos (z : Bits) : 0 < Mc x z := by unfold Mc nclauses; positivity

private theorem power_time (hx : x ∈ FP) (a : ℕ) (ha : a ≤ 2^96) : UnaryFn fun z => a^T A t₀ x z := by
  obtain ⟨t,b⟩ := GridCodeWriter.sizes A t₀
  apply (UnaryFn.const a).pow_of_le (t.comp hx) (b.comp hx)
  intro z; change a^(T A t₀ x z) ≤ 2^(96*T A t₀ x z)
  rw [pow_mul]; exact Nat.pow_le_pow_left ha _

private theorem dims (hx : x ∈ FP) : Dims (Ht A t₀ x) (Q A t₀ x) (Nv x) (Mc x) :=
  let sz := UnaryFn.length hx
  ⟨power_time A t₀ x hx 32 (by decide),power_time A t₀ x hx 64 (by decide),
   (((sz.add (UnaryFn.const 1)).add (sz.add (UnaryFn.const 2))).add (UnaryFn.const 3)),
   (sz.add (UnaryFn.const 1)).mul (UnaryFn.const 8),heightPos A t₀ x⟩

private abbrev W := (z : Bits) → Draw (Ht A t₀ x z) (Q A t₀ x z) (Nv x z) (Mc x z)

private theorem live_time (h₀ : 0<t₀) (hx : x ∈ FP) {w : W A t₀ x} (hw : DrawTime w) (j : Kind) :
    BTime fun z => live (show 0<24*T A t₀ x z from Nat.mul_pos (by decide) (tpos A t₀ x h₀ z))
      (codesAt (T A t₀ x z)) (w z) j := by
  let u := T A t₀ x
  have ht : UnaryFn u := (GridCodeWriter.sizes A t₀).1.comp hx
  have hk : UnaryFn (K A t₀ x) := (UnaryFn.const 4).mul ((UnaryFn.const 24).mul ht)
  have hK (z : Bits) : 0<K A t₀ x z := by have := tpos A t₀ x h₀ z; unfold K; omega
  have hp : UnaryFn (P A t₀ x) := power_time A t₀ x hx 4 (by decide)
  have base := hw.u.mod hk
  have point := ((hw.v.div (smallPow hp hw.arg 3 (fun z => (w z).arg.isLt.le) (by intro z; unfold P; positivity))).mod hp)
  have idx := (((hw.r.mod (GridCodeWriter.fixed_pow hk 8)).div
    (smallPow hk hw.test 8 (fun z => (w z).test.isLt.le) hK)).mod hk)
  cases j with
  | segmentTest => exact lookup A t₀ h₀ hx hw.v idx
  | literal => exact lookup A t₀ h₀ hx point base
  | cellSegment | privateMarker | leaf => exact FPPred.const (true=true)
  | test | up | output | start | down => exact lookup A t₀ h₀ hx hw.v base

def witness (A t₀ : ℕ) (h₀ : 0<t₀) (x : Bits) (a b r : ℕ) (j : Kind) : Prop :=
  let t := scale A t₀ x
  let hH : 0<height t := by unfold height; positivity
  let hq : 0<64^t := by positivity
  let hk : 0<24*t := Nat.mul_pos (by decide) (h₀.trans_le (Nat.le_max_left ..))
  let w := asDraw hH hq (nvPos id x) (mcPos id x) r
  let u := vertNum (left hH (normalized x) w j)
  let v := vertNum (right hH w j)
  live hk (codesAt t) w j = true ∧ ((a=u ∧ b=v) ∨ (a=v ∧ b=u))

private theorem witness_time (h₀ : 0<t₀) (hx : x ∈ FP) {a b r : Bits → ℕ}
    (ha : UnaryFn a) (hb : UnaryFn b) (hr : UnaryFn r) (j : Kind) :
    FPPred fun z => witness A t₀ h₀ (x z) (a z) (b z) (r z) j := by
  let d := dims A t₀ x hx
  let w : W A t₀ x := fun z => asDraw (d.pos z) (qPos A t₀ x z) (nvPos x z) (mcPos x z) (r z)
  have hw : DrawTime w := asDraw_time d _ _ _ hr
  have var : U fun z => (normalized (x z)).variableAt (w z).clause (w z).arg :=
    (NormalWriter.variable_time hx hw.clause hw.arg).of_eq fun z => (NormalWriter.eq_query ..).1
  have sign : BTime fun z => (normalized (x z)).sign (w z).clause (w z).arg :=
    (NormalWriter.sign_time hx hw.clause hw.arg).of_iff fun z => (congrArg (· = true) (NormalWriter.eq_query (x z) (w z).clause (w z).arg).2).to_iff
  obtain ⟨hu,hv⟩ := endpoints d hw var sign j
  exact (live_time A t₀ x h₀ hx hw j).and
    (((FPPred.eq ha hu).and (FPPred.eq hb hv)).or ((FPPred.eq ha hv).and (FPPred.eq hb hu)))

end

private def limit (A t₀ : ℕ) (x : Bits) :=
  let t := scale A t₀ x
  (bound (height t) (64^t) (nvars x) (nclauses x))^11

private theorem every_draw {H q n m : ℕ} (hH : 0<H) (hq : 0<q) (hn : 0<n) (hm : 0<m) (w : Draw H q n m) :
    ∃ r < (bound H q n m)^11, asDraw hH hq hn hm r = w := by
  obtain ⟨digits,eq⟩ := Lax552819.GridEdges.covers hH hq hn hm w
  let r := finFunctionFinEquiv digits
  refine ⟨r,r.isLt,?_⟩
  change readDraw hH hq hn hm (finFunctionFinEquiv.symm r) = w
  simpa [r] using eq

theorem adj_iff (A t₀ : ℕ) (h₀ : 0<t₀) (x : Bits) (a b : Fin (output A t₀ h₀ x).n) :
    (output A t₀ h₀ x).edges.Adj a b ↔ a.val ≠ b.val ∧ ∃ j r, r < limit A t₀ x ∧ witness A t₀ h₀ x a b r j := by
  let t := scale A t₀ x
  let H := height t
  let q := 64^t
  let F := normalized x
  let C := codesAt t
  let e : Vertex H q (nvars x) (nclauses x) ≃ Fin (output A t₀ h₀ x).n := (vertices H q (nvars x) (nclauses x)).equiv
  let pos := heightPos A t₀ id x
  let hk : 0<24*t := Nat.mul_pos (by decide) (h₀.trans_le (Nat.le_max_left ..))
  let hq := qPos A t₀ id x
  let hn := nvPos id x
  let hm := mcPos id x
  let R := relation pos hk C F
  have nr (a : Fin (output A t₀ h₀ x).n) (v : Vertex H q (nvars x) (nclauses x)) :
      e.symm a = v ↔ a.val = vertNum v := e.symm_apply_eq.trans Fin.ext_iff
  have family (a b : Fin (output A t₀ h₀ x).n) : R (e.symm a) (e.symm b) ↔
      ∃ j w, a.val = vertNum (left pos F w j) ∧ b.val = vertNum (right pos w j) ∧ live hk C w j=true := by
    rw [show R (e.symm a) (e.symm b) ↔ _ from Lax552819.GridEdges.generate pos hk hq hn hm C F _ _]
    constructor
    · rintro ⟨j,w,l,r,h⟩; exact ⟨j,w,(nr _ _).mp l,(nr _ _).mp r,h⟩
    · rintro ⟨j,w,l,r,h⟩; exact ⟨j,w,(nr _ _).mpr l,(nr _ _).mpr r,h⟩
  change (e.symm a ≠ e.symm b ∧ (R (e.symm a) (e.symm b) ∨ R (e.symm b) (e.symm a))) ↔ _
  rw [e.symm.injective.ne_iff,Fin.ne_iff_vne,family,family]
  apply and_congr_right
  intro _
  constructor
  · rintro (⟨j,w,au,bv,yes⟩ | ⟨j,w,bu,av,yes⟩)
    · obtain ⟨r,hr,eq⟩ := every_draw pos hq hn hm w
      refine ⟨j,r,hr,?_⟩
      change live hk C (asDraw pos hq hn hm r) j=true ∧ _
      rw [eq]; exact ⟨yes,Or.inl ⟨au,bv⟩⟩
    · obtain ⟨r,hr,eq⟩ := every_draw pos hq hn hm w
      refine ⟨j,r,hr,?_⟩
      change live hk C (asDraw pos hq hn hm r) j=true ∧ _
      rw [eq]; exact ⟨yes,Or.inr ⟨av,bu⟩⟩
  · rintro ⟨j,r,_,yes,⟨au,bv⟩|⟨av,bu⟩⟩
    · exact Or.inl ⟨j,_,au,bv,yes⟩
    · exact Or.inr ⟨j,_,bu,av,yes⟩

private theorem some_kind {P : Kind → Bits → Prop} (hp : ∀ j,FPPred (P j)) : FPPred fun z => ∃ j,P j z := by
  let kinds : List Kind := [.test,.up,.output,.start,.down,.literal,.segmentTest,.cellSegment,.privateMarker,.leaf]
  have all (j : Kind) : j ∈ kinds := by cases j <;> simp [kinds]
  have finite (l : List Kind) : FPPred fun z => ∃ j∈l,P j z := by
    induction l with
    | nil => exact (FPPred.const False).of_iff (by simp)
    | cons a l ih => exact ((hp a).or ih).of_iff (by simp)
  exact (finite kinds).of_iff (by simp [all])

theorem adjacency_test {x : Bits → Bits} (A t₀ : ℕ) (h₀ : 0<t₀) (hx : x ∈ FP) {a b : Bits → ℕ}
    (ha : UnaryFn a) (hb : UnaryFn b) : FPPred fun z => a z ≠ b z ∧
      ∃ j r, r < limit A t₀ (x z) ∧ witness A t₀ h₀ (x z) (a z) (b z) r j := by
  refine (FPPred.eq ha hb).not.and (some_kind fun j => ?_)
  have count := GridCodeWriter.fixed_pow (bound_time (dims A t₀ x hx)) 11
  have body := witness_time A t₀ (x ∘ pairFst) h₀ (mem_FP_comp pairFst_mem_FP hx)
    ha.lift hb.lift UnaryFn.index j
  apply (FPPred.exists_lt count body).of_iff
  intro z
  simp [limit,Ht,Q,Nv,Mc,T]


/--
---
conclusion: Lax552819.SATGrid.write_graph
---
Enumerate ordered vertex pairs. Test both orientations of the 10 edge
families by a bounded search through 11 radix digits. Compute the
endpoint numbers, the required literal coordinate and the bit of the
greedy code with polynomial-time machines. Write the threshold, the
order, and every entry of the resulting adjacency matrix.
-/
theorem write_graph (A t₀ : ℕ) (h₀ : 0<t₀) : Algorithms.Poly id Algorithms.Request.bits (fun x =>
    ⟨output A t₀ h₀ x,some (threshold (scale A t₀ x))⟩) := by
  classical
  let G := output A t₀ h₀
  let n := fun x => (G x).n
  let X := (Σ x : Bits, Fin (n x))
  let Y := (Σ a : X, Fin (n a.1))
  let encX := indexed id n
  let encY := indexed encX (fun a : X => n a.1)
  have hn : Counts id n := ⟨_,countV (dims A t₀ id id_mem_FP),fun _ => rfl⟩
  have hx : Writes encY (fun a : Y => a.1.1) := (base (enc := id) (n := n)).lift
  have hi : Counts encY (fun a : Y => a.1.2.val) := (index (enc := id) (n := n)).lift
  have hj : Counts encY (fun a : Y => a.2.val) := index
  obtain ⟨w,hw,ew⟩ := hx
  obtain ⟨I,hI,eI⟩ := hi
  obtain ⟨J,hJ,eJ⟩ := hj
  have test := adjacency_test A t₀ h₀ hw hI hJ
  let entry (a : X) (j : Fin (n a.1)) := [decide ((G a.1).edges.Adj a.2 j)]
  have hits : Writes encY (fun a : Y => entry a.1 a.2) := by
    refine ⟨_,test.flag_mem_FP,fun a => ?_⟩
    simp only [ew,eI,eJ,entry]
    congr 2
    exact propext (adj_iff A t₀ h₀ a.1.1 a.1.2 a.2).symm
  have row := enumerate (enc := encX) (n := fun a : X => n a.1) (row := entry) hn.lift hits
  have table := enumerate (row := fun x i => (List.ofFn (entry ⟨x,i⟩)).flatten) hn row
  have matrix : Writes id (fun x => Widths.matrix (n x) (G x).edges.Adj) := table.congr fun x => by
    have singles {α : Type} (f : α → Bool) (l : List α) : (l.map (fun a => [f a])).flatten = l.map f := by
      induction l with
      | nil => rfl
      | cons a l ih => simp [ih]
    simp [entry,Widths.matrix,List.ofFn_eq_map,singles]
  have graph := hn.encNat.append matrix
  have thresholdSize : Counts id (fun x => threshold (scale A t₀ x)) :=
    ⟨_,(power_time A t₀ id id_mem_FP 64 (by decide)).div
      ((UnaryFn.const 8).mul ((UnaryFn.const 96).mul (GridCodeWriter.sizes A t₀).1)),fun _ => rfl⟩
  exact Writes.poly ((Writes.const [true]).append (thresholdSize.encNat.append graph))

end Lax552819Proofs.GridEdgeTime
