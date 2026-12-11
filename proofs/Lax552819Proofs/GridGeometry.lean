import Lax552819.GridGeometry
import Mathlib.Tactic

namespace Lax552819Proofs.GridGeometry
open Lax552819.GridPhysical Lax552819.GridStrips Lax552819.GridCircuit Lax552819.GridLate Lax552819.GridGeometry

variable {H q n m k p : ℕ} (hH : 0<H)
private def agrees (u : V H q n m) (loc : Bool→ℕ) :=
  ∀ b (i : Fin 3), i.val < span (tag u).2.1 b →
    digits hH u (b,i)=readDigit hH i (loc b,0)

def good (u v : V H q n m) :=
  permitted (tag u).2.1 (tag v).2.1=true ∧
  ((tag u).1=(tag v).1 ∨ footprint (tag u).2.1=∅ ∧ footprint (tag v).2.1=∅) ∧
  ∀ z∈footprint (tag u).2.1, z∈footprint (tag v).2.1 → digits hH u z=digits hH v z

private theorem localEdge {u v : V H q n m} {loc : Bool→ℕ}
    (h : permitted (tag u).2.1 (tag v).2.1=true) (same : (tag u).1=(tag v).1)
    (a : agrees hH u loc) (b : agrees hH v loc) : good hH u v :=
  ⟨h,.inl same,fun z hz hv => (a z.1 z.2 (Finset.mem_filter.mp hz).2).trans (b z.1 z.2 (Finset.mem_filter.mp hv).2).symm⟩

private theorem emptyEdge {u v : V H q n m}
    (h : permitted (tag u).2.1 (tag v).2.1=true) (mu : footprint (tag u).2.1=∅) (mv : footprint (tag v).2.1=∅) : good hH u v :=
  ⟨h,.inr ⟨mu,mv⟩,fun _ h _ => (Finset.notMem_empty _ (mu ▸ h)).elim⟩

theorem prefix_digit (j : Fin 3) (r v : ℕ) (small : j.val+r<3) :
    readDigit hH j (v/H^r,r)=readDigit hH j (v,0) := by
  apply Fin.ext
  simp only [readDigit,Nat.sub_zero,Nat.div_div_eq_div_mul,←pow_add]
  rw [show r+(2-j.val-r)=2-j.val by omega]

private theorem agg_location (x : Fin n) (b : Bool) (i : Fin (side H)) (d : Fin 4) (u : Fin q) :
    agrees hH (.state (agg (m:=m) hH x b i d) u) (fun _ => i.val) := by
  intro f j hj
  change j.val < (if b=f then 3-d.val else 0) at hj
  by_cases bf : b=f
  · simp [bf] at hj
    by_cases last : d.val=3
    · omega
    · change readDigit hH j ((if d.val=3 then first hH else quotient i (H^d.val)).val,d.val) = _
      rw [if_neg last]; apply prefix_digit; omega
  · simp [bf] at hj

private theorem tree_location (x : Fin n) (i j : Fin (side H)) (d : Fin 7) (u : Fin q) :
    agrees hH (.state (markerNode (m:=m) x (i,j) d) u) (fun b => if b then i.val else j.val) := by
  intro axis z hz
  change z.val < 3 - shift d axis at hz
  cases axis <;> apply prefix_digit <;> simp [shift] at hz ⊢ <;> omega

private theorem arc_law {a b : Gate H n m} (edge : Arc hH a b) (u v : Fin q) :
    good hH (.state a u) (.state b v) := by
  cases edge with
  | test x b i e => exact localEdge hH (by simp [tag,agg,permitted]) rfl (fun _ _ _ => rfl) (agg_location hH x b i 0 v)
  | up x b i d => exact localEdge hH (by simp [tag,agg,permitted]) rfl (agg_location hH x b i _ u) (agg_location hH x b i _ v)
  | output c => exact emptyEdge hH rfl (by change footprint .clause=∅; decide) (by change footprint .output=∅; decide)
  | tree x ij => exact emptyEdge hH rfl (by change footprint .output=∅; decide) (by change footprint (.tree 0)=∅; decide)
  | down x ij d => exact localEdge hH (by simp [tag,markerNode,permitted]) rfl (tree_location hH x ij.1 ij.2 _ u) (tree_location hH x ij.1 ij.2 _ v)

private theorem root_clause (x : Fin n) (b : Bool) (c : Fin m) (u v : Fin q) :
    good hH (.state (root hH x b) u) (.state (.clause c) v) := by
  apply emptyEdge hH rfl _ (by change footprint .clause=∅; decide)
  cases b <;> simp only [tag,root] <;> decide

private theorem cell_segment (x : Fin n) (i j : Fin (side H)) (b : Bool) :
    good hH (m:=m) (q:=q) (.cell x i j) (if b then .segment x true i (intervalOf j) else .segment x false j (intervalOf i)) := by
  cases b <;> refine localEdge (loc:=fun c => if c then i.val else j.val) hH ?_ ?_ ?_ ?_
  all_goals first | rfl | exact fun _ _ _ => rfl | (intro axis z hz; cases axis <;> first | rfl | (change z.val < 2 at hz; first | (change readDigit hH z (i.val/H,1) = readDigit hH z (i.val,0); simpa only [pow_one] using prefix_digit hH z 1 i.val (by omega)) | (change readDigit hH z (j.val/H,1) = readDigit hH z (j.val,0); simpa only [pow_one] using prefix_digit hH z 1 j.val (by omega))))

private theorem test_segment (x : Fin n) (b : Bool) (i : Fin (side H)) (e : Fin 8) (r : Fin (groups H)) (u : Fin q) :
    good hH (m:=m) (.state (.test x b i e) u) (.segment x b i r) := by
  refine ⟨by simp [tag,permitted],.inl rfl,?_⟩
  rintro ⟨c,j⟩ hc _
  have use := (Finset.mem_filter.mp hc).2
  change j.val < (if b=c then 3 else 0) at use
  by_cases bf : b=c
  · simp [digits,address,bf]
  · simp [bf] at use

theorem incidence (hk : 0<k) (C : Tables k p q) (F : Formula n m)
    {u v : V H q n m} (h : relation hH hk C F u v) : good hH u v := by
  cases u with
  | state g s =>
    cases v with
    | state d t =>
      rcases h with ⟨arc,_⟩|⟨c,j,eq,rfl,_⟩
      · exact arc_law hH arc s t
      · subst g; exact root_clause hH _ _ _ _ _
    | segment x b i r =>
      cases g <;> try contradiction
      rcases h with ⟨rfl,rfl,rfl,_⟩; apply test_segment
    | _ => contradiction
  | cell x i j =>
    cases v with
    | marker y a b =>
      rcases h with ⟨rfl,rfl,rfl⟩
      exact localEdge (loc:=fun b => if b then i.val else j.val) hH rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    | segment y b k r =>
      rcases h with ⟨rfl,h⟩
      cases b <;> obtain ⟨rfl,rfl⟩:=h
      · exact cell_segment hH _ _ _ false
      · exact cell_segment hH _ _ _ true
    | _ => contradiction
  | marker x i j =>
    cases v with
    | state g v =>
      change g=markerNode x (i,j) 6 at h
      subst g
      exact localEdge hH rfl rfl (fun _ _ _ => rfl) (tree_location hH x i j 6 v)
    | _ => contradiction
  | segment => cases v <;> contradiction


theorem side_size (s : Fin (side H)) : s.val < H^3 := by
  simpa only [side,groups,pow_succ,pow_zero,one_mul] using s.isLt

include hH in
private theorem div_bound (x e : ℕ) (bound : x<H^3) (le : e≤3) : x/H^e < H^(3-e) := by
  apply (Nat.div_lt_iff_lt_mul (pow_pos hH e)).mpr
  simpa only [←pow_add,Nat.sub_add_cancel le] using bound

private theorem valid_agg (x : Fin n) (b : Bool) (i : Fin (side H)) (d : Fin 4) (u : Fin q) :
    valid (.state (agg (m:=m) hH x b i d) u) := by
  change (if d.val=3 then first hH else quotient i (H^d.val)).val < _
  split_ifs
  · change 0 < H^_; positivity
  · exact div_bound hH _ d.val (side_size i) (by omega)

include hH in
private theorem valid_tree (x : Fin n) (ij : Fin (side H) × Fin (side H)) (d : Fin 7) (u : Fin q) :
    valid (.state (markerNode (m:=m) x ij d) u) := by
  constructor
  · exact div_bound hH _ (shift d true) (side_size ij.1) (by simp [shift];omega)
  · exact div_bound hH _ (shift d false) (side_size ij.2) (by simp [shift];omega)

private theorem arc_valid {a b : Gate H n m} (arc : Arc hH a b) (u v : Fin q) :
    valid (.state a u) ∧ valid (.state b v) := by
  cases arc with
  | test => exact ⟨trivial,valid_agg hH _ _ _ _ _⟩
  | up => exact ⟨valid_agg hH _ _ _ _ _,valid_agg hH _ _ _ _ _⟩
  | output => exact ⟨trivial,trivial⟩
  | tree => exact ⟨trivial,valid_tree hH _ _ _ _⟩
  | down => exact ⟨valid_tree hH _ _ _ _,valid_tree hH _ _ _ _⟩

/--
---
conclusion: Lax552819.GridGeometry.legitimate
---
Every represented prefix is smaller than the radix raised to its length, by division of a valid 3-digit coordinate. All unused positions are therefore isolated.
-/
theorem legitimate (hk : 0<k) (C : Tables k p q) (F : Formula n m) {u v : V H q n m}
    (e : (native hH hk C F).Adj u v) : valid u ∧ valid v := by
  have one {u v : V H q n m} (h : relation hH hk C F u v) : valid u ∧ valid v := by
    cases u with
    | state g s =>
      cases v with
      | state gate t =>
        rcases h with ⟨e,_⟩|⟨c,j,rfl,rfl,_⟩
        · exact arc_valid hH e _ _
        · exact ⟨by change 0 < H^(3-3);simp,trivial⟩
      | _ => cases g <;> first | contradiction | exact ⟨trivial,trivial⟩
    | marker x i j =>
      cases v with
      | state g u =>
        change g=markerNode x (i,j) 6 at h
        subst g
        exact ⟨trivial,valid_tree hH _ _ _ _⟩
      | _ => exact ⟨trivial,trivial⟩
    | cell =>
      cases v <;> first | contradiction | exact ⟨trivial,trivial⟩
    | segment => cases v <;> contradiction
  exact e.2.elim one (fun h => (one h).symm)

/--
---
conclusion: Lax552819.GridGeometry.across
---
Ordinary arcs copy the common prefix of each coordinate. On a cell-to-segment edge, division by the radix drops precisely the last digit across the segment. The remaining families either share their coordinates or have no coordinates at one endpoint.
-/
theorem across (hk : 0<k) (C : Tables k p q) (F : Formula n m) {u v : V H q n m}
    (e : (native hH hk C F).Adj u v) :
    (permitted (tag u).2.1 (tag v).2.1 = true ∨ permitted (tag v).2.1 (tag u).2.1=true) ∧
    ((tag u).1=(tag v).1 ∨ footprint (tag u).2.1=∅ ∧ footprint (tag v).2.1=∅) ∧
    ∀ z∈footprint (tag u).2.1,z∈footprint (tag v).2.1 → digits hH u z=digits hH v z := by
  rcases e.2 with forward|back
  · obtain ⟨ok,owners,matchDigits⟩ := incidence hH hk C F forward; exact ⟨.inl ok,owners,matchDigits⟩
  · obtain ⟨ok,owners,matchDigits⟩ := incidence hH hk C F back
    exact ⟨.inr ok,owners.imp Eq.symm And.symm,fun z hu hv => (matchDigits z hv hu).symm⟩

include hH in
theorem recover (b x y : ℕ) (hx : x<H^b) (hy : y<H^b)
    (digits : ∀ j<b,(x/H^j)%H=(y/H^j)%H) : x=y := by
  induction b generalizing x y with
  | zero => simp at hx hy; omega
  | succ b ih =>
    have px : x/H<H^b := (Nat.div_lt_iff_lt_mul hH).mpr (by simpa only [pow_succ] using hx)
    have py : y/H<H^b := (Nat.div_lt_iff_lt_mul hH).mpr (by simpa only [pow_succ] using hy)
    have upper := ih _ _ px py (fun j hj => by
      simpa only [Nat.div_div_eq_div_mul,←pow_succ'] using digits (j+1) (by omega))
    have low : x%H=y%H := by simpa using digits 0 (by omega)
    have ex := Nat.mod_add_div x H; have ey := Nat.mod_add_div y H
    rw [upper,low] at ex; omega

theorem leading {x y d l : ℕ} (depth : d≤3) (size : l≤3-d) (vx : x<H^(3-d)) (vy : y<H^(3-d))
    (same : ∀ j : Fin 3, j.val<l → readDigit hH j (x,d)=readDigit hH j (y,d)) :
    x/H^(3-d-l)=y/H^(3-d-l) := by
  let r := 3-d-l
  have add : l+(3-d-l)=3-d := by omega
  apply recover hH l
  · apply (Nat.div_lt_iff_lt_mul (pow_pos hH _)).mpr;simpa only [←pow_add,add] using vx
  · apply (Nat.div_lt_iff_lt_mul (pow_pos hH _)).mpr;simpa only [←pow_add,add] using vy
  · intro j hj
    let z : Fin 3 := ⟨l-1-j,by omega⟩
    have eq := congrArg Fin.val (same z (by dsimp [z];omega))
    change (x/H^(2-z.val-d))%H=(y/H^(2-z.val-d))%H at eq
    have expo : 2-z.val-d=r+j := by dsimp [z,r];omega
    simpa only [Nat.div_div_eq_div_mul,←pow_add,expo] using eq

theorem number {x y d : ℕ} (depth : d≤3) (vx : x<H^(3-d)) (vy : y<H^(3-d))
    (same : ∀ j : Fin 3,j.val<3-d → readDigit hH j (x,d)=readDigit hH j (y,d)) : x=y := by
  simpa using leading hH depth le_rfl vx vy same

/--
---
conclusion: Lax552819.GridGeometry.site
---
The remainder modulo the radix gives the low digit. Division and induction on the number of digits recover the whole prefix. Together with the role, variable and clause keys this recovers the gate name.
-/
theorem site {g h : Gate H n m} {u v : Fin q} (vu : valid (.state g u)) (vv : valid (.state h v))
    (same : tag (.state g u)=tag (.state h v))
    (digitsMatch : ∀ z∈footprint (tag (.state g u)).2.1, digits hH (.state g u) z=digits hH (.state h v) z) : g=h := by
  cases g <;> cases h <;> simp only [tag,Prod.mk.injEq,Option.some.injEq,Shape.test.injEq,Shape.aggregate.injEq,Shape.tree.injEq,
    reduceCtorEq,true_and,and_true,and_false] at same <;> try contradiction
  case test.test x b i e x' b' j e' =>
    obtain ⟨rfl,rfl,rfl⟩ := same
    have eq : i=j := Fin.ext (number hH (d:=0) (by decide) (side_size i) (side_size j)
      (fun z hz => digitsMatch (b,z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [span,tag]⟩)))
    rw [eq]
  case aggregate.aggregate x b d i x' b' d' j =>
    obtain ⟨rfl,rfl,rfl⟩ := same
    have eq : i=j := Fin.ext (number hH (d:=d.val) (by omega) vu vv
      (fun z hz => digitsMatch (b,z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [span,tag] using hz⟩)))
    rw [eq]
  case clause.clause => congr 1
  case output.output => rfl
  case tree.tree x d i j x' d' a b =>
    obtain ⟨rfl,rfl⟩ := same
    have e1 : i=a := Fin.ext (number hH (d:=shift d true) (by simp [shift];omega) vu.1 vv.1
      (fun z hz => digitsMatch (true,z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [span,tag] using hz⟩)))
    have e2 : j=b := Fin.ext (number hH (d:=shift d false) (by simp [shift];omega) vu.2 vv.2
      (fun z hz => digitsMatch (false,z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [span,tag] using hz⟩)))
    rw [e1,e2]

end Lax552819Proofs.GridGeometry
