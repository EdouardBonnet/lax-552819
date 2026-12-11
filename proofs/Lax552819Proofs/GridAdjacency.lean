import Lax552819.GridAdjacency
import Mathlib.Tactic

namespace Lax552819Proofs.GridAdjacency

open Lax552819.GridCircuit Lax552819.GridPhysical Lax552819.GridAdjacency

variable {H n m : ℕ} (hH : 0<H)

private def slot (s : ℕ) : Fin (side H) := ⟨s%(side H),Nat.mod_lt _ (first hH).isLt⟩
private def lower (r : Fin (side H)) (j : Fin H) := slot hH (r.val*H+j.val)
private def next {N : ℕ} [NeZero N] (d : Fin N) := Fin.ofNat N (d.val+1)
private def prev {N : ℕ} [NeZero N] (d : Fin N) := Fin.ofNat N (d.val-1)

private theorem extension (s : Fin (side H)) : ∃ j : Fin H, lower hH (quotient s H) j=s := by
  refine ⟨⟨s.val%H,Nat.mod_lt _ hH⟩,Fin.ext ?_⟩
  change (s.val/H*H+s.val%H)%(side H)=s.val
  rw [Nat.div_add_mod' s.val H,Nat.mod_eq_of_lt s.isLt]

private theorem upper (i : Fin (side H)) (e : ℕ) :
    quotient (quotient i (H^e)) H = quotient i (H^(e+1)) := by
  apply Fin.ext; simp [quotient,Nat.div_div_eq_div_mul,pow_succ]

private theorem root_index (i : Fin (side H)) : quotient i (H^3)=first hH := by
  apply Fin.ext
  have h : i.val<H^3 := by convert i.isLt using 1 <;> unfold side groups <;> ring
  exact Nat.div_eq_of_lt h

private theorem agg_eq (x : Fin n) (b : Bool) (i : Fin (side H)) (d : Fin 4) :
    agg (m:=m) hH x b i d=.aggregate x b d (quotient i (H^d.val)) := by
  unfold agg
  split_ifs with last
  · rw [last,root_index hH]
  · rfl

private def treeRoot (x : Fin n) : Gate H n m := .tree x 0 (first hH) (first hH)
private def hubs : Finset (Gate H n m) :=
  insert .output ((Finset.univ.image Gate.clause) ∪ ((Finset.univ.image (treeRoot hH)) ∪
    (Finset.univ.image (fun pair : Fin n × Bool => root hH pair.1 pair.2))))

private def localSet : Gate H n m → Finset (Gate H n m)
  | .test x b i _ => {agg hH x b i 0}
  | .aggregate x b d i =>
    insert (.aggregate x b (next d) (quotient i H))
      ((Finset.univ.image (fun e : Fin 8 => .test x b i e)) ∪
       (Finset.univ.image (fun j : Fin H => .aggregate x b (prev d) (lower hH i j))))
  | .tree x d i j =>
    {Gate.tree x (prev d) (quotient i H) j, .tree x (prev d) i (quotient j H)} ∪
      ((Finset.univ.image (fun t : Fin H => .tree x (next d) (lower hH i t) j)) ∪
       (Finset.univ.image (fun t : Fin H => .tree x (next d) i (lower hH j t))))
  | _ => ∅

private def pool (g : Gate H n m) := hubs hH ∪ localSet hH g

private theorem at_output : Gate.output ∈ hubs (n:=n) (m:=m) hH := Finset.mem_insert_self ..
private theorem at_clause (c : Fin m) : Gate.clause c ∈ hubs (n:=n) hH :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
private theorem at_literal (x : Fin n) (b : Bool) : root (m:=m) hH x b ∈ hubs hH :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (x,b)))))
private theorem at_tree (x : Fin n) (ij : Fin (side H) × Fin (side H)) : markerNode (m:=m) x ij 0 ∈ hubs hH := by
  change Gate.tree x 0 (quotient ij.1 (H^3)) (quotient ij.2 (H^3)) ∈ _
  rw [root_index hH,root_index hH]
  exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem (treeRoot hH) (Finset.mem_univ x))))

private theorem tree_x (x : Fin n) (d : Fin 6) (i j : Fin (side H)) :
    let a : Gate H n m := .tree x d.castSucc (quotient i H) j
    let b : Gate H n m := .tree x d.succ i j
    b∈localSet hH a ∧ a∈localSet hH b := by
  have n : next d.castSucc=d.succ := Fin.ext (Nat.mod_eq_of_lt d.succ.isLt)
  have p : prev d.succ=d.castSucc := Fin.ext (by simp [prev,Fin.ofNat,Nat.mod_eq_of_lt (show d.val<7 by omega)])
  obtain ⟨k,sub⟩ := extension hH i
  constructor
  · apply Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,?_⟩)); simp [n,sub]
  · apply Finset.mem_union_left; simp [p]

private theorem tree_y (x : Fin n) (d : Fin 6) (i j : Fin (side H)) :
    let a : Gate H n m := .tree x d.castSucc i (quotient j H)
    let b : Gate H n m := .tree x d.succ i j
    b∈localSet hH a ∧ a∈localSet hH b := by
  have n : next d.castSucc=d.succ := Fin.ext (Nat.mod_eq_of_lt d.succ.isLt)
  have p : prev d.succ=d.castSucc := Fin.ext (by simp [prev,Fin.ofNat,Nat.mod_eq_of_lt (show d.val<7 by omega)])
  obtain ⟨k,sub⟩ := extension hH j
  constructor
  · apply Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,?_⟩)); simp [n,sub]
  · apply Finset.mem_union_left; simp [p]

private theorem downs (x : Fin n) (ij : Fin (side H) × Fin (side H)) (d : Fin 6) :
    markerNode (m:=m) x ij d.succ∈localSet hH (markerNode x ij d.castSucc) ∧
    markerNode (m:=m) x ij d.castSucc∈localSet hH (markerNode x ij d.succ) := by
  have row (e f : ℕ) := tree_x (m:=m) hH x d (quotient ij.1 (H^e)) (quotient ij.2 (H^f))
  have col (e f : ℕ) := tree_y (m:=m) hH x d (quotient ij.1 (H^e)) (quotient ij.2 (H^f))
  simp only [upper] at row col
  fin_cases d
  · exact row 2 3
  · exact col 2 2
  · exact row 1 2
  · exact col 1 1
  · exact row 0 1
  · exact col 0 0

private theorem ordinary {a b : Gate H n m} (arc : Arc hH a b) : b∈pool hH a ∧ a∈pool hH b := by
  cases arc with
  | test x b i e =>
    constructor
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · apply Finset.mem_union_right; apply Finset.mem_insert_of_mem; apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨e,Finset.mem_univ _,by simp [quotient]⟩
  | up x b i d =>
    have ne : next d.castSucc=d.succ := Fin.ext (Nat.mod_eq_of_lt d.succ.isLt)
    have pre : prev d.succ=d.castSucc := Fin.ext (by simp [prev,Fin.ofNat,Nat.mod_eq_of_lt (show d.val<4 by omega)])
    simp only [agg_eq]
    let z := quotient i (H^d.val)
    have par : quotient z H = quotient i (H^d.succ.val) := upper i d.val
    obtain ⟨j,sub⟩ := extension hH z
    constructor
    · apply Finset.mem_union_right; apply Finset.mem_insert.mpr; left
      simp only [ne,Fin.val_castSucc]; rw [←par]
    · apply Finset.mem_union_right; apply Finset.mem_insert_of_mem; apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by simp only [pre,Fin.val_castSucc]; rw [←par,sub]⟩
  | output c => exact ⟨Finset.mem_union_left _ (at_output hH),Finset.mem_union_left _ (at_clause hH c)⟩
  | tree x ij => exact ⟨Finset.mem_union_left _ (at_tree hH x ij),Finset.mem_union_left _ (at_output hH)⟩
  | down x ij d =>
    obtain ⟨h,g⟩ := downs (m:=m) hH x ij d
    exact ⟨Finset.mem_union_right _ h,Finset.mem_union_right _ g⟩

private theorem countHubs : (hubs (m:=m) (n:=n) hH).card ≤ 1+m+3*n := by
  apply (Finset.card_insert_le ..).trans
  have clauses := Finset.card_image_le (s:=Finset.univ) (f:=fun c : Fin m => (Gate.clause c : Gate H n m))
  have roots := Finset.card_image_le (s:=Finset.univ) (f:=fun i : Fin n => (treeRoot hH i : Gate H n m))
  have lits := Finset.card_image_le (s:=Finset.univ) (f:=fun p : Fin n × Bool => (root hH p.1 p.2 : Gate H n m))
  simp only [Finset.card_univ,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool] at clauses roots lits
  apply (Nat.add_le_add_right (Finset.card_union_le ..) 1).trans
  apply (Nat.add_le_add_right (Nat.add_le_add clauses (Finset.card_union_le ..)) 1).trans
  apply (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add roots lits) _) 1).trans
  omega

private theorem countLocal (g : Gate H n m) : (localSet hH g).card ≤ 2*H+9 := by
  classical
  cases g with
  | test => simp [localSet]
  | aggregate x b d i =>
    apply (Finset.card_insert_le ..).trans
    apply (Nat.add_le_add_right (Finset.card_union_le ..) 1).trans
    apply (Nat.add_le_add_right (Nat.add_le_add Finset.card_image_le Finset.card_image_le) 1).trans
    simp; omega
  | tree x d i j =>
    apply (Finset.card_union_le ..).trans
    apply (Nat.add_le_add (Finset.card_insert_le ..) (Finset.card_union_le ..)).trans
    apply (Nat.add_le_add_left (Nat.add_le_add Finset.card_image_le Finset.card_image_le) _).trans
    simp; omega
  | _ => simp [localSet]

/--
---
conclusion: Lax552819.GridAdjacency.neighbors
---
List the global literal, clause, marker-root and output gates separately. An ordinary local gate has at most $2H+9$ candidate neighbors. Its tree children extend one row or column digit, and its parent deletes one such digit. The quotient identities verify that every actual wire is on the list in both directions.
-/
theorem neighbors (F : Formula n m) (g : Gate H n m) : ∃ N : Finset (Gate H n m),
    N.card ≤ 2*H+3*n+m+10 ∧ ∀ v, touch hH F g v → v∈N := by
  refine ⟨pool hH g,(Finset.card_union_le ..).trans ((Nat.add_le_add (countHubs hH) (countLocal hH g)).trans (by omega)),?_⟩
  intro v edge
  rcases edge with forward|back|⟨c,j,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact (ordinary hH forward).1
  · exact (ordinary hH back).2
  · exact Finset.mem_union_left _ (at_clause hH _)
  · exact Finset.mem_union_left _ (at_literal hH _ _)

end Lax552819Proofs.GridAdjacency
