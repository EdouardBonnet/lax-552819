import Lax552819.CertificateConversion
import Lax552819Proofs.Conversion
import Mathlib.Tactic

namespace Lax552819Proofs.CertificateConversion.Canonical
open Lax552819.Widths Lax228581.TwinWidth Lax185574.PartialGraphs
open Lax185574.ConstructionSequences Lax185574.ConstructionWidth Lax552819Proofs.Conversion

variable {n : ℕ}
def ix (a b : Fin n) := a.val*n+b.val
def samePair (c : Fin n → ℕ) (a b x y : Fin n) :=
  (c x=c a ∧ c y=c b) ∨ (c y=c a ∧ c x=c b)
def seen (c : Fin n → ℕ) (k : ℕ) (x y : Fin n) :=
  ∃ a b : Fin n, ix a b<k ∧ samePair c a b x y

theorem ix_inj {a b p q : Fin n} (e : ix a b=ix p q) : a=p ∧ b=q := by
  have first (u v : Fin n) : ix u v / n = u.val := by
    rw [ix,Nat.mul_comm u.val n,Nat.mul_add_div (Nat.zero_lt_of_lt v.isLt),Nat.div_eq_of_lt v.isLt,Nat.add_zero]
  have last (u v : Fin n) : ix u v % n = v.val := by simp [ix,Nat.mod_eq_of_lt v.isLt]
  exact ⟨Fin.ext ((first a b).symm.trans ((congrArg (· / n) e).trans (first p q))),
    Fin.ext ((last a b).symm.trans ((congrArg (· % n) e).trans (last p q)))⟩

theorem seen_step (c : Fin n → ℕ) (a b x y : Fin n) :
    seen c (ix a b+1) x y ↔ seen c (ix a b) x y ∨ samePair c a b x y := by
  constructor
  · rintro ⟨p,q,h,matchPQ⟩
    by_cases small : ix p q < ix a b
    · exact .inl ⟨p,q,small,matchPQ⟩
    · obtain ⟨rfl,rfl⟩ := ix_inj (show ix p q=ix a b by omega)
      exact .inr matchPQ
  · rintro (⟨p,q,h,mat⟩|mat)
    · exact ⟨p,q,by omega,mat⟩
    · exact ⟨a,b,by omega,mat⟩

theorem all_seen (c : Fin n → ℕ) (x y : Fin n) : seen c (n*n) x y := by
  refine ⟨x,y,?_,.inl ⟨rfl,rfl⟩⟩
  exact (Nat.add_lt_add_left y.isLt (x.val*n)).trans_le (by
    rw [←Nat.succ_mul];exact Nat.mul_le_mul_right n x.isLt)

def mask (G : SimpleGraph (Fin n)) (c f : Fin n → ℕ) (k : ℕ) (x y : Fin n) :=
  near G c x y ∨ near G f x y ∧ seen c k x y

theorem mask_symm {G : SimpleGraph (Fin n)} {c f : Fin n → ℕ} {k : ℕ} {x y : Fin n}
    (h : mask G c f k x y) : mask G c f k y x := by
  rcases h with old|⟨new,a,b,lt,m⟩
  · exact .inl (near_symm old)
  · exact .inr ⟨near_symm new,a,b,lt,m.elim Or.inr Or.inl⟩

def state (G : SimpleGraph (Fin n)) (c f : Fin n → ℕ) (k : ℕ) : PartialGraph (Fin n) where
  color := c
  edge := {
    Adj x y := G.Adj x y ∧ mask G c f k x y
    symm := ⟨fun _ _ h => ⟨h.1.symm,mask_symm h.2⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  nonEdge := {
    Adj x y := Gᶜ.Adj x y ∧ mask G c f k x y
    symm := ⟨fun _ _ h => ⟨h.1.symm,mask_symm h.2⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  disjoint := by
    apply disjoint_iff_inf_le.mpr
    intro x y both
    exact (both.2.1.2 both.1.1).elim

theorem state_resolved (G : SimpleGraph (Fin n)) (c f : Fin n→ℕ) (k : ℕ) (x y : Fin n) :
    (state G c f k).resolved.Adj x y ↔ x≠y ∧ mask G c f k x y := by
  change (G.Adj x y ∧ _) ∨ (Gᶜ.Adj x y ∧ _) ↔ _
  constructor
  · rintro (⟨e,h⟩|⟨e,h⟩) <;> exact ⟨e.ne,h⟩
  · rintro ⟨d,h⟩
    by_cases e : G.Adj x y
    · exact .inl ⟨e,h⟩
    · exact .inr ⟨⟨d,e⟩,h⟩

theorem match_near {G : SimpleGraph (Fin n)} {c f : Fin n→ℕ}
    (coarse : ∀ ⦃x y⦄, c x=c y → f x=f y) {x y a b : Fin n} (mat : samePair c a b x y) :
    near G f x y ↔ near G f a b := by
  rcases mat with ⟨h,l⟩|⟨l,h⟩
  · exact near_congr (coarse h) (coarse l)
  · exact (Iff.intro near_symm near_symm).trans (near_congr (coarse l) (coarse h))

theorem mask_step (G : SimpleGraph (Fin n)) (c f : Fin n→ℕ)
    (coarse : ∀ ⦃x y⦄, c x=c y → f x=f y) (a b x y : Fin n) :
    mask G c f (ix a b+1) x y ↔
      mask G c f (ix a b) x y ∨ (near G f a b ∧ samePair c a b x y) := by
  simp only [mask,seen_step]
  constructor
  · rintro (h|⟨h,z|z⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨h,z⟩)
    · exact .inr ⟨(match_near @coarse z).mp h,z⟩
  · rintro ((h|⟨h,s⟩)|⟨h,z⟩)
    · exact .inl h
    · exact .inr ⟨h,.inl s⟩
    · exact .inr ⟨(match_near @coarse z).mpr h,.inr z⟩

theorem state_ext {A B : PartialGraph (Fin n)} (color : A.color=B.color)
    (e : ∀ x y,A.edge.Adj x y ↔ B.edge.Adj x y)
    (z : ∀ x y,A.nonEdge.Adj x y ↔ B.nonEdge.Adj x y) : A=B := by
  have edges : A.edge=B.edge := by ext x y;exact e x y
  have nonedges : A.nonEdge=B.nonEdge := by ext x y;exact z x y
  cases A;cases B;congr

private theorem idle (H : PartialGraph (Fin n)) : IsStep H H := by
  classical
  let u := (Finset.univ.image H.color).sup id + 1
  have absent (x : Fin n) : H.color x≠u := by
    have h := Finset.le_sup (f:=id) (Finset.mem_image_of_mem H.color (Finset.mem_univ x))
    change H.color x≤(Finset.univ.image H.color).sup id at h
    dsimp [u];omega
  refine ⟨u,u,.inr (.inl (state_ext rfl ?_ (fun _ _=>Iff.rfl)))⟩
  intro x y
  simp [resolvePos,between,SimpleGraph.fromRel,absent]

private theorem between_iff (G : SimpleGraph (Fin n)) (c f : Fin n→ℕ) (k : ℕ) (a b x y : Fin n) :
    (between (state G c f k) (c a) (c b)).Adj x y ↔ x≠y ∧ samePair c a b x y := Iff.rfl

theorem paint_step (G : SimpleGraph (Fin n)) (c f : Fin n→ℕ)
    (coarse : ∀ ⦃x y⦄, c x=c y → f x=f y) (a b : Fin n) :
    IsStep (state G c f (ix a b)) (state G c f (ix a b+1)) := by
  classical
  let H := state G c f (ix a b)
  let J := state G c f (ix a b+1)
  have masks := mask_step G c f @coarse a b
  by_cases stable : ¬ near G f a b ∨ near G c a b
  · have eq (x y : Fin n) : mask G c f (ix a b+1) x y ↔ mask G c f (ix a b) x y := by
      rw [masks];refine or_iff_left_of_imp ?_
      rintro ⟨need,mat⟩
      rcases stable with h|h
      · exact (h need).elim
      · exact .inl ((match_near (fun ⦃_ _⦄ e=>e) mat).mpr h)
    have same : J=H := state_ext rfl (fun x y => and_congr_right' (eq x y)) (fun x y => and_congr_right' (eq x y))
    change IsStep H J
    rw [same]; exact idle H
  · push Not at stable
    have hom : Homogeneous G (fiber c (c a)) (fiber c (c b)) := by
      by_contra bad;exact stable.2 (.inr bad)
    have update (x y : Fin n) : mask G c f (ix a b+1) x y ↔ mask G c f (ix a b) x y ∨ samePair c a b x y := by
      simp only [masks,stable.1,true_and]
    rcases hom with yes|no
    · have bit (x y : Fin n) (h : samePair c a b x y) : G.Adj x y := by
        rcases h with ⟨e,j⟩|⟨e,j⟩
        · exact yes x (mem_fiber.mpr e) y (mem_fiber.mpr j)
        · exact (yes y (mem_fiber.mpr e) x (mem_fiber.mpr j)).symm
      refine ⟨c a,c b,.inr (.inl (state_ext rfl ?_ ?_))⟩ <;> intro x y
      · change (G.Adj x y ∧ _) ↔ (G.Adj x y ∧ _) ∨ ((between _ _ _).Adj x y ∧ ¬(Gᶜ.Adj x y ∧ _))
        rw [update,between_iff]
        have hb := bit x y
        have ne : G.Adj x y → x≠y := fun e=>e.ne
        simp only [SimpleGraph.compl_adj]
        tauto
      · change (Gᶜ.Adj x y ∧ _) ↔ (Gᶜ.Adj x y ∧ _)
        rw [update]
        have hb := bit x y
        simp only [SimpleGraph.compl_adj];tauto
    · have bit (x y : Fin n) (h : samePair c a b x y) : ¬G.Adj x y := by
        rcases h with ⟨e,j⟩|⟨e,j⟩
        · exact no x (mem_fiber.mpr e) y (mem_fiber.mpr j)
        · exact fun adj=>no y (mem_fiber.mpr e) x (mem_fiber.mpr j) adj.symm
      refine ⟨c a,c b,.inr (.inr (state_ext rfl ?_ ?_))⟩ <;> intro x y
      · change (G.Adj x y ∧ _) ↔ (G.Adj x y ∧ _)
        rw [update]; have hb := bit x y; tauto
      · change (Gᶜ.Adj x y ∧ _) ↔ (Gᶜ.Adj x y ∧ _) ∨ ((between _ _ _).Adj x y ∧ ¬(G.Adj x y ∧ _))
        rw [update,between_iff]
        have hb := bit x y
        simp only [SimpleGraph.compl_adj];tauto

variable {G : Graph} {d : ℕ} (s : PartitionSequence G.edges d)

/-- Number the initial parts by their vertices and keep one existing name at every merger. -/
structure Track (s : PartitionSequence G.edges d) where
  colors : ℕ → Fin G.n → ℕ
  start : colors 0 = Fin.val
  atParts : ∀ i≤s.stepCount,blocks (colors i)=s.partition i
  atMerge : ∀ i<s.stepCount,∃ x y, colors i x ≠ colors i y ∧
    colors (i+1) = join (colors i) (colors i x) (colors i y)

theorem track_exists : Nonempty (Track s) := by
  classical
  have existsThrough (t : ℕ) (ht : t≤s.stepCount) :
      ∃ c : ℕ→Fin G.n→ℕ, c 0=Fin.val ∧ (∀i≤t,blocks (c i)=s.partition i) ∧
        ∀ i<t,∃ x y,c i x≠c i y ∧ c (i+1)=join (c i) (c i x) (c i y) := by
    induction t with
    | zero =>
      refine ⟨fun _=>Fin.val,rfl,?_,by omega⟩
      intro i hi
      obtain rfl : i=0 := by omega
      rw [s.starts]
      apply Finset.image_congr
      intro a _
      ext v
      change (v ∈ fiber Fin.val a.val) ↔ v ∈ {a}
      simp [Fin.ext_iff]
    | succ t ih =>
      obtain ⟨c,c0,parts,merges⟩:=ih (by omega)
      obtain ⟨A,hA,B,hB,ne,after⟩:=s.step_merges t (by omega)
      rw [←parts t le_rfl] at hA hB after
      obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hA
      obtain ⟨y,_,rfl⟩:=Finset.mem_image.mp hB
      have diff : c t x≠c t y := ne ∘ sameFiber.mpr
      let f:=join (c t) (c t x) (c t y)
      let c' (i : ℕ) := if i=t+1 then f else c i
      have old (i : ℕ) (hi : i≤t) : c' i=c i := if_neg (by omega)
      have new : c' (t+1)=f := if_pos rfl
      refine ⟨c',(old 0 (by omega)).trans c0,?_,?_⟩
      · intro i le
        by_cases earlier : i≤t
        · rw [old i earlier];exact parts i earlier
        · obtain rfl : i=t+1 := by omega
          rw [new];exact (merged_blocks (c t) x y diff).trans after.symm
      · intro i le
        by_cases earlier : i<t
        · rw [old i (by omega),old (i+1) (by omega)]
          exact merges i earlier
        · obtain rfl : i=t := by omega
          rw [new,old _ le_rfl];exact ⟨x,y,diff,rfl⟩
  obtain ⟨c,c0,p,j⟩ := existsThrough s.stepCount le_rfl
  exact ⟨⟨c,c0,p,j⟩⟩

def slots (n : ℕ) := n*n+1
def length (s : PartitionSequence G.edges d) := s.stepCount*slots G.n+1

def stamp (C : Track s) (i k : ℕ) := state G.edges (C.colors i) (C.colors (i+1)) k

def row (C : Track s) (t : ℕ) := stamp s C (t/slots G.n) (t%slots G.n)

def rows (C : Track s) : List (PartialGraph (Fin G.n)) := List.ofFn fun t : Fin (length s) => row s C t.val

theorem get_row (C : Track s) (j : ℕ) (hj : j<(rows s C).length) : (rows s C)[j]=row s C j := by
  simp [rows]

private theorem final_mask {n : ℕ} (G : SimpleGraph (Fin n)) (c f : Fin n→ℕ)
    (coarse : ∀ ⦃x y⦄, c x=c y → f x=f y) (x y : Fin n) :
    mask G c f (n*n) x y ↔ near G f x y := by
  simp only [mask,all_seen,and_true];exact or_iff_right_of_imp (near_mono @coarse)

private theorem initial_mask {n : ℕ} (G : SimpleGraph (Fin n)) (c f : Fin n→ℕ) (x y : Fin n) :
    mask G c f 0 x y ↔ near G c x y := by simp [mask,seen]

private theorem swap (C : Track s) (i : ℕ) (hi : i<s.stepCount) :
    IsStep (stamp s C i (G.n*G.n)) (stamp s C (i+1) 0) := by
  obtain ⟨a,b,diff,joins⟩:=C.atMerge i hi
  have coarse ⦃x y⦄ (h : C.colors i x=C.colors i y) : C.colors (i+1) x=C.colors (i+1) y := by
    rw [joins];exact join_eq h
  refine ⟨C.colors i a,C.colors i b,.inl ⟨diff,state_ext joins ?_ ?_⟩⟩ <;> intro x y <;>
    change (_ ∧ mask _ _ _ 0 _ _) ↔ (_ ∧ mask _ _ _ (G.n*G.n) _ _) <;>
    rw [initial_mask,final_mask _ _ _ @coarse]

theorem rows_chain (C : Track s) (t : ℕ) (ht : t+1<(rows s C).length) :
    IsStep (rows s C)[t] (rows s C)[t+1] := by
  rw [get_row,get_row]
  have pos := G.nonempty
  have wide : 0<slots G.n := by unfold slots;omega
  have before : t<s.stepCount * slots G.n := by simpa [rows,length] using ht
  let i := t / slots G.n
  let k := t % slots G.n
  have full : i<s.stepCount := (Nat.div_lt_iff_lt_mul wide).mpr before
  have val : t=k+slots G.n*i := (Nat.mod_add_div t (slots G.n)).symm
  have km : k<slots G.n := Nat.mod_lt _ wide
  have convert (j h : ℕ) (eq : t+1=h+slots G.n*j) (small : h<slots G.n) :
      row s C (t+1)=stamp s C j h := by
    rw [row,eq,Nat.add_mul_div_left _ _ wide,Nat.div_eq_of_lt small,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  change IsStep (stamp s C i k) (row s C (t+1))
  by_cases last : k+1=slots G.n
  · have eq : t+1=0+slots G.n*(i+1) := by rw [Nat.mul_succ];omega
    rw [convert (i+1) 0 eq wide]
    have endK : k=G.n*G.n := by unfold slots at last;omega
    rw [endK];exact swap s C i full
  · have next : k+1<slots G.n := by omega
    rw [convert i (k+1) (by omega) next]
    let a : Fin G.n := ⟨k/G.n,(Nat.div_lt_iff_lt_mul pos).mpr (by dsimp [slots] at next;omega)⟩
    let b : Fin G.n := ⟨k%G.n,Nat.mod_lt _ pos⟩
    have ab : ix a b = k := by
      change k/G.n*G.n+k%G.n=k
      rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
    obtain ⟨u,v,_,joins⟩:=C.atMerge i full
    have coarse ⦃x y⦄ (h : C.colors i x=C.colors i y) : C.colors (i+1) x=C.colors (i+1) y := by
      rw [joins];exact join_eq h
    simpa [stamp,ab] using paint_step G.edges (C.colors i) (C.colors (i+1)) @coarse a b

private theorem start_empty (C : Track s) : IsInitial (row s C 0) := by
  have eq : row s C 0=unresolved Fin.val := by
    change stamp s C (0/slots G.n) (0%slots G.n)=unresolved Fin.val
    simp only [Nat.zero_div,Nat.zero_mod,stamp,C.start]
    refine state_ext (B:=unresolved Fin.val) rfl ?_ ?_ <;> intro x y
    all_goals
      change (_ ∧ mask G.edges Fin.val _ 0 x y) ↔ False
      rw [initial_mask]
      apply iff_false_intro
      intro h
      have ne : x≠y := h.1.ne
      exact initial_separate G.edges ne h.2
  rw [eq];exact ⟨rfl,rfl,Fin.val_injective⟩

private theorem end_row (C : Track s) :
    row s C (s.stepCount*slots G.n)=stamp s C s.stepCount 0 := by
  simp [row,slots]

theorem valid (C : Track s) : IsConstructionSequence G.edges (rows s C) := by
  classical
  have len : (rows s C).length=length s := by simp [rows]
  have hn : rows s C≠[] := List.length_pos_iff.mp (len ▸ (by unfold length;omega))
  refine ⟨hn,?_,rows_chain s C,?_⟩
  · rw [List.head_eq_getElem, get_row];exact start_empty s C
  · have final : (rows s C).getLast hn=stamp s C s.stepCount 0 := by
      rw [List.getLast_eq_getElem,get_row,len,length,Nat.add_sub_cancel,end_row]
    rw [final]
    have one (u v : Fin G.n) : C.colors s.stepCount u=C.colors s.stepCount v := by
      have cap:=s.ends
      rw [←C.atParts _ le_rfl] at cap
      exact sameFiber.mp (Finset.card_le_one.mp cap _ (active _ u) _ (active _ v))
    refine ⟨one,?_,?_⟩ <;> ext x y <;>
      change (_ ∧ mask G.edges _ _ 0 x y) ↔ _ <;> rw [initial_mask] <;> exact and_iff_left (.inl (one x y))

theorem row_bound (C : Track s) {r B : ℕ} (cap : RedBallBound s r B) (t : ℕ) (ht : t<length s) :
    Narrow r (B+1) (row s C t) := by
  let n := G.n
  let D := slots n
  let i := t / D
  let k := t % D
  have size : 0<D := by dsimp [D,slots];omega
  change t<s.stepCount*D+1 at ht
  by_cases last : t=s.stepCount*D
  · subst t
    change Narrow _ _ (row s C (s.stepCount*slots G.n))
    rw [end_row]
    intro v
    apply (projected s cap le_rfl (C.colors s.stepCount) (C.atParts _ le_rfl) _ ?_ v).trans (Nat.le_succ B)
    intro x y h
    have z := (state_resolved _ _ _ 0 x y).mp h
    exact (initial_mask ..).mp z.2
  · have hd : i<s.stepCount := (Nat.div_lt_iff_lt_mul size).mpr (by omega)
    obtain ⟨a,b,_ne,joins⟩:=C.atMerge i hd
    have co ⦃x y⦄ (h : C.colors i x=C.colors i y) : C.colors (i+1) x=C.colors (i+1) y := by
      rw [joins];exact join_eq h
    let H := stamp s C i k
    have bound (v : Fin G.n) : (C.colors (i+1) '' H.ball r v).ncard ≤ B := by
      apply projected s cap hd _ (C.atParts (i+1) hd) H ?_ v
      intro x y h
      rcases ((state_resolved _ _ _ k x y).mp h).2 with old|⟨new,_⟩
      · exact near_mono @co old
      · exact new
    change Narrow _ _ H
    apply pre_bound (c:=C.colors i) (P:=C.colors i a) (Q:=C.colors i b) rfl
    simpa only [←joins] using bound

theorem width_bound (C : Track s) {r B : ℕ} (cap : RedBallBound s r B) :
    constructionWidth r (rows s C) ≤ B+1 := by
  have len : (rows s C).length=length s := by simp [rows]
  apply csSup_le
  · exact ⟨_,0,by rw [len];unfold length;omega,⟨0,G.nonempty⟩,rfl⟩
  · rintro _ ⟨i,hi,v,rfl⟩
    rw [get_row]
    exact row_bound s C cap i (len ▸ hi) v


/--
---
conclusion: Lax552819.CertificateConversion.sequence
---
Give each original merge $n^2$ ordered-pair resolutions followed by 1 merger. At a resolution, the mask records which old pairs are already resolved and which new color pairs have been visited. Every resolved walk projects into the new red graph. Only the merged color can contribute 2 old colors to its ball.
-/
theorem sequence {G : Graph} {d : ℕ} (s : PartitionSequence G.edges d) :
    ∃ h : Construction G, h.val.length=s.stepCount*(G.n*G.n+1)+1 ∧
      ∀ r B, RedBallBound s r B → constructionWidth r h.val≤B+1 := by
  obtain ⟨C⟩ := track_exists s
  exact ⟨⟨rows s C,valid s C⟩,by simp [rows,length,slots],fun _ _ h=>width_bound s C h⟩

end Lax552819Proofs.CertificateConversion.Canonical
