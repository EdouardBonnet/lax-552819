import Lax552819.GridCoordinates
import Lax552819Proofs.GridStrips
import Lax552819Proofs.ContractionStages
import Mathlib.Tactic

namespace Lax552819Proofs.GridCoordinates

open Lax552819.GridStrips Lax552819.ContractionStages Lax552819.GridCoordinates Lax552819Proofs.GridStrips

variable {V I B : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [DecidableEq B]
  {G : SimpleGraph V} {H : ℕ} (C : Chart (I:=I) (B:=B) G H) (hH : 0<H)

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq B] in
private theorem keyEq (M : B→Finset I) {u v : V} :
    key C hH M u=key C hH M v ↔ C.label u=C.label v ∧ ∀ i∈M (C.label u), C.digits u i=C.digits v i := by
  constructor
  · intro h
    obtain ⟨tag,pos⟩ := Prod.mk.inj h
    refine ⟨tag,fun i hi => ?_⟩
    have eq := congrFun pos i
    simpa [tag ▸ hi,hi] using eq
  · rintro ⟨tag,pos⟩
    apply Prod.ext tag
    funext i
    by_cases h : i∈M (C.label u)
    · simp [key,h,tag ▸ h,pos i h]
    · simp [key,h,tag ▸ h]

private theorem estimates (S T : B→Finset I) (sd : ∀ b,S b⊆C.mask b) (td : ∀ b,T b⊆C.mask b) (v : V) :
    (mixed G (bag (key C hH S) v) (parts (key C hH T))).ncard ≤
      ∑ b∈C.near (C.label v), H^((T b) \ (S (C.label v))).card := by
  classical
  let A := C.label v
  let free (b : B) := T b \ S A
  let target (b : B) (values : free b → Fin H) : B × (I → Fin H) :=
    (b,fun i => if f : i∈free b then values ⟨i,f⟩ else if i∈T b then C.digits v i else ⟨0,hH⟩)
  let candidates (b : B) := Finset.univ.image (target b)
  let Z := (C.near A).biUnion candidates
  let block (z : B × (I → Fin H)) := Finset.univ.filter (fun w : V => key C hH T w=z)
  have contains {u y : V} (e : G.Adj u y) (same : key C hH S u=key C hH S v) : key C hH T y∈Z := by
    obtain ⟨label,coords⟩ := (keyEq C hH S).mp same
    apply Finset.mem_biUnion.mpr
    refine ⟨C.label y,by simpa only [A,←label] using C.labelAdj _ _ e,Finset.mem_image.mpr ⟨fun i => C.digits y i.val,Finset.mem_univ _,?_⟩⟩
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    by_cases f : i∈free (C.label y)
    · simp [target,f,key,(Finset.mem_sdiff.mp f).1]
    · by_cases hy : i∈T (C.label y)
      · have hv : i∈S (C.label u) := by
          rw [label]; by_contra miss; exact f (Finset.mem_sdiff.mpr ⟨hy,miss⟩)
        have equal := C.matchAdj u y e i (sd _ hv) (td _ hy)
        simp [target,key,f,hy,←coords i hv,equal]
      · simp [target,key,f,hy]
  have bounded : mixed G (bag (key C hH S) v) (parts (key C hH T)) ⊆ (Z.image block : Finset (Finset V)) := by
    intro D hD
    obtain ⟨u,hu,y,hy,adj⟩ := ContractionStages.touches G hD.2
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hD.1
    have keyY := (Finset.mem_filter.mp hy).2
    exact Finset.mem_image.mpr ⟨key C hH T y,contains adj (Finset.mem_filter.mp hu).2,by simp [block,bag,keyY]⟩
  have cap := Set.ncard_le_ncard bounded
  rw [Set.ncard_coe_finset] at cap
  apply (cap.trans Finset.card_image_le).trans
  apply (Finset.card_biUnion_le ..).trans
  apply Finset.sum_le_sum
  intro b _
  apply Finset.card_image_le.trans
  simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  exact le_rfl

/--
---
conclusion: Lax552819.GridCoordinates.step
---
For each incident label, enumerate all assignments of its free digits. Every adjacent old part has a key on that list because the two endpoints agree on their common displayed digits. The new neighbor counts satisfy the same bound. Binary interpolation costs at most twice this count plus 1.
-/
theorem step (P Q : B→Finset I) (p : ∀ b,P b⊆C.mask b) (sub : ∀ b,Q b⊆P b) (d : ℕ)
    (budget : ∀ u, (∑ b∈C.near (C.label u), H^((P b) \ (Q (C.label u))).card) ≤ d) :
    Relation.ReflTransGen (Step G (2*d+1)) (parts (key C hH P)) (parts (key C hH Q)) := by
  classical
  have q (b) := (sub b).trans (p b)
  apply Lax552819.ContractionStages.interpolate _ _ _ _ (partition_parts _) (partition_parts _)
  · rintro A hA; obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hA
    refine ⟨bag (key C hH Q) u,Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩,?_⟩
    intro v hv
    obtain ⟨tag,pos⟩ := (keyEq C hH P).mp (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(keyEq C hH Q).mpr ⟨tag,fun i hi => pos i (sub _ hi)⟩⟩
  · rintro A hA; obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hA
    have lo := (estimates C hH Q P q p u).trans (budget u)
    have hi := estimates C hH Q Q q q u
    have cmp : (∑ b∈C.near (C.label u),H^((Q b) \ (Q (C.label u))).card) ≤
        ∑ b∈C.near (C.label u), H^((P b) \ (Q (C.label u))).card :=
      Finset.sum_le_sum fun b _ => Nat.pow_le_pow_right hH (Finset.card_le_card (Finset.sdiff_subset_sdiff_left _ (sub b)))
    have upper := hi.trans (cmp.trans (budget u))
    omega

private def trim (M : B→Finset I) (R : Finset I) (i : I) (k : ℕ) (b : B) :=
  (M b ∩ R).filter (fun j => j≠i ∨ (M b).card ≤ k)

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq B] in
private theorem free_le (R : Finset I) (i : I) (k : ℕ) (a b : B)
    (nested : C.mask b ⊆ C.mask a ∨ C.mask a ⊆ C.mask b) (one : (C.mask b \ C.mask a).card ≤ 1) :
    (trim C.mask R i (k+1) b \ trim C.mask R i k a).card ≤ 1 := by
  classical
  by_cases ba : C.mask b ⊆ C.mask a
  · apply (Finset.card_le_card (t:={i}) ?_).trans (by simp)
    intro j hj
    obtain ⟨yes,no⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨mem,_⟩ := Finset.mem_filter.mp yes
    obtain ⟨hb,hr⟩ := Finset.mem_inter.mp mem
    apply Finset.mem_singleton.mpr
    by_contra ne
    exact no (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨ba hb,hr⟩,.inl ne⟩)
  · have ab := nested.resolve_left ba
    have bigger := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨ab,fun eq => ba (eq ▸ Finset.Subset.refl _)⟩)
    apply (Finset.card_le_card ?_).trans one
    intro j hj
    obtain ⟨yes,no⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨mem,when⟩ := Finset.mem_filter.mp yes
    obtain ⟨hb,hr⟩ := Finset.mem_inter.mp mem
    refine Finset.mem_sdiff.mpr ⟨hb,fun ha => no (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨ha,hr⟩,?_⟩)⟩
    exact when.imp_right fun small => by omega

/--
---
conclusion: Lax552819.GridCoordinates.collapse
---
Erase one digit across all labels, handling the labels with more coordinates first. If the neighbor mask is contained in the current mask, only the digit being erased can be free. In the strictly larger case a common digit is erased first at the neighbor, leaving only the original mask difference free. Thus a nonempty label contributes at most $H$ parts and an empty label at most 1 throughout every binary interpolation.
-/
theorem collapse (d : ℕ)
    (nested : ∀ a, ∀ b∈C.near a, C.mask b ⊆ C.mask a ∨ C.mask a ⊆ C.mask b)
    (one : ∀ a, ∀ b∈C.near a, (C.mask b \ C.mask a).card ≤ 1)
    (budget : ∀ a, (∑ b∈C.near a, if (C.mask b).Nonempty then H else 1) ≤ d) :
    Relation.ReflTransGen (Step G (2*d+1)) (parts (key C hH C.mask)) (parts C.label) := by
  classical
  let Walk (A B : Blocks V) := Relation.ReflTransGen (Step G (2*d+1)) A B
  let current (R : Finset I) := parts (key C hH fun b => C.mask b ∩ R)
  have eraseOne (R : Finset I) (i : I) : Walk (current R) (current (R.erase i)) := by
    let pos (k : ℕ) := parts (key C hH (trim C.mask R i k))
    have run (k : ℕ) : Walk (pos k) (pos 0) := by
      induction k with
      | zero => exact .refl
      | succ k ih =>
        apply Relation.ReflTransGen.trans _ ih
        apply Lax552819.GridCoordinates.step C hH (trim C.mask R i (k+1)) (trim C.mask R i k) _ _ d
        · intro u
          apply (Finset.sum_le_sum ?_).trans (budget (C.label u))
          intro b hb
          by_cases haveMask : (C.mask b).Nonempty
          · simp only [haveMask,if_true]
            simpa only [pow_one] using Nat.pow_le_pow_right hH (free_le C R i k (C.label u) b
              (nested _ _ hb) (one _ _ hb))
          · rw [Finset.not_nonempty_iff_eq_empty] at haveMask
            simp [trim,haveMask]
        · intro b j hj; exact (Finset.mem_inter.mp (Finset.mem_filter.mp hj).1).1
        · intro b j hj
          obtain ⟨inBoth,when⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨inBoth,when.imp_right Nat.le_succ_of_le⟩
    have first : trim C.mask R i (Fintype.card I) = fun b => C.mask b ∩ R := by
      funext b; ext j
      simp [trim,Finset.card_le_univ]
    have last : trim C.mask R i 0 = fun b => C.mask b ∩ R.erase i := by
      funext b; ext j
      by_cases ne : j=i
      · subst j; by_cases h : i∈C.mask b
        · have count : 0 < (C.mask b).card := Finset.card_pos.mpr ⟨i,h⟩
          simp [trim,h,Nat.ne_of_gt count]
        · simp [trim,h]
      · simp [trim,ne]
    have full := run (Fintype.card I)
    dsimp only [pos] at full
    rw [first,last] at full
    exact full
  have drain (R : Finset I) : Walk (current R) (current ∅) := by
    induction R using Finset.induction_on with
    | empty => exact .refl
    | insert i R hi ih =>
      have head := eraseOne (insert i R) i
      rw [Finset.erase_insert hi] at head
      exact head.trans ih
  have done := drain Finset.univ
  have start : current Finset.univ = parts (key C hH C.mask) := by simp [current]
  have finish : current ∅ = parts C.label := by
    unfold current parts
    congr 1
    funext u; ext v
    simp [bag,key]
  rw [start,finish] at done
  exact done

end Lax552819Proofs.GridCoordinates
