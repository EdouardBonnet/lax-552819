import Lax552819Proofs.UnionTwin
import Mathlib.Tactic

namespace Lax552819Proofs.DisjointUnion

open Lax552819.Widths Lax552819Proofs.Conversion Lax552819Proofs.Restriction
open Lax185574.PartialGraphs Lax185574.ConstructionSequences Lax185574.ConstructionWidth

variable {V W : Type}

@[simp] private theorem even_ne_odd (x y : ℕ) : 2*x ≠ 2*y+1 := by omega
@[simp] private theorem odd_ne_even (x y : ℕ) : 2*x+1 ≠ 2*y := by omega

def combine (H : PartialGraph V) (J : PartialGraph W) : PartialGraph (V ⊕ W) where
  edge := H.edge ⊕g J.edge
  nonEdge := H.nonEdge ⊕g J.nonEdge
  color := Sum.elim (fun x => 2*H.color x) (fun y => 2*J.color y+1)
  disjoint := by
    apply SimpleGraph.disjoint_left.mpr
    intro x y
    cases x <;> cases y
    · apply SimpleGraph.disjoint_left.mp H.disjoint
    · simp
    · simp
    · apply SimpleGraph.disjoint_left.mp J.disjoint

private theorem left_step {H K : PartialGraph V} (J : PartialGraph W) (s : IsStep H K) :
    IsStep (combine H J) (combine K J) := by
  obtain ⟨P,Q,⟨ne,rfl⟩ | rfl | rfl⟩ := s
  · refine ⟨2*P,2*Q,.inl ⟨by omega,partial_ext rfl rfl ?_⟩⟩
    funext z
    cases z with
    | inl x => by_cases h : H.color x = Q <;> simp [combine,merge,h]
    | inr y => simp [combine,merge]
  · refine ⟨2*P,2*Q,.inr (.inl (partial_ext ?_ rfl rfl))⟩
    ext x y
    cases x <;> cases y <;> simp [combine,resolvePos,between,SimpleGraph.fromRel]
  · refine ⟨2*P,2*Q,.inr (.inr (partial_ext rfl ?_ rfl))⟩
    ext x y
    cases x <;> cases y <;> simp [combine,resolveNeg,between,SimpleGraph.fromRel]

private theorem right_step (H : PartialGraph V) {J K : PartialGraph W} (s : IsStep J K) :
    IsStep (combine H J) (combine H K) := by
  obtain ⟨P,Q,⟨ne,rfl⟩ | rfl | rfl⟩ := s
  · refine ⟨2*P+1,2*Q+1,.inl ⟨by omega,partial_ext rfl rfl ?_⟩⟩
    funext z
    cases z with
    | inl x => simp [combine,merge]
    | inr y => by_cases h : J.color y = Q <;> simp [combine,merge,h]
  · refine ⟨2*P+1,2*Q+1,.inr (.inl (partial_ext ?_ rfl rfl))⟩
    ext x y
    cases x <;> cases y <;> simp [combine,resolvePos,between,SimpleGraph.fromRel]
  · refine ⟨2*P+1,2*Q+1,.inr (.inr (partial_ext rfl ?_ rfl))⟩
    ext x y
    cases x <;> cases y <;> simp [combine,resolveNeg,between,SimpleGraph.fromRel]

private theorem stutter [Fintype V] (H : PartialGraph V) : IsStep H H := by
  let p := Finset.univ.sup H.color + 1
  have absent (v : V) : H.color v ≠ p := by
    have h := Finset.le_sup (f := H.color) (Finset.mem_univ v)
    dsimp [p]; omega
  refine ⟨p,p,.inr (.inl (partial_ext ?_ rfl rfl))⟩
  ext x y; simp [resolvePos,between,SimpleGraph.fromRel,absent]

private theorem combine_initial {H : PartialGraph V} {J : PartialGraph W} (h : IsInitial H) (j : IsInitial J) :
    IsInitial (combine H J) := by
  constructor
  · ext x y; cases x <;> cases y <;> simp [combine,h.1,j.1]
  constructor
  · ext x y; cases x <;> cases y <;> simp [combine,h.2.1,j.2.1]
  · intro x y
    cases x <;> cases y <;> simp [combine,h.2.2.eq_iff,j.2.2.eq_iff]

private theorem combine_ball [Finite V] [Finite W] {d : ℕ} (H : PartialGraph V) (J : PartialGraph W)
    (h : ∀ x, (H.color '' H.ball 1 x).ncard ≤ d) (j : ∀ y, (J.color '' J.ball 1 y).ncard ≤ d) :
    ∀ z, ((combine H J).color '' (combine H J).ball 1 z).ncard ≤ d := by
  rintro (v | v)
  · have sub : (combine H J).color '' (combine H J).ball 1 (.inl v) ⊆
        (fun n : ℕ => 2*n) '' (H.color '' H.ball 1 v) := by
      rintro _ ⟨w,hw,rfl⟩
      obtain eq | adj := ball_one hw
      · subst w; exact ⟨_,⟨v,⟨SimpleGraph.Walk.nil,by simp⟩,rfl⟩,rfl⟩
      · cases w with
        | inl u =>
          have e : H.resolved.Adj v u := adj
          exact ⟨_,⟨u,⟨e.toWalk,by simp⟩,rfl⟩,rfl⟩
        | inr u => simp [PartialGraph.resolved,combine] at adj
    exact (Set.ncard_le_ncard sub (((H.ball 1 v).toFinite.image _).image _)).trans
      ((Set.ncard_image_le (hs := (H.ball 1 v).toFinite.image _)).trans (h v))
  · have sub : (combine H J).color '' (combine H J).ball 1 (.inr v) ⊆
        (fun n : ℕ => 2*n+1) '' (J.color '' J.ball 1 v) := by
      rintro _ ⟨w,hw,rfl⟩
      obtain eq | adj := ball_one hw
      · subst w; exact ⟨_,⟨v,⟨SimpleGraph.Walk.nil,by simp⟩,rfl⟩,rfl⟩
      · cases w with
        | inr u =>
          have e : J.resolved.Adj v u := adj
          exact ⟨_,⟨u,⟨e.toWalk,by simp⟩,rfl⟩,rfl⟩
        | inl u => simp [PartialGraph.resolved,combine] at adj
    exact (Set.ncard_le_ncard sub (((J.ball 1 v).toFinite.image _).image _)).trans
      ((Set.ncard_image_le (hs := (J.ball 1 v).toFinite.image _)).trans (j v))

private theorem one_ball [Finite V] (H : PartialGraph V) {p : ℕ} (single : ∀ v, H.color v = p) (v : V) :
    (H.color '' H.ball 1 v).ncard ≤ 1 := by
  have sub : H.color '' H.ball 1 v ⊆ {p} := by rintro _ ⟨x,_,rfl⟩; exact single x
  exact (Set.ncard_le_ncard sub).trans (by simp)

def start {G : Graph} (s : Construction G) := s.val.head s.property.choose
def finish {G : Graph} (s : Construction G) := s.val.getLast s.property.choose

def joined {G T : Graph} (s : Construction G) (t : Construction T) :=
  merge (combine (finish s) (finish t)) (2*(finish s).color ⟨0,G.nonempty⟩)
    (2*(finish t).color ⟨0,T.nonempty⟩+1)

theorem joined_color {G T : Graph} (s : Construction G) (t : Construction T) (x) :
    (joined s t).color x = 2*(finish s).color ⟨0,G.nonempty⟩ := by
  obtain ⟨_,_,_,oneS,_,_⟩ := s.property
  obtain ⟨_,_,_,oneT,_,_⟩ := t.property
  cases x with
  | inl x => simpa [joined,merge,combine,finish] using oneS x ⟨0,G.nonempty⟩
  | inr y => simp [joined,merge,combine,finish,oneT y ⟨0,T.nonempty⟩]

def finished {G T : Graph} (s : Construction G) (t : Construction T) :=
  resolveNeg (joined s t) (2*(finish s).color ⟨0,G.nonempty⟩) (2*(finish s).color ⟨0,G.nonempty⟩)

def sumStates {G T : Graph} (s : Construction G) (t : Construction T) :=
  (s.val.map fun H => combine H (start t)) ++ (t.val.map fun J => combine (finish s) J) ++
    [joined s t,finished s t]

private theorem sumSeq {G T : Graph} (s : Construction G) (t : Construction T) :
    IsConstructionSequence (G.edges ⊕g T.edges) (sumStates s t) := by
  obtain ⟨hs,initS,stepsS,_,endS,noS⟩ := s.property
  obtain ⟨ht,initT,stepsT,_,endT,noT⟩ := t.property
  let l := s.val.map fun H => combine H (start t)
  let r := t.val.map fun J => combine (finish s) J
  have lne : l ≠ [] := by simpa [l] using hs
  have rne : r ≠ [] := by simpa [r] using ht
  have ls : l.IsChain IsStep := List.isChain_map_of_isChain (fun H => combine H (start t)) (fun _ _ => left_step (start t)) (List.isChain_iff_getElem.mpr stepsS)
  have rs : r.IsChain IsStep := List.isChain_map_of_isChain (combine (finish s)) (fun _ _ => right_step (finish s)) (List.isChain_iff_getElem.mpr stepsT)
  have lr := ls.append rs (by
    simp only [List.getLast?_eq_some_getLast lne,List.head?_eq_some_head rne,l,r,List.getLast_map,List.head_map,
      Option.mem_some_iff]
    rintro _ rfl _ rfl
    exact stutter (combine (finish s) (start t)))
  have js : IsStep (combine (finish s) (finish t)) (joined s t) :=
    ⟨2*(finish s).color ⟨0,G.nonempty⟩,2*(finish t).color ⟨0,T.nonempty⟩+1,.inl ⟨even_ne_odd _ _,rfl⟩⟩
  have fs : IsStep (joined s t) (finished s t) := ⟨_,_,.inr (.inr rfl)⟩
  have lastSteps : [joined s t,finished s t].IsChain IsStep := by simpa using fs
  have chain : (sumStates s t).IsChain IsStep := lr.append lastSteps (by
    simp only [List.getLast?_append_of_ne_nil _ rne,List.getLast?_eq_some_getLast rne,r,List.getLast_map,
      List.head?_cons,Option.mem_some_iff]
    rintro _ rfl _ rfl
    exact js)
  have ne : sumStates s t ≠ [] := by simp [sumStates]
  refine ⟨ne,?_,List.isChain_iff_getElem.mp chain,?_⟩
  · have fst : (sumStates s t).head ne = combine (start s) (start t) := by
      change ((l++r)++_).head _ = _
      have hlr : l ++ r ≠ [] := by simp [lne]
      exact (List.head_append_of_ne_nil hlr).trans ((List.head_append_of_ne_nil lne).trans (by simp [l,start]))
    rw [fst]; exact combine_initial initS initT
  · have final : (sumStates s t).getLast ne = finished s t := by simp [sumStates]
    rw [final]
    refine ⟨fun u v => (joined_color s t u).trans (joined_color s t v).symm,?_,?_⟩
    · change (finish s).edge ⊕g (finish t).edge = _
      simp only [finish,endS,endT]
    · ext x y
      have between_all : (between (joined s t) (2*(finish s).color ⟨0,G.nonempty⟩)
          (2*(finish s).color ⟨0,G.nonempty⟩)).Adj x y ↔ x ≠ y := by
        simp [between,SimpleGraph.fromRel,joined_color]
      simp only [finished,resolveNeg,SimpleGraph.sup_adj,SimpleGraph.sdiff_adj,between_all]
      cases x <;> cases y <;>
        simp [joined,merge,combine,finish,endS,endT,noS,noT,SimpleGraph.compl_adj]

theorem last_nonEdge {G T : Graph} (s : Construction G) (t : Construction T) :
    (finished s t).nonEdge = (G.edges ⊕g T.edges)ᶜ := by
  obtain ⟨_,_,_,_,_,hn⟩ := sumSeq s t
  simpa [sumStates] using hn

def packedStates {G T : Graph} (s : Construction G) (t : Construction T) :=
  (sumStates s t).map (restrictPartial finSumFinEquiv.symm.toEmbedding)

def mergeSequence (G T : Graph) (s : Construction G) (t : Construction T) : Construction (union G T) := by
  refine ⟨packedStates s t,?_⟩
  obtain ⟨hn,init,steps,one,edges,no⟩ := sumSeq s t
  have chain := List.isChain_map_of_isChain (restrictPartial finSumFinEquiv.symm.toEmbedding)
    (fun _ _ => restrict_step _) (List.isChain_iff_getElem.mpr steps)
  refine ⟨by simpa [packedStates] using hn,?_,List.isChain_iff_getElem.mp chain,?_⟩
  · simp only [packedStates,List.head_map]
    exact ⟨by simp [restrictPartial,init.1],by simp [restrictPartial,init.2.1],init.2.2.comp finSumFinEquiv.symm.injective⟩
  · simp only [packedStates,List.getLast_map]
    refine ⟨fun x y => one _ _,by simp [restrictPartial,edges],?_⟩
    ext x y
    simp [restrictPartial,no,SimpleGraph.compl_adj]

theorem merge_bound (G T : Graph) (s : Construction G) (t : Construction T) :
    width (.merge 1) (mergeSequence G T s t) ≤ max (width (.merge 1) s) (width (.merge 1) t) := by
  classical
  let d := max (width (.merge 1) s) (width (.merge 1) t)
  have small {A : Graph} (u : Construction A) (H : PartialGraph (Fin A.n)) (hu : H ∈ u.val) (v) :
      (H.color '' H.ball 1 v).ncard ≤ width (.merge 1) u := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hu
    exact Lax552819.Widths.state_le_width u 1 i hi v
  have pairSmall (H : PartialGraph (Fin G.n)) (J : PartialGraph (Fin T.n))
      (h : H ∈ s.val) (j : J ∈ t.val) := combine_ball (d := d) H J
    (fun v => (small s H h v).trans (le_max_left ..)) (fun v => (small t J j v).trans (le_max_right ..))
  have dpos : 1 ≤ d :=
    (Lax552819.Widths.merge_positive G 1 s).trans_le
      ((Lax552819.Widths.optimum_le_width G (.merge 1) s).trans (le_max_left ..))
  have each (H : PartialGraph (Fin G.n ⊕ Fin T.n)) (h : H ∈ sumStates s t) (v) :
      (H.color '' H.ball 1 v).ncard ≤ d := by
    rcases List.mem_append.mp h with prior | last
    · rcases List.mem_append.mp prior with left | right
      · obtain ⟨K,hK,rfl⟩ := List.mem_map.mp left
        exact pairSmall _ _ hK (List.head_mem _) v
      · obtain ⟨K,hK,rfl⟩ := List.mem_map.mp right
        exact pairSmall _ _ (List.getLast_mem _) hK v
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at last
      rcases last with rfl | rfl
      · exact (one_ball _ (joined_color s t) v).trans dpos
      · exact (one_ball (finished s t) (fun w => joined_color s t w) v : ((finished s t).color '' (finished s t).ball 1 v).ncard ≤ 1).trans dpos
  let u := mergeSequence G T s t
  apply csSup_le
  · exact ⟨_,0,List.length_pos_iff.mpr u.property.choose,⟨0,(union G T).nonempty⟩,rfl⟩
  · rintro _ ⟨i,hi,v,rfl⟩
    change ((packedStates s t)[i].color '' (packedStates s t)[i].ball 1 v).ncard ≤ _
    simp only [packedStates,List.getElem_map]
    let H := (sumStates s t)[i]'(by simpa [u,mergeSequence,packedStates] using hi)
    let e := (finSumFinEquiv (m := G.n) (n := T.n)).symm.toEmbedding
    have sub : (restrictPartial e H).color '' (restrictPartial e H).ball 1 v ⊆ H.color '' H.ball 1 (e v) := by
      rintro _ ⟨w,hw,rfl⟩
      refine ⟨e w,?_,rfl⟩
      obtain eq | adj := ball_one hw
      · exact eq ▸ ⟨SimpleGraph.Walk.nil,by simp⟩
      · exact ⟨(show H.resolved.Adj (e v) (e w) from adj).toWalk,by simp⟩
    exact (Set.ncard_le_ncard sub ((H.ball 1 _).toFinite.image _)).trans (each H (List.getElem_mem _) (e v))

end Lax552819Proofs.DisjointUnion
