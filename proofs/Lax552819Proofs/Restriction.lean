import Lax552819.ContractionStages
import Lax552819.Padding
import Lax552819Proofs.Conversion
import Mathlib.Tactic

namespace Lax552819Proofs.Restriction

open Lax552819.Widths Lax552819Proofs.Conversion Lax228581.TwinWidth
open Lax185574.PartialGraphs Lax185574.ConstructionSequences Lax185574.ConstructionWidth

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

def Bounded (G : SimpleGraph V) (d : ℕ) (P : Finset (Finset V)) : Prop :=
  ∀ A ∈ P, redDegree G P A ≤ d

def Merges (P Q : Finset (Finset V)) : Prop :=
  ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ Q = insert (A ∪ B) ((P.erase A).erase B)

private abbrev Chain (G : SimpleGraph V) (d : ℕ) := Relation.ReflTransGen
  (fun P Q => Merges P Q ∧ Bounded G d Q)

private theorem singleton_bound (G : SimpleGraph V) (d : ℕ) : Bounded G d (singletonPartition V) := by
  classical
  intro A hA
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hA
  have all (B : Finset V) (hB : B ∈ singletonPartition V) : Homogeneous G {x} B := by
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hB
    by_cases adj : G.Adj x y
    · exact .inl (by simpa using adj)
    · exact .inr (by simpa using adj)
  have e : {B | B ∈ singletonPartition V ∧ B ≠ {x} ∧ ¬Homogeneous G {x} B} = (∅ : Set (Finset V)) :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hb,_,h⟩ => h (all _ hb)
  simp only [redDegree,e,Set.ncard_empty,Nat.zero_le]

open Lax552819.ContractionStages in
theorem of_checked_chain (G:SimpleGraph U) (d:ℕ) (test:Blocks U→Prop) (initial:test (singletonPartition U)) {Q:Blocks U}
    (path:Relation.ReflTransGen (fun S T=>Step G d S T ∧ test T) (singletonPartition U) Q) (one:Q.card≤1):
    ∃s:PartitionSequence G d,∀i≤s.stepCount,test (s.partition i):=by
  have pref {P:Blocks U} (h:Relation.ReflTransGen (fun S T=>Step G d S T ∧ test T) (singletonPartition U) P):
      ∃n:ℕ,∃f:ℕ→Blocks U,f 0=singletonPartition U ∧ f n=P ∧
      (∀i<n,Merges (f i) (f (i+1))) ∧
      ∀i≤n,Bounded G d (f i) ∧ test (f i):=by
    induction h with
    | refl=>
      exact ⟨0,fun _=>_,rfl,rfl,by simp,fun _ _=>⟨singleton_bound _ _,initial⟩⟩
    | @tail A B prev step ih=>
      obtain ⟨n,f,h₀,hn,hs,hb⟩:=ih
      let g:=fun j=>if j=n+1 then B else f j
      refine ⟨n+1,g,by simpa [g] using h₀,by simp [g],?_,?_⟩
      · intro i hi
        by_cases e:i=n
        · subst i;simpa [g,hn,Merges] using step.1.1
        · simpa [g,e,show i≠n+1 by omega] using hs i (by omega)
      · intro i hi
        by_cases e:i=n+1
        · simpa [g,e,Bounded] using And.intro step.1.2 step.2
        · simpa [g,e] using hb i (by omega)
  obtain ⟨n,f,h₀,hn,hs,hb⟩:=pref path
  exact ⟨⟨n,f,h₀,hn ▸ one,hs,fun i hi=>(hb i hi).1⟩,fun i hi=>(hb i hi).2⟩

theorem of_chain {G : SimpleGraph V} {d : ℕ} {P : Finset (Finset V)}
    (path : Chain G d (singletonPartition V) P) (endP : P.card ≤ 1) :
    Nonempty (PartitionSequence G d) := by
  obtain ⟨s,_⟩:=of_checked_chain G d (fun _=>True) trivial
    (Relation.ReflTransGen.mono (fun _ _ step=>⟨step,trivial⟩) _ _ path) endP
  exact ⟨s⟩

private theorem same_blocks {c f : V → ℕ} (eq : ∀ x y, c x = c y ↔ f x = f y) : blocks c = blocks f := by
  apply Finset.image_congr
  intro x _
  ext y
  exact mem_fiber.trans ((eq _ _).trans mem_fiber.symm)

omit [Fintype V] [DecidableEq V] in
private theorem restrict_blocks (e : U ↪ V) (c : V → ℕ) (x y : V) (diff : c x ≠ c y) :
    let old := blocks (c ∘ e)
    let next := blocks (join c (c x) (c y) ∘ e)
    old = next ∨ Merges old next := by
  classical
  let f := c ∘ e
  let j := join c (c x) (c y) ∘ e
  by_cases both : (∃ u, f u = c x) ∧ (∃ v, f v = c y)
  · obtain ⟨⟨u,hu⟩,v,hv⟩ := both
    right
    refine ⟨_,active f u,_,active f v,fun eq => diff (hu.symm.trans ((sameFiber.mp eq).trans hv)),?_⟩
    change blocks j = _
    have same : j = join f (f u) (f v) := by funext z; simp [j,join,f,Function.comp_apply] at hu hv ⊢; rw [hu,hv]
    rw [same]
    exact merged_blocks _ _ _ (by rw [hu,hv]; exact diff)
  · left
    apply same_blocks (c := f) (f := j)
    intro u v
    constructor
    · exact fun h => join_eq h
    · intro h
      change (if f u = c y then c x else f u) = (if f v = c y then c x else f v) at h
      split_ifs at h with hu hv hv
      · exact hu.trans hv.symm
      · exact (both ⟨⟨v,h.symm⟩,u,hu⟩).elim
      · exact (both ⟨⟨u,h⟩,v,hv⟩).elim
      · exact h

private theorem restrict_red {G : SimpleGraph V} (e : U ↪ V) (c : V → ℕ) (u : U) :
    redDegree (G.comap e) (blocks (c ∘ e)) (fiber (c ∘ e) (c (e u))) ≤
      redDegree G (blocks c) (fiber c (c (e u))) := by
  classical
  let f := c ∘ e
  let pull (B : Finset V) := Finset.univ.filter fun x : U => e x ∈ B
  have fp (x : U) : pull (fiber c (c (e x))) = fiber f (f x) := by
    ext y; simp [pull,f]
  let A := fiber c (c (e u))
  let old : Set (Finset V) := {B | B ∈ blocks c ∧ B ≠ A ∧ ¬Homogeneous G A B}
  let next : Set (Finset U) := {B | B ∈ blocks f ∧ B ≠ fiber f (f u) ∧ ¬Homogeneous (G.comap e) (fiber f (f u)) B}
  have sub : next ⊆ pull '' old := by
    rintro B ⟨hB,ne,mixed⟩
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hB
    refine ⟨fiber c (c (e v)),⟨active _ _,fun eq => ne ((fp v).symm.trans ((congrArg pull eq).trans (fp u))),?_⟩,fp v⟩
    have mem {x y : U} (h : x ∈ fiber f (f y)) : e x ∈ fiber c (c (e y)) := mem_fiber.mpr ((mem_fiber (c := f)).mp h)
    rintro (yes | no)
    · exact mixed (.inl fun x hx y hy => yes _ (mem hx) _ (mem hy))
    · exact mixed (.inr fun x hx y hy => no _ (mem hx) _ (mem hy))
  exact (Set.ncard_le_ncard sub).trans Set.ncard_image_le

theorem twin_mono (G S : Graph) (e : Fin S.n ↪ Fin G.n) (induced : S.edges = G.edges.comap e) :
    optimum .twin S ≤ optimum .twin G := by
  classical
  let d := optimum .twin G
  obtain ⟨seq⟩ := optimal_partition G
  have walk (i : ℕ) (hi : i ≤ seq.stepCount) :
      ∃ c : Fin G.n → ℕ, blocks c = seq.partition i ∧ Chain S.edges d (singletonPartition _) (blocks (c ∘ e)) := by
    induction i with
    | zero =>
      have initial {n : ℕ} (f : Fin n → ℕ) (inj : Function.Injective f) : blocks f = singletonPartition _ := by
        apply Finset.image_congr
        intro v _; ext w; simp [inj.eq_iff]
      refine ⟨Fin.val,(initial _ Fin.val_injective).trans seq.starts.symm,?_⟩
      rw [initial _ (Fin.val_injective.comp e.injective)]
    | succ i ih =>
      obtain ⟨c,prev,path⟩ := ih (by omega)
      obtain ⟨A,hA,B,hB,ne,after⟩ := seq.step_merges i (by omega)
      rw [← prev] at hA hB after
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hB
      have diff : c x ≠ c y := ne ∘ sameFiber.mpr
      let f := join c (c x) (c y)
      have next : blocks f = seq.partition (i+1) := (merged_blocks c x y diff).trans after.symm
      refine ⟨f,next,?_⟩
      rcases restrict_blocks e c x y diff with same | step
      · exact same ▸ path
      · apply path.tail
        refine ⟨step,?_⟩
        intro B hB
        obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hB
        rw [induced]
        have red := restrict_red (G := G.edges) e f v
        have active' := active f (e v)
        rw [next] at red active'
        exact red.trans (seq.redDegree_le _ hi active')
  obtain ⟨c,parts,path⟩ := walk seq.stepCount le_rfl
  apply Nat.sInf_le
  apply of_chain path
  apply Finset.card_le_one.mpr
  intro A hA B hB
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hB
  have n := seq.ends
  rw [← parts] at n
  exact sameFiber.mpr ((sameFiber (c := c)).mp (Finset.card_le_one.mp n _ (active c (e x)) _ (active c (e y))))

def restrictPartial (e : U ↪ V) (H : PartialGraph V) : PartialGraph U where
  edge := H.edge.comap e
  nonEdge := H.nonEdge.comap e
  color := H.color ∘ e
  disjoint := SimpleGraph.disjoint_left.mpr fun x y => SimpleGraph.disjoint_left.mp H.disjoint (e x) (e y)

omit [Fintype U] [DecidableEq U] in
theorem partial_ext {H J : PartialGraph U}
    (edge : H.edge = J.edge) (nonEdge : H.nonEdge = J.nonEdge) (col : H.color = J.color) : H = J := by
  cases H; cases J; congr

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] in
theorem restrict_step (e : U ↪ V) {H J : PartialGraph V} (step : IsStep H J) :
    IsStep (restrictPartial e H) (restrictPartial e J) := by
  obtain ⟨P,Q,⟨diff,rfl⟩ | rfl | rfl⟩ := step
  · exact ⟨P,Q,.inl ⟨diff,rfl⟩⟩
  · refine ⟨P,Q,.inr (.inl (partial_ext ?_ rfl rfl))⟩
    ext x y
    simp [restrictPartial,resolvePos,between,SimpleGraph.fromRel,e.injective.eq_iff]
  · refine ⟨P,Q,.inr (.inr (partial_ext rfl ?_ rfl))⟩
    ext x y
    simp [restrictPartial,resolveNeg,between,SimpleGraph.fromRel,e.injective.eq_iff]

theorem merge_mono (G S : Graph) (e : Fin S.n ↪ Fin G.n) (induced : S.edges = G.edges.comap e) :
    optimum (.merge 1) S ≤ optimum (.merge 1) G := by
  classical
  obtain ⟨s,opt⟩ := optimal_construction G 1
  obtain ⟨hn,init,steps,one,edges,no⟩ := s.property
  let l := s.val.map (restrictPartial e)
  have hn' : l ≠ [] := by simpa [l] using hn
  have chain := List.isChain_map_of_isChain (restrictPartial e) (fun _ _ => restrict_step e)
    (List.isChain_iff_getElem.mpr steps)
  have seq : IsConstructionSequence S.edges l := by
    refine ⟨hn',?_,List.isChain_iff_getElem.mp chain,?_⟩
    · simp only [l,List.head_map]
      exact ⟨by simp [restrictPartial,init.1],by simp [restrictPartial,init.2.1],init.2.2.comp e.injective⟩
    · simp only [l,List.getLast_map]
      refine ⟨fun x y => one (e x) (e y),by simp [restrictPartial,edges,induced],?_⟩
      ext x y
      simp [restrictPartial,no,induced,SimpleGraph.compl_adj,e.injective.eq_iff]
  let t : Construction S := ⟨l,seq⟩
  apply (Lax552819.Widths.optimum_le_width S (.merge 1) t).trans
  apply csSup_le
  · exact ⟨_,0,List.length_pos_iff.mpr hn',⟨0,S.nonempty⟩,rfl⟩
  · rintro _ ⟨i,hi,v,rfl⟩
    have hi' : i < s.val.length := by simpa [t,l] using hi
    let H := s.val[i]
    change ((l[i]).color '' (l[i]).ball 1 v).ncard ≤ _
    simp only [l,List.getElem_map]
    have sub : (restrictPartial e H).color '' (restrictPartial e H).ball 1 v ⊆ H.color '' H.ball 1 (e v) := by
      rintro _ ⟨u,hu,rfl⟩
      refine ⟨e u,?_,rfl⟩
      obtain eq | adj := ball_one hu
      · exact eq ▸ ⟨SimpleGraph.Walk.nil,by simp⟩
      · exact ⟨(show H.resolved.Adj (e v) (e u) from adj).toWalk,by simp⟩
    exact (Set.ncard_le_ncard sub ((H.ball 1 (e v)).toFinite.image _)).trans
      ((Lax552819.Widths.state_le_width s 1 i hi' (e v)).trans_eq opt)

end Lax552819Proofs.Restriction
