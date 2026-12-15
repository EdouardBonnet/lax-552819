import Lax552819Proofs.Conversion
import Lax552819Proofs.RadiusNumber

/-! Completing a construction once all positive edges have been resolved. -/
namespace Lax552819Proofs.PrefixMerge
open Lax552819 Lax552819.Widths Lax552819.ContractionStages Lax228581.TwinWidth
open Lax185574.PartialGraphs Lax185574.ConstructionSequences Lax185574.ConstructionWidth
open Lax552819Proofs.Conversion
variable {r b d : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : Graph}


omit [DecidableEq V] in
theorem shrink {H : PartialGraph V} (h : Narrow r b H) (a c : ℕ) :
    Narrow r b (merge H a c) := by
  intro v
  let f (i : ℕ) := if i=c then a else i
  change ((f ∘ H.color) '' H.ball r v).ncard ≤ b
  rw [Set.image_comp]
  exact (Set.ncard_image_le (s:=H.color '' H.ball r v) (f:=f)
    ((H.ball r v).toFinite.image _)).trans (h v)

theorem absorb {H : PartialGraph V} (h : Narrow r b H) (x : V) (U : Finset V) :
    ∃ K, Path r b H K ∧ Narrow r b K ∧ K.edge = H.edge ∧ K.nonEdge = H.nonEdge ∧
      ∀ i ∈ U, K.color i = K.color x := by
  induction U using Finset.induction_on with
  | empty => exact ⟨H,.refl,h,rfl,rfl,by simp⟩
  | @insert y S _ ih =>
    obtain ⟨K,path,good,edge,neg,old⟩ := ih
    by_cases eq : K.color x = K.color y
    · exact ⟨K,path,good,edge,neg,by simpa using And.intro eq.symm old⟩
    let J := merge K (K.color x) (K.color y)
    have small : Narrow r b J := shrink good _ _
    refine ⟨J,path.tail ⟨⟨_,_,.inl ⟨eq,rfl⟩⟩,small⟩,small,edge,neg,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|prev
    · simp [J,merge,eq]
    · simp [J,merge,old i prev]

omit [Fintype V] [DecidableEq V] in
theorem one_color {K : PartialGraph V} (x : V) (h : ∀ i, K.color i = K.color x) :
    Narrow r (b+1) K := by
  intro v
  have sub : K.color '' K.ball r v ⊆ {K.color x} := by
    rintro _ ⟨w,_,rfl⟩
    exact h w
  exact (Set.ncard_le_ncard sub).trans (by simp)

theorem finish {H : PartialGraph (Fin G.n)} (path : Path r (b+1) (unresolved Fin.val) H)
    (small : Narrow r (b+1) H) (all : H.edge = G.edges) (neg : H.nonEdge ≤ G.edgesᶜ) :
    optimum (.merge r) G ≤ b+1 := by
  let x : Fin G.n := ⟨0,G.nonempty⟩
  obtain ⟨K,rest,_,e,n,constant⟩ := absorb small x Finset.univ
  have same (v) := constant v (Finset.mem_univ v)
  have correct : K.edge = G.edges := e.trans all
  have non : K.nonEdge ≤ G.edgesᶜ := n ▸ neg
  let J := resolveNeg K (K.color x) (K.color x)
  have last : Path r (b+1) (unresolved Fin.val) J :=
    (path.trans rest).tail ⟨⟨_,_,.inr (.inr rfl)⟩,one_color (K:=J) x same⟩
  have complement : J.nonEdge = G.edgesᶜ := by
    ext a c
    have whole : (between K (K.color x) (K.color x)).Adj a c ↔ a≠c := by
      simp [between,SimpleGraph.fromRel,same a,same c]
    simp only [J,resolveNeg,SimpleGraph.sup_adj,SimpleGraph.sdiff_adj,whole,
      correct,SimpleGraph.compl_adj]
    have imp : K.nonEdge.Adj a c → a≠c ∧ ¬ G.edges.Adj a c := fun h => non h
    tauto
  have init : Narrow r (b+1) (unresolved (Fin.val (n:=G.n))) := by
    intro v
    have sub : (unresolved Fin.val).color '' (unresolved Fin.val).ball r v ⊆ {v.val} := by
      rintro _ ⟨w,⟨walk,_⟩,rfl⟩
      cases walk with
      | nil => rfl
      | cons adj _ => simp [PartialGraph.resolved,unresolved] at adj
    exact (Set.ncard_le_ncard sub).trans (by simp)
  obtain ⟨l,hn,first,endAt,steps,cap⟩ := list_of_path last init
  have complete : IsConstructionSequence G.edges l := by
    refine ⟨hn,first ▸ ⟨rfl,rfl,Fin.val_injective⟩,List.isChain_iff_getElem.mp steps,?_⟩
    rw [endAt]
    exact ⟨fun u v => (same u).trans (same v).symm,correct,complement⟩
  refine (optimum_le_width G (.merge r) ⟨l,complete⟩).trans ?_
  change constructionWidth r l ≤ b+1
  apply csSup_le
  · exact ⟨_,0,List.length_pos_iff.mpr hn,x,rfl⟩
  · rintro _ ⟨i,hi,v,rfl⟩
    exact cap l[i] (List.getElem_mem (h:=hi)) v

theorem project (f : Fin G.n → ℕ) (ok : RadiusFinish.Good G.edges r b (blocks f))
    (H : PartialGraph (Fin G.n))
    (upper : ∀⦃x y⦄, H.resolved.Adj x y → near G.edges f x y) (v : Fin G.n) :
    (f '' H.ball r v).ncard ≤ b := by
  have inj : Set.InjOn (fiber f) (f '' H.ball r v) := by
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ e
    exact sameFiber.mp e
  have sub : fiber f '' (f '' H.ball r v) ⊆
      GroupBalls.ball (RedSupport.red G.edges (blocks f)) (fiber f (f v)) r := by
    rintro _ ⟨_,⟨y,⟨walk,len⟩,rfl⟩,rfl⟩
    obtain ⟨w,h⟩ := project_walk (G:=G) f @upper walk
    exact ⟨w,h.trans len⟩
  exact inj.ncard_image.symm.le.trans ((Set.ncard_le_ncard sub).trans (ok _ (active f v)))

/-- Every pair of blocks containing an edge is mixed or internal. -/
def Exposed (K : SimpleGraph V) (P : Blocks V) :=
  ∀ A ∈ P, ∀ B ∈ P, ∀ x ∈ A, ∀ y ∈ B, K.Adj x y → A=B ∨ ¬ Homogeneous K A B

omit [Fintype V] [DecidableEq V] in
theorem mapped {K : SimpleGraph V} (e : K ≃g G.edges) {P : Blocks V} (h : Exposed K P) :
    Exposed G.edges (P.image (Finset.image e.toEquiv)) := by
  intro _ ha0 _ hb0 _ hx0 _ hy0 adj
  obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp ha0
  obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp hb0
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hx0
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hy0
  rcases h A ha B hb x hx y hy (e.map_rel_iff.mp adj) with eq|bad
  · exact .inl (by rw [eq])
  · exact .inr fun ok => bad ((Lax228581Proofs.Main.homogeneous_image e A B).mp ok)

theorem converted {K : SimpleGraph V} (e : K ≃g G.edges) {P : Blocks V}
    (path : Relation.ReflTransGen (fun S T => Step K d S T ∧ RadiusFinish.Good K r b T)
      (singletonPartition V) P) (h : Exposed K P) : optimum (.merge r) G ≤ b+1 := by
  classical
  let start : PartialGraph (Fin G.n) := unresolved Fin.val
  have init : Narrow r (b+1) start := by
    intro v
    have sub : start.color '' start.ball r v ⊆ {start.color v} := by
      rintro _ ⟨w,⟨walk,_⟩,rfl⟩
      cases walk with
      | nil => rfl
      | cons adj _ => simp [start,PartialGraph.resolved,unresolved] at adj
    exact (Set.ncard_le_ncard sub).trans (by simp)
  have done : ∃ H, Path r (b+1) start H ∧ Narrow r (b+1) H ∧ Stable G.edges H ∧
      blocks H.color = P.image (Finset.image e.toEquiv) := by
    clear h
    induction path with
    | refl =>
      refine ⟨start,.refl,init,initial_stable _,?_⟩
      rw [Lax228581Proofs.Main.image_singletonPartition]
      apply Finset.image_congr
      intro a _
      ext v
      change v ∈ fiber Fin.val a.val ↔ v ∈ {a}
      simp [Fin.ext_iff]
    | @tail U W old step ih =>
      obtain ⟨H,p,_,stable,parts⟩ := ih
      obtain ⟨⟨⟨A,ha,B,hb,ne,eq⟩,_⟩,good⟩ := step
      let F := Finset.image e.toEquiv
      have inj : Function.Injective F := Finset.image_injective e.toEquiv.injective
      have ax : F A ∈ blocks H.color := parts ▸ Finset.mem_image_of_mem F ha
      have by' : F B ∈ blocks H.color := parts ▸ Finset.mem_image_of_mem F hb
      obtain ⟨x,_,ex⟩ := Finset.mem_image.mp ax
      obtain ⟨y,_,ey⟩ := Finset.mem_image.mp by'
      have neq : H.color x ≠ H.color y := fun h =>
        ne (inj (ex.symm.trans ((sameFiber.mpr h).trans ey)))
      let f := join H.color (H.color x) (H.color y)
      have next : blocks f = W.image F := by
        rw [eq,Finset.image_insert,Finset.image_erase inj,Finset.image_erase inj]
        unfold F at *
        rw [Finset.image_union,← ex,← ey,← parts]
        exact merged_blocks _ _ _ neq
      have chk : RadiusFinish.Good G.edges r b (blocks f) := by
        rw [next]
        exact RadiusNumber.transfer e W r b good
      obtain ⟨J,more,stableJ,col⟩ := stage (r:=r) (b:=b) stable x y neq (fun T => project f chk T)
      have narrowJ : Narrow r (b+1) J := by
        intro v
        rw [col]
        refine (project f chk J ?_ v).trans (Nat.le_succ b)
        intro a c edge
        have ok := (stableJ.2 edge.ne).mp edge
        rw [col] at ok
        exact ok
      exact ⟨J,p.trans more,narrowJ,stableJ,col ▸ next⟩
  obtain ⟨H,p,nh,stable,parts⟩ := done
  have exposed : Exposed G.edges (blocks H.color) := by rw [parts]; exact mapped e h
  apply finish p nh _ stable.1.2
  apply le_antisymm stable.1.1
  intro x y adj
  have obs := exposed _ (active H.color x) _ (active H.color y) x (mem_fiber.mpr rfl) y
    (mem_fiber.mpr rfl) adj
  have pair := (stable.2 adj.ne).mpr (obs.imp_left sameFiber.mp)
  exact pair.resolve_right fun en => (stable.1.2 en).2 adj


end Lax552819Proofs.PrefixMerge
