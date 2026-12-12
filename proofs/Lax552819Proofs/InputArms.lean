import Lax552819.InputArms
import Lax552819Proofs.RestorationBalls
import Lax552819Proofs.RadiusFinish.Counts

namespace Lax552819Proofs.InputArms
open Lax552819 GroupBalls RestorationBalls

variable {C E U:Type} {L:ℕ}
variable (G:SimpleGraph C) (s t:E→C) (K:SimpleGraph (Vertex C E L))
variable (edges:∀a b,K.Adj a b→edge G s t a b)
def special (major:C→Prop):Vertex C E L→Prop
  | .inl h=>major h
  | .inr _=>False

theorem noEscape {u v:C} (isolated:∀w,¬G.Adj u w) (path:G.Walk u v):u=v:=by
  cases path with | nil=>rfl | cons e _=>exact False.elim (isolated _ e)

include edges in
theorem apart (major:C→Prop) (isolated:∀h,major h→∀v,¬G.Adj h v) (r:ℕ) (space:2*r<L)
    (a b:Vertex C E L) (first:special major a) (last:special major b) (within:b∈ball K a (2*r)):a=b:=by
  cases a with | inr=>contradiction | inl a=>
    cases b with | inr=>contradiction | inl b=>
      obtain ⟨w,length⟩:=within
      have loc:=RestorationBalls.locate G s t K edges space w.reverse a rfl (by simpa using length)
      obtain ⟨route,_⟩:=loc
      exact congrArg Sum.inl (noEscape G (isolated a first) route)

include edges in
theorem alongArm (major:C→Prop) (e:E) (tip:Fin L) (endAt:tip.val+1=L) (attached:major (t e)) (r:ℕ) (space:r+1<L)
    {u v:Vertex C E L} (walk:(ordinary K (special major)).Walk u v) (root:v=.inr (e,tip)) (length:walk.length≤r):
    ∃j:Fin L,u=.inr (e,j) ∧ tip.val≤ j.val+walk.length:=by
  induction walk with
  | nil=>exact ⟨tip,root,by simp⟩
  | @cons u v w adj path ih=>
    have shorter:path.length≤r:=by change path.length+1≤r at length;omega
    obtain ⟨j,rfl,near⟩:=ih root shorter
    have hit:=edges u _ adj.1
    cases u with
    | inl c=>
      rcases hit with ⟨_,lo⟩|⟨hc,hi⟩
      · omega
      · exact False.elim (adj.2.1 (hc.symm ▸ attached))
    | inr a=>
      obtain ⟨f,i⟩:=a
      obtain ⟨rfl,front,back⟩:=hit
      exact ⟨i,rfl,by change tip.val≤ i.val+(path.length+1);omega⟩

include edges in
theorem endNeighborhood (major:C→Prop) (e:E) (tip:Fin L) (endAt:tip.val+1=L) (attached:major (t e)) (r:ℕ)
    (space:r+1<L) (v:Vertex C E L) (mem:v∈ball (ordinary K (special major)) (.inr (e,tip)) r):
    ∃j:Fin L,v=.inr (e,j) ∧ tip.val≤ j.val+r:=by
  obtain ⟨walk,within⟩:=mem
  obtain ⟨j,eq,length⟩:=alongArm G s t K edges major e tip endAt attached r space walk.reverse rfl (by simpa using within)
  rw [SimpleGraph.Walk.length_reverse] at length
  exact ⟨j,eq,by omega⟩

section Counts
variable [Fintype C] [Fintype E] [DecidableEq C] [DecidableEq E] [DecidableEq U]

theorem walkIndices (j:Fin L):∃S:Finset (Fin L),S.card≤3 ∧ ∀i:Fin L,i.val≤ j.val+1→j.val≤ i.val+1→i∈S:=by
  let S:=RadiusLabels.indices L 1 j.val
  refine ⟨S,RadiusLabels.indexSize _ _ _,?_⟩
  intro i h k;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,RadiusLabels.inside ⟨k,h⟩⟩

include edges in
theorem ordinaryDegree (major:C→Prop) (neighbors:C→Finset C) (ends:C→Finset (E×Fin L)) (d b:ℕ)
    (small:∀c,¬major c→(neighbors c).card≤d) (few:∀c,¬major c→(ends c).card≤b)
    (inside:∀a c,¬major a→¬major c→G.Adj a c→c∈neighbors a)
    (endpoints:∀a e j,¬major a→((a=s e ∧ j.val=0) ∨ (a=t e ∧ j.val+1=L))→(e,j)∈ends a)
    (u:Vertex C E L):((ordinary K (special major)).neighborSet u).ncard≤max (d+b) 5:=by
  classical
  by_cases high:special major u
  · have empty:((ordinary K (special major)).neighborSet u)=∅:=by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v h;exact h.2.1 high
    simp [empty]
  cases u with
  | inl a=>
    let cover:Finset (Vertex C E L):=(neighbors a).image Sum.inl ∪ (ends a).image Sum.inr
    have bound:cover.card≤d+b:=(Finset.card_union_le ..).trans (Nat.add_le_add
      (Finset.card_image_le.trans (small a high)) (Finset.card_image_le.trans (few a high)))
    have sub:((ordinary K (special major)).neighborSet (.inl a))⊆(cover:Set _):=by
      intro v adj
      have ok:=edges _ _ adj.1
      cases v with
      | inl c=>exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (inside a c high adj.2.2 ok))
      | inr p=>obtain ⟨e,j⟩:=p;exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (endpoints a e j high ok))
    exact ((Set.ncard_le_ncard sub cover.finite_toSet).trans_eq (Set.ncard_coe_finset _)).trans (bound.trans (le_max_left ..))
  | inr p=>
    obtain ⟨e,j⟩:=p
    obtain ⟨S,size,near⟩:=walkIndices j
    let between:Finset (Vertex C E L):=S.image (fun i=>Sum.inr (e,i))
    let cover:=insert (Sum.inl (s e)) (insert (Sum.inl (t e)) between)
    have sub:((ordinary K (special major)).neighborSet (.inr (e,j)))⊆(cover:Set _):=by
      intro v adj
      have ok:=edges _ _ adj.1
      cases v with
      | inl c=>rcases ok with ⟨eq,_⟩|⟨eq,_⟩ <;> simp [cover,eq]
      | inr p=>
        obtain ⟨f,i⟩:=p;obtain ⟨rfl,hi,lo⟩:=ok
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (near i lo hi)))
    have bound:cover.card≤5:=by
      have h:=Finset.card_insert_le (Sum.inl (s e)) (insert (Sum.inl (t e)) between)
      have k:=Finset.card_insert_le (Sum.inl (t e)) between
      have l:between.card≤3:=Finset.card_image_le.trans size
      dsimp only [cover];omega
    exact ((Set.ncard_le_ncard sub cover.finite_toSet).trans_eq (Set.ncard_coe_finset _)).trans (bound.trans (le_max_right ..))

include edges in
/--
---
conclusion: Lax552819.InputArms.linear
---
Delete the formula groups. A walk from a completed input stays on its own wire near the last position. Bound the ordinary degree using its core neighbors and wire ends, then apply the group count with the completed and exceptional arms.
-/
theorem linear (H:SimpleGraph U) (tag:U→Vertex C E L) (cell:Vertex C E L→Finset U) (major:C→Prop)
    (r m d b A T B:ℕ) (hm:0<m) (space:2*r+1<L) (tip:Fin L) (endAt:tip.val+1=L)
    (neighbors:C→Finset C) (ends:C→Finset (E×Fin L)) (isolated:∀h,major h→∀v,¬G.Adj h v)
    (small:∀c,¬major c→(neighbors c).card≤d) (few:∀c,¬major c→(ends c).card≤b)
    (inside:∀a c,¬major a→¬major c→G.Adj a c→c∈neighbors a)
    (endpoints:∀a e j,¬major a→((a=s e ∧ j.val=0) ∨ (a=t e ∧ j.val+1=L))→(e,j)∈ends a)
    (step:∀x y,H.Adj x y → (tag x=tag y ∨ K.Adj (tag x) (tag y)) ∧ y∈cell (tag y))
    (size:∀i,(cell i).card≤A*m)
    (finished:C→Finset E) (extra:C→Finset (Vertex C E L))
    (atNode:∀h,major h→∀e∈finished h,t e=h)
    (counts:∀h,major h→(finished h).card≤m ∧ (extra h).card≤B)
    (arms:∀h,major h→∀z,z=.inl h ∨ K.Adj (.inl h) z →
      (∃e∈finished h,z=.inr (e,tip)) ∨ z∈extra h)
    (thin:∀h,major h→∀e∈finished h,∀j:Fin L,tip.val≤ j.val+r→(cell (.inr (e,j))).card≤T) (u:U):
    (ball H u r).ncard≤(1+(A+T+B*A)*(∑j∈Finset.range (r+1),(max (d+b) 5)^j))*m:=by
  classical
  let light:Vertex C E L→Finset (Vertex C E L):=fun
    | .inl h=>(finished h).image (fun e=>Sum.inr (e,tip))
    | .inr _=>∅
  let heavy:Vertex C E L→Finset (Vertex C E L):=fun | .inl h=>extra h | .inr _=>∅
  apply Lax552819.GroupBalls.linear H K tag cell (special major) step r m (max (d+b) 5) A T B hm
    (apart G s t K edges major isolated r (by omega)) (ordinaryDegree G s t K edges major neighbors ends d b small few inside endpoints)
    size light heavy _ _ _ u
  · intro h high z adj
    cases h with
    | inr=>contradiction
    | inl c=>
      rcases arms c high z adj with ⟨e,done,rfl⟩|mem
      · exact .inl (Finset.mem_image_of_mem _ done)
      · exact .inr mem
  · intro h high
    cases h with
    | inr=>contradiction
    | inl c=>exact ⟨Finset.card_image_le.trans (counts c high).1,(counts c high).2⟩
  · intro h high z linked i close
    cases h with
    | inr=>contradiction
    | inl c=>
      obtain ⟨e,done,rfl⟩:=Finset.mem_image.mp linked
      have matchNode:=atNode c high e done
      obtain ⟨j,rfl,dist⟩:=endNeighborhood G s t K edges major e tip endAt (matchNode.symm ▸ high) r (by omega) i close
      exact thin c high e done j dist

end Counts
end Lax552819Proofs.InputArms
