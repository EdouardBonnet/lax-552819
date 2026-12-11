import Lax552819.GroupBalls
import Lax552819Proofs.RedSupport
import Lax552819Proofs.RedBalls

namespace Lax552819Proofs.GroupBalls
open Lax552819 Lax552819.GroupBalls RedBalls
variable {U I : Type}
theorem project (H : SimpleGraph U) (K : SimpleGraph I) (tag : U→I)
    (step : ∀x y,H.Adj x y → tag x=tag y ∨ K.Adj (tag x) (tag y)) {a b : U}
    (w : H.Walk a b) : tag b∈ball K (tag a) w.length := by
  induction w with
  | nil=>exact ⟨.nil,le_rfl⟩
  | @cons a b c e w ih=>
    obtain ⟨u,short⟩:=ih
    rcases step a b e with eq|edge
    · rw [eq];exact ⟨u,short.trans (by simp)⟩
    · exact ⟨u.cons edge,by simp;omega⟩

theorem by_hub (K : SimpleGraph I) (major : I→Prop) {a b : I} (w : K.Walk a b) :
    b∈ball (ordinary K major) a w.length ∨
      ∃h,major h ∧ h∈ball K a w.length ∧ ∃z,(z=h ∨ K.Adj h z) ∧ b∈ball (ordinary K major) z w.length := by
  induction w with
  | nil=>exact .inl ⟨.nil,le_rfl⟩
  | @cons a b c e w ih=>
    rcases ih with ⟨v,hv⟩|⟨h,high,⟨p,hp⟩,z,near,⟨v,hv⟩⟩
    · by_cases high:major a
      · exact .inr ⟨a,high,⟨.nil,by simp⟩,b,.inr e,⟨v,hv.trans (by simp)⟩⟩
      · by_cases next:major b
        · exact .inr ⟨b,next,⟨SimpleGraph.Walk.cons e .nil,by simp⟩,b,.inl rfl,⟨v,hv.trans (by simp)⟩⟩
        · exact .inl ⟨v.cons (show (ordinary K major).Adj a b from ⟨e,high,next⟩),by simp;omega⟩
    · exact .inr ⟨h,high,⟨p.cons e,by simp;omega⟩,z,near,⟨v,hv.trans (by simp)⟩⟩

theorem one_hub (K : SimpleGraph I) (major : I→Prop) (r : ℕ)
    (apart : ∀h k,major h → major k → k∈ball K h (2*r) → h=k) (a : I) :
    ∀h k,major h → h∈ball K a r → major k → k∈ball K a r → h=k := by
  rintro h k hh ⟨p,hp⟩ hk ⟨q,hq⟩
  apply apart _ _ hh hk
  exact ⟨p.reverse.append q,by simp;omega⟩

private theorem monotone (K : SimpleGraph I) (a : I) {s t : ℕ} (le : s≤t) : ball K a s⊆ball K a t :=
  fun _ ⟨w,hw⟩=>⟨w,hw.trans le⟩

private theorem local_union {A B : Type} [DecidableEq B] (S : Finset A) (cell : A→Finset B) (d : ℕ)
    (bound : ∀i∈S,(cell i).card≤d) : (S.biUnion cell).card≤S.card*d := by
  apply Finset.card_biUnion_le.trans
  simpa using (Finset.sum_le_sum bound)

variable [Fintype I] [DecidableEq I] [DecidableEq U]
private theorem reached {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℕ) {x y : V}
    (mem : y∈reach G r x) : y∈ball G x r := by
  classical
  induction r generalizing x y with
  | zero=>
    have eq:y=x:=by simpa only [reach,Finset.mem_singleton] using mem
    subst y;exact ⟨.nil,by simp⟩
  | succ r ih=>
    rcases Finset.mem_insert.mp mem with rfl|rest
    · exact ⟨.nil,by simp⟩
    · obtain ⟨u,near,hy⟩:=Finset.mem_biUnion.mp rest
      have adj:G.Adj x u:=(Finset.mem_filter.mp near).2
      obtain ⟨w,short⟩:=ih hy
      exact ⟨w.cons adj,by simp;omega⟩

noncomputable def around (K : SimpleGraph I) (major : I→Prop) (r : ℕ) (cell : I→Finset U) (z : I) :=
  (RedBalls.reach (ordinary K major) r z).biUnion cell

theorem grouped (H : SimpleGraph U) (K : SimpleGraph I) (tag : U→I) (cell : I→Finset U) (major : I→Prop)
    (step : ∀x y,H.Adj x y → (tag x=tag y ∨ K.Adj (tag x) (tag y)) ∧ y∈cell (tag y))
    (r : ℕ) (apart : ∀h k,major h → major k → k∈ball K h (2*r) → h=k)
    (light heavy : I→Finset I)
    (cover : ∀h,major h → ∀z,z=h ∨ K.Adj h z → z∈light h ∨ z∈heavy h)
    (a t lightN heavyN : ℕ) (ordinarySize : ∀z,(around K major r cell z).card≤a)
    (simpleSize : ∀h,major h → ∀z∈light h,(around K major r cell z).card≤t)
    (fans : ∀h,major h → (light h).card≤lightN ∧ (heavy h).card≤heavyN) (v : U) :
    (ball H v r).ncard≤1+a+lightN*t+heavyN*a := by
  classical
  let patch:=around K major r cell
  have inPatch {z i : I} {w : U} (hw : w∈cell i) (e : i∈ball (ordinary K major) z r) : w∈patch z:=by
    obtain ⟨walk,short⟩:=e
    exact Finset.mem_biUnion.mpr ⟨i,covers _ _ walk short,hw⟩
  have located {w : U} (hv : w∈ball H v r) : w=v ∨ (w∈cell (tag w) ∧ tag w∈ball K (tag v) r) := by
    obtain ⟨walk,short⟩:=hv
    have projected:=monotone K (tag v) short (project H K tag (fun x y h=>(step _ _ h).1) walk)
    cases walk.reverse with
    | nil=>exact .inl rfl
    | cons e tail=>exact .inr ⟨(step _ _ e.symm).2,projected⟩
  let normal:=insert v (patch (tag v))
  have plain:normal.card≤1+a:=by have cut:=Finset.card_insert_le v (patch (tag v));have:=ordinarySize (tag v);dsimp [normal,patch] at *;omega
  by_cases found:∃h,major h ∧ h∈ball K (tag v) r
  · obtain ⟨h,hh,close⟩:=found
    let S:=normal∪(light h).biUnion patch∪(heavy h).biUnion patch
    have contained:ball H v r⊆(S:Set U):=by
      intro w hw
      rcases located hw with rfl|⟨mem,⟨path,within⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self ..))
      · rcases by_hub K major path with easy|⟨k,hk,see,z,hz,route⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (inPatch mem (monotone _ _ within easy))))
        · have eq:=one_hub K major r apart (tag v) k h hk (monotone _ _ within see) hh close
          subst k
          have inside:=inPatch mem (monotone _ _ within route)
          rcases cover h hh z hz with left|right
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,left,inside⟩))
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,right,inside⟩)
    have count:=(Set.ncard_le_ncard contained S.finite_toSet).trans_eq (Set.ncard_coe_finset _)
    apply count.trans
    have lightCap:=(local_union (light h) patch t (simpleSize h hh)).trans (Nat.mul_le_mul_right _ (fans h hh).1)
    have heavyCap:=(local_union (heavy h) patch a (fun i _=>ordinarySize i)).trans (Nat.mul_le_mul_right _ (fans h hh).2)
    have x:=Finset.card_union_le normal ((light h).biUnion patch)
    have y:=Finset.card_union_le (normal∪(light h).biUnion patch) ((heavy h).biUnion patch)
    dsimp only [S];omega
  · have contained:ball H v r⊆(normal:Set U):=by
      intro w hw
      rcases located hw with rfl|⟨mem,⟨path,within⟩⟩
      · exact Finset.mem_insert_self ..
      · rcases by_hub K major path with easy|⟨h,high,see,_⟩
        · exact Finset.mem_insert_of_mem (inPatch mem (monotone _ _ within easy))
        · exact (found ⟨h,high,monotone _ _ within see⟩).elim
    exact ((Set.ncard_le_ncard contained normal.finite_toSet).trans_eq (Set.ncard_coe_finset _)).trans (by omega)
/--
---
conclusion: Lax552819.GroupBalls.linear
---
A walk either avoids every formula node or meets a unique such node and finishes along an ordinary arm. The ordinary group graph contributes at most a geometric sum in its degree. At the formula node at most $m$ thin arms and at most $B$ exceptional arms contribute, giving the stated linear bound for the whole red ball.
-/
theorem linear (H : SimpleGraph U) (K : SimpleGraph I) (tag : U→I) (cell : I→Finset U) (major : I→Prop)
    (step : ∀x y,H.Adj x y → (tag x=tag y ∨ K.Adj (tag x) (tag y)) ∧ y∈cell (tag y))
    (r m D A T B : ℕ) (hm : 0<m)
    (apart : ∀h k,major h → major k → k∈ball K h (2*r) → h=k)
    (degree : ∀i,((ordinary K major).neighborSet i).ncard≤D)
    (size : ∀i,(cell i).card≤A*m)
    (light heavy : I→Finset I) (cover : ∀h,major h → ∀z,z=h ∨ K.Adj h z → z∈light h ∨ z∈heavy h)
    (fans : ∀h,major h → (light h).card≤m ∧ (heavy h).card≤B)
    (thin : ∀h,major h → ∀z∈light h,∀i∈ball (ordinary K major) z r,(cell i).card≤T) (v : U) :
    (ball H v r).ncard≤(1+(A+T+B*A)*(∑j∈Finset.range (r+1),D^j))*m := by
  classical
  let G:=ordinary K major
  let S:=∑j∈Finset.range (r+1),D^j
  have deg (i : I) : (next G i).card≤D:=by
    have eq : (next G i:Set I)=G.neighborSet i:=by ext j;simp [next,SimpleGraph.mem_neighborSet]
    exact ((Set.ncard_coe_finset (next G i)).symm.trans (congrArg Set.ncard eq)).le.trans (degree i)
  have estimate (z : I) (k : ℕ) (mass : ∀i∈ball G z r,(cell i).card≤k) : (around K major r cell z).card≤S*k:=by
    apply (local_union (reach G r z) cell k (fun i hi=>mass i (reached _ _ hi))).trans
    exact Nat.mul_le_mul_right _ (capacity G D deg r z)
  have g:=grouped H K tag cell major step r apart light heavy cover (S*(A*m)) (S*T) m B
    (fun z=>estimate z _ (fun i _=>size i)) (fun h hh z hz=>estimate z _ (thin h hh z hz)) fans v
  apply g.trans
  change 1+S*(A*m)+m*(S*T)+B*(S*(A*m))≤(1+(A+T+B*A)*S)*m
  nlinarith only [hm]

end Lax552819Proofs.GroupBalls
