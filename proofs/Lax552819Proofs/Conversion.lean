import Lax552819.Widths
import Lax228581Proofs.Main
import Mathlib.Tactic

namespace Lax552819Proofs.Conversion

open Lax552819.Widths Lax228581.TwinWidth Lax185574.PartialGraphs
open Lax185574.ConstructionSequences Lax185574.ConstructionWidth

variable {V : Type} [Fintype V] [DecidableEq V]

def fiber (c : V → ℕ) (i : ℕ) := Finset.univ.filter fun x => c x = i

def blocks (c : V → ℕ) := Finset.univ.image fun x => fiber c (c x)

omit [DecidableEq V] in
@[simp] theorem mem_fiber {c : V → ℕ} {x i} : x ∈ fiber c i ↔ c x = i := by
  simp [fiber]

theorem active (c : V → ℕ) (x : V) : fiber c (c x) ∈ blocks c :=
  Finset.mem_image_of_mem _ (Finset.mem_univ x)

omit [DecidableEq V] in
theorem sameFiber {c : V → ℕ} {x y : V} :
    fiber c (c x) = fiber c (c y) ↔ c x = c y := by
  refine ⟨fun h => mem_fiber.mp (h ▸ (mem_fiber.mpr rfl : x ∈ fiber c (c x))), congrArg _⟩

def join (c : V → ℕ) (P Q : ℕ) (v : V) := if c v = Q then P else c v

omit [Fintype V] [DecidableEq V] in
theorem join_eq {c : V → ℕ} {P Q : ℕ} {x y : V} (h : c x = c y) :
    join c P Q x = join c P Q y := by simp [join, h]

theorem merged_blocks (c : V → ℕ) (x y : V) (hne : c x ≠ c y) :
    blocks (join c (c x) (c y)) =
      insert (fiber c (c x) ∪ fiber c (c y)) (((blocks c).erase (fiber c (c x))).erase (fiber c (c y))) := by
  classical
  let f := join c (c x) (c y)
  have combined (v : V) (h : c v = c x ∨ c v = c y) :
      fiber f (f v) = fiber c (c x) ∪ fiber c (c y) := by
    have hv : f v = c x := by rcases h with h | h <;> simp [f, join, h, hne]
    ext u
    simp only [mem_fiber, hv, Finset.mem_union]
    dsimp [f,join]
    split_ifs <;> tauto
  have other (v : V) (hx : c v ≠ c x) (hy : c v ≠ c y) : fiber f (f v) = fiber c (c v) := by
    ext u
    simp only [mem_fiber]
    dsimp [f,join]
    rw [if_neg hy]
    split_ifs <;> grind
  ext B
  constructor
  · rintro hB
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hB
    by_cases h : c v = c x ∨ c v = c y
    · exact Finset.mem_insert.mpr (.inl (combined v h))
    · push Not at h
      rw [show fiber (join c (c x) (c y)) (join c (c x) (c y) v) = _ from other v h.1 h.2]
      simp [sameFiber, h.1, h.2, active]
  · intro hB
    rcases Finset.mem_insert.mp hB with rfl | h
    · exact combined x (.inl rfl) ▸ active f x
    · obtain ⟨hy,h⟩ := Finset.mem_erase.mp h
      obtain ⟨hx,h⟩ := Finset.mem_erase.mp h
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
      exact other v (hx ∘ sameFiber.mpr) (hy ∘ sameFiber.mpr) ▸ active f v

def near (G : SimpleGraph V) (c : V → ℕ) (x y : V) : Prop :=
  c x = c y ∨ ¬ Homogeneous G (fiber c (c x)) (fiber c (c y))

omit [Fintype V] [DecidableEq V] in
private theorem homogeneous_symm {G : SimpleGraph V} {A B : Finset V} :
    Homogeneous G A B → Homogeneous G B A := by
  rintro (h | h)
  · exact .inl fun b hb a ha => (h a ha b hb).symm
  · exact .inr fun b hb a ha e => h a ha b hb e.symm

omit [DecidableEq V] in
theorem near_symm {G : SimpleGraph V} {c : V → ℕ} {x y : V} :
    near G c x y → near G c y x := by
  rintro (h | h)
  · exact .inl h.symm
  · exact .inr (h ∘ homogeneous_symm)

omit [DecidableEq V] in
theorem near_congr {G : SimpleGraph V} {c : V → ℕ} {x y a b : V}
    (hx : c x = c a) (hy : c y = c b) : near G c x y ↔ near G c a b := by
  simp only [near, hx, hy]

omit [DecidableEq V] in
theorem near_mono {G : SimpleGraph V} {c f : V → ℕ}
    (coarse : ∀ ⦃x y⦄, c x = c y → f x = f y) {x y : V} : near G c x y → near G f x y := by
  rintro (h | h)
  · exact .inl (coarse h)
  · right
    intro hh
    have sub (v : V) : fiber c (c v) ⊆ fiber f (f v) :=
      fun _ hm => mem_fiber.mpr (coarse (mem_fiber.mp hm))
    rcases hh with yes | no
    · exact h (.inl fun a ha b hb => yes a (sub x ha) b (sub y hb))
    · exact h (.inr fun a ha b hb => no a (sub x ha) b (sub y hb))

private def Fits (G : SimpleGraph V) (H : PartialGraph V) : Prop :=
  H.edge ≤ G ∧ H.nonEdge ≤ Gᶜ

def Narrow (r d : ℕ) (H : PartialGraph V) : Prop :=
  ∀ v, (H.color '' H.ball r v).ncard ≤ d

private abbrev Path (r d : ℕ) := Relation.ReflTransGen
  (fun H K : PartialGraph V => IsStep H K ∧ Narrow r d K)

omit [Fintype V] [DecidableEq V] in
theorem ball_one {H : PartialGraph V} {x y : V} (h : y ∈ H.ball 1 x) :
    x = y ∨ H.resolved.Adj x y := by
  obtain ⟨w,hw⟩ := h
  cases w with
  | nil => exact .inl rfl
  | cons adj w =>
    simp only [SimpleGraph.Walk.length_cons] at hw
    exact .inr (SimpleGraph.Walk.eq_of_length_eq_zero (p := w) (by omega) ▸ adj)

private theorem colored_ball {G : SimpleGraph V} {H : PartialGraph V} {f : V → ℕ}
    (upper : ∀ ⦃x y⦄, H.resolved.Adj x y → near G f x y) (v : V) :
    (f '' H.ball 1 v).ncard ≤ redDegree G (blocks f) (fiber f (f v)) + 1 := by
  classical
  let A := fiber f (f v)
  let reds : Set (Finset V) := {B | B ∈ blocks f ∧ B ≠ A ∧ ¬ Homogeneous G A B}
  let S := f '' H.ball 1 v
  have inj : Set.InjOn (fiber f) S := by
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ h
    exact sameFiber.mp h
  have sub : fiber f '' S ⊆ insert A reds := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have hn : near G f v x := (ball_one hx).elim (fun e => .inl (congrArg f e)) (fun e => upper e)
    by_cases h : f x = f v
    · exact .inl (congrArg (fiber f) h)
    · exact .inr ⟨active f x, h ∘ sameFiber.mp, hn.resolve_left (Ne.symm h)⟩
  exact inj.ncard_image.symm.le.trans
    ((Set.ncard_le_ncard sub).trans (Set.ncard_insert_le A reds))

omit [DecidableEq V] in
theorem pre_bound {H : PartialGraph V} {c : V → ℕ} {P Q r b : ℕ}
    (color : H.color = c) (bound : ∀ v, (join c P Q '' H.ball r v).ncard ≤ b) :
    Narrow r (b+1) H := by
  intro v
  let f := join c P Q
  have sub : H.color '' H.ball r v ⊆ insert Q (f '' H.ball r v) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [color]
    by_cases e : c x = Q
    · exact .inl e
    · exact .inr ⟨x,hx,by simp [f,join,e]⟩
  exact (Set.ncard_le_ncard sub (((H.ball r v).toFinite.image f).insert Q)).trans
    ((Set.ncard_insert_le ..).trans (Nat.add_le_add_right (bound v) 1))

/-- During the resolves preceding a merge, old internal and mixed pairs have
already been resolved. Every resolved pair is internal or mixed after the merge. -/
private structure Frame (G : SimpleGraph V) (c f : V → ℕ) (H : PartialGraph V) : Prop where
  color : H.color = c
  fits : Fits G H
  lower : ∀ ⦃a b⦄, a ≠ b → near G c a b → H.resolved.Adj a b
  upper : ∀ ⦃a b⦄, H.resolved.Adj a b → near G f a b

omit [Fintype V] [DecidableEq V] in
private theorem resolve_class {G : SimpleGraph V} {H : PartialGraph V} (fit : Fits G H)
    {P Q : ℕ} (hom : between H P Q ≤ G ∨ between H P Q ≤ Gᶜ) :
    ∃ K, IsStep H K ∧ K.color = H.color ∧ Fits G K ∧ K.resolved = H.resolved ⊔ between H P Q := by
  rcases hom with yes | no
  · refine ⟨resolvePos H P Q, ⟨P,Q,.inr (.inl rfl)⟩, rfl, ⟨sup_le fit.1 (sdiff_le.trans yes), fit.2⟩, ?_⟩
    ext a b
    simp only [PartialGraph.resolved, resolvePos, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]
    tauto
  · refine ⟨resolveNeg H P Q, ⟨P,Q,.inr (.inr rfl)⟩, rfl, ⟨fit.1, sup_le fit.2 (sdiff_le.trans no)⟩, ?_⟩
    ext a b
    simp only [PartialGraph.resolved, resolveNeg, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]
    tauto

omit [DecidableEq V] in
private theorem paint_pair {G : SimpleGraph V} {c f : V → ℕ}
    (coarse : ∀ ⦃a b⦄, c a = c b → f a = f b) {H : PartialGraph V} (h : Frame G c f H)
    (x y : V) (xy : x ≠ y) (need : near G f x y) (missing : ¬H.resolved.Adj x y) :
    ∃ K, IsStep H K ∧ Frame G c f K ∧ H.resolved ≤ K.resolved ∧ K.resolved.Adj x y := by
  classical
  let B := between H (c x) (c y)
  have ends {a b : V} (e : B.Adj a b) :
      (c a = c x ∧ c b = c y) ∨ (c b = c x ∧ c a = c y) := by
    simpa only [B,between,SimpleGraph.fromRel,h.color] using e.2
  have orig : B.Adj x y := ⟨xy, .inl ⟨congrFun h.color x, congrFun h.color y⟩⟩
  have hh : Homogeneous G (fiber c (c x)) (fiber c (c y)) := by
    by_contra nh
    exact missing (h.lower xy (.inr nh))
  have valid : B ≤ G ∨ B ≤ Gᶜ := by
    rcases hh with yes | no
    · left
      intro a b e
      obtain ⟨ha,hb⟩ | ⟨hb,ha⟩ := ends e
      · exact yes _ (mem_fiber.mpr ha) _ (mem_fiber.mpr hb)
      · exact (yes _ (mem_fiber.mpr hb) _ (mem_fiber.mpr ha)).symm
    · right
      intro a b e
      refine ⟨e.ne, ?_⟩
      obtain ⟨ha,hb⟩ | ⟨hb,ha⟩ := ends e
      · exact no _ (mem_fiber.mpr ha) _ (mem_fiber.mpr hb)
      · exact fun adj => no _ (mem_fiber.mpr hb) _ (mem_fiber.mpr ha) adj.symm
  obtain ⟨K,step,col,fit,mask⟩ := resolve_class h.fits valid
  have grows : H.resolved ≤ K.resolved := mask ▸ le_sup_left
  refine ⟨K,step,⟨col.trans h.color, fit, fun ⦃_ _⦄ e n => grows (h.lower e n), ?_⟩,grows, mask ▸ Or.inr orig⟩
  intro a b e
  rw [mask] at e
  rcases e with old | extra
  · exact h.upper old
  · obtain ⟨ha,hb⟩ | ⟨hb,ha⟩ := ends extra
    · exact (near_congr (coarse ha) (coarse hb)).mpr need
    · exact near_symm ((near_congr (coarse hb) (coarse ha)).mpr need)

private theorem paint {G : SimpleGraph V} {c f : V → ℕ} {r d : ℕ}
    (coarse : ∀ ⦃a b⦄, c a = c b → f a = f b)
    (bound : ∀ H, Frame G c f H → Narrow r d H)
    (l : List (V × V)) {H : PartialGraph V} (h : Frame G c f H) :
    ∃ K, Path r d H K ∧ Frame G c f K ∧ H.resolved ≤ K.resolved ∧
      ∀ p ∈ l, p.1 ≠ p.2 → near G f p.1 p.2 → K.resolved.Adj p.1 p.2 := by
  classical
  induction l generalizing H with
  | nil => exact ⟨H,.refl,h,le_rfl,by simp⟩
  | cons p l ih =>
    obtain ⟨K,path,hK,grows,done⟩ := ih h
    by_cases more : p.1 ≠ p.2 ∧ near G f p.1 p.2 ∧ ¬K.resolved.Adj p.1 p.2
    · obtain ⟨J,step,hJ,grows',hit⟩ := paint_pair (fun ⦃_ _⦄ e => coarse e) hK _ _ more.1 more.2.1 more.2.2
      refine ⟨J,path.tail ⟨step,bound J hJ⟩,hJ,grows.trans grows',?_⟩
      intro t ht n e
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hit
      · exact grows' (done t ht n e)
    · refine ⟨K,path,hK,grows,?_⟩
      intro t ht n e
      rcases List.mem_cons.mp ht with rfl | ht
      · by_contra miss
        exact more ⟨n,e,miss⟩
      · exact done t ht n e

private def Stable (G : SimpleGraph V) (H : PartialGraph V) : Prop :=
  Fits G H ∧ ∀ ⦃x y⦄, x ≠ y → (H.resolved.Adj x y ↔ near G H.color x y)

private theorem stage {G : SimpleGraph V} {H : PartialGraph V} (stable : Stable G H)
    (x y : V) (diff : H.color x ≠ H.color y) {r b : ℕ}
    (bound : ∀ K : PartialGraph V, let f := join H.color (H.color x) (H.color y)
      (∀ ⦃u v⦄, K.resolved.Adj u v → near G f u v) → ∀ v, (f '' K.ball r v).ncard ≤ b) :
    ∃ J, Path r (b+1) H J ∧ Stable G J ∧ J.color = join H.color (H.color x) (H.color y) := by
  classical
  let c := H.color
  let f := join c (c x) (c y)
  have coarse {a b : V} (e : c a = c b) : f a = f b := join_eq e
  have initial : Frame G c f H :=
    ⟨rfl,stable.1, fun ⦃_ _⦄ e hn => (stable.2 e).mpr hn,
      fun ⦃_ _⦄ adj => near_mono (fun ⦃_ _⦄ e => coarse e) ((stable.2 adj.ne).mp adj)⟩
  have narrow (K : PartialGraph V) (hK : Frame G c f K) : Narrow r (b+1) K :=
    pre_bound hK.color (bound K (fun ⦃_ _⦄ adj => hK.upper adj))
  obtain ⟨K,path,hK,_,done⟩ := paint (fun ⦃_ _⦄ e => coarse e) narrow (Finset.univ : Finset (V × V)).toList initial
  let J := merge K (c x) (c y)
  have col : J.color = f := by funext v; simp only [J,merge,hK.color,f,join]
  have stableJ : Stable G J := by
    refine ⟨hK.fits, ?_⟩
    intro a b ne
    change K.resolved.Adj a b ↔ _
    rw [col]
    exact ⟨fun e => hK.upper e, done (a,b) (by simp) ne⟩
  have narrowJ : Narrow r (b+1) J := by
    intro v
    rw [col]
    exact (bound J (fun ⦃_ _⦄ e => hK.upper e) v).trans (Nat.le_succ _)
  exact ⟨J,path.tail ⟨⟨c x,c y,.inl ⟨diff,rfl⟩⟩,narrowJ⟩,stableJ,col⟩

omit [Fintype V] [DecidableEq V] in
private theorem list_of_path {r d : ℕ} {H K : PartialGraph V} (h : Path r d H K) (hH : Narrow r d H) :
    ∃ l : List (PartialGraph V), ∃ hn : l ≠ [], l.head hn = H ∧ l.getLast hn = K ∧
      l.IsChain IsStep ∧ ∀ J ∈ l, Narrow r d J := by
  induction h with
  | refl => exact ⟨[_],by simp,rfl,rfl,.singleton _,by simpa⟩
  | @tail a b old step ih =>
    obtain ⟨l,hn,first,last,chain,small⟩ := ih
    refine ⟨l++[b], by simp, ?_, List.getLast_concat, ?_, ?_⟩
    · simpa [List.head_append_of_ne_nil hn] using first
    · apply chain.append (.singleton _)
      simpa [List.getLast?_eq_some_getLast hn, last] using step.1
    · intro J hJ
      obtain prev | rfl : J ∈ l ∨ J = b := by simpa using hJ
      · exact small J prev
      · exact step.2

private theorem initial_stable {n : ℕ} (G : SimpleGraph (Fin n)) :
    Stable G (unresolved Fin.val) := by
  have fiber_eq (v : Fin n) : fiber Fin.val v.val = {v} := by ext w; simp [Fin.ext_iff]
  refine ⟨⟨bot_le,bot_le⟩,?_⟩
  intro x y ne
  change ((⊥ : SimpleGraph (Fin n)).Adj x y ∨ (⊥ : SimpleGraph (Fin n)).Adj x y) ↔ near G Fin.val x y
  apply iff_of_false (by simp)
  rintro (same | mixed)
  · exact ne (Fin.ext same)
  · apply mixed
    rw [fiber_eq, fiber_eq]
    by_cases edge : G.Adj x y
    · exact Or.inl (by simpa using edge)
    · exact Or.inr (by simpa using edge)

theorem initial_separate {n : ℕ} (G : SimpleGraph (Fin n)) {x y : Fin n} (h : x≠y) :
    ¬near G Fin.val x y := by
  intro same
  exact ((initial_stable G).2 h).mpr same |>.elim (by simp [unresolved]) (by simp [unresolved])

private theorem convert_using_balls {G : Graph} {d r b : ℕ} (s : PartitionSequence G.edges d)
    (bound : ∀ i ≤ s.stepCount, ∀ f : Fin G.n → ℕ, blocks f = s.partition i →
      ∀ K : PartialGraph (Fin G.n), (∀ ⦃x y⦄, K.resolved.Adj x y → near G.edges f x y) →
        ∀ v, (f '' K.ball r v).ncard ≤ b) :
    ∃ seq : Construction G, constructionWidth r seq.val ≤ b+1 := by
  classical
  let H₀ : PartialGraph (Fin G.n) := unresolved Fin.val
  have base := initial_stable G.edges
  have parts (i : ℕ) (hi : i ≤ s.stepCount) :
      ∃ H, Path r (b+1) H₀ H ∧ Stable G.edges H ∧ blocks H.color = s.partition i := by
    induction i with
    | zero =>
      refine ⟨H₀,.refl,base,?_⟩
      rw [s.starts]
      apply Finset.image_congr
      intro a _
      ext v
      change (v ∈ fiber Fin.val a.val) ↔ v ∈ {a}
      simp [Fin.ext_iff]
    | succ i ih =>
      obtain ⟨H,path,stable,partsH⟩ := ih (by omega)
      obtain ⟨A,hA,B,hB,diff,after⟩ := s.step_merges i (by omega)
      rw [← partsH] at hA hB after
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hB
      have colors : H.color x ≠ H.color y := diff ∘ sameFiber.mpr
      let f := join H.color (H.color x) (H.color y)
      have next : blocks f = s.partition (i+1) := (merged_blocks H.color x y colors).trans after.symm
      obtain ⟨J,rest,hJ,col⟩ := stage stable x y colors (bound _ hi f next)
      exact ⟨J,path.trans rest,hJ,col ▸ next⟩
  obtain ⟨K,path,stable,last⟩ := parts s.stepCount le_rfl
  have one (x y : Fin G.n) : K.color x = K.color y := by
    have card := s.ends
    rw [← last] at card
    exact sameFiber.mp (Finset.card_le_one.mp card _ (active _ x) _ (active _ y))
  have full {x y : Fin G.n} (ne : x ≠ y) : K.resolved.Adj x y :=
    (stable.2 ne).mpr (.inl (one x y))
  have edges : K.edge = G.edges := by
    apply le_antisymm stable.1.1
    intro x y e
    exact (full e.ne).resolve_right fun en => (stable.1.2 en).2 e
  have nonedges : K.nonEdge = G.edgesᶜ := by
    apply le_antisymm stable.1.2
    intro x y en
    exact (full en.1).resolve_left fun e => en.2 (stable.1.1 e)
  have small₀ : Narrow r (b+1) H₀ := by
    intro v
    have sub : H₀.color '' H₀.ball r v ⊆ {H₀.color v} := by
      rintro _ ⟨w,⟨walk,_⟩,rfl⟩
      cases walk with
      | nil => rfl
      | cons adj _ => simp [H₀,PartialGraph.resolved,unresolved] at adj
    exact (Set.ncard_le_ncard sub).trans (by simp)
  obtain ⟨l,hn,first,final,chain,small⟩ := list_of_path path small₀
  have seq : IsConstructionSequence G.edges l := by
    refine ⟨hn,first ▸ ⟨rfl,rfl,Fin.val_injective⟩,List.isChain_iff_getElem.mp chain,?_⟩
    simpa only [final] using And.intro one (And.intro edges nonedges)
  refine ⟨⟨l,seq⟩,?_⟩
  apply csSup_le
  · exact ⟨_, 0, List.length_pos_iff.mpr hn, ⟨0,G.nonempty⟩,rfl⟩
  · rintro _ ⟨i,hi,v,rfl⟩
    exact small l[i] (List.getElem_mem (h := hi)) v

private theorem converted {G : Graph} {d : ℕ} (s : PartitionSequence G.edges d) :
    ∃ seq : Construction G, constructionWidth 1 seq.val ≤ d+2 := by
  apply convert_using_balls (b := d+1) s
  intro i hi f parts K upper v
  have hv := active f v
  have red : redDegree G.edges (blocks f) (fiber f (f v)) ≤ d := by
    rw [parts] at hv ⊢; exact s.redDegree_le i hi hv
  exact (colored_ball (H := K) (fun ⦃_ _⦄ e => upper e) v).trans (Nat.add_le_add_right red 1)

private theorem project_walk {G : Graph} {H : PartialGraph (Fin G.n)} (f : Fin G.n → ℕ)
    (upper : ∀ ⦃u v⦄, H.resolved.Adj u v → near G.edges f u v) {x y}
    (w : H.resolved.Walk x y) :
    ∃ p : (redGraph (G := G) (blocks f)).Walk (fiber f (f x)) (fiber f (f y)), p.length ≤ w.length := by
  induction w with
  | nil => exact ⟨.nil,le_rfl⟩
  | @cons u v z edge walk ih =>
    obtain ⟨p,hp⟩ := ih
    by_cases eq : f u = f v
    · rw [eq]; exact ⟨p,hp.trans (by simp)⟩
    · have e : (redGraph (G := G) (blocks f)).Adj (fiber f (f u)) (fiber f (f v)) :=
        ⟨fun h => eq (sameFiber.mp h),.inl ⟨active _ _,active _ _,(upper edge).resolve_left eq⟩⟩
      exact ⟨.cons e p,by simpa using hp⟩

theorem projected {G : Graph} {d : ℕ} (s : PartitionSequence G.edges d) {r B : ℕ} (cap : RedBallBound s r B) {i : ℕ} (hi : i≤s.stepCount)
    (f : Fin G.n→ℕ) (p : blocks f=s.partition i) (H : PartialGraph (Fin G.n))
    (upper : ∀⦃x y⦄,H.resolved.Adj x y → near G.edges f x y) (v : Fin G.n) :
    (f '' H.ball r v).ncard ≤ B := by
  have inj : Set.InjOn (fiber f) (f '' H.ball r v) := by
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ e
    exact sameFiber.mp e
  have sub : fiber f '' (f '' H.ball r v) ⊆ {K | ∃ w : (redGraph (G:=G) (blocks f)).Walk (fiber f (f v)) K,
      w.length ≤ r} := by
    rintro _ ⟨_,⟨y,⟨walk,len⟩,rfl⟩,rfl⟩
    obtain ⟨w,h⟩:=project_walk f @upper walk
    exact ⟨w,h.trans len⟩
  have hv:=active f v
  have count:=Set.ncard_le_ncard sub
  rw [p] at hv count
  exact inj.ncard_image.symm.le.trans (count.trans (cap i hi _ hv))

/--
---
conclusion: Lax552819.Widths.binary_radius
---
Project each resolved walk onto the mixed-block graph. A step inside a
block disappears, and every other step follows a red edge. During
pre-merge resolution at most one block in the projected ball splits
into two old colors. The construction works at every finite radius.
-/
theorem binary_radius {G : Graph} {d r B : ℕ} (s : PartitionSequence G.edges d) (h : RedBallBound s r B) :
    ∃ seq : Construction G, constructionWidth r seq.val ≤ B+1 := by
  apply convert_using_balls s
  intro i hi f parts H upper v
  exact projected s h hi f parts H @upper v

theorem optimal_partition (G : Graph) : Nonempty (PartitionSequence G.edges (optimum .twin G)) := by
  apply Nat.sInf_mem (s := {d | HasTwinWidthAtMost G.edges d})
  obtain ⟨s⟩ := Lax228581Proofs.TwinWidth.SimpleGraph.hasTwinWidthAtMost_card G.edges
  exact ⟨_,⟨Lax228581Proofs.Main.submittedOfSource s⟩⟩

theorem optimal_construction (G : Graph) (r : ℕ) :
    ∃ seq : Construction G, constructionWidth r seq.val = optimum (.merge r) G := by
  obtain ⟨s⟩ := optimal_partition G
  obtain ⟨seq,_⟩ := converted s
  have : Nonempty (Construction G) := ⟨seq⟩
  exact Nat.sInf_mem (Set.range_nonempty (fun t : Construction G => constructionWidth r t.val))

/--
---
conclusion: Lax552819.Widths.conversion
---
Before a binary contraction, resolve each old homogeneous block pair that will
be internal or mixed in the next partition. A radius-$1$ ball projects to the
center and its red neighbors there. At most one projected block splits into
two old colors. Concatenating the resolves and merges gives width at most
the original red-degree bound plus $2$.
-/
theorem conversion (G : Graph) : optimum (.merge 1) G ≤ optimum .twin G + 2 := by
  obtain ⟨s⟩ := optimal_partition G
  obtain ⟨seq,bound⟩ := converted s
  exact (Nat.sInf_le (show constructionWidth 1 seq.val ∈ Set.range (fun s : Construction G => constructionWidth 1 s.val) from ⟨seq,rfl⟩)).trans bound

end Lax552819Proofs.Conversion
