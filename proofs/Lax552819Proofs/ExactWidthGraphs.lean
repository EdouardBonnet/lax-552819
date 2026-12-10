import Lax552819.Padding
import Lax552819.Precedence
import Lax552819Proofs.Conversion
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Tactic

namespace Lax552819Proofs.ExactWidthGraphs

open Lax552819.Widths Lax552819.Precedence Lax552819Proofs.Conversion
open Lax228581.TwinWidth Lax228581Proofs.Main
open Lax185574.PartialGraphs Lax185574.ConstructionSequences Lax185574.ConstructionWidth

private def rook (t : ℕ) (ht : 0 < t) : Graph where
  n := t*t
  nonempty := Nat.mul_pos ht ht
  edges := {
    Adj x y := x ≠ y ∧
      (((finProdFinEquiv.symm x : Fin t × Fin t).1 = (finProdFinEquiv.symm y).1) ∨
       ((finProdFinEquiv.symm x : Fin t × Fin t).2 = (finProdFinEquiv.symm y).2))
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.elim (fun e => .inl e.symm) (fun e => .inr e.symm)⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }

private theorem rook_witnesses {t : ℕ} (ht : 0 < t) (x y : Fin (t*t)) (ne : x ≠ y) :
    ∃ Z : Finset (Fin (t*t)), t-2 ≤ Z.card ∧ ∀ z ∈ Z, Distinguishes (rook t ht) z x y := by
  classical
  let e : Fin t × Fin t ≃ Fin (t*t) := finProdFinEquiv
  obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨c,d⟩,rfl⟩ := e.surjective y
  have bound (i j : Fin t) : t-2 ≤ ((Finset.univ.erase i).erase j).card := by
    have h₁ := Finset.pred_card_le_card_erase (s := Finset.univ) (a := i)
    have h₂ := Finset.pred_card_le_card_erase (s := Finset.univ.erase i) (a := j)
    simp only [Finset.card_univ,Fintype.card_fin] at h₁
    omega
  by_cases ac : a = c
  · subst c
    have bd : b ≠ d := fun h => ne (h ▸ rfl)
    let f (i : Fin t) := e (i,b)
    have inj : Function.Injective f := fun i j h => congrArg Prod.fst (e.injective h)
    refine ⟨(Finset.univ.erase a).image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ inj]
      exact (bound a a).trans Finset.card_erase_le
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      have ia := (Finset.mem_erase.mp hi).1
      have xv : e (a,b) ≠ f i := fun h => ia ((congrArg Prod.fst (e.injective h)).symm)
      have yv : e (a,d) ≠ f i := fun h => ia ((congrArg Prod.fst (e.injective h)).symm)
      refine ⟨xv,yv,?_⟩
      change ¬((_ ∧ ((e.symm _).1 = (e.symm _).1 ∨ (e.symm _).2 = (e.symm _).2)) ↔
        (_ ∧ ((e.symm _).1 = (e.symm _).1 ∨ (e.symm _).2 = (e.symm _).2)))
      simp [f,xv,yv,Ne.symm ia,Ne.symm bd]
  · let f (i : Fin t) := e (a,i)
    have inj : Function.Injective f := fun i j h => congrArg Prod.snd (e.injective h)
    refine ⟨((Finset.univ.erase b).erase d).image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ inj]
      exact bound b d
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨id,hb⟩ := Finset.mem_erase.mp hi
      have ib := (Finset.mem_erase.mp hb).1
      have xv : e (a,b) ≠ f i := fun h => ib ((congrArg Prod.snd (e.injective h)).symm)
      have yv : e (c,d) ≠ f i := fun h => ac ((congrArg Prod.fst (e.injective h)).symm)
      refine ⟨xv,yv,?_⟩
      change ¬((_ ∧ ((e.symm _).1 = (e.symm _).1 ∨ (e.symm _).2 = (e.symm _).2)) ↔
        (_ ∧ ((e.symm _).1 = (e.symm _).1 ∨ (e.symm _).2 = (e.symm _).2)))
      simp [f,xv,yv,Ne.symm ac,Ne.symm id,Ne.symm ib]

private theorem first_collision {G : Graph} (s : Construction G) (two : 1 < G.n) :
    ∃ i, ∃ hi : i+1 < s.val.length, Function.Injective s.val[i].color ∧
      ∃ x y, x ≠ y ∧ s.val[i+1].color x = s.val[i+1].color y := by
  classical
  obtain ⟨hn,init,_,one,_,_⟩ := s.property
  have len := List.length_pos_iff.mpr hn
  let fail (i : ℕ) := ∃ hi : i < s.val.length, ¬Function.Injective s.val[i].color
  have ex : ∃ i, fail i := by
    refine ⟨s.val.length-1,by omega,?_⟩
    rw [← List.getLast_eq_getElem hn]
    intro inj
    have eq := inj (one (⟨0,by omega⟩ : Fin G.n) ⟨1,two⟩)
    exact Nat.zero_ne_one (congrArg Fin.val eq)
  obtain ⟨hi,bad⟩ := Nat.find_spec ex
  have pos : 0 < Nat.find ex := by
    by_contra! h
    have eq : Nat.find ex = 0 := by omega
    simp only [eq] at bad
    exact bad (List.head_eq_getElem hn ▸ init.2.2)
  let i := Nat.find ex - 1
  have eq : i+1 = Nat.find ex := by dsimp [i]; omega
  have pre : Function.Injective s.val[i].color := by
    by_contra h
    exact Nat.find_min ex (m := i) (by dsimp [i]; omega) ⟨by omega,h⟩
  refine ⟨i,by omega,pre,?_⟩
  simp only [← eq] at bad
  simpa [Function.Injective,and_comm] using bad

private theorem high (k : ℕ) : ∃ G : Graph, k < optimum (.merge 1) G ∧ k < optimum .twin G := by
  let t := 2*(k+2)+4
  have ht : 0 < t := by dsimp [t]; omega
  let G := rook t ht
  obtain ⟨s,opt⟩ := optimal_construction G 1
  have n : 1 < G.n := by
    change 1 < t*t
    have h : 2 ≤ t := by dsimp [t]; omega
    exact lt_of_lt_of_le (by decide : 1 < 2*2) (Nat.mul_le_mul h h)
  have big : k+2 < optimum (.merge 1) G := by
    by_contra! small
    obtain ⟨i,hi,inj,x,y,ne,same⟩ := first_collision s n
    obtain ⟨Z,card,witness⟩ := rook_witnesses ht x y ne
    apply earlier_touch s i hi same Z witness (lt_of_lt_of_le ?_ card) inj.injOn
    dsimp [t]
    omega
  have comp := Lax552819.Widths.conversion G
  exact ⟨G,by omega,by omega⟩

private def withEdge (G : Graph) (a b : Fin G.n) : Graph :=
  {G with edges := G.edges ⊔ SimpleGraph.edge a b}

private def forceEdge {V : Type} (a b : V) (H : PartialGraph V) : PartialGraph V where
  edge := H.edge ⊔ SimpleGraph.edge a b
  nonEdge := H.nonEdge \ SimpleGraph.edge a b
  color := H.color
  disjoint := by
    apply SimpleGraph.disjoint_left.mpr
    rintro x y (old | added) ⟨no,absent⟩
    · exact SimpleGraph.disjoint_left.mp H.disjoint x y old no
    · exact absent added

private theorem partial_ext {V : Type} {H J : PartialGraph V}
    (edge : H.edge = J.edge) (nonEdge : H.nonEdge = J.nonEdge) (col : H.color = J.color) : H = J := by
  cases H; cases J; congr

private theorem force_step {V : Type} (a b : V) {H J : PartialGraph V} (h : IsStep H J) :
    IsStep (forceEdge a b H) (forceEdge a b J) := by
  obtain ⟨P,Q,⟨ne,rfl⟩ | rfl | rfl⟩ := h
  · exact ⟨P,Q,.inl ⟨ne,rfl⟩⟩
  · refine ⟨P,Q,.inr (.inl (partial_ext ?_ rfl rfl))⟩
    ext x y
    simp only [forceEdge,resolvePos,between,SimpleGraph.sup_adj,SimpleGraph.sdiff_adj]
    tauto
  · refine ⟨P,Q,.inr (.inr (partial_ext rfl ?_ rfl))⟩
    ext x y
    simp only [forceEdge,resolveNeg,between,SimpleGraph.sup_adj,SimpleGraph.sdiff_adj]
    tauto

private theorem force_start {V : Type} (a b : V) {H : PartialGraph V} (h : IsInitial H) :
    IsStep H (forceEdge a b H) := by
  refine ⟨H.color a,H.color b,.inr (.inl (partial_ext ?_ ?_ rfl))⟩
  · ext x y
    simp [forceEdge,resolvePos,between,SimpleGraph.fromRel,SimpleGraph.edge_adj,h.1,h.2.1,h.2.2.eq_iff]
    tauto
  · simp [forceEdge,resolvePos,h.2.1]

private theorem force_ball {V : Type} [Finite V] [DecidableEq V] (a b : V) (H : PartialGraph V) (v : V) :
    ((forceEdge a b H).color '' (forceEdge a b H).ball 1 v).ncard ≤ (H.color '' H.ball 1 v).ncard+1 := by
  let mate := if v = a then b else a
  have sub : (forceEdge a b H).color '' (forceEdge a b H).ball 1 v ⊆ insert (H.color mate) (H.color '' H.ball 1 v) := by
    rintro _ ⟨w,hw,rfl⟩
    obtain eq | adj := ball_one hw
    · exact .inr ⟨w,eq ▸ ⟨SimpleGraph.Walk.nil,by simp⟩,rfl⟩
    · by_cases edge : (SimpleGraph.edge a b).Adj v w
      · left
        obtain ⟨va,wb⟩ | ⟨vb,wa⟩ := ((SimpleGraph.edge_adj _ _ _ _).mp edge).1
        · simp [mate,va,wb,forceEdge]
        · have va : v ≠ a := fun e => edge.ne (e.trans wa.symm)
          simp [mate,va,wa,forceEdge]
      · have old : H.resolved.Adj v w := by
          simpa [PartialGraph.resolved,forceEdge,edge] using adj
        exact .inr ⟨w,⟨old.toWalk,by simp⟩,rfl⟩
  exact (Set.ncard_le_ncard sub (((H.ball 1 v).toFinite.image _).insert _)).trans (Set.ncard_insert_le ..)

private theorem increment_merge (G : Graph) (a b : Fin G.n) :
    optimum (.merge 1) (withEdge G a b) ≤ optimum (.merge 1) G + 1 := by
  classical
  obtain ⟨s,opt⟩ := optimal_construction G 1
  obtain ⟨hn,init,steps,one,lastE,lastN⟩ := s.property
  let H := s.val.head hn
  let l := H :: s.val.map (forceEdge a b)
  have nmap : s.val.map (forceEdge a b) ≠ [] := by simpa using hn
  have chain := List.isChain_map_of_isChain (forceEdge a b) (fun _ _ => force_step a b)
    (List.isChain_iff_getElem.mpr steps)
  have allSteps : l.IsChain IsStep := chain.cons_of_ne_nil nmap
    (by simpa [List.head_map] using force_start a b init)
  have last : l.getLast (by simp [l]) = forceEdge a b (s.val.getLast hn) := by
    simp [l,List.getLast_cons nmap]
  have seq : IsConstructionSequence (G.edges ⊔ SimpleGraph.edge a b) l := by
    refine ⟨List.cons_ne_nil _ _,init,List.isChain_iff_getElem.mp allSteps,?_⟩
    rw [last]
    refine ⟨one,by simp [forceEdge,lastE],?_⟩
    ext x y
    simp [forceEdge,lastN,SimpleGraph.compl_adj]
    tauto
  let S : Construction (withEdge G a b) := ⟨l,seq⟩
  have original (K : PartialGraph (Fin G.n)) (hK : K ∈ s.val) (v : Fin G.n) :
      (K.color '' K.ball 1 v).ncard ≤ optimum (.merge 1) G := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hK
    exact (Lax552819.Widths.state_le_width s 1 i hi v).trans_eq opt
  refine (Nat.sInf_le (show constructionWidth 1 S.val ∈ Set.range
    (fun t : Construction (withEdge G a b) => constructionWidth 1 t.val) from ⟨S,rfl⟩)).trans ?_
  apply csSup_le
  · exact ⟨_,0,Nat.zero_lt_succ _,a,rfl⟩
  · rintro _ ⟨i,hi,v,rfl⟩
    have mem : S.val[i] ∈ l := List.getElem_mem hi
    rcases List.mem_cons.mp mem with h | h
    · rw [h]
      exact (original H (List.head_mem hn) v).trans (Nat.le_succ _)
    · obtain ⟨K,hK,e⟩ := List.mem_map.mp h
      rw [← e]
      exact (force_ball a b K v).trans (Nat.add_le_add_right (original K hK v) 1)

private theorem increment_twin (G : Graph) (a b : Fin G.n) :
    optimum .twin (withEdge G a b) ≤ optimum .twin G + 1 := by
  classical
  obtain ⟨s⟩ := optimal_partition G
  let J := (withEdge G a b).edges
  apply Nat.sInf_le
  refine ⟨{ s with redDegree_le := ?_ }⟩
  intro i hi A hA
  let P := s.partition i
  have part := isPartitionFamily_partition s i hi
  have uniq {B C : Finset (Fin G.n)} (hB : B ∈ P) (hC : C ∈ P) {v} (vb : v ∈ B) (vc : v ∈ C) : B = C := by
    by_contra e
    exact Finset.disjoint_left.mp (part.2.1 hB hC e) vb vc
  let v := if a ∈ A then b else a
  obtain ⟨C,hC,vC⟩ := part.2.2 v
  let old : Set (Finset (Fin G.n)) := {B | B ∈ P ∧ B ≠ A ∧ ¬ Homogeneous G.edges A B}
  let new : Set (Finset (Fin G.n)) := {B | B ∈ P ∧ B ≠ A ∧ ¬ Homogeneous J A B}
  have sub : new ⊆ insert C old := by
    rintro B ⟨hB,ne,mixed⟩
    by_cases bc : B = C
    · exact .inl bc
    right
    refine ⟨hB,ne,?_⟩
    have outside : v ∉ B := fun hv => bc (uniq hB hC hv vC)
    have same {x y} (hx : x ∈ A) (hy : y ∈ B) : J.Adj x y ↔ G.edges.Adj x y := by
      change (_ ∨ (SimpleGraph.edge a b).Adj x y) ↔ _
      refine or_iff_left ?_
      intro e
      obtain ⟨ex,ey⟩ | ⟨ex,ey⟩ := ((SimpleGraph.edge_adj _ _ _ _).mp e).1
      · have ha : a ∈ A := ex ▸ hx
        have hv : v = b := if_pos ha
        exact outside (hv ▸ ey ▸ hy)
      · rw [ey] at hy
        have hn : a ∉ A := fun h => ne (uniq hB hA hy h)
        exact outside (by simpa [v,hn] using hy)
    rintro (all | none)
    · exact mixed (.inl fun x hx y hy => (same hx hy).mpr (all x hx y hy))
    · exact mixed (.inr fun x hx y hy e => none x hx y hy ((same hx hy).mp e))
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_insert_le C old).trans
    (Nat.add_le_add_right (s.redDegree_le i hi hA) 1))

private theorem empty_twin (n : ℕ) (hn : 0 < n) : optimum .twin ⟨n,hn,⊥⟩ = 0 := by
  let G : Graph := ⟨n,hn,⊥⟩
  obtain ⟨s⟩ := optimal_partition G
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  refine ⟨{s with redDegree_le := ?_}⟩
  intro i hi A hA
  have hom (B : Finset (Fin n)) : Homogeneous (⊥ : SimpleGraph (Fin n)) A B :=
    .inr fun _ _ _ _ => id
  simp [redDegree,hom]

private theorem tiny : ∃ G : Graph, optimum (.merge 1) G = 1 := by
  let G : Graph := ⟨1,by decide,⊥⟩
  let H : PartialGraph (Fin 1) := unresolved Fin.val
  have seq : IsConstructionSequence G.edges [H] := by
    refine ⟨by simp,⟨rfl,rfl,Fin.val_injective⟩,by simp,fun x y => congrArg H.color (Subsingleton.elim x y),rfl,?_⟩
    ext x y
    simp [G,H,unresolved,Subsingleton.elim x y]
  let s : Construction G := ⟨[H],seq⟩
  refine ⟨G,le_antisymm ((Lax552819.Widths.optimum_le_width G (.merge 1) s).trans ?_)
    (Lax552819.Widths.merge_positive G 1 s)⟩
  apply csSup_le
  · exact ⟨_,0,Nat.zero_lt_succ _,0,rfl⟩
  · rintro _ ⟨i,hi,v,rfl⟩
    exact (Set.ncard_image_le (hs := (s.val[i].ball 1 v).toFinite)).trans (by simpa [G] using (s.val[i].ball 1 v).ncard_le_card)

private def graphAt (n : ℕ) (hn : 0 < n) (l : List (Fin n × Fin n)) : Graph where
  n := n
  nonempty := hn
  edges := l.foldr (fun p J => J ⊔ SimpleGraph.edge p.1 p.2) ⊥

private theorem fill (G : Graph) : ∃ l : List (Fin G.n × Fin G.n), graphAt G.n G.nonempty l = G := by
  classical
  let l := (Finset.univ.filter fun p : Fin G.n × Fin G.n => G.edges.Adj p.1 p.2).toList
  have adj (s : List (Fin G.n × Fin G.n)) (x y : Fin G.n) :
      (graphAt G.n G.nonempty s).edges.Adj x y ↔ ∃ p ∈ s, (SimpleGraph.edge p.1 p.2).Adj x y := by
    induction s with
    | nil => simp [graphAt]
    | cons p s ih => simpa [graphAt,or_comm] using
        (or_congr ih Iff.rfl : ((_ : Prop) ∨ (SimpleGraph.edge p.1 p.2).Adj x y) ↔ _)
  have eq : (graphAt G.n G.nonempty l).edges = G.edges := by
    ext x y
    apply (adj l x y).trans
    constructor
    · rintro ⟨p,hp,e⟩
      have hp' : G.edges.Adj p.1 p.2 := by simpa [l] using hp
      rcases ((SimpleGraph.edge_adj _ _ _ _).mp e).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hp'
      · exact hp'.symm
    · intro e
      exact ⟨(x,y),by simpa [l] using e,(SimpleGraph.edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,e.ne⟩⟩
  exact ⟨l,congrArg (fun E : SimpleGraph (Fin G.n) => (⟨G.n,G.nonempty,E⟩ : Graph)) eq⟩

/--
---
conclusion: Lax552819.Padding.exact_width
---
In a sufficiently large rook graph every vertex pair has many distinguishers
in distinct blocks before the first merge. This forces large radius-one
merge-width and hence large twin-width. Insert its edges one at a time.
Each insertion changes the upward bound in either width by at most $1$,
so the sequence of graphs passes through every requested positive width.
-/
theorem exact_width (q : Base) (k : ℕ) (hk : 0 < k) :
    ∃ G : Graph, optimum q.parameter G = k := by
  classical
  obtain ⟨top,hm,ht⟩ := high k
  obtain ⟨l,full⟩ := fill top
  by_cases small : q = .mergeOne ∧ k = 1
  · obtain ⟨rfl,rfl⟩ := small
    exact tiny
  have base : optimum q.parameter (graphAt top.n top.nonempty []) ≤ k := by
    cases q with
    | twin => exact (empty_twin _ _).le.trans (Nat.zero_le _)
    | mergeOne =>
      have ne : k ≠ 1 := fun e => small ⟨rfl,e⟩
      have h := Lax552819.Widths.conversion (graphAt top.n top.nonempty [])
      have e : optimum .twin (graphAt top.n top.nonempty []) = 0 := empty_twin _ _
      change optimum (.merge 1) _ ≤ _
      omega
  have step (p : Fin top.n × Fin top.n) (s : List (Fin top.n × Fin top.n)) :
      optimum q.parameter (graphAt top.n top.nonempty (p::s)) ≤
        optimum q.parameter (graphAt top.n top.nonempty s)+1 := by
    cases q with
    | twin => exact increment_twin (graphAt top.n top.nonempty s) p.1 p.2
    | mergeOne => exact increment_merge (graphAt top.n top.nonempty s) p.1 p.2
  have hit (s : List (Fin top.n × Fin top.n)) (large : k ≤ optimum q.parameter (graphAt top.n top.nonempty s)) :
      ∃ J : Graph, optimum q.parameter J = k := by
    induction s with
    | nil => exact ⟨_,le_antisymm base large⟩
    | cons p s ih =>
      by_cases prev : k ≤ optimum q.parameter (graphAt top.n top.nonempty s)
      · exact ih prev
      · exact ⟨_,le_antisymm (by have h := step p s; omega) large⟩
  apply hit l
  rw [full]
  cases q <;> first | exact ht.le | exact hm.le

end Lax552819Proofs.ExactWidthGraphs
