import Lax552819.GridBundles
import Lax552819Proofs.GridStrips
import Lax552819Proofs.ContractionStages
import Mathlib.Tactic

set_option synthInstance.maxSize 256

namespace Lax552819Proofs.GridBundles

open Lax552819.GridPhysical Lax552819.GridStrips Lax552819.GridCircuit Lax552819.GridBundles
open Lax552819.ContractionStages Lax552819Proofs.GridStrips Lax228581.TwinWidth

variable {H q n m k p : ℕ} (a : Fin n → Bool)
private def Bundle (K : ℕ) (A : Finset (V H q n m)) := ∃ (x : Fin n) (b : Bool) (i : Fin (side H)) (z : Fin H) (t : ℕ), b=a x ∧
  ∀ v∈A, ∃ r : Fin (groups H), v=.segment x b i r ∧ largeGroup r=z ∧ r.val%(K^8)=t

private def Core (K : ℕ) (A : Finset (V H q n m)) := (∃ v, isCell v=false ∧ A={v}) ∨ Bundle a K A

private def Classes (K : ℕ) (A : Finset (V H q n m)) :=
  (∃ x b i r, A ⊆ line x b i r) ∨ Core a K A

private theorem oldClass (K : ℕ) (A : Finset (V H q n m)) (inside : A ∈ parts (color a)) : Classes a K A := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp inside
  cases h : color a v with
  | inr s =>
    obtain ⟨x,b,i,r⟩:=s
    exact .inl ⟨x,b,i,r, fun z hz => (member a z _ _ _ _ ((Finset.mem_filter.mp hz).2.trans h)).2⟩
  | inl w =>
    have vfree := free_only a v w h
    have nc : isCell v=false := by cases v <;> first | rfl | cases h
    refine .inr (.inl ⟨v,nc,?_⟩)
    ext z
    simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro eq; exact (free_only a z w (eq.trans h)).trans vfree.symm
    · rintro rfl; rfl

private theorem pack_left {K : ℕ} {u c : StripKey H q n m} (h : pack a K u=.inl c) : u=c := by
  cases u with
  | inr s => exact Sum.inl.inj h
  | inl v =>
    cases v with
    | segment x b i r => by_cases e : b=a x <;> simp [pack,e] at h ⊢ <;> exact h
    | _ => exact Sum.inl.inj h

private theorem pack_right {K : ℕ} {v : V H q n m} {x b i z t} (h : grouped a K v=.inr (x,b,i,z,t)) :
    b=a x ∧ ∃ r : Fin (groups H), v=.segment x b i r ∧ largeGroup r=z ∧ r.val%(K^8)=t := by
  cases v with
  | segment y f j s =>
    by_cases good : f=a y
    · simp only [grouped,color,pack,good,if_true,Sum.inr.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
      exact ⟨rfl,s,by rw [good],rfl,rfl⟩
    · simp [grouped,color,pack,good] at h
  | _ => simp [grouped,color,pack] at h

private theorem newClass (K : ℕ) (A : Finset (V H q n m)) (inside : A∈parts (grouped (H:=H) (q:=q) (m:=m) a K)) : Classes a K A := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp inside
  cases h : grouped a K v with
  | inl c =>
    have eq : bag (grouped a K) v=bag (color a) v := by
      ext z
      simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and]
      refine ⟨fun e => (pack_left a (e.trans h)).trans (pack_left a h).symm,fun e => congrArg (pack a K) e⟩
    rw [eq]; exact oldClass a K _ (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩)
  | inr s =>
    obtain ⟨x,b,i,z,t⟩:=s
    exact .inr (.inr ⟨x,b,i,z,t,(pack_right a h).1,fun v hv => (pack_right a ((Finset.mem_filter.mp hv).2.trans h)).2⟩)

private theorem line_cell {x : Fin n} {b i r} {v : V H q n m} (h : v ∈ line x b i r) : isCell v=true := by
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h; cases b <;> rfl

variable (pH : 0<H) (hk : 0<k) (C : Tables k p q) (F : Formula n m)

private theorem twinCore (x : Fin n) (b : Bool) (i : Fin (side H)) (r s : Fin (groups H))
    (eq : r.val%((4*k)^8)=s.val%((4*k)^8)) (v : V H q n m) (nc : isCell v=false) :
    (native pH hk C F).Adj (.segment x b i r) v ↔ (native pH hk C F).Adj (.segment x b i s) v := by
  have code : Lax552819.TupleCycles.cycle (Nat.mul_pos (by decide : 0<4) hk) C.order r.val =
      Lax552819.TupleCycles.cycle (Nat.mul_pos (by decide : 0<4) hk) C.order s.val := congrArg C.order (Fin.ext eq)
  change (_ ≠ v ∧ (relation pH hk C F _ v ∨ relation pH hk C F v _)) ↔
    (_ ≠ v ∧ (relation pH hk C F _ v ∨ relation pH hk C F v _))
  cases v with
  | cell => contradiction
  | state g u => cases g <;> simp [relation,code]
  | _ => simp [relation]

private theorem coreFacts (A : Finset (V H q n m)) (core : Core a (4*k) A) :
    (∀ u∈A, isCell u=false) ∧ (∀ u∈A, ∀ v∈A, ∀ z, isCell z=false →
        ((native pH hk C F).Adj u z ↔ (native pH hk C F).Adj v z)) := by
  rcases core with ⟨u,nc,rfl⟩|⟨x,b,i,B,t,_,all⟩
  · simp [nc]
  · constructor
    · intro u hu; obtain ⟨_,rfl,_,_⟩:=all u hu; rfl
    · intro u hu v hv z hz
      obtain ⟨r,rfl,_,ht⟩:=all u hu
      obtain ⟨s,rfl,_,hs⟩:=all v hv
      exact twinCore pH hk C F x b i r s (ht.trans hs.symm) z hz

private theorem homogeneous (A B : Finset (V H q n m)) (ac : Core a (4*k) A) (bc : Core a (4*k) B) :
    Homogeneous (native pH hk C F) A B := by
  have ga := coreFacts a pH hk C F A ac
  have gb := coreFacts a pH hk C F B bc
  by_cases edge : ∃ x∈A, ∃ y∈B,(native pH hk C F).Adj x y
  · obtain ⟨x,hx,y,hy,e⟩ := edge
    exact .inl fun u hu v hv => ((gb.2 y hy v hv u (ga.1 u hu)).mp ((ga.2 x hx u hu y (gb.1 y hy)).mp e).symm).symm
  · push Not at edge; exact .inr edge

private def anchor (x : Fin n) (b : Bool) (i : Fin (side H)) (r : Fin (groups H)) : V H q n m :=
  if b then .cell x i (finProdFinEquiv (r,(⟨0,pH⟩ : Fin H))) else .cell x (finProdFinEquiv (r,(⟨0,pH⟩ : Fin H))) i

private theorem same_strip (x : Fin n) (b : Bool) (i : Fin (side H)) (r : Fin (groups H))
    (u : V H q n m) (cell : isCell u=true) (chosen : b=a x) (adj : (native pH hk C F).Adj (.segment x b i r) u) :
    color a u = color a (anchor pH x b i r) := by
  cases u with
  | cell y l t =>
    rcases (cell_adj pH hk C F y l t _).mp adj.symm with no|eq|eq
    · contradiction
    all_goals
      obtain ⟨rfl,rfl,rfl,rfl⟩ := Vertex.segment.inj eq
      simp [color,anchor,←chosen,intervalOf]
  | _ => contradiction

private theorem budget {X : Type} [DecidableEq X] (f : StripKey H q n m → X)
    (cl : ∀ B∈parts (fun v => f (color a v)), Classes a (4*k) B) (A : Finset (V H q n m)) (ac : Classes a (4*k) A) :
    (mixed (native pH hk C F) A (parts (fun v => f (color a v)))).ncard ≤ 3*H := by
  classical
  let G := native pH hk C F
  let P := parts fun v => f (color a v)
  have bound (Z : Finset (V H q n m)) (size : Z.card ≤ 3*H)
      (hit : ∀ B∈mixed G A P, ∃ v∈Z,v∈B) := (ContractionStages.mixed_witness_bound G A P (partition_parts _) Z hit).trans size
  rcases ac with ⟨x,b,i,r,sub⟩|core
  · let Z := A.biUnion (neighbors G)
    apply bound Z
    · have count := Finset.card_biUnion_le_card_mul A (neighbors G) 3 (fun u hu => by
        have cell := line_cell (sub hu); cases u <;> first | contradiction | apply cell_degree)
      have sz := (Finset.card_le_card sub).trans (size_line x b i r)
      exact count.trans (by omega)
    · intro B hB
      obtain ⟨u,hu,v,hv,edge⟩ := ContractionStages.touches G hB.2
      exact ⟨v,Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩⟩,hv⟩
  · have cellTarget (B) (hb : B∈mixed G A P) (v) (hv : v∈B) : isCell v=true := by
      rcases cl B hb.1 with ⟨_,_,_,_,sub⟩|bc
      · exact line_cell (sub hv)
      · exact (hb.2 (homogeneous a pH hk C F A B core bc)).elim
    rcases core with ⟨u,_,rfl⟩|⟨x,b,i,z,t,chosen,all⟩
    · let Z := neighbors G u ∩ Finset.univ.filter (fun v => isCell v)
      apply bound Z ((incoming pH hk C F u).trans (by omega))
      intro B hB
      obtain ⟨v,hv,w,hw,edge⟩ := ContractionStages.touches G hB.2
      have eq := Finset.mem_singleton.mp hv
      exact ⟨w,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ edge⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,cellTarget B hB w hw⟩⟩,hw⟩
    · let anchors (j : Fin H) := anchor (q:=q) (m:=m) pH x b i (finProdFinEquiv (z,j))
      apply bound (Finset.univ.image anchors) (Finset.card_image_le.trans (by simp; omega))
      intro B hB
      obtain ⟨v,hv,u,hu,edge⟩ := ContractionStages.touches G hB.2
      obtain ⟨r,rfl,group,_⟩ := all v hv
      let j := (finProdFinEquiv.symm r : Fin H × Fin H).2
      have idr : finProdFinEquiv (z,j)=r := by rw [←group]; exact finProdFinEquiv.apply_symm_apply r
      have same := same_strip a pH hk C F x b i r u (cellTarget B hB u hu) chosen edge
      refine ⟨anchors j,Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hB.1
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change f (color a (anchor pH x b i (finProdFinEquiv (z,j)))) = _
      rw [idr,←same]
      exact (Finset.mem_filter.mp hu).2

/--
---
conclusion: Lax552819.GridBundles.initial
---
Every cell strip has at most $3H$ neighbors. Within one segment part all vertices have identical adjacency on noncells because the complete tuples agree. Its incident cells occupy at most one chosen strip per segment in the group, hence at most $H$ strips. Apply binary interpolation to these two partitions after the first strip stage.
-/
theorem initial :
    Relation.ReflTransGen (Step (native pH hk C F) (6*H+1)) (singletonPartition _) (parts (grouped (H:=H) (q:=q) (n:=n) (m:=m) a (4*k))) := by
  apply (Lax552819.GridStrips.first_stage pH hk C F a).trans
  apply Lax552819.ContractionStages.interpolate _ _ _ _ (partition_parts _) (partition_parts _)
  · intro A hA; obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hA
    exact ⟨bag (grouped a (4*k)) v, Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩,
      fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg (pack a (4*k)) (Finset.mem_filter.mp hu).2⟩⟩
  · intro A ha
    have ac := newClass a (4*k) A ha
    have lo := budget a pH hk C F id (oldClass a (4*k)) A ac
    have hi := budget a pH hk C F (pack a (4*k)) (newClass a (4*k)) A ac
    change (mixed _ A (parts (fun v => id (color a v)))).ncard + (mixed _ A (parts (fun v => pack a (4*k) (color a v)))).ncard + 1 ≤ _
    omega

end Lax552819Proofs.GridBundles
