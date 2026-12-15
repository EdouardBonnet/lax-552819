import Lax552819Proofs.StateInk

namespace Lax552819Proofs.StateGraph
open Lax552819.WireNetwork Lax552819.StateModel
open Lax552819.MCP Lax552819.Widths Lax552819Proofs.WireBoard Lax552819Proofs.Strands
open Lax552819Proofs.Monotone
variable {C : Circuit} {s m y : ℕ}

open Lax552819 Lax552819.GroupBalls Lax552819.GridStrips Lax552819.LabelSteps
open Lax552819.RedSupport Lax552819.ContractionStages Lax228581.TwinWidth
open Finset Vertex
variable {X : C.Choice} {r : ℕ}
variable {k : Hue C s m y} {Z : Finset (Site C s)} {extra : Option (Site C s)}


theorem projected_edge (h : Audit X Z extra k) {A B : Finset (Vertex C s m y)}
    (ha : A ∈ parts (label k)) (hb : B ∈ parts (label k))
    (bad : ¬ Homogeneous (graph C s m y) A B)
    {x z : Vertex C s m y} (hx : x ∈ A) (hz : z ∈ B) (rel : relation x z) :
    step (active X Z extra) (axis x) (axis z) := by
  cases x with
  | node u a =>
    cases z with
    | pin => exact False.elim rel
    | node v b =>
      obtain ⟨d,e,f,_⟩ := rel
      exact ⟨d,e,f⟩
  | pin l j =>
    cases z with
    | pin => exact False.elim rel
    | node v a =>
      obtain ⟨i,eq,rfl,bit0⟩ := rel
      obtain rfl := raw_eq.mp eq
      refine ⟨i,rfl,rfl,?_⟩
      by_contra off
      apply bad
      left
      intro w hw t ht
      have e := same ha hw hx
      have f := same hb ht hz
      cases w with
      | node => contradiction
      | pin l' j' =>
        simp only [label,Sum.inr.injEq,Prod.mk.injEq] at e
        rw [e.1,e.2]
        cases t with
        | pin => contradiction
        | node u b =>
          simp only [label,Sum.inl.injEq,Prod.mk.injEq] at f
          obtain ⟨rfl,key⟩ := f
          rw [pins]
          exact ⟨i,eq,rfl,by rw [h.bits i off b a key]; exact bit0⟩

theorem red_step (h : Audit X Z extra k) (A B : Finset (Vertex C s m y))
    (e : (red (graph C s m y) (parts (label k))).Adj A B) :
    (district A = district B ∨ (routes s (active X Z extra)).Adj (district A) (district B)) ∧
      B ∈ swatch k Z (district B) := by
  obtain ⟨ha,hb,bad⟩ := Lax552819Proofs.RedSupport.edge_mixed e
  have other := (Lax552819Proofs.RedSupport.edge_mixed e.symm).2.2
  obtain ⟨x,hx,z,hz,adj⟩ := Lax552819Proofs.ContractionStages.touches _ bad
  rw [district_eq ha hx,district_eq hb hz]
  refine ⟨?_,swatch_mem h hb ha other hz hx adj.symm⟩
  by_cases eq : axis x = axis z
  · exact .inl eq
  · exact .inr ⟨eq,adj.2.imp (projected_edge h ha hb bad hx hz) (projected_edge h hb ha other hz hx)⟩

def ringAt (s : ℕ) (l : Fin C.lists) (j : Fin C.arity) : Area C s :=
  .inl (inputSite s (l,j))

def finished (Z : Finset (Site C s)) : Area C s → Finset (Area C s)
  | .inl _ => ∅
  | .inr l => (univ.filter (fun j => inputSite s (l,j) ∈ Z)).image (ringAt s l)

def extras (X : C.Choice) (extra : Option (Site C s)) : Area C s → Finset (Area C s)
  | .inl _ => ∅
  | .inr l => insert (.inr l) ((X l).image (ringAt s l) ∪ extra.toFinset.image Sum.inl)

theorem neighbors (X : C.Choice) (Z : Finset (Site C s)) (extra : Option (Site C s))
    (a : Area C s) (h : major a) (z : Area C s)
    (e : z=a ∨ (routes s (active X Z extra)).Adj a z) :
    z ∈ finished Z a ∨ z ∈ extras X extra a := by
  cases a with
  | inl => contradiction
  | inr l =>
    rcases e with rfl | e
    · exact .inr (mem_insert_self ..)
    cases z with
    | inr j => rcases e.2 with e|e <;> contradiction
    | inl u =>
      rcases e.2 with e|e
      · obtain ⟨⟨k,j⟩,rfl,rfl,cond⟩ := e
        rcases cond with chosen | done | other
        · exact .inr (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ chosen)))
        · exact .inl (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,done⟩))
        · exact .inr (mem_insert_of_mem (mem_union_right _
            (mem_image_of_mem _ (by simp [other]))))
      · contradiction

theorem fans (thin : Thin X) (Z : Finset (Site C s)) (extra : Option (Site C s))
    (a : Area C s) (h : major a) : #(finished Z a) ≤ cap C m y ∧ #(extras X extra a) ≤ 3 := by
  cases a with
  | inl => contradiction
  | inr l =>
    constructor
    · unfold finished cap
      refine card_image_le.trans ((card_filter_le ..).trans ?_)
      rw [card_univ,Fintype.card_fin]
      omega
    · unfold extras
      have he : #(extra.toFinset) ≤ 1 := by cases extra <;> simp
      exact (card_insert_le ..).trans (Nat.add_le_add_right
        ((card_union_le ..).trans (Nat.add_le_add (card_image_le.trans (thin l)) (card_image_le.trans he))) 1)

theorem light (h : Audit X Z extra k) (gap : 2*r ≤ s)
    (a : Area C s) (ma : major a) (z : Area C s) (hz : z ∈ finished Z a)
    (i : Area C s)
    (walk : i ∈ ball (Lax552819.GroupBalls.ordinary (routes s (active X Z extra)) major) z r) :
    #(swatch k Z i) ≤ 1 := by
  cases a with
  | inl => contradiction
  | inr l =>
    obtain ⟨j,mem,rfl⟩ := mem_image.mp hz
    have done : inputSite s (l,j) ∈ Z := (mem_filter.mp mem).2
    obtain ⟨u,rfl,same⟩ := local_core _ (by omega : r ≤ s) (.raw (l,j)) walk
    have hu : u ∈ Z := same.elim (fun e => e.symm ▸ done) (h.first _ done u)
    simp [swatch,hu]

theorem audited (thin : Thin X) (h : Audit X Z extra k) (gap : 2*r ≤ s) :
    Lax552819.RadiusFinish.Good (graph C s m y) r (radiusLimit C r m y) (parts (label k)) := by
  intro A _
  exact Lax552819.GroupBalls.linear _ _ _ _ _ (red_step h)
    r (cap C m y) 14 1 1 3 (by unfold cap; omega)
    (far _ gap) (area_degree _) (fun i => by simpa using swatch_size k Z i)
    (finished Z) (extras X extra) (neighbors X Z extra)
    (fans thin Z extra) (light h gap) A

theorem ball_degree {U : Type} [Fintype U] {G : SimpleGraph U} {P : Blocks U} {b : ℕ}
    (hr : 0 < r) (good : Lax552819.RadiusFinish.Good G r b P) :
    ∀ A ∈ P, redDegree G P A ≤ b := by
  classical
  intro A ha
  have h : {B | B ∈ P ∧ B ≠ A ∧ ¬Homogeneous G A B} ⊆ ball (red G P) A r := by
    rintro B ⟨hb,ne,bad⟩
    have e : (red G P).Adj A B := ⟨ne.symm,.inl ⟨ha,hb,bad⟩⟩
    exact ⟨e.toWalk,by simpa using (show 1 ≤ r by omega)⟩
  exact (Set.ncard_le_ncard h).trans (good A ha)

end Lax552819Proofs.StateGraph
