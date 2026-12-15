import Lax552819Proofs.StateGraph
import Lax552819.GroupBalls

namespace Lax552819Proofs.StateGraph
open Lax552819.WireNetwork Lax552819.StateModel
open Lax552819.MCP Lax552819.Widths Lax552819Proofs.WireBoard Lax552819Proofs.Strands
open Lax552819Proofs.Monotone
variable {C : Circuit} {s m y : ℕ}

open Lax552819.GroupBalls Finset
abbrev Area (C : Circuit) (s : ℕ) := Site C s ⊕ Fin C.lists
def major : Area C s → Prop
  | .inl _ => False
  | .inr _ => True

def axis : Vertex C s m y → Area C s
  | .node u _ => .inl u
  | .pin l _ => .inr l

def step (A : C.I → Prop) : Area C s → Area C s → Prop
  | .inl u, .inl v => ∃ d : Seg C s, tail d = u ∧ head d = v
  | .inr l, .inl v => ∃ i, v = inputSite s i ∧ i.1=l ∧ A i
  | _,_ => False

def routes (s : ℕ) (A : C.I → Prop) := SimpleGraph.fromRel (step (s:=s) A)

theorem area_degree (A : C.I → Prop) (u : Area C s) :
    ((Lax552819.GroupBalls.ordinary (routes s A) major).neighborSet u).ncard ≤ 14 := by
  cases u with
  | inr l =>
    have no : (Lax552819.GroupBalls.ordinary (routes s A) major).neighborSet (.inr l) = ∅ :=
      Set.eq_empty_of_forall_notMem (fun _ h => h.2.1 trivial)
    simp [no]
  | inl a =>
    let next := (univ.filter fun d : Seg C s => tail d = a).image head
    let prev := (univ.filter fun d : Seg C s => head d = a).image tail
    let all := (next ∪ prev).image (Sum.inl (β:=Fin C.lists))
    have sub : (Lax552819.GroupBalls.ordinary (routes s A) major).neighborSet (.inl a) ⊆
        (all : Set (Area C s)) := by
      intro b e
      cases b with
      | inr l => exact (e.2.2 trivial).elim
      | inl b =>
        apply mem_image.mpr
        refine ⟨b,mem_union.mpr ?_,rfl⟩
        rcases e.1.2 with ⟨d,hd,eq⟩|⟨d,eq,hd⟩
        · exact .inl (mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,hd⟩,eq⟩)
        · exact .inr (mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,hd⟩,eq⟩)
    have p : #next ≤ 7 := card_image_le.trans (segment_bound a tail (.inr rfl))
    have q : #prev ≤ 7 := card_image_le.trans (segment_bound a head (.inl rfl))
    rw [show 14 = (7:ℕ)+7 by rfl]
    exact (Set.ncard_le_ncard sub).trans (by
      rw [Set.ncard_coe_finset]
      exact card_image_le.trans ((card_union_le ..).trans (Nat.add_le_add p q)))

noncomputable def height (s : ℕ) (f : Core C → Bool) (a : Link C) (t : ℕ) :=
  if f (src a) then (if f (dst a) then 0 else t)
  else if f (dst a) then s+1-t else s+1

noncomputable def distance (f : Core C → Bool) : Site C s → ℕ
  | .core v => if f v then 0 else s+1
  | .strand a j => height s f a (j.val+1)

theorem slope (f : Core C → Bool) (d : Seg C s) :
    distance f (tail d) ≤ distance f (head d)+1 ∧
    distance f (head d) ≤ distance f (tail d)+1 := by
  have p : distance f (tail d) = height s f d.1 d.2.val := by
    unfold tail
    split
    · rename_i e
      simp [distance,height,e]
    · simp only [distance]
      rw [Nat.sub_add_cancel (by omega)]
  have q : distance f (head d) = height s f d.1 (d.2.val+1) := by
    unfold head
    split
    · rfl
    · have e : d.2.val=s := by omega
      cases h : f (src d.1) <;> simp [distance,height,e,h]
  rw [p,q]
  unfold height
  split_ifs <;> omega

theorem lipschitz {I : Type} {K : SimpleGraph I} (d : I → ℕ)
    (le : ∀ x y, K.Adj x y → d y ≤ d x+1) {x y : I} {r : ℕ} (w : y ∈ ball K x r) :
    d y ≤ d x+r := by
  obtain ⟨w,h⟩ := w
  suffices d y ≤ d x + w.length by omega
  clear h
  induction w with
  | nil => simp
  | @cons x y z e w ih =>
    have := le _ _ e
    rw [SimpleGraph.Walk.length_cons]
    omega

def listTest (l : Fin C.lists) : Core C → Bool
  | .raw i => decide (i.1 = l)
  | _ => false

noncomputable def depth (l : Fin C.lists) : Area C s → ℕ
  | .inl v => distance (listTest l) v
  | .inr j => if j=l then 0 else s+1

theorem step_depth (A : C.I → Prop) (l : Fin C.lists) (a b : Area C s) (h : step A a b) :
    depth l a ≤ depth l b + 1 ∧ depth l b ≤ depth l a + 1 := by
  cases a with
  | inl u =>
    cases b with
    | inl v =>
      obtain ⟨d,rfl,rfl⟩ := h
      exact slope _ _
    | inr j => exact False.elim h
  | inr j =>
    cases b with
    | inl v =>
      obtain ⟨i,rfl,rfl,_⟩ := h
      simp [depth,distance,listTest,inputSite]
    | inr j => exact False.elim h

theorem far (A : C.I → Prop) {r : ℕ} (gap : 2*r ≤ s) (a b : Area C s)
    (ma : major a) (mb : major b) (w : b ∈ ball (routes s A) a (2*r)) : a=b := by
  cases a with
  | inl => contradiction
  | inr l =>
    cases b with
    | inl => contradiction
    | inr j =>
      have le (x z : Area C s) (e : (routes s A).Adj x z) : depth l z ≤ depth l x+1 :=
        e.2.elim (fun h => (step_depth A l _ _ h).2) (fun h => (step_depth A l _ _ h).1)
      have h := lipschitz _ le w
      by_contra ne
      have nej : j ≠ l := fun he => ne (by rw [he])
      simp [depth,nej] at h
      omega

theorem local_core (A : C.I → Prop) {r : ℕ} (gap : r ≤ s) (a : Core C) {v : Area C s}
    (w : v ∈ ball (Lax552819.GroupBalls.ordinary (routes s A) major) (.inl (.core a)) r) :
    ∃ u, v = .inl u ∧ (u = .core a ∨ Ordinary u) := by
  let f : Core C → Bool := fun b => decide (b=a)
  let phi : Area C s → ℕ := Sum.elim (distance f) (fun _ => s+1)
  have h (x z : Area C s) (e : (Lax552819.GroupBalls.ordinary (routes s A) major).Adj x z) :
      phi z ≤ phi x+1 := by
    cases x with
    | inr => exact (e.2.1 trivial).elim
    | inl x =>
      cases z with
      | inr => exact (e.2.2 trivial).elim
      | inl z =>
        rcases e.1.2 with ⟨d,rfl,rfl⟩|⟨d,rfl,rfl⟩
        · exact (slope f d).2
        · exact (slope f d).1
  have bound := lipschitz _ h w
  cases v with
  | inr => simp [phi,distance,f] at bound; omega
  | inl u =>
    refine ⟨u,rfl,?_⟩
    cases u with
    | strand d j => exact .inr (by intro i; simp [inputSite])
    | core b =>
      by_cases hba : b=a
      · exact .inl (by rw [hba])
      simp [phi,f,distance,hba] at bound
      omega

end Lax552819Proofs.StateGraph
