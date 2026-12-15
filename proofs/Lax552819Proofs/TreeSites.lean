import Lax552819Proofs.TreeRouting
import Lax552819Proofs.StateLayout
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

open Lax552819Proofs.TreeRouting
variable {M H : ℕ}

abbrev Token (C : Circuit) (s m : ℕ) := Site C s ⊕ (Fin C.lists × Fin m)
abbrev Hub (C : Circuit) := Core C ⊕ Fin C.lists
abbrev Paint (C : Circuit) (s m : ℕ) := Token C s m ⊕ ℕ

def token : Vertex C s m y → Token C s m
  | .node u _ => .inl u
  | .pin l j => .inr (l,j)

def home : Core C → Hub C
  | .raw i => .inr i.1
  | a => .inl a

def estate (C : Circuit) := Labels.plus (coreCode C) (Labels.basic C.lists)
def address (a : Hub C) := ((estate C).code a).val

def houses (s m : ℕ) : Hub C → Finset (Token C s m)
  | .inl u => {.inl (.core u)}
  | .inr l => (univ.image (fun j => Sum.inl (inputSite s (l,j) : Site C s))) ∪
      univ.image (fun j => Sum.inr (l,j))

def residents (C : Circuit) (s m n : ℕ) : Finset (Token C s m) :=
  if h : n < (estate C).size then houses s m ((estate C).code.symm ⟨n,h⟩) else ∅

theorem house_size (h : Hub C) : #(houses s m h) ≤ C.arity + m + 1 := by
  cases h with
  | inl u => simp [houses]
  | inr l =>
    refine (card_union_le ..).trans ?_
    exact (Nat.add_le_add card_image_le card_image_le).trans (by simp)

theorem resident_size (C : Circuit) (s m n : ℕ) :
    #(residents C s m n) ≤ C.arity + m + 1 := by
  unfold residents
  split
  · exact house_size _
  · simp

theorem residence (s m : ℕ) (h : Hub C) : residents C s m (address h) = houses s m h := by
  unfold residents address
  rw [dif_pos (Fin.isLt _)]
  simp

theorem core_house (s m : ℕ) (u : Core C) :
    Sum.inl (.core u) ∈ residents C s m (address (home u)) := by
  rw [residence]
  cases u with
  | raw i =>
    exact mem_union.mpr (.inl (mem_image.mpr ⟨i.2,mem_univ _,rfl⟩))
  | _ => exact mem_singleton_self _

theorem pin_house (s : ℕ) (l : Fin C.lists) (j : Fin m) :
    Sum.inr (l,j) ∈ residents C s m (address (C:=C) (.inr l)) := by
  rw [residence]
  exact mem_union.mpr (.inr (mem_image.mpr ⟨j,mem_univ _,rfl⟩))

structure Room (C : Circuit) (s M H : ℕ) : Prop where
  base : 2 ≤ M
  long : 2*H+2 ≤ s
  space : (estate C).size ≤ M^H

noncomputable def route (M H : ℕ) : Token C s m → ℕ
  | .inl (.core a) => address (home a)
  | .inl (.strand a j) =>
    walk M H s (address (home (src a))) (address (home (dst a))) j.val
  | .inr (l,_) => address (C:=C) (.inr l)

theorem termini (h : Room C s M H) (d : Seg C s) :
    Near M (route (m:=m) M H (.inl (tail d))) (route (m:=m) M H (.inl (head d))) := by
  have len := h.long
  have cap (u : Core C) : address (home u) < M^H := lt_of_lt_of_le (Fin.isLt _) h.space
  unfold tail head
  split_ifs with ht hh hh
  · left; simp [route,ht,walk_left]
  · omega
  · simp only [route]
    have pos := h.base
    have path := walk_step (by omega) len (cap (src d.1)) (cap (dst d.1)) (d.2.val-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d.2.val)] at path
    exact path
  · have endpt : d.2.val = s := by omega
    left; simp only [route,endpt,walk_right _ _ len]

inductive Touch : Token C s m → Token C s m → Prop
  | arc (d : Seg C s) : Touch (.inl (tail d)) (.inl (head d))
  | mark (i : C.I) (j : Fin m) : Touch (.inr (i.1,j)) (.inl (inputSite s i))

theorem contacts {v w : Vertex C s m y} (h : relation v w) : Touch (token v) (token w) := by
  cases v with
  | node =>
    cases w with
    | pin => exact h.elim
    | node =>
      obtain ⟨d,rfl,rfl,_⟩ := h
      exact .arc _
  | pin =>
    cases w with
    | pin => exact h.elim
    | node =>
      obtain ⟨i,e,rfl,_⟩ := h
      obtain rfl := raw_eq.mp e
      exact .mark _ _

def Touches (a b : Token C s m) := Touch a b ∨ Touch b a

theorem contact {v w : Vertex C s m y} (h : (graph C s m y).Adj v w) :
    Touches (token v) (token w) := h.2.imp contacts contacts

theorem route_near (q : Room C s M H) {a b : Token C s m} (edge : Touches a b) :
    Near M (route M H a) (route M H b) := by
  have f {u v : Token C s m} (e : Touch u v) : Near M (route M H u) (route M H v) := by
    cases e with
    | arc d => exact termini q d
    | mark => exact .inl rfl
  exact edge.elim f (fun h => (f h).symm)

noncomputable def adjacent : Token C s m → Finset (Token C s m)
  | .inr _ => ∅
  | .inl u =>
    let f := (univ.filter fun d : Seg C s => tail d=u).image head
    let g := (univ.filter fun d : Seg C s => head d=u).image tail
    (f ∪ g).image Sum.inl

theorem adjacent_size (a : Token C s m) : #(adjacent a) ≤ 14 := by
  cases a with
  | inr => simp [adjacent]
  | inl u =>
    refine card_image_le.trans ((card_union_le ..).trans ?_)
    exact Nat.add_le_add (card_image_le.trans (segment_bound u tail (.inr rfl)))
      (card_image_le.trans (segment_bound u head (.inl rfl)))

theorem local_touch (M H : ℕ) {a b : Token C s m} (e : Touches a b) :
    b ∈ adjacent a ∪ residents C s m (route M H a) := by
  apply mem_union.mpr
  rcases e with e|e
  · cases e with
    | arc d => exact .inl (mem_image.mpr ⟨_,mem_union.mpr (.inl
        (mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩)),rfl⟩)
    | mark i j => exact .inr (core_house _ _ (.raw i))
  · cases e with
    | arc d => exact .inl (mem_image.mpr ⟨_,mem_union.mpr (.inr
        (mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩)),rfl⟩)
    | mark i j => exact .inr (pin_house _ _ _)

theorem last_house (q : Room C s M H) (d : Seg C s) (u : Core C) (eq : head d = .core u) :
    Sum.inl (head d) ∈ residents C s m (route (m:=m) M H (.inl (tail d))) := by
  obtain ⟨rfl,h⟩ := (head_core ..).mp eq
  rw [eq]
  have len := q.long
  have z : d.2.val = s := by rw [h]; rfl
  have place : route (m:=m) M H (.inl (tail d)) = address (home (dst d.1)) := by
    simp [tail,z,show s≠0 by omega,route,walk_right _ _ len]
  rw [place]
  exact core_house _ _ _

theorem first_house (q : Room C s M H) (d : Seg C s) (u : Core C) (eq : tail d = .core u) :
    Sum.inl (tail d) ∈ residents C s m (route (m:=m) M H (.inl (head d))) := by
  obtain ⟨rfl,h⟩ := (tail_core ..).mp eq
  rw [eq]
  have len := q.long
  have place : route (m:=m) M H (.inl (head d)) = address (home (src d.1)) := by
    simp [head,h,show 0 < s by omega,route,walk_left]
  rw [place]
  exact core_house _ _ _

theorem outer (q : Room C s M H) {a b : Token C s m} (e : Touches a b) :
    b ∈ residents C s m (route M H a) ∨ ∃ t j, b = .inl (.strand t j) := by
  rcases e with e|e
  · cases e with
    | arc d =>
      cases h : head d with
      | strand t j => exact .inr ⟨t,j,rfl⟩
      | core u => exact .inl (h ▸ last_house q d u h)
    | mark i j => exact .inl (core_house _ _ (.raw i))
  · cases e with
    | arc d =>
      cases h : tail d with
      | strand t j => exact .inr ⟨t,j,rfl⟩
      | core u => exact .inl (h ▸ first_house q d u h)
    | mark i j => exact .inl (pin_house _ _ _)


end Lax552819Proofs.StateGraph
