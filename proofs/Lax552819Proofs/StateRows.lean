import Lax552819Proofs.StateView

namespace Lax552819Proofs.StateGraph
open Lax552819.WireNetwork Lax552819.StateModel
open Lax552819.MCP Lax552819.Widths Lax552819Proofs.WireBoard Lax552819Proofs.Strands
open Lax552819Proofs.Monotone
variable {C : Circuit} {s m y : ℕ}

open Vertex Finset
namespace View
variable (V : View C s m y)

def Clear (V : View C s m y) :=
  ∀ i : C.I, Function.Injective (V.color (tail (.back i,Fin.last s)))

def Tripped (V : View C s m y) (hs : 0 < s) (i : C.I) :=
  ¬Function.Injective (V.color (first hs i))

def onRow (i : C.I) (g : Label m y) (b : Label m y) :=
  V.color (inputSite s i) (g,b)

noncomputable def rows (i : C.I) : Finset (Label m y) := by
  classical
  exact univ.filter (fun g => ¬Function.Injective (V.onRow i g))

theorem rows_iff {i : C.I} {g : Label m y} :
    g ∈ V.rows i ↔ ¬Function.Injective (V.onRow i g) := by
  classical
  simp [rows]

def zone (u : Site C s) (a b : State m y) :=
  V.seen (.node u a) ∪ V.seen (.node u b)

theorem bound_zone (u : Site C s) (a b : State m y) :
    #(V.zone u a b) ≤ 2*y^2 := by
  exact (card_union_le _ _).trans ((Nat.add_le_add (V.bound _) (V.bound _)).trans
    (by omega))

theorem distinguish (u : Site C s) (a : State m y) (v : Site C s) (b : State m y)
    (w : Site C s) (c : State m y) (eq : V.color u a = V.color v b)
    (ne : w ≠ u) (nf : w ≠ v)
    (mix : ¬ ((graph C s m y).Adj (.node w c) (.node u a) ↔
      (graph C s m y).Adj (.node w c) (.node v b))) :
    V.color w c ∈ V.seen (.node u a) ∪ V.seen (.node v b) :=
  (V.detect u a v b _ eq (node_ne _ _ ne.symm) (node_ne _ _ nf.symm) mix).2 w c rfl

theorem guard_ne (_hs : 2 ≤ s) (i k : C.I) :
    tail (.back i,Fin.last s) ≠ inputSite s k := by
  rw [Ne,leaves_input]
  simp

theorem separate (d : Scale m y) (hs : 2 ≤ s) (guard : V.Clear)
    {i k : C.I} {a b : State m y}
    (same : V.color (inputSite s i) a = V.color (inputSite s k) b) :
    i=k ∧ a.1=b.1 := by
  by_contra e
  have diff : ∃ j : Fin m, ¬ (bit a.1 j = true ↔ i=k ∧ bit b.1 j = true) := by
    by_cases h : i=k
    · obtain ⟨j,hj⟩ := difference d (a:=a.1) (b:=b.1) (fun p => e ⟨h,p⟩)
      exact ⟨j,fun h' => hj (Bool.eq_iff_iff.mpr (by simpa [h] using h'))⟩
    · obtain ⟨j,hj⟩ := nonzero d a.1
      exact ⟨j,by simp [h,hj]⟩
  obtain ⟨j,hj⟩ := diff
  let u : Site C s := tail (.back i,Fin.last s)
  let f : Fin y × Label m y → ℕ := V.color u ∘ slice (false,j)
  let A := V.seen (.node (inputSite s i) a) ∪ V.seen (.node (inputSite s k) b)
  have inj : Function.Injective f := (guard i).comp (slice_inj _)
  have sub : univ.image f ⊆ A := by
    intro r hr
    obtain ⟨w,_,rfl⟩ := mem_image.mp hr
    apply V.distinguish _ _ _ _ u (slice (false,j) w) same (guard_ne hs _ _) (guard_ne hs _ _)
    rw [guard_arc hs,guard_arc hs]
    exact fun h => hj (by simpa [slice,slot] using h)
  have aBound : #A ≤ 2*y^2 :=
    (card_union_le ..).trans ((Nat.add_le_add (V.bound _) (V.bound _)).trans (by omega))
  have bound := (card_le_card sub).trans aBound
  rw [card_image_of_injective _ inj,card_univ] at bound
  exact (size_slot d).not_ge (by omega)

theorem exposed (hs : 2 ≤ s) (d : Scale m y) {i : C.I} (trip : V.Tripped (by omega) i) :
    ∃ (j : J m) (A : Finset ℕ), #A ≤ 2*y^2 ∧
      ∀ r : Fin y, ∀ b, V.onRow i (j,r) b ∈ A := by
  unfold Tripped Function.Injective at trip
  push Not at trip
  obtain ⟨a,b,he,ne⟩ := trip
  obtain ⟨j,diff⟩ := varies d ne
  let v := first (show 0<s by omega) i
  refine ⟨j,V.zone v a b,V.bound_zone ..,?_⟩
  intro r c
  let e : Seg C s := (.exit i,0)
  have start : tail e = inputSite s i := tail_first _
  have stop : head e = v := head_step (.exit i) (⟨0,by omega⟩ : Fin s)
  have different : inputSite s i ≠ v := start ▸ stop ▸ distinct hs e
  apply V.distinguish v a v b _ ((j,r),c) he different different
  rw [← start,← stop,arc hs,arc hs]
  have normal : Ordinary (head e) := by rw [stop]; intro k; simp [v,first,inputSite]
  have covers : covers (face e) j.1 := Or.inl (face_step (.exit i) (⟨0,by omega⟩ : Fin s))
  change ¬ (reads e j a = true ↔ reads e j b = true)
  rw [reads_of_cover a normal covers,reads_of_cover b normal covers]
  exact fun h => diff (Bool.eq_iff_iff.mpr h)

theorem many_rows (hs : 2 ≤ s) (d : Scale m y) (guard : V.Clear)
    {i : C.I} (trip : V.Tripped (by omega) i) : y ≤ 2 * #(V.rows i) := by
  classical
  obtain ⟨j,A,bound,all⟩ := V.exposed hs d trip
  let good (r : Fin y) := Function.Injective (V.onRow i (j,r))
  let R := univ.filter good
  let f : Fin y × Label m y → ℕ := fun a => V.onRow i (j,a.1) a.2
  have inj : Set.InjOn f ↑(R ×ˢ (univ : Finset (Label m y))) := by
    rintro ⟨r,b⟩ hr ⟨t,c⟩ ht e
    have h : (j,r) = (j,t) :=
      (V.separate d hs guard (i:=i) (k:=i) (a:=((j,r),b)) (b:=((j,t),c)) e).2
    obtain rfl := (Prod.mk.inj h).2
    have u : good r := (mem_filter.mp (mem_product.mp hr).1).2
    exact Prod.ext rfl (u e)
  have sub : (R ×ˢ univ).image f ⊆ A :=
    image_subset_iff.mpr fun a _ => all a.1 a.2
  have count := (card_le_card sub).trans bound
  rw [card_image_of_injOn inj,card_product,card_univ,size_label,side] at count
  have le : 2 * #R ≤ y := by
    have h : #R*(2*2*y) ≤ 2*y^2 :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 d.types))).trans count
    apply le_of_mul_le_mul_right _ (Nat.mul_pos (by decide : 0<2) d.rows)
    nlinarith
  let B := univ.filter (fun r => ¬good r)
  have left : #R + #B = y := by
    simpa [R,B] using card_filter_add_card_filter_not (s:=univ) good
  have bot : #B ≤ #(V.rows i) := by
    have hi : Function.Injective (fun r : Fin y => (j,r)) := fun _ _ h => (Prod.mk.inj h).2
    rw [← card_image_of_injective B hi]
    exact card_le_card (image_subset_iff.mpr fun r hr => (V.rows_iff).mpr (mem_filter.mp hr).2)
  omega

end View
end Lax552819Proofs.StateGraph
