import Lax552819Proofs.StateRows

namespace Lax552819Proofs.StateGraph
open Lax552819.WireNetwork Lax552819.StateModel
open Lax552819.MCP Lax552819.Widths Lax552819Proofs.WireBoard Lax552819Proofs.Strands
open Lax552819Proofs.Monotone
variable {C : Circuit} {s m y : ℕ}

open Vertex Finset
namespace View
variable (V : View C s m y)


noncomputable def watchers (l : Fin C.lists) : Finset ℕ :=
  univ.biUnion fun j : Fin m => V.seen (.pin l j)

theorem watchers_bound (l : Fin C.lists) : #(V.watchers l) ≤ m*y^2 := by
  refine card_biUnion_le.trans ?_
  simpa using sum_le_card_nsmul univ (fun j : Fin m => #(V.seen (.pin l j))) (y^2)
    (fun _ _ => V.bound _)

theorem recorded (d : Scale m y) {i : C.I} {g : Label m y} (h : g ∈ V.rows i) :
    ∃ b, V.onRow i g b ∈ V.watchers i.1 := by
  have dup := V.rows_iff.mp h
  unfold Function.Injective at dup
  push Not at dup
  obtain ⟨b,c,eq,ne⟩ := dup
  obtain ⟨j,hj⟩ := difference d ne
  have mix : ¬ ((graph C s m y).Adj (.pin i.1 j) (.node (inputSite s i) (g,b)) ↔
      (graph C s m y).Adj (.pin i.1 j) (.node (inputSite s i) (g,c))) := by
    rw [pins,pins]
    simp [inputSite,raw]
    exact hj
  have a := (V.detect _ _ _ _ _ eq (by simp) (by simp) mix).1
  exact ⟨b,mem_biUnion.mpr ⟨j,mem_univ _,a⟩⟩

theorem bound_list (hs : 2 ≤ s) (d : Scale m y) (guard : V.Clear)
    (l : Fin C.lists) (L : Finset (Fin C.arity))
    (hit : ∀ u ∈ L, V.Tripped (by omega) (l,u)) :
    #L ≤ side m y := by
  classical
  let W := L.sigma (fun u => V.rows (l,u))
  have many : #L * y ≤ 2 * #W := by
    rw [show #W = ∑ u ∈ L, #(V.rows (l,u)) from card_sigma _ _,mul_sum]
    simpa using sum_le_sum (s:=L) (f:=fun _ => y)
      (g:=fun u => 2 * #(V.rows (l,u))) (fun u hu => V.many_rows hs d guard (hit u hu))
  have existsColor (w : (_ : Fin C.arity) × Label m y) (h : w ∈ W) :
      ∃ b, V.onRow (l,w.1) w.2 b ∈ V.watchers l :=
    V.recorded d (mem_sigma.mp h).2
  let choose (w) (h : w ∈ W) := (existsColor w h).choose
  let mark (w) (h : w ∈ W) := V.onRow (l,w.1) w.2 (choose w h)
  have few : #W ≤ #(V.watchers l) := by
    refine card_le_card_of_injOn (fun w => if h : w ∈ W then mark w h else 0) ?_ ?_
    · intro w h
      change w ∈ W at h
      simp only [dif_pos h]
      exact (existsColor w h).choose_spec
    · intro w hw t ht eq
      change w ∈ W at hw
      change t ∈ W at ht
      simp only [dif_pos hw,dif_pos ht] at eq
      have key := V.separate d hs guard (i:=(l,w.1)) (k:=(l,t.1)) (a:=(w.2,choose w hw))
        (b:=(t.2,choose t ht)) eq
      exact Sigma.ext (congrArg Prod.snd key.1) (heq_of_eq key.2)
  have h := V.watchers_bound l
  apply le_of_mul_le_mul_right _ d.rows
  unfold side
  calc
    _ ≤ 2*(m*y^2) := many.trans (Nat.mul_le_mul_left 2 (few.trans h))
    _ = _ := by ring

end View

namespace Printout
open Lax552819.PortEvents Lax185574.ConstructionWidth

theorem small_choice (P : Printout C s m y) (hs : 2 ≤ s) (d : Scale m y)
    (R : Construction P.G) (narrow : constructionWidth 1 R.val ≤ y^2) :
    ∃ X, C.Accepts X ∧ ∀ i, (X i).card ≤ side m y := by
  choose times pos hit minimal using P.first_time R d
  let t : Site C s → ℕ := fun u => (times u).val
  have h : Strict t := P.strict R hs d narrow times hit minimal
  let u : Site C s := .core (root C)
  have cp : 0 < deadline t := pos u
  have len : deadline t < R.val.length := (times u).isLt
  let k : Fin R.val.length := ⟨deadline t-1,by omega⟩
  let V := P.view R narrow k
  have guard : V.Clear := by
    intro i a b e
    by_contra ne
    have lt := minimal (tail (.back i,Fin.last s)) k ⟨a,b,ne,e⟩
    change t _ ≤ deadline t-1 at lt
    have := locked h i
    omega
  have hs' : 0 < s := by omega
  refine ⟨selected hs' t,trace_input h hs',?_⟩
  intro l
  apply V.bound_list hs d guard
  intro j hj
  have prev : t (first hs' (l,j)) < deadline t := (chosen (hs:=hs') (t:=t) (i:=(l,j))).mp hj
  have le : (times (first hs' (l,j))).val ≤ k.val := by
    change t _ ≤ deadline t-1
    omega
  obtain ⟨a,b,ne,e⟩ := P.persistence R le (hit _)
  exact fun inj => ne (inj e)

end Printout
end Lax552819Proofs.StateGraph
