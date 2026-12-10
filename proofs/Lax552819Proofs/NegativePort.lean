import Lax552819.PortConstruction
import Lax552819Proofs.ExactWidthGraphs
import Lax552819Proofs.TableWriter
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Lax552819Proofs.NegativePort

open Lax552819.Widths Lax552819.Algorithms Lax552819.Precedence
open Lax552819Proofs.Conversion Lax552819Proofs.ExactWidthGraphs Lax552819Proofs.TableWriter
open Lax185574.ConstructionWidth Lax228581.TwinWidth

private abbrev Space (n : ℕ) := Fin n → ZMod 2

private noncomputable def number (n : ℕ) : Space n ≃ Fin (2^n) :=
  Fintype.equivFinOfCardEq (by simp [Space,ZMod.card])

private def dot {n} (x y : Space n) := ∑ i, x i * y i

private def graph (n : ℕ) : Graph where
  n := 2^n
  nonempty := by positivity
  edges := {
    Adj x y := x ≠ y ∧ dot ((number n).symm x) ((number n).symm y) = 1
    symm := ⟨fun _ _ h => ⟨h.1.symm,by simpa only [dot,mul_comm] using h.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }

private theorem witnesses {m : ℕ} (x y : Fin (2^(m+1))) (ne : x ≠ y) :
    ∃ Z : Finset (Fin (2^(m+1))), 2^m-2 ≤ Z.card ∧ ∀ z ∈ Z, Distinguishes (graph (m+1)) z x y := by
  classical
  let e := number (m+1)
  let X := e.symm x
  let Y := e.symm y
  have xy : X ≠ Y := fun h => ne (e.symm.injective h)
  obtain ⟨i,diff⟩ : ∃ i, X i ≠ Y i := not_forall.mp fun same => xy (funext same)
  let rest (w : Space m) := ∑ j, (X (i.succAbove j)-Y (i.succAbove j))*w j
  let ext (w : Space m) : Space (m+1) := i.insertNth ((1-rest w)/(X i-Y i)) w
  have eval (w : Space m) : dot X (ext w) - dot Y (ext w) = 1 := by
    simp only [dot,← Finset.sum_sub_distrib,← sub_mul]
    rw [Fin.sum_univ_succAbove _ i]
    simp only [ext,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    change (X i-Y i)*((1-rest w)/(X i-Y i))+rest w = 1
    field_simp [sub_ne_zero.mpr diff]
    ring
  let f := fun w => e (ext w)
  have inj : Function.Injective f := by
    intro a b h
    have eq := e.injective h
    funext j
    simpa only [ext,Fin.insertNth_apply_succAbove] using congrFun eq (i.succAbove j)
  let S := Finset.univ.image f
  refine ⟨(S.erase x).erase y,?_,?_⟩
  · have card : S.card = 2^m := by simp [S,Finset.card_image_of_injective _ inj,Space,ZMod.card]
    have a := Finset.pred_card_le_card_erase (s := S) (a := x)
    have b := Finset.pred_card_le_card_erase (s := S.erase x) (a := y)
    omega
  · intro z hz
    obtain ⟨zy,hz⟩ := Finset.mem_erase.mp hz
    obtain ⟨zx,hz⟩ := Finset.mem_erase.mp hz
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨zx.symm,zy.symm,?_⟩
    change ¬((x ≠ f w ∧ dot X (e.symm (f w)) = 1) ↔ (y ≠ f w ∧ dot Y (e.symm (f w)) = 1))
    rw [and_iff_right zx.symm, and_iff_right zy.symm]
    simp only [f,Equiv.symm_apply_apply]
    have vals : ∀ a b : ZMod 2, a-b=1 → ¬(a=1 ↔ b=1) := by decide
    exact vals _ _ (eval w)

private theorem small_cert (G : Graph) (p : Parameter) : ∃ s : Certificate p G, width p s ≤ G.n := by
  classical
  cases p with
  | twin =>
    obtain ⟨s⟩ := Lax228581Proofs.TwinWidth.SimpleGraph.hasTwinWidthAtMost_card G.edges
    let u := Lax228581Proofs.Main.submittedOfSource s
    refine ⟨⟨_,u⟩,?_⟩
    change contractionWidth u ≤ G.n
    unfold contractionWidth
    apply Finset.sup_le
    intro i hi
    apply Finset.sup_le
    intro B hB
    exact (u.redDegree_le i (by simpa using Finset.mem_range.mp hi) hB).trans_eq (Fintype.card_fin _)
  | merge r =>
    obtain ⟨s,_⟩ := optimal_construction G r
    refine ⟨s,csSup_le ?_ ?_⟩
    · have len := List.length_pos_iff.mpr s.property.choose
      exact ⟨_,0,len,⟨0,G.nonempty⟩,rfl⟩
    · rintro _ ⟨i,hi,v,rfl⟩
      apply (Set.ncard_image_le ..).trans
      simpa using (s.val[i].ball r v).ncard_le_card

/--
---
conclusion: Lax552819.PortConstruction.impossible_test
---
Use the binary dot-product graph on $2^{m+1}$ vectors. For a pair of
distinct vectors, choose a bit where they differ. Every assignment of
the other $m$ bits has exactly one extension that distinguishes the pair
before their endpoints are excluded. The first merger cannot accommodate
these witnesses at the proposed width. At fixed $m$ the graph and a
certificate of each kind can be written by constant-output machines.
-/
theorem impossible_test (m : ℕ) (hm : 3 ≤ m) :
    ∃ G : Graph, G.n = 2*2^m ∧ 2^(m-2) < optimum (.merge 1) G ∧
      ∀ p : Parameter, ∃ f : Family p, (∀ x, f.graph x = G) ∧
        ∀ x, width p (f.sequence x) ≤ G.n := by
  let G := graph (m+1)
  have ord : G.n = 2*2^m := by simp [G,graph,pow_succ,Nat.mul_comm]
  refine ⟨G,ord,?_,?_⟩
  · obtain ⟨s,opt⟩ := optimal_construction G 1
    have hp : 0 < 2^m := by positivity
    have two : 1 < G.n := by rw [ord]; omega
    obtain ⟨i,hi,inj,x,y,ne,same⟩ := first_collision s two
    obtain ⟨Z,card,hz⟩ := witnesses x y ne
    by_contra! bad
    have div : 2^m = 2^(m-2)*4 := by
      conv_lhs => rw [show m = (m-2)+2 by omega,pow_add]
      rfl
    have pos : 2 ≤ 2^(m-2) := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ m-2 by omega)
    have wide : 2 * constructionWidth 1 s.val + 1 < Z.card := calc
      _ ≤ 2*2^(m-2)+1 := by rw [opt]; omega
      _ < 2^m-2 := by omega
      _ ≤ Z.card := card
    exact earlier_touch s i hi same Z hz wide inj.injOn
  · intro p
    obtain ⟨seq,bound⟩ := small_cert G p
    let f : Family p := {
      graph := fun _ => G
      sequence := fun _ => seq
      writeGraph := Writes.poly (Writes.const _)
      writeSequence := Writes.poly (Writes.const _)
      writeQuery := fun _ => Writes.poly (Writes.const _) }
    exact ⟨f,fun _ => rfl,fun _ => bound⟩

end Lax552819Proofs.NegativePort
