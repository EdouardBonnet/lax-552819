import Lax552819.ProjectionGames
import Lax429075.SATinNP
import Lax253009Proofs.RegisteredBridge.ComputableSmallValue
import Lax253009Proofs.RegisteredBridge.MultitapeTransducer
import Lax253009Proofs.RegisteredBridge.GraphAlgorithm
import Mathlib.Tactic

namespace Lax552819Proofs.ProjectionGames

open Lax552819.ProjectionGames Lax552819.Algorithms Lax429075.Encoding
open Lax253009.CenteredProjection Lax253009.FiniteProbability
open Lax253009Proofs.PCPFoundation.Complexity Lax253009Proofs.RegisteredBridge
open ComputableEncoding ComputableNumbering
open scoped Classical

private abbrev indices (u o k : ℕ) : ((Fin u × Fin o) × Fin k) ≃ Fin (u*o*k) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

private def total {X Y : Type} {u o w : ℕ} (h : System (Fin u) (Fin o) (Fin w) X Y)
    {k : ℕ} (e : Fin u × Fin o) (j : Fin k) (a : Y) : X ⊕ Fin k :=
  if h.valid e.1 e.2 a then Sum.inl (h.project e.1 e.2 a) else Sum.inr j

private noncomputable def tabulate {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    {u o w k : ℕ} (hu : 0 < u) (ho : 0 < o) (hk : 0 < k)
    (h : System (Fin u) (Fin o) (Fin w) X Y) : Game where
  leftSize := w
  rightSize := u
  edgeCount := u*o*k
  leftAlphabet := Fintype.card Y
  rightAlphabet := Fintype.card (X ⊕ Fin k)
  edges_pos := by positivity
  left_pos := Fintype.card_pos
  right_pos := by simpa using (show 0 < Fintype.card X + k by omega)
  left i := let e := ((indices u o k).symm i).1; h.question e.1 e.2
  right i := ((indices u o k).symm i).1.1
  project i a := let ej := (indices u o k).symm i
                 Fintype.equivFin _ (total h ej.1 ej.2 ((Fintype.equivFin Y).symm a))

private theorem complete {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    {u o w k : ℕ} (hu : 0 < u) (ho : 0 < o) (hk : 0 < k)
    (h : System (Fin u) (Fin o) (Fin w) X Y) (hc : h.Complete) :
    Perfect (tabulate hu ho hk h) := by
  obtain ⟨P,Q,H⟩ := hc
  refine ⟨(Fintype.equivFin Y) ∘ P, fun v => Fintype.equivFin (X ⊕ Fin k) (.inl (Q v)), ?_⟩
  intro i
  obtain ⟨⟨⟨a,b⟩,j⟩,rfl⟩ := (indices u o k).surjective i
  obtain ⟨valid, proj⟩ := H a b
  simp [Game.wins,tabulate,Equiv.symm_apply_apply,Function.comp_apply,total,valid,proj]

private theorem sound {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {u o w den : ℕ} (hu : 0 < u) (ho : 0 < o) (hd : 0 < den)
    (h : System (Fin u) (Fin o) (Fin w) X Y) (hs : h.Sound (1/(4*(den:ℝ)))) :
    ¬ValueAtLeast (tabulate hu ho (by omega : 0 < 4*den) h) den := by
  classical
  let k := 4*den
  let g := tabulate hu ho (show 0 < k by dsimp [k]; omega) h
  rintro ⟨a,b,large⟩
  let P : Fin w → Y := (Fintype.equivFin Y).symm ∘ a
  let R : Fin u → X ⊕ Fin k := (Fintype.equivFin _).symm ∘ b
  let Q : Fin u → X := fun z => (R z).elim id (fun _ => Classical.arbitrary X)
  let good (e : Fin u × Fin o) := h.Test e.1 e.2 (P (h.question e.1 e.2)) (Q e.1)
  let wins (e : Fin u × Fin o) (j : Fin k) := total h e j (P (h.question e.1 e.2)) = R e.1
  have eqv (e : Fin u × Fin o) (j : Fin k) : g.wins a b (indices u o k (e,j)) ↔ wins e j := by
    simp only [g, Game.wins, tabulate, Equiv.symm_apply_apply, wins, P, R]
    exact (Equiv.eq_symm_apply _).symm
  have fiber (e : Fin u × Fin o) : (Finset.univ.filter (wins e)).card ≤ (if good e then k else 0)+1 := by
    split_ifs with hg
    · exact (Fintype.card_fin k ▸ (Finset.univ.filter (wins e)).card_le_univ).trans (Nat.le_succ _)
    · rw [zero_add]
      apply Finset.card_le_one.mpr
      intro j hj l hl
      have h₁ := (Finset.mem_filter.mp hj).2
      have h₂ := (Finset.mem_filter.mp hl).2
      dsimp [wins,total] at h₁ h₂
      split at h₁ <;> rename_i hv
      · exfalso
        apply hg
        refine ⟨hv,?_⟩
        simp [Q,← h₁]
      · rw [if_neg hv] at h₂
        exact Sum.inr.inj (h₁.trans h₂.symm)
  have count : (Finset.univ.filter (g.wins a b)).card =
      ∑ e : Fin u × Fin o, (Finset.univ.filter (wins e)).card := by
    simp only [Finset.card_filter]
    rw [← Fintype.sum_prod_type (fun t : (Fin u × Fin o) × Fin k => if wins t.1 t.2 then 1 else 0)]
    symm
    apply Fintype.sum_equiv (indices u o k)
    intro ⟨e,j⟩
    simp only [eqv]
  let goodCount := (Finset.univ.filter good).card
  have hsum : (∑ e : Fin u × Fin o, ((if good e then k else 0) + 1)) = goodCount*k + u*o := by
    rw [Finset.sum_add_distrib]
    simp [goodCount, Finset.sum_ite]
  have bound : (Finset.univ.filter (g.wins a b)).card ≤ goodCount*k+u*o :=
    count.le.trans ((Finset.sum_le_sum fun e _ => fiber e).trans_eq hsum)
  have soundBound := hs P Q
  change (goodCount:ℝ) / Fintype.card (Fin u × Fin o) ≤ 1/(4*(den:ℝ)) at soundBound
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at soundBound
  have mulBound := (div_le_div_iff₀ (by positivity) (by positivity)).mp soundBound
  have nums : goodCount*k ≤ u*o := by
    dsimp [k]; exact_mod_cast (by simpa using mulBound : (goodCount:ℝ)*(4*den) ≤ (u:ℝ)*o)
  change u*o*k ≤ den*(Finset.univ.filter (g.wins a b)).card at large
  have small := Nat.mul_le_mul_left den (bound.trans (Nat.add_le_add_right nums _))
  dsimp [k] at large
  have pos : 0 < den*(u*o) := by positivity
  nlinarith only [large.trans small,pos]

private abbrev Chunk {n : List Bool → ℕ} (f : ∀ z, Fin (n z) → List Bool) : Prop :=
  Realizes (unary n) (fun _ => id) f

private theorem numChunk {n m : List Bool → ℕ} {f : ∀ z, Fin (n z) → Fin (m z)}
    (h : Realizes (unary n) (unary m) f) : Chunk (fun z i => encodeNat (f z i).val) := by
  obtain ⟨F,hF,hc⟩ := h
  exact ⟨fun z => F z ++ [false], Cobham.appendFn_mem_FP hF (constFn_mem_FP _),
    fun z i => congrArg (fun w => w ++ [false]) (hc z i)⟩

private theorem appendChunk {n : List Bool → ℕ} {f g : ∀ z, Fin (n z) → List Bool}
    (hf : Chunk f) (hg : Chunk g) : Chunk (fun z i => f z i ++ g z i) := by
  obtain ⟨F,hF,h₁⟩ := hf
  obtain ⟨G,hG,h₂⟩ := hg
  exact ⟨fun x => F x ++ G x, Cobham.appendFn_mem_FP hF hG, fun z i => by simp [h₁,h₂]⟩

private theorem listChunk {A : Type} {n : List Bool → ℕ} (f : A → ∀ z, Fin (n z) → List Bool)
    (hf : ∀ a, Chunk (f a)) (l : List A) : Chunk (fun z i => l.flatMap (fun a => f a z i)) := by
  induction l with
  | nil => exact ⟨fun _ => [],constFn_mem_FP _,fun _ _ => rfl⟩
  | cons a l ih => exact appendChunk (hf a) ih

private theorem table {n : List Bool → ℕ} (hn : UnaryFn n) {f : ∀ z, Fin (n z) → List Bool}
    (h : Chunk f) : (fun z => (List.ofFn (f z)).flatten) ∈ FP := by
  obtain ⟨F,hF,hc⟩ := h
  apply mem_FP_of_eq (flatMap_range_mem_FP hF hn.mem_FP)
  intro z
  simp only [List.length_replicate, List.ofFn_eq_map, ← List.flatMap_def]
  exact flatMap_range_finRange _ _ _ fun i hi => hc z ⟨i,hi⟩

private theorem unaryHeader {n : List Bool → ℕ} (hn : UnaryFn n) : (fun z => encodeNat (n z)) ∈ FP :=
  Cobham.appendFn_mem_FP hn.mem_FP (constFn_mem_FP _)

private theorem polynomial {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    {u o w : List Bool → ℕ} (hu : UnaryFn u) (ho : UnaryFn o) (hw : UnaryFn w)
    (pos : ∀ z, 0 < u z ∧ 0 < o z ∧ 0 < w z) {k : ℕ} (hk : 0 < k)
    (ex : X → List Bool) (ey : Y → List Bool) (hx : Function.Injective ex)
    (H : ∀ z, System (Fin (u z)) (Fin (o z)) (Fin (w z)) X Y)
    (algs : ComputableAmplification.Algorithms (unary u) (unary o) (unary w) ex ey H) :
    Poly id Game.bits (fun z => tabulate (pos z).1 (pos z).2.1 hk (H z)) := by
  let E := fun z => u z*o z*k
  let g := fun z => tabulate (pos z).1 (pos z).2.1 hk (H z)
  let eu := unary u
  let eo := unary o
  let ej := unary (fun _ : List Bool => k)
  let p := ComputableNumbering.product (fin u hu) (fin o ho)
  let n := ComputableNumbering.product p (fin (fun _ => k) (UnaryFn.const k))
  have unpack : Realizes (unary E) (prod (prod eu eo) ej) (fun z i => (indices (u z) (o z) k).symm i) := n.element
  have edge := ComputableEncoding.comp unpack (fst (prod eu eo) ej)
  have first : Realizes (unary E) (unary w) (fun z i => (g z).left i) := by
    have h := ComputableEncoding.comp edge algs.question
    exact h
  have second : Realizes (unary E) (unary u) (fun z i => (g z).right i) := by
    have h := ComputableEncoding.comp edge (fst eu eo)
    exact h
  let N := Fintype.card (X ⊕ Fin k)
  let out := fun (v : X ⊕ Fin k) => List.replicate ((Fintype.equivFin _ v).val) true
  have inl := fixed_map ex hx out (Sum.inl (β := Fin k))
  have tag := fixed_map (fun j : Fin k => List.replicate j.val true)
    (fun i j e => Fin.ext (by simpa using congrArg List.length e)) out (Sum.inr (α := X))
  have proj (a : Fin (Fintype.card Y)) : Realizes (unary E) (unary (fun _ => N))
      (fun z i => (g z).project i a) := by
    let letter := (Fintype.equivFin Y).symm a
    have constLetter : Realizes (unary E) (fun _ => ey) (fun _ _ => letter) :=
      ⟨fun _ => ey letter, constFn_mem_FP _, fun _ _ => rfl⟩
    have args := pair_maps edge constLetter
    have valid := ComputableEncoding.comp args algs.valid
    have real := ComputableEncoding.comp (ComputableEncoding.comp args algs.project) inl
    have invalid := ComputableEncoding.comp (ComputableEncoding.comp unpack (snd (prod eu eo) ej)) tag
    let choose (b : Bool) (z : List Bool) (i : Fin (E z)) : X ⊕ Fin k :=
      let t := (indices (u z) (o z) k).symm i
      if b then .inl ((H z).project t.1.1 t.1.2 letter) else .inr t.2
    have choice (b : Bool) : Realizes (unary E) (fun _ => out) (choose b) := by
      cases b
      · exact invalid
      · exact real
    obtain ⟨F,hF,hc⟩ := finite_dispatch valid choice
    exact ⟨F,hF,fun z i => by simpa [out,g,tabulate,unary,total,choose,letter] using hc z i⟩
  have cells := listChunk (fun (a : Fin (Fintype.card Y)) z i => encodeNat ((g z).project i a).val)
    (fun a => numChunk (proj a)) (List.finRange (Fintype.card Y))
  have rows := appendChunk (appendChunk (numChunk first) (numChunk second)) cells
  have matrix := table ((hu.mul ho).mul (UnaryFn.const k)) rows
  have header := Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (unaryHeader hw) (unaryHeader hu)) (constFn_mem_FP (encodeNat (Fintype.card Y))))
    (constFn_mem_FP (encodeNat N))) (unaryHeader ((hu.mul ho).mul (UnaryFn.const k)))
  have encoded : (fun z => (g z).bits) ∈ FP := by
    apply mem_FP_of_eq (Cobham.appendFn_mem_FP header matrix)
    intro z
    dsimp [Game.bits, g, tabulate, N]
    simp only [List.ofFn_eq_map, ← List.flatMap_def]
    rfl
  obtain ⟨M⟩ := FP_registered_computer encoded
  exact ⟨{M with outputsFun := M.outputsFun}⟩

/--
---
conclusion: Lax552819.ProjectionGames.fixed_soundness
---
Use the registered small-value projection-game algorithm with soundness $1/(4d)$.
Repeat every edge $4d$ times. An invalid answer projects to a different new
symbol on every copy, so it can win at most one copy. Valid answers keep their
old projection. The finite queries write the whole indexed table in polynomial time.
-/
theorem fixed_soundness (den : ℕ) (hden : 0 < den) :
  ∃ (family : List Bool → Game) (alphabet : ℕ), Poly id Game.bits family ∧ ∀ x,
    (family x).leftAlphabet ≤ alphabet ∧ (family x).rightAlphabet ≤ alphabet ∧
    (x ∈ Lax429075.Satisfiability.SAT → Perfect (family x)) ∧
    (x ∉ Lax429075.Satisfiability.SAT → ¬ValueAtLeast (family x) den) := by
  obtain ⟨F,hF⟩ := exists_finBase
  obtain ⟨S,hS⟩ := computable_small_value F hF (1/(4*(den:ℝ))) (by positivity)
  obtain ⟨u,o,w,hu,ho,hw,hp,H,ha,hyes,hno⟩ := hS _ Lax429075.SATinNP.membership
  have hk : 0 < 4*den := by omega
  let g := fun z => tabulate (hp z).1 (hp z).2.1 hk (H z)
  refine ⟨g, max (Fintype.card (S.questions (DinurAlpha × DinurAlpha)))
    (Fintype.card ((S.centers DinurAlpha) ⊕ Fin (4*den))), ?_, fun z => ⟨le_max_left ..,le_max_right ..,?_,?_⟩⟩
  · exact polynomial hu ho hw hp hk _ _ (ComputableAmplification.center_code_injective S _ FiniteEncoding.code_injective) H ha
  · exact fun hz => complete _ _ _ _ (hyes z hz)
  · exact fun hz => sound (hp z).1 (hp z).2.1 hden _ (hno z hz)

end Lax552819Proofs.ProjectionGames
