import Lax552819.RoutedTimetable
import Lax552819Proofs.RoutedPaths
import Lax552819Proofs.OrderedStage

namespace Lax552819Proofs.RoutedTimetable
open Lax552819 RoutedPaths ContractionStages GridStrips Lax228581.TwinWidth Lax552819.LabelSteps
open Lax552819.RoutedTimetable Lax552819Proofs.RoutedPaths
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {L N : ℕ}
  (r : Routes E L) (ix : E≃Fin N) (piece : ℕ→ℕ) {M emax : ℕ} (bd : CoreBounds r piece M emax)
  (G : SimpleGraph V) (tag : V→Named E L)
  (edge : ∀x y,G.Adj x y → tag x≠tag y → con r piece (tag x) (tag y))

private theorem address_lt {a b j k : ℕ} (hj : j<L) (hk : k≤L) :
    a*L+j<b*L+k ↔ a<b ∨ a=b ∧ j<k := by
  rcases lt_trichotomy a b with lt|rfl|gt
  · have h:=Nat.mul_le_mul_right L lt
    rw [Nat.succ_mul] at h
    exact iff_of_true (by omega) (.inl lt)
  · simp
  · have h:=Nat.mul_le_mul_right L gt
    rw [Nat.succ_mul] at h
    exact iff_of_false (by omega) (by omega)

private theorem paint_prefix (e : E) (k : ℕ) (hk : k≤L) :
    paintAt r ix ((ix e).val*L+k) =
      paint r (Finset.univ.filter (fun f=>(ix f).val<(ix e).val)) (some e) k := by
  funext v
  cases v with
  | core i=>rfl
  | path f j=>
    have eq : (ix f).val=(ix e).val ↔ e=f := Fin.ext_iff.symm.trans (ix.injective.eq_iff.trans eq_comm)
    simp only [paintAt,paint,done,Finset.mem_filter,Finset.mem_univ,true_and,Option.some.injEq,address_lt j.isLt hk,eq]

include bd edge in
private theorem paint_degree (F : Finset E) (e : E) (k : ℕ) (A) (inA : A∈parts (paint r F (some e) k ∘ tag)) :
    redDegree G (parts (paint r F (some e) k ∘ tag)) A≤max (M+emax) 6 := by
  apply Lax552819.LabelSteps.degree _ G A inA
  intro v
  obtain ⟨T,small,covers⟩:=Lax552819Proofs.RoutedPaths.paint_contacts r piece bd F (some e) k v
  refine ⟨T,small,?_⟩
  intro x y atX adj ne
  have sep : tag x≠tag y:=fun eq=>ne ((congrArg (paint r F (some e) k) eq.symm).trans atX)
  exact covers _ _ atX (edge _ _ adj sep)

include bd edge in
theorem paint_step (pos : 0<L) (t : ℕ) (ht : t<N*L) :
    parts (paintAt r ix t ∘ tag)=parts (paintAt r ix (t+1) ∘ tag) ∨
      Step G (max (M+emax) 6) (parts (paintAt r ix t ∘ tag)) (parts (paintAt r ix (t+1) ∘ tag)) := by
  let i : Fin N:=⟨t/L,(Nat.div_lt_iff_lt_mul pos).mpr ht⟩
  let e:=ix.symm i
  let j : Fin L:=⟨t%L,Nat.mod_lt t pos⟩
  let F:=Finset.univ.filter (fun f=>(ix f).val<(ix e).val)
  have off : e∉F:=by simp [F]
  have t0 : (ix e).val*L+j.val=t:=by
    simp only [e,Equiv.apply_symm_apply,i,j]
    exact (Nat.mul_comm _ _ ▸ Nat.div_add_mod t L)
  have t1 : (ix e).val*L+(j.val+1)=t+1:=by omega
  have pre : paintAt r ix t=paint r F (some e) j.val:=t0 ▸ paint_prefix r ix e j.val j.isLt.le
  have post : paintAt r ix (t+1)=paint r F (some e) (j.val+1):=t1 ▸ paint_prefix r ix e (j.val+1) j.isLt
  rw [pre,post]
  have move : paint r F (some e) (j.val+1) ∘ tag =
    changeKey (Ink.path e j) (.spine (r.position e j)) ∘ (paint r F (some e) j.val ∘ tag) :=
    congrArg (fun f=>f ∘ tag) (next r F e off j)
  have safe:=paint_degree r piece bd G tag edge F e (j.val+1)
  rw [move] at safe ⊢
  exact OrderedStage.move_once _ _ _ _ _ safe

theorem paint_starts : parts (paintAt r ix 0 ∘ tag)=parts tag := by
  apply Finset.image_congr
  intro v _
  ext w
  simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply]
  cases em:tag v <;> cases ew:tag w <;> simp [paintAt]

theorem paint_ends : paintAt r ix (N*L)=arrived r := by
  funext v
  cases v with
  | core i=>rfl
  | path e j=>
    have scaled:=Nat.mul_le_mul_right L (ix e).isLt
    rw [Nat.succ_mul] at scaled
    have hj:=j.isLt
    simp [paintAt,arrived,show (ix e).val*L+j.val<N*L by omega]

private theorem fold_eq (t : ℕ) : foldAt (E:=E) (L:=L) t=collapse ((t+1)/2) (t/2) := by
  funext v;cases v <;> rfl

theorem fold_zero : foldAt (E:=E) (L:=L) 0=id := by
  funext v
  cases v with
  | core i=>simp [foldAt] <;> omega
  | spine i=>simp [foldAt] <;> omega
  | path=>rfl

variable (mono : Monotone piece)
include bd edge mono in
private theorem fold_degree (a b : ℕ) (close : near a b) (A) (inA : A∈parts (collapse a b ∘ arrived r ∘ tag)) :
    redDegree G (parts (collapse a b ∘ arrived r ∘ tag)) A≤max (M+emax+3) 6 := by
  apply Lax552819.LabelSteps.degree _ G A inA
  intro v
  obtain ⟨T,small,covers⟩:=Lax552819Proofs.RoutedPaths.fold_contacts r piece bd mono a b close v
  refine ⟨T,small.trans (by omega),?_⟩
  intro x y atX adj ne
  have sep : tag x≠tag y:=fun eq=>ne ((congrArg (collapse a b ∘ arrived r) eq.symm).trans atX)
  exact covers _ _ atX (connection r piece _ _ (edge _ _ adj sep))

include bd edge mono in
theorem fold_step (t : ℕ) :
    parts (foldAt t ∘ arrived r ∘ tag)=parts (foldAt (t+1) ∘ arrived r ∘ tag) ∨
      Step G (max (M+emax+3) 6) (parts (foldAt t ∘ arrived r ∘ tag)) (parts (foldAt (t+1) ∘ arrived r ∘ tag)) := by
  let a:=(t+1)/2
  let b:=t/2
  let c:=(t+2)/2
  have close : near c a:=by unfold near;dsimp [c,a];omega
  have safe:=fold_degree r piece bd G tag edge mono c a close
  rw [fold_eq,fold_eq]
  change parts (collapse a b ∘ arrived r ∘ tag)=parts (collapse c a ∘ arrived r ∘ tag) ∨
    Step G _ (parts (collapse a b ∘ arrived r ∘ tag)) (parts (collapse c a ∘ arrived r ∘ tag))
  by_cases even:t%2=0
  · have ha:a=b:=by dsimp [a,b];omega
    have hc:c=b+1:=by dsimp [c,b];omega
    rw [ha,hc] at safe ⊢
    have move:=congrArg (fun f=>f ∘ arrived r ∘ tag) (coreMove (E:=E) (L:=L) b b)
    rw [move] at safe ⊢
    exact OrderedStage.move_once _ _ _ _ _ safe
  · have ha:a=b+1:=by dsimp [a,b];omega
    have hc:c=a:=by dsimp [c,a];omega
    rw [hc,ha] at safe ⊢
    have move:=congrArg (fun f=>f ∘ arrived r ∘ tag) (spineMove (E:=E) (L:=L) (b+1) b)
    rw [move] at safe ⊢
    exact OrderedStage.move_once _ _ _ _ _ safe

private theorem before_end {K : ℕ} (covered : ∀v,match tag v with
    | .core i=>i≤K | .path e j=>r.position e j≤K) (v : V) :
    (foldAt (2*K) ∘ arrived r ∘ tag) v=.core 0 ∨ (foldAt (2*K) ∘ arrived r ∘ tag) v=.spine 0 := by
  have small:=covered v
  cases eq:tag v with
  | core i=>
    rw [eq] at small
    change i≤K at small
    left;simp [Function.comp_apply,eq,arrived,foldAt,show (2*K+1)/2=K by omega,small]
  | path e j=>
    rw [eq] at small
    change r.position e j≤K at small
    right;simp [Function.comp_apply,eq,arrived,foldAt,show 2*K/2=K by omega,small]

theorem last_step {K : ℕ} (covered : ∀v,match tag v with
    | .core i=>i≤K | .path e j=>r.position e j≤K) (d : ℕ) :
    parts (foldAt (2*K) ∘ arrived r ∘ tag)=parts (fun _ : V=>Ink.core (E:=E) (L:=L) 0) ∨
      Step G d (parts (foldAt (2*K) ∘ arrived r ∘ tag)) (parts (fun _ : V=>Ink.core (E:=E) (L:=L) 0)) := by
  let p:=foldAt (2*K) ∘ arrived r ∘ tag
  let q:=fun _ : V=>Ink.core (E:=E) (L:=L) 0
  have move:q=changeKey (.spine 0) (.core 0) ∘ p:=by
    funext v
    rcases before_end r tag covered v with e|e <;> simp [q,p,Function.comp_apply,changeKey] at e ⊢ <;> rw [e] <;> simp
  have safe (A) (inA : A∈parts q) : redDegree G (parts q) A≤d:=by
    apply Lax552819.LabelSteps.degree q G A inA
    intro s
    exact ⟨∅,by simp,fun _ _ eq _ ne=>(ne eq).elim⟩
  change parts p=parts q ∨ Step G d (parts p) (parts q)
  rw [move] at safe ⊢
  exact OrderedStage.move_once _ _ _ _ _ safe

private theorem before {K t : ℕ} (ht : t≤N*L) : colorAt r ix K t=paintAt r ix t := by
  rcases lt_or_eq_of_le ht with early|rfl
  · funext v;simp [colorAt,early]
  · rw [paint_ends r ix]
    funext v
    simp [colorAt,fold_zero]

private theorem middle {K t : ℕ} (ht : t≤2*K) :
    colorAt r ix K (N*L+t)=foldAt t ∘ arrived r := by
  funext v
  have low : ¬N*L+t<N*L:=by omega
  have upper : N*L+t≤N*L+2*K:=by omega
  simp [colorAt,low,upper]

/--
---
conclusion: Lax552819.RoutedTimetable.starts
---
At the first tick every core vertex and every interior path position still has its own label.
-/
theorem starts (K : ℕ) : parts (colorAt r ix K 0 ∘ tag)=parts tag := by
  rw [before r ix (Nat.zero_le _)]
  exact paint_starts r ix tag

/--
---
conclusion: Lax552819.RoutedTimetable.ends
---
After the last fold all vertices receive a common label. This also gives the count when the vertex type is empty.
-/
theorem ends (K : ℕ) : (parts (colorAt r ix K (clock N L K) ∘ tag)).card≤1 := by
  have same:colorAt r ix K (clock N L K) ∘ tag=(fun _ : V=>Ink.core (E:=E) (L:=L) 0):=by
    funext z
    have late : ¬clock N L K<N*L:=by unfold clock;omega
    have beyond : ¬clock N L K≤N*L+2*K:=by unfold clock;omega
    simp [Function.comp_apply,colorAt,late,beyond]
  rw [same,OrderedStage.card_labels]
  apply Finset.card_le_one_iff.mpr
  rintro x y hx hy
  obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp hy
  rfl

include bd edge mono in
/--
---
conclusion: Lax552819.RoutedTimetable.binary
---
At tick $iL+j$, move position $j$ of wire $i$ to the spine. The bounded contact sets for absorbed paths control the new block. Once all wires are absorbed, alternate one core fold and one spine fold. Their frontiers are at distance at most 1. A final merge joins the last 2 labels.
-/
theorem binary {K : ℕ} (pos : 0<L) (covered : ∀v,match tag v with
    | .core i=>i≤K | .path e j=>r.position e j≤K) (t : ℕ) (ht : t<clock N L K) :
    parts (colorAt r ix K t ∘ tag)=parts (colorAt r ix K (t+1) ∘ tag) ∨
    Step G (max (M+emax+3) 6) (parts (colorAt r ix K t ∘ tag)) (parts (colorAt r ix K (t+1) ∘ tag)) := by
  by_cases first:t<N*L
  · rw [before r ix first.le,before r ix first]
    rcases paint_step r ix piece bd G tag edge pos t first with same|⟨step,degree⟩
    · exact .inl same
    · exact .inr ⟨step,fun A mem=>(degree A mem).trans (by omega)⟩
  · let j:=t-N*L
    have atTick : t=N*L+j:=by dsimp [j];omega
    have lim : j≤2*K:=by unfold clock at ht;omega
    rw [atTick,middle r ix lim]
    by_cases more:j<2*K
    · rw [Nat.add_assoc,middle r ix more]
      exact fold_step r piece bd G tag edge mono j
    · have all:j=2*K:=by omega
      have stop : colorAt r ix K (N*L+j+1) ∘ tag=(fun _ : V=>Ink.core (E:=E) (L:=L) 0):=by
        funext v
        have a:¬N*L+j+1<N*L:=by omega
        have b:¬N*L+j+1≤N*L+2*K:=by omega
        simp [Function.comp_apply,colorAt,a,b]
      rw [stop,all]
      exact last_step r G tag covered _

end Lax552819Proofs.RoutedTimetable
