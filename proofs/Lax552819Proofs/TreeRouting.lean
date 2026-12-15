import Lax552819Proofs.LabelSteps

/-! Routing a path up and down the tree with parent function n ↦ n/M. -/
namespace Lax552819Proofs.TreeRouting
open Lax552819 Lax552819.ContractionStages Lax552819.GridStrips Lax552819.LabelSteps
open Lax228581.TwinWidth Finset
variable {M H s : ℕ}

def Near (M a b : ℕ) := a=b ∨ a/M=b ∨ b/M=a

theorem Near.symm {a b : ℕ} (h : Near M a b) : Near M b a :=
  h.elim (fun h => .inl h.symm) (fun h => .inr h.symm)

def neighbors (M a : ℕ) : Finset ℕ :=
  insert a (insert (a/M) ((range M).image fun i => i + M*a))

theorem size (M a : ℕ) : #(neighbors M a) ≤ M+2 := by
  apply (card_insert_le ..).trans
  apply Nat.add_le_add_right
  apply (card_insert_le ..).trans
  exact Nat.add_le_add_right (card_image_le.trans (card_range _).le) _

theorem include_near (p : 0 < M) {a b : ℕ} (h : Near M a b) : b ∈ neighbors M a := by
  rcases h with rfl|rfl|rfl
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_insert_self _ _)
  · exact mem_insert_of_mem (mem_insert_of_mem
      (mem_image.mpr ⟨b % M,mem_range.mpr (Nat.mod_lt _ p),Nat.mod_add_div _ _⟩))

def walk (M H s a b t : ℕ) :=
  if t ≤ H then a / M^t else b / M^(s-1-t)

theorem walk_left (a b : ℕ) : walk M H s a b 0 = a := by simp [walk]

theorem walk_right (a b : ℕ) (l : 2*H+2 ≤ s) : walk M H s a b (s-1) = b := by
  simp [walk,show ¬s-1 ≤ H by omega]

theorem walk_step {a b : ℕ} (m : 0 < M) (l : 2*H+2 ≤ s)
    (ha : a < M^H) (hb : b < M^H) (t : ℕ) (ht : t+1 < s) :
    Near M (walk M H s a b t) (walk M H s a b (t+1)) := by
  by_cases h : t < H
  · right; left
    simp only [walk,if_pos (le_of_lt h),if_pos (show t+1 ≤ H from h)]
    rw [Nat.div_div_eq_div_mul, pow_succ]
  by_cases i : t=H
  · subst t
    left
    simp only [walk,le_refl,↓reduceIte,show ¬ H+1 ≤ H by omega]
    rw [Nat.div_eq_of_lt ha,Nat.div_eq_of_lt
      (hb.trans_le (Nat.pow_le_pow_right m (show H ≤ s-1-(H+1) by omega)))]
  right; right
  simp only [walk,if_neg (show ¬ t ≤ H by omega),if_neg (show ¬ t+1 ≤ H by omega)]
  rw [Nat.div_div_eq_div_mul, ← pow_succ,show s-1-(t+1)+1=s-1-t by omega]

theorem parent (m : 2 ≤ M) {a b n : ℕ} (ha : a ≤ n+1) (_hb : b ≤ n+1)
    (e : a / M = b) :
    Near M (changeKey (n+1) ((n+1)/M) a) (changeKey (n+1) ((n+1)/M) b) := by
  have small : b < n+1 :=
    (e ▸ (Nat.div_le_div_right ha : a/M ≤ (n+1)/M)).trans_lt (Nat.div_lt_self (by omega) m)
  rw [changeKey,changeKey,if_neg small.ne]
  split
  · subst a; exact .inl e
  · exact .inr (.inl e)

theorem retract (m : 2 ≤ M) {a b n : ℕ} (ha : a ≤ n+1) (hb : b ≤ n+1)
    (h : Near M a b) :
    Near M (changeKey (n+1) ((n+1)/M) a) (changeKey (n+1) ((n+1)/M) b) := by
  rcases h with rfl|e|e
  · exact .inl rfl
  · exact parent m ha hb e
  · exact (parent m hb ha e).symm

theorem contract {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ}
    (m : 2 ≤ M) (cap : M+2 ≤ d) (n : ℕ) (f : V → ℕ) (small : ∀ x, f x ≤ n)
    (support : ∀ x y, G.Adj x y → Near M (f x) (f y)) :
    ∃ P, Relation.ReflTransGen (Step G d) (parts f) P ∧ P.card ≤ 1 := by
  induction n generalizing f with
  | zero =>
    refine ⟨_,.refl,card_le_one.mpr ?_⟩
    rintro A ha B hb
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp hb
    change fiber f (f u) = fiber f (f v)
    rw [Nat.eq_zero_of_le_zero (small u),Nat.eq_zero_of_le_zero (small v)]
  | succ n ih =>
    let g := changeKey (n+1) ((n+1)/M) ∘ f
    have upper (x) : g x ≤ n := by
      have := small x
      have lt : (n+1) / M < n+1 := Nat.div_lt_self (by omega) m
      dsimp [g,changeKey]
      split <;> omega
    have ok (x y) (e : G.Adj x y) : Near M (g x) (g y) :=
      retract m (small x) (small y) (support x y e)
    obtain ⟨P,path,last⟩ := ih g upper ok
    refine ⟨P,Relation.ReflTransGen.trans ?_ path,last⟩
    apply LabelSteps.move
    intro A ha
    apply LabelSteps.degree g G A ha
    intro k
    exact ⟨neighbors M k,(size ..).trans cap,by
      rintro x y rfl h _
      exact include_near (by omega) (ok x y h)⟩

end Lax552819Proofs.TreeRouting
