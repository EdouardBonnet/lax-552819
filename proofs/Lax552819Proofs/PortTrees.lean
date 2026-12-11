import Lax552819.PortTrees
import Mathlib.Tactic

set_option synthInstance.maxSize 1024

namespace Lax552819Proofs.PortTrees
open Lax552819 Lax552819.PortTrees
open PortCatalog PortFormulas Widths PortCircuit
variable {m : ℕ} {A : Type} {G : Graph} {q : ℕ}

/--
---
conclusion: Lax552819.PortTrees.tree
---
Inductively map the addresses of each child into the address space of the parent. Deliver its output to the appropriate private pin, then apply the connection at the parent.
-/
theorem tree {V B : Type} (label : A→B) {src : B→Signal G m q} (W : V→Signal G m q) (description : V→ Op m B V)
    (leaves : ∀ v a,description v=.atom a → Relation.ReflTransGen Feeds (src a) (W v))
    (nodes : ∀ v f,description v=.node f → ∃ pins : Fin m→Port G q,
      (∀i,Relation.TransGen Feeds (W (f i)) (fun _=>pins i)) ∧ Feeds pins (W v))
    (h : ℕ) (f : Trees m A h) (site : Nodes h f→V)
    (inside : ∀ v,description (site v)=(op h f v).rename label site) :
    Realizes (src ∘ label) (formula h f) (W (site (root h f))) := by
  induction h with
  | zero => exact .leaf f _ (leaves _ (label f) (inside ()))
  | succ h ih =>
    cases f with
    | inl a => exact .leaf a _ (leaves _ (label a) (inside ()))
    | inr f =>
      let ch (i : Fin m) (v : Nodes h (f i)) := site (some ⟨i,v⟩)
      have subOp (i : Fin m) (v : Nodes h (f i)) : description (ch i v)=(op h (f i) v).rename label (ch i) := by
        have use := inside (some ⟨i,v⟩)
        dsimp only [op] at use
        exact use.trans (rename_twice id label _ site _)
      obtain ⟨pins,delivered,here⟩ := nodes _ _ (inside none)
      exact .gate _ (fun i=>W (ch i (root h (f i)))) pins _ (fun i => ih (f i) (ch i) (subOp i)) delivered here

/--
---
conclusion: Lax552819.PortTrees.card_sites
---
A node with $m$ children has 1 address of its own in addition to their addresses. Induction gives at most $(m+1)^h$ addresses at height $h$.
-/
theorem card_sites (h : ℕ) (f : Trees m A h) :
    Fintype.card (Nodes h f) ≤ (m+1)^h := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    cases f with
    | inl _ => exact Nat.one_le_pow _ _ (by omega)
    | inr f =>
      change Fintype.card (Option ((i : Fin m) × Nodes h (f i))) ≤ _
      rw [Fintype.card_option,Fintype.card_sigma]
      have bound := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin m) _ => ih (f i))
      have p : 0<(m+1)^h := by positivity
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at bound
      rw [pow_succ];nlinarith

end Lax552819Proofs.PortTrees
