import Lax552819.PortLocal
import Mathlib.Tactic

namespace Lax552819Proofs.PortLocal
open Lax552819 Lax552819.PortLocal
open Lax552819.PortFormulas Lax552819.ProjectionGames Lax552819.PortAssembly PortCircuit PortCatalog PortTrees
set_option synthInstance.maxSize 2048
variable {g : Game} {m L A : ℕ}
variable (t : Test g m) (hl : g.leftAlphabet≤A) (hr : g.rightAlphabet≤A)
/--
---
conclusion: Lax552819.PortLocal.solve_iff
---
Number the distinct left endpoints in increasing order and pull the local labels back along this equivalence. Every test edge is represented exactly once by the increasing edge list, so compatibility is equivalent to the normalized local condition.
-/
theorem solve_iff (a : Tuple g t.val.2) : Compatible g t.val.2 a ↔ consistent (describe t hl hr) (answerEquiv t hl hr a) := by
  constructor
  · intro valid i
    have same : (answerEquiv t hl hr a).1 ((describe t hl hr).owner i)=a.1 (here t i) :=
      congrArg a.1 (((ends t).orderIsoOfFin rfl).apply_symm_apply _)
    change g.project (row t i) ((answerEquiv t hl hr a).1 ((describe t hl hr).owner i))=a.2
    rw [same]
    exact valid _ ((t.val.2.orderIsoOfFin t.property.1 i).property)
  · intro valid e he
    have image : Finset.univ.image (row t)=t.val.2:=Finset.image_orderEmbOfFin_univ ..
    rw [←image] at he
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp he
    have h:=valid i
    change g.project (row t i) (a.1 ((ends t).orderIsoOfFin rfl (((ends t).orderIsoOfFin rfl).symm (here t i))))=a.2 at h
    simpa only [OrderIso.apply_symm_apply,here] using h

theorem carries_iff (a : Tuple g t.val.2) (z : PortFormulas.Atom g t.val.2 L) :
    Carries a z ↔ holds (describe t hl hr) (answerEquiv t hl hr a) (atomEquiv t hl hr L z) := by
  change (z.2.1 (a.1 z.1)=z.2.2) ↔ (z.2.1 (a.1 ((ends t).orderIsoOfFin rfl (((ends t).orderIsoOfFin rfl).symm z.1)))=z.2.2)
  rw [OrderIso.apply_symm_apply]

/--
---
conclusion: Lax552819.PortLocal.height_eq
---
The tuple equivalence maps the finset of compatible tuples onto the finset of solutions of the normalized shape. Their cardinalities, and hence the available tree heights, agree.
-/
theorem height_eq : height t=(solutions (describe t hl hr)).card := by
  classical
  have eq : (tuples g t.val.2).map (answerEquiv t hl hr).toEmbedding=solutions (describe t hl hr) := by
    ext y
    obtain ⟨a,rfl⟩:=(answerEquiv t hl hr).surjective y
    simp only [Finset.mem_map,Equiv.toEmbedding_apply,Equiv.apply_eq_iff_eq,exists_eq_right,tuples,solutions,
      Finset.mem_filter,Finset.mem_univ,true_and,solve_iff t hl hr]
  rw [height,←eq,Finset.card_map]

def treeEquiv {U V : Type} (e : U≃V) : (h : ℕ)→Trees m U h≃Trees m V h
  | 0=>e
  | h+1=>e.sumCongr (Equiv.piCongrRight fun _ : Fin m=>treeEquiv e h)

theorem strong_iff {U V : Type} (e : U≃V) (p : U→Prop) (q : V→Prop) (eq : ∀x,p x ↔ q (e x))
    (h : ℕ) (F : Trees m U h) : Strong p (formula h F) ↔ Strong q (formula h (treeEquiv e h F)) := by
  induction h with
  | zero=>exact eq F
  | succ h ih=>
    cases F with
    | inl z=>exact eq z
    | inr f=>
      change (∃ I : Finset (Fin m),m-1≤I.card ∧ ∀i∈I,Strong p (formula h (f i))) ↔
        (∃ I : Finset (Fin m),m-1≤I.card ∧ ∀i∈I,Strong q (formula h (treeEquiv e h (f i))))
      simp only [ih]

def nodesEquiv {U V : Type} (e : U≃V) : (h : ℕ) → (F : Trees m U h) → Nodes h F≃Nodes h (treeEquiv e h F)
  | 0,_=>Equiv.refl _
  | _+1,.inl _=>Equiv.refl _
  | h+1,.inr f=>Equiv.optionCongr (Equiv.sigmaCongrRight fun i=>nodesEquiv e h (f i))

theorem root_eq {U V : Type} (e : U≃V) (h : ℕ) (F : Trees m U h) :
    nodesEquiv e h F (root h F)=root h (treeEquiv e h F) := by
  cases h with
  | zero=>rfl
  | succ h=>cases F <;> rfl

theorem op_eq {U V : Type} (e : U≃V) (h : ℕ) (F : Trees m U h) (v : Nodes h F) :
    op h (treeEquiv e h F) (nodesEquiv e h F v)=(op h F v).rename e (nodesEquiv e h F) := by
  induction h with
  | zero=>rfl
  | succ h ih=>
    cases F with
    | inl=>rfl
    | inr f=>
      let k : Fin m→Trees m V h:=fun i=>treeEquiv e h (f i)
      let put (i : Fin m) (z : Nodes h (k i)) : Option ((j : Fin m) × Nodes h (k j)) := some ⟨i,z⟩
      let old (i : Fin m) (z : Nodes h (f i)) : Option ((j : Fin m) × Nodes h (f j)) := some ⟨i,z⟩
      rcases v with _|⟨i,t⟩
      · change Op.node (A:=V) (fun i=>put i (root h (k i)))=Op.node (fun i=>put i (nodesEquiv e h (f i) (root h (f i))))
        exact congrArg Op.node (funext fun i=>congrArg (put i) (root_eq e h (f i)).symm)
      · change (op h (treeEquiv e h (f i)) (nodesEquiv e h (f i) t)).rename id (put i)=
          ((op h (f i) t).rename id (old i)).rename e (nodesEquiv e (h+1) (Sum.inr f))
        rw [ih]
        cases (op h (f i) t) <;> rfl

/--
---
conclusion: Lax552819.PortLocal.catalogue
---
Relabel the atoms using the endpoint order and transport each tree recursively. Both strong evaluations agree for corresponding tuples. Paired trees have corresponding vertex addresses with the same root and the same children or leaf instruction.
-/
theorem catalogue (L : ℕ) : Nonempty (Book t (describe t hl hr) L (solutions (describe t hl hr)).card (atomEquiv t hl hr L)) := by
  classical
  let s:=describe t hl hr
  let e:=atomEquiv t hl hr L
  let a:=answerEquiv t hl hr
  let h:=height t
  have matchSize : h=(solutions s).card:=height_eq t hl hr
  have keep (v : Trees m (PortFormulas.Atom g t.val.2 L) h) :
      (∀u∈tuples g t.val.2,Strong (Carries u) (formula h v)) ↔
        ∀b∈solutions s,Strong (holds s b) (formula h (treeEquiv e h v)) := by
    have valid (u : Tuple g t.val.2):u∈tuples g t.val.2 ↔ a u∈solutions s := by
      simp only [tuples,solutions,Finset.mem_filter,Finset.mem_univ,true_and]
      exact solve_iff t hl hr u
    have matchF (u : Tuple g t.val.2) := strong_iff e (Carries u) (holds s (a u)) (carries_iff t hl hr u) h v
    constructor
    · intro every b hb
      obtain ⟨u,rfl⟩:=a.surjective b
      exact (matchF u).mp (every _ ((valid u).mpr hb))
    · intro every u hu
      exact (matchF u).mpr (every _ ((valid u).mp hu))
  let iso : Retained g m L t≃LocalForest s L h:=Equiv.subtypeEquiv (treeEquiv e h) keep
  let hh : Book t s L h e:=⟨iso,fun i=>nodesEquiv e h i.val,fun i=>root_eq e h i.val,fun i j=>op_eq e h i.val j⟩
  exact ⟨matchSize ▸ hh⟩

/--
---
conclusion: Lax552819.PortLocal.sizes
---
Use the catalogue bijection on trees and its address bijection within each tree. Taking finite cardinalities gives both the number of retained roots and the number of their vertices.
-/
theorem sizes (L : ℕ) :
    Fintype.card (Retained g m L t)=Fintype.card (Forest (describe t hl hr) L) ∧
    Fintype.card (SitesAt g m L t)=Fintype.card (LocalSites (describe t hl hr) L) := by
  obtain ⟨b⟩:=catalogue t hl hr L
  exact ⟨Fintype.card_congr b.tree,Fintype.card_congr (Equiv.sigmaCongr b.tree b.node)⟩

end Lax552819Proofs.PortLocal
