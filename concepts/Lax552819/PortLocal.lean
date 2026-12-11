import Lax552819.PortAssembly

/-!
---
title: A bounded catalogue of projection-test shapes, trees and instructions
type: lemma
---
Replace the actual endpoints of one test by their ranks. The resulting shape uses only the fixed test size and alphabet bound. Its local formula forest preserves each root, vertex, leaf and child address.
-/

namespace Lax552819.PortLocal
open Lax552819.PortFormulas Lax552819.ProjectionGames Lax552819.PortAssembly PortCircuit PortCatalog PortTrees
set_option synthInstance.maxSize 2048

structure Shape (m A : ℕ) where
  vertices : Fin (m+1)
  leftA : Fin (A+1)
  rightA : Fin (A+1)
  owner : Fin m→Fin vertices.val
  label : Fin m→Fin leftA.val→Fin rightA.val
  deriving DecidableEq,Fintype

variable {g : Game} {m L A : ℕ}

noncomputable def row (t : Test g m) := t.val.2.orderEmbOfFin t.property.1
noncomputable abbrev ends (t : Test g m) := t.val.2.image g.left
noncomputable abbrev here (t : Test g m) (i : Fin m) : (ends t) :=
  ⟨g.left (row t i),Finset.mem_image_of_mem _ ((t.val.2.orderIsoOfFin t.property.1 i).property)⟩

noncomputable def describe (t : Test g m) (hl : g.leftAlphabet≤A) (hr : g.rightAlphabet≤A) : Shape m A where
  vertices:=⟨(ends t).card,by have h:=Finset.card_image_le (s:=t.val.2) (f:=g.left);exact Nat.lt_succ_of_le (h.trans_eq t.property.1)⟩
  leftA:=⟨g.leftAlphabet,by omega⟩
  rightA:=⟨g.rightAlphabet,by omega⟩
  owner i:=((ends t).orderIsoOfFin rfl).symm (here t i)
  label i a:=g.project (row t i) a

abbrev Answers (s : Shape m A) := (Fin s.vertices.val→Fin s.leftA.val) × Fin s.rightA.val
abbrev Literal (s : Shape m A) (L : ℕ) := Fin s.vertices.val × (Fin s.leftA.val→Fin (L+1)) × Fin (L+1)
def consistent (s : Shape m A) (ans : Answers s) := ∀i,s.label i (ans.1 (s.owner i))=ans.2
noncomputable def solutions (s : Shape m A) : Finset (Answers s) := by classical exact Finset.univ.filter (consistent s)
def holds (s : Shape m A) {L : ℕ} (a : Answers s) (z : Literal s L) := z.2.1 (a.1 z.1)=z.2.2
abbrev Forest (s : Shape m A) (L : ℕ) :=
  {F : Trees m (Literal s L) (solutions s).card // ∀a∈solutions s,Strong (holds s a) (formula (solutions s).card F)}

variable (t : Test g m) (hl : g.leftAlphabet≤A) (hr : g.rightAlphabet≤A)

noncomputable def answerEquiv : Tuple g t.val.2 ≃ Answers (describe t hl hr) :=
  (Equiv.arrowCongr ((ends t).orderIsoOfFin rfl).toEquiv.symm (Equiv.refl _)).prodCongr (Equiv.refl _)

noncomputable def atomEquiv (L : ℕ) : PortFormulas.Atom g t.val.2 L ≃ Literal (describe t hl hr) L :=
  (((ends t).orderIsoOfFin rfl).toEquiv.symm).prodCongr (Equiv.refl _)

axiom solve_iff (a : Tuple g t.val.2) : Compatible g t.val.2 a ↔ consistent (describe t hl hr) (answerEquiv t hl hr a)

axiom height_eq : height t=(solutions (describe t hl hr)).card

abbrev LocalForest (s : Shape m A) (L k : ℕ) :=
  {F : Trees m (Literal s L) k // ∀a∈solutions s,Strong (holds s a) (formula k F)}

structure Book (t : Test g m) (s : Shape m A) (L k : ℕ) (e : PortFormulas.Atom g t.val.2 L≃Literal s L) where
  tree : Retained g m L t≃LocalForest s L k
  node : ∀i : Retained g m L t,Nodes (height t) i.val≃Nodes k (tree i).val
  rootMap : ∀i,node i (root (height t) i.val)=root k (tree i).val
  instruction : ∀i j,op k (tree i).val (node i j)=(op (height t) i.val j).rename e (node i)

axiom catalogue (L : ℕ) : Nonempty (Book t (describe t hl hr) L (solutions (describe t hl hr)).card (atomEquiv t hl hr L))

abbrev LocalSites (s : Shape m A) (L : ℕ) := (i : Forest s L)×Nodes (solutions s).card i.val
abbrev SitesAt (g : Game) (m L : ℕ) (t : Test g m) := (i : Retained g m L t)×Nodes (height t) i.val

noncomputable instance forestFinite (s : Shape m A) (L : ℕ) : Fintype (Forest s L) := by classical exact Fintype.ofFinite _
noncomputable instance keptFinite (L : ℕ) : Fintype (Retained g m L t) := PortAssembly.finiteKeep g m L t

axiom sizes (L : ℕ) :
    Fintype.card (Retained g m L t)=Fintype.card (Forest (describe t hl hr) L) ∧
    Fintype.card (SitesAt g m L t)=Fintype.card (LocalSites (describe t hl hr) L)

end Lax552819.PortLocal
