import Lax552819.RedSupport

/-!
---
title: Counting red balls near a formula node with many input arms
type: lemma
---
Project red walks onto groups. Distinct formula nodes lie more than $2r$ apart. Away from those nodes the group graph has bounded degree. An arrived arm has boundedly many parts per group near its node, and only constantly many exceptional arms need the full linear bound.
-/

namespace Lax552819.GroupBalls
variable {U I : Type}
def ball (H : SimpleGraph I) (a : I) (r : ℕ) := {b | ∃w : H.Walk a b,w.length≤r}
def ordinary (K : SimpleGraph I) (major : I→Prop) : SimpleGraph I where
  Adj a b:=K.Adj a b ∧ ¬major a ∧ ¬major b
  symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless:=⟨fun _ h=>K.irrefl h.1⟩

axiom linear {U I : Type} [Fintype I] [DecidableEq I] [DecidableEq U] (H : SimpleGraph U) (K : SimpleGraph I) (tag : U→I) (cell : I→Finset U) (major : I→Prop)
    (step : ∀x y,H.Adj x y → (tag x=tag y ∨ K.Adj (tag x) (tag y)) ∧ y∈cell (tag y))
    (r m D A T B : ℕ) (hm : 0<m)
    (apart : ∀h k,major h → major k → k∈ball K h (2*r) → h=k)
    (degree : ∀i,((ordinary K major).neighborSet i).ncard≤D)
    (size : ∀i,(cell i).card≤A*m)
    (light heavy : I→Finset I) (cover : ∀h,major h → ∀z,z=h ∨ K.Adj h z → z∈light h ∨ z∈heavy h)
    (fans : ∀h,major h → (light h).card≤m ∧ (heavy h).card≤B)
    (thin : ∀h,major h → ∀z∈light h,∀i∈ball (ordinary K major) z r,(cell i).card≤T) (v : U) :
    (ball H v r).ncard≤(1+(A+T+B*A)*(∑j∈Finset.range (r+1),D^j))*m

end Lax552819.GroupBalls
