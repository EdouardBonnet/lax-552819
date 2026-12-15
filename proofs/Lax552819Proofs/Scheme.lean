import Lax552819.MCP
import Mathlib.Tactic

namespace Lax552819Proofs.Monotone
open Lax552819.MCP

structure Labels (α : Type) where
  size : ℕ
  code : α ≃ Fin size

namespace Labels
variable {A B : Type}
def basic (n : ℕ) : Labels (Fin n) := ⟨n, Equiv.refl _⟩
def flag : Labels Bool := ⟨2, finTwoEquiv.symm⟩
def unit : Labels Unit := ⟨1, finOneEquiv.symm⟩
def plus (a : Labels A) (b : Labels B) : Labels (A ⊕ B) :=
  ⟨a.size+b.size, (Equiv.sumCongr a.code b.code).trans finSumFinEquiv⟩
def prod (a : Labels A) (b : Labels B) : Labels (A × B) :=
  ⟨a.size*b.size, (Equiv.prodCongr a.code b.code).trans finProdFinEquiv⟩
def pair (a : Labels A) (b : Labels B) : Labels ((_ : A) × B) :=
  ⟨a.size*b.size, (Equiv.sigmaEquivProd _ _).trans (prod a b).code⟩
def along (e : A ≃ B) (b : Labels B) : Labels A := ⟨b.size,e.trans b.code⟩
end Labels

structure Scheme (I G : Type) where
  lists : ℕ
  width : ℕ
  hl : 0 < lists
  hw : 0 < width
  input : I ≃ Input lists width
  gate : Labels G
  Pin : G → Type
  wire : Labels (Σ g, Pin g)
  inhabited : ∀ g, Nonempty (Pin g)
  output : G
  isOr : G → Bool
  source : (g : G) → Pin g → I ⊕ G
  rank : G → ℕ
  earlier : ∀ g i t, source g i = .inr t → rank t < rank g

namespace Scheme
variable {I G : Type} (S : Scheme I G)

def fromPin (w : Σ g, S.Pin g) : I ⊕ G := S.source w.1 w.2

def toCircuit : Circuit where
  lists := S.lists
  arity := S.width
  gates := S.gate.size
  wires := S.wire.size
  nonempty := S.hl
  positive := S.hw
  output := S.gate.code S.output
  isOr := S.isOr ∘ S.gate.code.symm
  source e :=
    Sum.map S.input S.gate.code (S.fromPin (S.wire.code.symm e))
  target e := S.gate.code (S.wire.code.symm e).1
  incoming := by
    intro g
    obtain ⟨i⟩ := S.inhabited (S.gate.code.symm g)
    exact ⟨S.wire.code ⟨_,i⟩,by simp⟩
  acyclic := by
    refine ⟨S.rank ∘ S.gate.code.symm,?_⟩
    intro e g h
    obtain ⟨⟨t,i⟩,rfl⟩ := S.wire.code.surjective e
    simp only [Equiv.symm_apply_apply,Function.comp_apply] at h ⊢
    change Sum.map S.input S.gate.code (S.source t i) = .inr g at h
    cases he : S.source t i with
    | inl a => simp [he] at h
    | inr u =>
      simp [he] at h
      rw [← h,Equiv.symm_apply_apply]
      exact S.earlier _ _ _ he

def Live (X : S.toCircuit.Choice) (f : G → Prop) : I ⊕ G → Prop :=
  Sum.elim (fun a => (S.input a).2 ∈ X (S.input a).1) f

def Run (X : S.toCircuit.Choice) (f : G → Prop) : Prop := ∀ g, f g ↔
  if S.isOr g then ∃ i, S.Live X f (S.source g i)
  else ∀ i, S.Live X f (S.source g i)

theorem run_iff (X : S.toCircuit.Choice) (f : S.toCircuit.G → Prop) :
    S.toCircuit.Evaluates X f ↔ S.Run X (f ∘ S.gate.code) := by
  let R := fun (g : G) (i : S.Pin g) => S.Live X (f ∘ S.gate.code) (S.source g i)
  have val (g : G) (i : S.Pin g) :
      S.toCircuit.value X f (S.toCircuit.source (S.wire.code ⟨g,i⟩)) ↔ R g i := by
    simp only [R,Live,Circuit.value,toCircuit,Equiv.symm_apply_apply]
    rw [fromPin]
    cases S.source g i <;> rfl
  have tgt (g : G) (i : S.Pin g) (h : G) :
      S.toCircuit.target (S.wire.code ⟨g,i⟩) = S.gate.code h ↔ g = h := by
    simp [toCircuit]
  rw [Circuit.Evaluates,Run]
  symm
  refine Equiv.forall_congr S.gate.code ?_
  intro g
  symm
  change (f (S.gate.code g) ↔ if S.isOr (S.gate.code.symm (S.gate.code g)) then _
    else _) ↔ _
  rw [Equiv.symm_apply_apply]
  refine iff_congr Iff.rfl ?_
  split
  · constructor
    · rintro ⟨e,he,h⟩
      obtain ⟨⟨u,i⟩,rfl⟩ := S.wire.code.surjective e
      obtain rfl := (tgt u i g).mp he
      exact ⟨i,(val _ _).mp h⟩
    · rintro ⟨i,h⟩
      exact ⟨_,(tgt g i g).mpr rfl,(val _ _).mpr h⟩
  · constructor
    · intro h i
      exact (val _ _).mp (h _ ((tgt g i g).mpr rfl))
    · intro h e he
      obtain ⟨⟨u,i⟩,rfl⟩ := S.wire.code.surjective e
      obtain rfl := (tgt u i g).mp he
      exact (val _ _).mpr (h i)

theorem runs_same (X : S.toCircuit.Choice) (f t : G → Prop) (h : S.Run X f) (d : S.Run X t) :
    ∀ g, f g ↔ t g := by
  suffices ∀ n : ℕ, ∀ g, S.rank g < n → (f g ↔ t g) from fun g => this _ g (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ e => (Nat.not_lt_zero _ e).elim
  | succ n ih =>
    intro g hg
    have eq (i : S.Pin g) : S.Live X f (S.source g i) ↔ S.Live X t (S.source g i) := by
      cases e : S.source g i with
      | inl a => rfl
      | inr a => exact ih a ((S.earlier g i a e).trans_le (Nat.lt_succ_iff.mp hg))
    rw [h g,d g]
    split
    · exact exists_congr eq
    · exact forall_congr' eq

theorem accepts (X : S.toCircuit.Choice) {f : G → Prop} (h : S.Run X f) :
    S.toCircuit.Accepts X ↔ f S.output := by
  constructor
  · rintro ⟨t,ht,hit⟩
    exact (S.runs_same X _ _ ((S.run_iff X t).mp ht) h _).mp hit
  · intro hit
    refine ⟨f ∘ S.gate.code.symm,(S.run_iff X _).mpr ?_,?_⟩
    · have e : ((f ∘ S.gate.code.symm) ∘ S.gate.code) = f := by ext; simp
      exact e.symm ▸ h
    · change f (S.gate.code.symm (S.gate.code _))
      simpa

end Scheme
end Lax552819Proofs.Monotone
