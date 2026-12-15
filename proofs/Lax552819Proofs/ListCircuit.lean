import Lax552819Proofs.ListLayout

namespace Lax552819Proofs.ListCode
open Finset Lax552819Proofs.Monotone Lax552819.GridCircuit Lax552819.MCP
variable {n m q Q p : ℕ} [Fact q.Prime] [Fact Q.Prime] (F : Formula n m)

def signal (L : Lists q) : Node n m q Q → Prop
  | .anyIn => someEntry n L
  | .allIn => allEntries n L
  | .row a z v r x u => table n L z a.val v r x u
  | .pre i z v r x u => before z i.val (table n L z i.val) v r x u
  | .hit i z v x u => before z i.val (table n L z i.val) v false x u ∧ u ∈ L i.val x
  | .existsHit i z v x => ∃ w, before z i.val (table n L z i.val) v false x w ∧ w ∈ L i.val x
  | .check i z v => checkRow L z i.val (table n L z i.val) v
  | .clause z v c => ∃ j, table n L z n v true ((F.variableAt c j).val : ZMod q) (digit (F.sign c j))
  | .allClauses z v => ∀ c, ∃ j, table n L z n v true ((F.variableAt c j).val : ZMod q) (digit (F.sign c j))
  | .witness z => ∃ v, ∀ c, ∃ j, table n L z n v true ((F.variableAt c j).val : ZMod q) (digit (F.sign c j))
  | .out => accepts Q F L

abbrev Flags (n q : ℕ) := Fin (n*q) → Finset (Fin q)
def zindex (q : ℕ) [NeZero q] : ZMod q ≃ Fin q := (zlabel q).code
def address (i : Fin n) (x : ZMod q) : Fin (n*q) :=
  finProdFinEquiv (i,(zindex q) x)

def Agrees (X : Flags n q) (L : Lists q) : Prop :=
  ∀ i : Fin n, ∀ x w, (zindex q) w ∈ X (address i x) ↔ w ∈ L i.val x

variable (hn : 0 < n) (hm : 0 < m)
noncomputable abbrev circuit (q Q : ℕ) [Fact q.Prime] [Fact Q.Prime] :=
  (scheme q Q F hn hm).toCircuit

theorem run {X : Flags n q} {L : Lists q} (h : Agrees X L) :
    (scheme q Q F hn hm).Run X (signal F L) := by
  intro g
  let read : Slot n q ⊕ Node n m q Q → Prop :=
    Sum.elim (fun a => (zindex q) a.2.2 ∈ X (address a.1 a.2.1)) (signal F L)
  change signal F L g ↔ if isOr g then ∃ j : Pin g, read (source F g j)
    else ∀ j : Pin g, read (source F g j)
  cases g with
  | anyIn =>
    change someEntry n L ↔ ∃ j : Slot n q, (zindex q) j.2.2 ∈ X (address j.1 j.2.1)
    simp [Slot,someEntry,h _ _ _]
  | allIn =>
    change allEntries n L ↔ ∀ j : Slot n q, (zindex q) j.2.2 ∈ X (address j.1 j.2.1)
    simp [Slot,allEntries,h _ _ _]
  | row a z v r x u =>
    change table n L z a.val v r x u ↔ ∀ j : Bool, read (source F (.row a z v r x u) j)
    rcases a with ⟨_|i,hi⟩
    · simp only [source,table,read]
      split_ifs <;> simp [signal]
    · simp [source,table,read,signal]
  | pre => rfl
  | hit i z v x u =>
    change _ ↔ ∀ j : Bool, read (source F (.hit i z v x u) j)
    simp [source,read,signal,h _ _ _]
  | existsHit => rfl
  | check => rfl
  | clause => rfl
  | allClauses => rfl
  | witness => rfl
  | out => rfl

theorem acceptance {X : Flags n q} {L : Lists q} (h : Agrees X L) :
    (circuit F hn hm q Q).Accepts X ↔ accepts Q F L :=
  (scheme q Q F hn hm).accepts X (run F hn hm h)

def choices (n : ℕ) (L : Lists q) : Flags n q :=
  fun ix => let ij := (finProdFinEquiv.symm ix : Fin n × Fin q)
            (L ij.1.val ((zindex q).symm ij.2)).map (zindex q).toEmbedding

theorem agree_choices (L : Lists q) : Agrees (choices n L) L := by
  intro i x w
  simp [choices,address]

def listsOf (X : Flags n q) : Lists q :=
  fun i x => if h : i < n then (X (address ⟨i,h⟩ x)).map (zindex q).symm.toEmbedding else ∅

theorem agree_lists (X : Flags n q) : Agrees X (listsOf X) := by
  intro i x w
  simp [listsOf]

theorem cardinal (X : Flags n q) (i : Fin n) (x : ZMod q) :
    #(listsOf X i.val x) = #(X (address i x)) := by simp [listsOf]

theorem yes {a : Fin n → Bool} (hq : n ≤ q) (h : Satisfies F a) :
    ∃ X, (circuit F hn hm q Q).Accepts X ∧ ∀ i, #(X i) = 1 := by
  refine ⟨choices n (singletons q a),(acceptance F hn hm (agree_choices _)).mpr
    (complete hn hq a h),?_⟩
  change ∀ i : Fin (n*q), #(choices n (singletons q a) i) = 1
  intro i
  simp [choices,singletons]

theorem no {X : Flags n q} (hp : 0 < p) (hq : 4*(n+1)*p < q)
    (hQ : n*(4*p*(4*p*(n+1))) < Q)
    (h : (circuit F hn hm q Q).Accepts X) (unsat : ¬ ∃ a, Satisfies F a) :
    ∃ i : Fin n, q*p < ∑ x : ZMod q, #(X (address i x)) := by
  by_contra! e
  apply unsat
  apply sound hn hm hp hq hQ _ ((acceptance F hn hm (agree_lists X)).mp h)
  intro i hi
  simpa only [← cardinal] using e ⟨i,hi⟩

theorem list_gap {X : Flags n q} (hp : 0 < p) (hq : 4*(n+1)*p < q)
    (hQ : n*(4*p*(4*p*(n+1))) < Q)
    (h : (circuit F hn hm q Q).Accepts X) (unsat : ¬ ∃ a, Satisfies F a) :
    ∃ i, p < #(X i) := by
  obtain ⟨i,hi⟩ := no F hn hm hp hq hQ h unsat
  by_contra! e
  apply hi.not_ge
  simpa [ZMod.card] using sum_le_card_nsmul univ (fun x : ZMod q => #(X (address i x))) p
    (fun x _ => e _)

theorem cost_gap {X : Flags n q} (hp : 0 < p) (hq : 4*(n+1)*p < q)
    (hQ : n*(4*p*(4*p*(n+1))) < Q)
    (h : (circuit F hn hm q Q).Accepts X) (unsat : ¬ ∃ a, Satisfies F a) :
    q*p < (circuit F hn hm q Q).cost X := by
  obtain ⟨i,hi⟩ := no F hn hm hp hq hQ h unsat
  have inj : Function.Injective (address i (q:=q)) := by
    intro x y eq
    exact (zindex q).injective (congrArg Prod.snd (finProdFinEquiv.injective eq))
  refine hi.trans_le ?_
  rw [← sum_image (f:=fun j => #(X j)) inj.injOn]
  exact sum_le_sum_of_subset (subset_univ _)

end Lax552819Proofs.ListCode
