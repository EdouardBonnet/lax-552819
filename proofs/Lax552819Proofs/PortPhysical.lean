import Lax552819.PortPhysical
import Mathlib.Tactic

namespace Lax552819Proofs.PortPhysical

open Lax552819.Widths Lax552819.PortEvents Lax552819.PortCircuit Lax552819.PortPhysical

variable {P X E : Type} {m q l N : ℕ} (d : Net P X E m l) (num : Vertex P X E m q l ≃ Fin N)

private theorem numbered (a b : Vertex P X E m q l) :
    (graph d num).edges.Adj (num a) (num b) ↔ a≠b ∧ (relation d a b ∨ relation d b a) := by
  change (num.symm (num a) ≠ num.symm (num b) ∧ _) ↔ _
  simp only [Equiv.symm_apply_apply]

private theorem bank_target (e : E) (t : Fin (d.arity e)) (u j : Fin q) (w : Bits m) :
    (graph d num).edges.Adj (num (.state (d.target e t) u)) (num (.bank e (groupOf (d.bound e) t) j w)) ↔ j≤u := by
  rw [numbered]
  simp only [ne_eq,reduceCtorEq,not_false_eq_true,true_and,relation,false_or]
  constructor
  · rintro (⟨_,i,eq,_⟩|⟨i,_,_,le⟩)
    · exact (d.disjoint e i t eq.symm).elim
    · exact le
  · intro le; exact .inr ⟨t,rfl,rfl,le⟩

private theorem bank_input (e : E) (t : Fin (d.arity e)) (i : Fin m) (u j : Fin q) (w : Bits m) :
    (graph d num).edges.Adj (num (.bank e (groupOf (d.bound e) t) j w)) (num (.state (d.input e i) u)) ↔ w i=true := by
  rw [numbered]
  simp only [ne_eq,reduceCtorEq,not_false_eq_true,true_and,relation,or_false]
  constructor
  · rintro (⟨_,s,eq,bit⟩|⟨s,eq,_,_⟩)
    · exact d.inputInj e eq ▸ bit
    · exact (d.disjoint e i s eq).elim
  · intro bit; exact .inl ⟨⟨t,rfl⟩,i,rfl,bit⟩

private def ordinaryMap (e : E) (t : Fin (d.arity e)) :
    (Fin q ⊕ (Fin q × Bits m) ⊕ (Fin m × Fin q)) → Vertex P X E m q l
  | .inl u => .state (d.target e t) u
  | .inr (.inl (j,w)) => .bank e (groupOf (d.bound e) t) j w
  | .inr (.inr (i,u)) => .state (d.input e i) u

private theorem ordinaryInj (e : E) (t : Fin (d.arity e)) : Function.Injective (ordinaryMap (q:=q) d e t) := by
  rintro (u | ⟨j,w⟩ | ⟨i,u⟩) (v | ⟨j',w'⟩ | ⟨i',v⟩) eq <;>
    simp only [ordinaryMap,reduceCtorEq,Vertex.state.injEq,Vertex.bank.injEq,true_and,
      (d.inputInj e).eq_iff,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at eq ⊢
  all_goals first | exact eq | exact (d.disjoint _ _ _ eq.1.symm).elim | exact (d.disjoint _ _ _ eq.1).elim

/--
---
conclusion: Lax552819.PortPhysical.connection
---
Map a target port, its grouped banks and its inputs into the numbered vertex constructors. Distinct inputs and disjoint endpoints give injectivity. The two directions of the edge test read respectively the threshold and the word bit.
-/
theorem connection (e : E) (t : Fin (d.arity e)) : ∃ c : Connection (graph d num) m q,
    c.target = port num (d.target e t) ∧ ∀ i, c.input i = port num (d.input e i) := by
  let c : Connection (graph d num) m q :=
    ⟨⟨fun v => num (ordinaryMap d e t v),num.injective.comp (ordinaryInj d e t)⟩,bank_target d num e t,
      fun j w i u => bank_input d num e t i u j w⟩
  exact ⟨c,rfl,fun _ => rfl⟩

private def rawMap (x : X) :
    (Fin m ⊕ (Fin l × Fin q) ⊕ (Fin l × Fin (groups m*q) × Bits m)) → Vertex P X E m q l
  | .inl i => .coordinate x i
  | .inr (.inl (b,u)) => .state (d.guard x b) u
  | .inr (.inr (b,j,w)) => .raw x b j w

private theorem rawInj (x : X) : Function.Injective (rawMap (q:=q) d x) := by
  rintro (i | ⟨b,u⟩ | ⟨b,j,w⟩) (s | ⟨b',v⟩ | ⟨b',j',w'⟩) eq <;>
    simpa only [rawMap,reduceCtorEq,Vertex.coordinate.injEq,Vertex.state.injEq,Vertex.raw.injEq,true_and,
      (d.guardInj x).eq_iff,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] using eq

private def rawVar (x : X) : RawVariable (graph d num) m q l (groups m*q) where
  site := ⟨fun v => num (rawMap d x v),num.injective.comp (rawInj d x)⟩
  guardAdj := by
    intro b j w c u
    change (graph d num).edges.Adj (num (.raw x b j w)) (num (.state (d.guard x c) u)) ↔ _
    rw [numbered]; simp only [ne_eq,reduceCtorEq,not_false_eq_true,true_and,relation,or_false,(d.guardInj x).eq_iff]
    constructor
    · rintro (e|⟨i,e,_,_⟩)
      · exact e.symm
      · exact (d.separate x b i c e.symm).elim
    · intro e; exact .inl e.symm
  coordAdj := by
    intro b j w i
    change (graph d num).edges.Adj (num (.raw x b j w)) (num (.coordinate x i)) ↔ _
    simp [numbered,relation]

/--
---
conclusion: Lax552819.PortPhysical.raw
---
The private guard is complete exactly to its own raw banks. The common coordinates read the bits of every bank. Index a bank by the product of its port group and its threshold level to recover the raw link.
-/
theorem raw (x : X) : ∃ v : RawVariable (graph d num) m q l (groups m*q),
    (∀ b, v.guard b = port num (d.guard x b)) ∧
    ∀ b, Nonempty (RawLink v b fun i => port num (d.source x b i)) := by
  refine ⟨rawVar d num x,fun _ => rfl,fun b => ⟨?_⟩⟩
  refine ⟨fun i j => finProdFinEquiv (groupOf le_rfl i,j),?_,?_,?_⟩
  · intro i a c eq; exact (Vertex.state.inj (num.injective eq)).2
  · intro i u j w eq
    have bad := num.injective eq
    change Vertex.state (d.source x b i) u = Vertex.raw x b (finProdFinEquiv (groupOf le_rfl i,j)) w at bad
    contradiction
  · intro i u j w
    change (graph d num).edges.Adj (num (.state (d.source x b i) u))
      (num (.raw x b (finProdFinEquiv (groupOf le_rfl i,j)) w)) ↔ _
    rw [numbered]; simp only [ne_eq,reduceCtorEq,not_false_eq_true,true_and,relation,false_or,
      Equiv.symm_apply_apply,Prod.mk.injEq,(d.sourceInj x b).eq_iff]
    constructor
    · rintro (e|⟨i',_,_,le⟩)
      · exact (d.separate x b i b e).elim
      · exact le
    · intro le; exact .inr ⟨i,rfl,by simp,le⟩

end Lax552819Proofs.PortPhysical
