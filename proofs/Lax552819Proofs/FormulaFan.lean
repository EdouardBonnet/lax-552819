import Lax552819.FormulaFan

namespace Lax552819Proofs.FormulaFan
open Lax552819 PortProgram PortPhysical PortPaths
open Lax552819.FormulaFan
open scoped Classical
variable {X:Type} {m l v f n:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n)

theorem child_mem (g:Gate c) (i:Fin m):Routes.child g i∈children (n:=n) c g:=Finset.mem_image_of_mem _ (Finset.mem_univ _)
theorem childCount (g:Gate c):(children (n:=n) c g).card≤m:=Finset.card_image_le.trans_eq (Finset.card_fin m)
theorem pinWire (e:Wire c n) (g:Gate c) (i:Fin m) (hit:(plan c ix).stop e=.pin g i):e=.child g i:=by
  cases e <;> simp_all [plan]
theorem nodeReceives (g:Gate c) (e:Wire c n):(plan c ix).stop e≠.full (.expr g.val.1):=by
  intro hit
  cases e with
  | leaf j=>
    have eq:j.val.1=g.val.1:=by exact SignalName.expr.inj (Sink.full.inj hit)
    have leaf:=j.property
    rw [eq,g.property] at leaf;contradiction
  | _=>cases hit

theorem sameChild (g:Gate c) (e h:Wire c n) (u:e∈children c g) (v:h∈children c g)
    (same:(plan c ix).stop e=(plan c ix).stop h):e=h:=by
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp u
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp v
  exact congrArg (Routes.child g) (Sink.pin.inj same).2

theorem outputCount (tree:PortParents.TreeEdges c) (g:Gate c):(outputs c ix g).card≤2:=
  Lax552819.PortParents.starts_bound c ix tree _

theorem waitingCount (g:Gate c) (start finish:Wire c n→ℕ) (k:ℕ)
    (order:∀e h,(plan c ix).stop e≠(plan c ix).stop h→finish e<start h ∨ finish h<start e):
    (waiting c g start finish k).card≤1:=by
  apply Finset.card_le_one.mpr
  intro e he h hh
  obtain ⟨ec,el,er⟩:=Finset.mem_filter.mp he
  obtain ⟨hc,hl,hr⟩:=Finset.mem_filter.mp hh
  apply sameChild c ix g e h ec hc
  by_contra diff
  rcases order e h diff with earlier|later <;> omega

/--
---
conclusion: Lax552819.FormulaFan.counts
---
Count the child pins, the outgoing wires and the unfinished child wires. Distinct children have distinct destinations, so two unfinished children cannot both be in delivery at the same tick.
-/
theorem counts (g:Gate c) (kept:Finset (Wire c n)) (start finish:Wire c n→ℕ) (k:ℕ) (tree:PortParents.TreeEdges c)
    (order:∀e h,(plan c ix).stop e≠(plan c ix).stop h→finish e<start h ∨ finish h<start e):
    (thin c g kept).card≤m ∧ (extra c ix g start finish k).card≤4:=by
  refine ⟨(Finset.card_le_card Finset.inter_subset_left).trans (childCount c g),?_⟩
  have a:((outputs c ix g).image Contact.first).card≤2:=Finset.card_image_le.trans (outputCount c ix tree g)
  have b:((waiting c g start finish k).image Contact.last).card≤1:=Finset.card_image_le.trans (waitingCount c ix g start finish k order)
  unfold extra
  exact (Finset.card_insert_le ..).trans ((Nat.add_le_add_right ((Finset.card_union_le ..).trans (Nat.add_le_add a b)) 1).trans (by decide))

/--
---
conclusion: Lax552819.FormulaFan.covers
---
An outgoing contact belongs to the output list. The output of an internal formula has no incoming wire. A contact through a private pin therefore comes from its unique child, which is complete or currently in delivery.
-/
theorem covers (g:Gate c) (kept:Finset (Wire c n)) (start finish:Wire c n→ℕ) (k:ℕ) (z:Contact (Wire c n))
    (exposed:∀e,z=.last e→e∈kept ∨ start e≤k ∧ k≤finish e)
    (incidence:z=.gate ∨ (∃e,z=.first e ∧ (plan c ix).start e=.expr g.val.1) ∨
        ∃e,z=.last e ∧ ((plan c ix).stop e=.full (.expr g.val.1) ∨ ∃i,(plan c ix).stop e=.pin g i)):
    (∃e∈thin c g kept,z=.last e) ∨ z∈extra c ix g start finish k:=by
  rcases incidence with rfl|⟨e,rfl,atStart⟩|⟨e,rfl,hit⟩
  · exact .inr (Finset.mem_insert_self ..)
  · exact .inr (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,atStart⟩))))
  · rcases hit with impossible|⟨i,atPin⟩
    · exact False.elim (nodeReceives c ix g e impossible)
    · have member:e∈children c g:=(pinWire c ix e g i atPin).symm ▸ child_mem c g i
      rcases exposed e rfl with ready|moving
      · exact .inl ⟨e,Finset.mem_inter.mpr ⟨member,ready⟩,rfl⟩
      · exact .inr (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨member,moving⟩))))
end Lax552819Proofs.FormulaFan
