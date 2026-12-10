import Lax552819.PortEvents
import Mathlib.Tactic

namespace Lax552819Proofs.PortEvents

open Lax552819.Widths Lax552819.Precedence Lax552819.PortEvents
open Lax185574.PartialGraphs Lax185574.ConstructionWidth

theorem distinguishers_before {G : Graph} (s : Construction G) (k : Fin s.val.length) {I : Type} [Fintype I]
    {x y : Fin G.n} (ne : x ≠ y) (eq : s.val[k.val].color x = s.val[k.val].color y)
    (port : I → Fin G.n) (inj : Function.Injective port) (dist : ∀ i, Distinguishes G (port i) x y)
    (large : 2 * constructionWidth 1 s.val + 1 < Fintype.card I) :
    ∃ j < k, Collision s j port := by
  classical
  obtain ⟨k,hk⟩ := k
  cases k with
  | zero =>
    obtain ⟨hn,start,_⟩ := s.property
    rw [← List.head_eq_getElem hn] at eq
    exact (ne (start.2.2 eq)).elim
  | succ j =>
    let Z := Finset.univ.image port
    have bad := earlier_touch s j hk eq Z (fun z hz => by
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hz; exact dist u)
      (by simpa [Z,Finset.card_image_of_injective _ inj] using large)
    refine ⟨⟨j,by omega⟩,by simp,?_⟩
    by_contra! none
    apply bad
    intro v hv w hw cs
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hw
    by_contra neq
    exact none ⟨a,b,fun e => neq (congrArg port e),cs⟩

/--
---
conclusion: Lax552819.PortEvents.input_before
---
At a collision of target states $u<v$, all states of the bank at $v$
distinguish them. At the earlier collision of two bank words, choose a
bit on which they differ. Every state of its input port distinguishes
these words. Both steps are strict even when other gadgets already
share parts with this connection.
-/
theorem input_before {G : Graph} {m q : ℕ} (c : Connection G m q) (s : Construction G)
    (nq : 2*constructionWidth 1 s.val + 1 < q) (nb : 2*constructionWidth 1 s.val + 1 < 2^m)
    (k : Fin s.val.length) (hit : Collision s k c.target) :
    ∃ i, ∃ j < k, Collision s j (c.input i) := by
  obtain ⟨u,v,uv,eq⟩ := hit
  wlog lt : u < v generalizing u v
  · exact this v u uv.symm eq.symm (lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm uv))
  have binj : Function.Injective (c.bank v) := by
    intro a b eq; simpa [Connection.bank,c.site.injective.eq_iff] using eq
  have d (w) : Distinguishes G (c.bank v w) (c.target u) (c.target v) := by
    refine ⟨by simp [Connection.target,Connection.bank,c.site.injective.eq_iff],
      by simp [Connection.target,Connection.bank,c.site.injective.eq_iff],?_⟩
    change ¬(G.edges.Adj (c.site _) (c.site _) ↔ G.edges.Adj (c.site _) (c.site _))
    rw [c.threshold,c.threshold]
    simp [not_le.mpr lt]
  obtain ⟨j,jk,a,b,ab,eq'⟩ := distinguishers_before s k (fun e => uv (by simpa [Connection.target,c.site.injective.eq_iff] using e)) eq
    (c.bank v) binj d (by simpa [Bits] using nb)
  obtain ⟨i,bi⟩ : ∃ i, a i ≠ b i := by exact not_forall.mp (fun e => ab (funext e))
  have iinj : Function.Injective (c.input i) := by
    intro a b eq; simpa [Connection.input,c.site.injective.eq_iff] using eq
  obtain ⟨l,lj,last⟩ := distinguishers_before s j (fun e => ab (binj e)) eq' (c.input i) iinj (fun p => by
    refine ⟨by simp [Connection.input,Connection.bank,c.site.injective.eq_iff],
      by simp [Connection.input,Connection.bank,c.site.injective.eq_iff],?_⟩
    change ¬(G.edges.Adj (c.site _) (c.site _) ↔ G.edges.Adj (c.site _) (c.site _))
    rw [c.coordinate,c.coordinate]
    simpa using bi) (by simpa using nq)
  exact ⟨i,l,lj.trans jk,last⟩

private noncomputable def seen {G : Graph} (s : Construction G) (k : Fin s.val.length) (v : Fin G.n) :
    Finset ℕ := ((s.val[k.val].ball 1 v).toFinite.image s.val[k.val].color).toFinset

private lemma seen_mem {G : Graph} (s : Construction G) (k : Fin s.val.length) (v : Fin G.n) (a : ℕ) :
    a ∈ seen s k v ↔ a ∈ visible s.val[k.val] v := Set.Finite.mem_toFinset _

private lemma seen_bound {G : Graph} (s : Construction G) (k : Fin s.val.length) (v : Fin G.n) :
    (seen s k v).card ≤ constructionWidth 1 s.val := by
  have h := state_le_width s 1 k.val k.isLt v
  rwa [Set.ncard_eq_toFinset_card _ ((s.val[k.val].ball 1 v).toFinite.image _)] at h

private lemma disjoint_colors {G : Graph} {m q l h : ℕ} (v : RawVariable G m q l h)
    (s : Construction G) (k : Fin s.val.length) (large : 2*constructionWidth 1 s.val < q)
    (guards : ∀ b, ¬Collision s k (v.guard b)) {b c : Fin l} (bc : b ≠ c)
    (j d : Fin h) (w t : Bits m) :
    s.val[k.val].color (v.bank b j w) ≠ s.val[k.val].color (v.bank c d t) := by
  classical
  intro same
  let color := s.val[k.val].color
  let C := Finset.univ.image (color ∘ v.guard b)
  have inj : Function.Injective (color ∘ v.guard b) := by
    intro x y eq; by_contra ne; exact guards b ⟨x,y,ne,eq⟩
  have cap : C ⊆ seen s k (v.bank b j w) ∪ seen s k (v.bank c d t) := by
    intro a ha
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    have dist : Distinguishes G (v.guard b u) (v.bank b j w) (v.bank c d t) := by
      refine ⟨by simp [RawVariable.bank,RawVariable.guard,v.site.injective.eq_iff],
        by simp [RawVariable.bank,RawVariable.guard,v.site.injective.eq_iff],?_⟩
      change ¬(G.edges.Adj (v.site _) (v.site _) ↔ G.edges.Adj (v.site _) (v.site _))
      simp [v.guardAdj,bc.symm]
    have hit := (resolved_witness s k.val k.isLt same dist).1
    simpa only [Finset.mem_union,Set.mem_union,seen_mem,Function.comp_apply,color] using hit
  have bound := (Finset.card_le_card cap).trans (Finset.card_union_le ..)
  have x := seen_bound s k (v.bank b j w)
  have y := seen_bound s k (v.bank c d t)
  simp only [C,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at bound
  omega

/--
---
conclusion: Lax552819.PortEvents.selected_bound
---
Before a guard collision, different labels cannot contribute the same
color: all states of the first guard distinguish the two representatives.
For each selected label a coordinate distinguishing its two bank words
reaches their color. The $m$ coordinate balls together contain at most
$mD$ colors at radius-one width $D$.
-/
theorem selected_bound {G : Graph} {m q l h : ℕ} (v : RawVariable G m q l h)
    (s : Construction G) (k : Fin s.val.length) (large : 2*constructionWidth 1 s.val < q)
    (guards : ∀ b, ¬Collision s k (v.guard b)) (W : Finset (Fin l))
    (chosen : ∀ b ∈ W, ∃ j, Collision s k (v.bank b j)) :
    W.card ≤ m * constructionWidth 1 s.val := by
  classical
  choose j a b ne same using fun c : W => chosen c.val c.property
  have coord (c : W) : ∃ i, a c i ≠ b c i := not_forall.mp fun all => ne c (funext all)
  choose i diff using coord
  let color (c : W) := s.val[k.val].color (v.bank c.val (j c) (a c))
  have inj : Function.Injective color := by
    intro c d eq; by_contra cd
    exact disjoint_colors v s k large guards (fun h => cd (Subtype.ext h)) _ _ _ _ eq
  have cover : Finset.univ.image color ⊆ Finset.univ.biUnion (fun u => seen s k (v.coord u)) := by
    intro z hz
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hz
    apply Finset.mem_biUnion.mpr
    refine ⟨i c,Finset.mem_univ _,(seen_mem ..).mpr ?_⟩
    apply (resolved_witness s k.val k.isLt (same c) _).2
    refine ⟨by simp [RawVariable.coord,RawVariable.bank,v.site.injective.eq_iff],
      by simp [RawVariable.coord,RawVariable.bank,v.site.injective.eq_iff],?_⟩
    change ¬(G.edges.Adj (v.site _) (v.site _) ↔ G.edges.Adj (v.site _) (v.site _))
    rw [v.coordAdj,v.coordAdj]
    simpa using diff c
  have bound := (Finset.card_le_card cover).trans (Finset.card_biUnion_le_card_mul _ _ _ (fun u _ => seen_bound s k (v.coord u)))
  simpa only [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe,Fintype.card_fin] using bound

end Lax552819Proofs.PortEvents
