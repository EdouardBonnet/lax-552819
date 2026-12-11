import Lax552819.GridGateStates
import Lax552819Proofs.ContractionStages
import Lax552819Proofs.GridStrips
import Mathlib.Tactic

namespace Lax552819Proofs.GridGateStates

open Lax552819.GridPhysical Lax552819.GridCircuit Lax552819.GridStrips Lax552819.GridGateStates
open Lax552819.GridAdjacency Lax552819.ContractionStages Lax552819Proofs.GridStrips

variable {H n m k p q : ℕ} (hH : 0<H) (hk : 0<k) (C : Tables k p q) (F : Formula n m)
  (skip : Fin m → Fin 3)

private theorem arcRank {a b : Gate H n m} (arc : Arc hH a b) : rank a < rank b := by
  cases arc <;> simp [rank,agg,markerNode]

private theorem ready {a b : Gate H n m} (arc : Arc hH a b) (assn : Fin n→Bool) :
    triggered assn b=true → triggered assn a=true := by
  cases arc <;> simp [triggered,agg,markerNode]

theorem prereq (assn : Fin n→Bool) (second : Bool) (r : ℕ) {a b : Gate H n m}
    (arc : Arc hH a b) : active assn second (r+1) b=true → active assn second r a=true := by
  have earlier := arcRank hH arc
  have goes := ready hH arc assn
  cases ca : triggered assn a <;> cases cb : triggered assn b <;> cases second <;> simp_all [active] <;> omega

theorem clause_ready (assn : Fin n→Bool) (correct : ∀ c, F.sign c (skip c)=assn (F.variableAt c (skip c)))
    (second : Bool) (r : ℕ) (c : Fin m) (on : active assn second (r+1) (.clause c : Gate H n m)=true) :
    active assn second r (root (m:=m) hH (F.variableAt c (skip c)) (F.sign c (skip c)))=true := by
  cases second <;> simp [active,triggered,root,rank,correct] at on ⊢ <;> omega

private theorem frozen {P : Gate H n m→Bool} {g : Gate H n m} {s t : Fin q}
    (eq : paint hk C skip P g s=paint hk C skip P g t) : index hk s=index hk t := by
  by_cases on : P g=true
  · cases g <;> simp [paint,on] at eq <;> first | exact eq | exact eq.1
  · exact congrArg (index hk) (by simpa [paint,on] using eq)

private theorem partial_eq {P : Gate H n m→Bool} {c : Fin m} {e : Fin 3} (ne : e≠skip c) {s t : Fin q}
    (eq : paint hk C skip P (.clause c) s=paint hk C skip P (.clause c) t) : C.triple s e = C.triple t e := by
  by_cases on : P (.clause c)=true
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq ne
    simp [paint,on] at eq
    exact congrFun eq.2 i
  · exact congrArg (fun v => C.triple v e) (by simpa [paint,on] using eq)

private theorem irreflex (a : Gate H n m) (u v : Fin q) : ¬gateRel hH hk C F a u a v := by
  rintro (⟨arc,_⟩|⟨c,e,hg,hc,_⟩)
  · exact (Nat.lt_irrefl _) (arcRank hH arc)
  · rw [hg] at hc; cases hc

theorem stateGraph (a b : Gate H n m) (s t : Fin q) :
    (induced hH hk C F).Adj (a,s) (b,t) ↔ gateRel hH hk C F a s b t ∨ gateRel hH hk C F b t a s := by
  change (Vertex.state a s ≠ Vertex.state b t ∧ _) ↔ _
  constructor
  · exact And.right
  · intro union
    refine ⟨?_,union⟩
    intro eq; obtain ⟨rfl,rfl⟩ := Vertex.state.inj eq
    exact union.elim (irreflex hH hk C F a s s) (irreflex hH hk C F a s s)

theorem stable {P Q : Gate H n m→Bool}
    (arcs : ∀ {a b}, Arc hH a b → Q b=true → P a=true)
    (yes : ∀ c, Q (.clause c)=true → P (root hH (F.variableAt c (skip c)) (F.sign c (skip c)))=true)
    {a b : Gate H n m} {s t v : Fin q} (untouched : P b=false)
    (eq : paint hk C skip Q a s=paint hk C skip Q a t) :
    (induced hH hk C F).Adj (a,s) (b,v) ↔ (induced hH hk C F).Adj (a,t) (b,v) := by
  by_cases on : Q a=true
  · have tau := frozen hk C skip eq
    rw [stateGraph,stateGraph]
    have out : gateRel hH hk C F a s b v ↔ gateRel hH hk C F a t b v := by
      change ((Arc hH a b ∧ C.full v (index hk s)=true) ∨ ∃ c e, _ ∧ _ ∧ C.partialCode (C.triple v e) (index hk s)=true) ↔
        ((Arc hH a b ∧ C.full v (index hk t)=true) ∨ ∃ c e, _ ∧ _ ∧ C.partialCode (C.triple v e) (index hk t)=true)
      rw [tau]
    apply or_congr out
    have implies {s t : Fin q} (eq : paint hk C skip Q a s=paint hk C skip Q a t) :
        gateRel hH hk C F b v a s → gateRel hH hk C F b v a t := by
      rintro (⟨arc,_⟩ | ⟨c,e,rfl,rfl,edge⟩)
      · exact False.elim (by have impossible := arcs arc on; simp [untouched] at impossible)
      · have ne : e≠skip c := fun h => by subst e; exact Bool.noConfusion (untouched.symm.trans (yes c on))
        exact .inr ⟨c,e,rfl,rfl,partial_eq hk C skip ne eq ▸ edge⟩
    exact ⟨implies eq,implies eq.symm⟩
  · have same : s=t := by simpa [paint,on] using eq
    rw [same]

theorem touch_of_edge {a b : Gate H n m} {s t : Fin q} (e : (induced hH hk C F).Adj (a,s) (b,t)) :
    touch hH F a b := by
  rcases (stateGraph hH hk C F a b s t).mp e with (⟨h,_⟩|⟨c,e,src,dst,_⟩)|(⟨h,_⟩|⟨c,e,src,dst,_⟩)
  · exact .inl h
  · exact .inr (.inr ⟨c,e,.inl ⟨src,dst⟩⟩)
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨c,e,.inr ⟨src,dst⟩⟩)

/--
---
conclusion: Lax552819.GridGateStates.contacts
---
Every singleton neighbor remains homogeneous. Outgoing arcs only read the common type. An ordinary predecessor has already been grouped, and a remaining ungrouped clause input reads one of the two retained coordinates. Count the possible ordinary neighbor types and all clause types separately.
-/
theorem contacts {P Q : Gate H n m→Bool}
    (arcs : ∀ {a b}, Arc hH a b → Q b=true → P a=true)
    (yes : ∀ c, Q (.clause c)=true → P (root hH (F.variableAt c (skip c)) (F.sign c (skip c)))=true)
    (z : Gate H n m × Fin q) :
    (mixed (induced hH hk C F) (bag (key hk C skip Q) z) (parts (key hk C skip P))).ncard ≤ gateBudget H n m (4*k) p := by
  classical
  let G := induced hH hk C F
  obtain ⟨N,card,nearby⟩ := Lax552819.GridAdjacency.neighbors hH F z.1
  let K := 4*k
  let std := (N ×ˢ (Finset.univ : Finset (Fin K))).image (fun a => (a.1,(Bin.plain a.2 : Bin q K p)))
  let extra := Finset.univ.image (fun a : Fin m × Fin K × (Fin 2→Fin p) => ((Gate.clause a.1 : Gate H n m),(Bin.tuple a.2.1 a.2.2 : Bin q K p)))
  let tags := std ∪ extra
  let part (b : Gate H n m × Bin q K p) := Finset.univ.filter (fun v => key hk C skip P v=b)
  let A := bag (key hk C skip Q) z
  have inc : mixed G A (parts (key hk C skip P)) ⊆ ((tags.image part) : Finset _) := by
    rintro B ⟨hB,bad⟩
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hB
    have source (v) (hv : v∈A) := Prod.mk.inj ((Finset.mem_filter.mp hv).2 : key hk C skip Q v=key hk C skip Q z)
    have target (v) (hv : v∈bag (key hk C skip P) w) := Prod.mk.inj ((Finset.mem_filter.mp hv).2 : key hk C skip P v=key hk C skip P w)
    have varying : P w.1=true := by
      by_contra! off
      have uniq (v) (hv : v∈bag (key hk C skip P) w) : v=w := by
        obtain ⟨tag,val⟩ := target v hv
        exact Prod.ext tag (by simpa [tag,paint,off] using val)
      have same (u) (hu : u∈A) : G.Adj u w ↔ G.Adj z w := by
        rcases u with ⟨g,s⟩
        obtain ⟨tag,val⟩ := source (g,s) hu
        change g=z.1 at tag
        subst g
        exact stable hH hk C F skip arcs yes (by simpa using off) val
      by_cases adjacent : G.Adj z w
      · exact bad (.inl fun u hu v hv => uniq v hv ▸ (same u hu).mpr adjacent)
      · exact bad (.inr fun u hu v hv => uniq v hv ▸ fun edge => adjacent ((same u hu).mp edge))
    obtain ⟨u,hu,v,hv,edge⟩ := Lax552819Proofs.ContractionStages.touches G bad
    have contact := touch_of_edge hH hk C F edge
    rw [(source u hu).1,(target v hv).1] at contact
    have member : key hk C skip P w∈tags := by
      rcases w with ⟨g,s⟩
      change P g=true at varying
      have hn := nearby g contact
      cases g with
      | clause c =>
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(c,index hk s,fun j => C.triple s ((skip c).succAbove j)),Finset.mem_univ _,by simp [key,paint,varying]⟩)
      | _ =>
        apply Finset.mem_union_left; apply Finset.mem_image.mpr
        exact ⟨(_,index hk s),Finset.mem_product.mpr ⟨hn,Finset.mem_univ _⟩,by simp [key,paint,varying]⟩
    exact Finset.mem_image.mpr ⟨key hk C skip P w,member,rfl⟩
  have s := Set.ncard_le_ncard inc
  rw [Set.ncard_coe_finset] at s
  have small : std.card ≤ N.card*K := Finset.card_image_le.trans (by simp)
  have big : extra.card ≤ m*K*p^2 := Finset.card_image_le.trans (by simp [Nat.mul_assoc])
  exact ((s.trans Finset.card_image_le).trans (Finset.card_union_le ..)).trans
    ((Nat.add_le_add small big).trans (Nat.add_le_add_right (Nat.mul_le_mul_right K card) _))

/--
---
conclusion: Lax552819.GridGateStates.ranks
---
First process the gates selected by the assignment in increasing rank. On the second pass all of them are already present. Every ordinary prerequisite is earlier in the same pass or was reached before it. The chosen clause input obeys the same order. Binary interpolation between the two successive ranks yields the stated width on the induced gate graph.
-/
theorem ranks (a : Fin n→Bool) (ok : ∀ c,F.sign c (skip c)=a (F.variableAt c (skip c))) (second : Bool) (r : ℕ) :
    Relation.ReflTransGen (Step (induced hH hk C F) (2*((2*H+3*n+m+10)*(4*k) + m*(4*k)*p^2)+1))
      (parts (key hk C skip (active a second r))) (parts (key hk C skip (active a second (r+1)))) := by
  classical
  let P := active (H:=H) (m:=m) a second r
  let Q := active (H:=H) (m:=m) a second (r+1)
  have sub (g) : P g=true → Q g=true := by
    cases flag : triggered a g <;> cases second <;> simp_all [P,Q,active] <;> omega
  apply Lax552819.ContractionStages.interpolate _ _ _ _ (partition_parts _) (partition_parts _)
  · rintro A hA; obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hA
    refine ⟨bag (key hk C skip Q) z,Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩,?_⟩
    rintro ⟨g,u⟩ hu
    obtain ⟨eq,paintEq⟩ := Prod.mk.inj ((Finset.mem_filter.mp hu).2 : key hk C skip P (g,u)=key hk C skip P z)
    change g=z.1 at eq; subst g
    change paint hk C skip P z.1 u=paint hk C skip P z.1 z.2 at paintEq
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Prod.ext rfl ?_⟩
    by_cases h : P z.1=true
    · simpa [key,paint,h,sub _ h] using paintEq
    · have eq : u=z.2 := by simpa [paint,h] using paintEq
      rw [eq]
  · intro A hA; obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hA
    have ordinary := fun {g h : Gate H n m} (e : Arc hH g h) => prereq hH a second r e
    have clause := clause_ready (H:=H) hH F skip a ok second r
    have previous := Lax552819.GridGateStates.contacts hH hk C F skip ordinary clause z
    have after := Lax552819.GridGateStates.contacts hH hk C F skip (fun e h => sub _ (ordinary e h)) (fun c h => sub _ (clause c h)) z
    unfold gateBudget at previous after
    exact (Nat.add_le_add_right (Nat.add_le_add previous after) 1).trans (by omega)

end Lax552819Proofs.GridGateStates
