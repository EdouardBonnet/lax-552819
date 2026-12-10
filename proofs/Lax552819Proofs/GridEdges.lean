import Lax552819.GridEdges
import Mathlib.Tactic

namespace Lax552819Proofs.GridEdges

open Lax552819 Lax552819.GridEdges Lax552819.GridPhysical Lax552819.GridCircuit Lax552819.TupleCycles

private theorem realizes {H n m q k p : ℕ} (pos : 0<H) (hk : 0<k) (C : Tables k p q)
    (F : Formula n m) (w : Draw H q n m) (j : Kind) (ok : live hk C w j = true) :
    relation pos hk C F (left pos F w j) (right pos w j) := by
  cases j with
  | test => exact Or.inl ⟨Arc.test ..,ok⟩
  | up => exact Or.inl ⟨Arc.up ..,ok⟩
  | output => exact Or.inl ⟨Arc.output ..,ok⟩
  | start => exact Or.inl ⟨Arc.tree w.x (w.i,w.j),ok⟩
  | down => exact Or.inl ⟨Arc.down w.x (w.i,w.j) w.depth,ok⟩
  | literal => exact Or.inr ⟨w.clause,w.arg,rfl,rfl,ok⟩
  | segmentTest => exact ⟨rfl,rfl,rfl,ok⟩
  | cellSegment => cases h : w.sign <;> simp [left,right,h,relation]
  | privateMarker => exact ⟨rfl,rfl,rfl⟩
  | leaf => rfl

/--
---
conclusion: Lax552819.GridEdges.generate
---
Decompose the adjacency relation by its two vertex constructors. For a gate-to-gate pair, inspect the ordinary arc or the literal coordinate. Each case gives exactly one of the ten permitted edge families, and every listed edge satisfies its incidence law.
-/
theorem generate {H n m k p q : ℕ} (pos : 0<H) (hk : 0<k) (hq : 0<q) (hn : 0<n) (hm : 0<m)
    (C : Tables k p q) (F : Formula n m) (a b : Vertex H q n m) :
    relation pos hk C F a b ↔ ∃ j w, a = left pos F w j ∧ b = right pos w j ∧ live hk C w j = true := by
  let d : Draw H q n m := ⟨⟨0,hn⟩,false,first pos,first pos,intervalOf (first pos),0,⟨0,hm⟩,0,0,⟨0,hq⟩,⟨0,hq⟩⟩
  refine ⟨?_,fun ⟨j,w,h₁,h₂,ok⟩ => h₁ ▸ h₂ ▸ realizes pos hk C F w j ok⟩
  intro h
  cases a with
  | state g u =>
    cases b with
    | state g' v =>
      obtain ⟨arc,bit⟩ | ⟨c,j,rfl,rfl,bit⟩ := h
      · cases arc with
        | test x sign i e => exact ⟨.test,{d with x,sign,i,test:=e,u,v},rfl,rfl,bit⟩
        | up x sign i l => exact ⟨.up,{d with x,sign,i,arg:=l,u,v},rfl,rfl,bit⟩
        | output c => exact ⟨.output,{d with clause:=c,u,v},rfl,rfl,bit⟩
        | tree x ij => exact ⟨.start,{d with x,i:=ij.1,j:=ij.2,u,v},rfl,rfl,bit⟩
        | down x ij l => exact ⟨.down,{d with x,i:=ij.1,j:=ij.2,depth:=l,u,v},rfl,rfl,bit⟩
      · exact ⟨.literal,{d with clause:=c,arg:=j,u,v},rfl,rfl,bit⟩
    | segment x s i r =>
      cases g with
      | test y f l e =>
        obtain ⟨rfl,rfl,rfl,bit⟩ := h
        exact ⟨.segmentTest,{d with x:=y,sign:=f,i:=l,r,test:=e,v:=u},rfl,rfl,bit⟩
      | aggregate => exact False.elim h
      | clause => exact False.elim h
      | tree => exact False.elim h
      | output => exact False.elim h
    | cell => cases g <;> exact False.elim h
    | marker => cases g <;> exact False.elim h
  | cell x i j =>
    cases b with
    | segment y s l r =>
      obtain ⟨rfl,h⟩ := h
      cases s
      · obtain ⟨rfl,rfl⟩ := h
        exact ⟨.cellSegment,{d with x,i,j,sign:=false},rfl,rfl,rfl⟩
      · obtain ⟨rfl,rfl⟩ := h
        exact ⟨.cellSegment,{d with x,i,j,sign:=true},rfl,rfl,rfl⟩
    | marker y l r =>
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨.privateMarker,{d with x,i,j},rfl,rfl,rfl⟩
    | state => exact False.elim h
    | cell => exact False.elim h
  | marker x i j =>
    cases b with
    | state g v => obtain rfl := h; exact ⟨.leaf,{d with x,i,j,v},rfl,rfl,rfl⟩
    | cell => exact False.elim h
    | marker => exact False.elim h
    | segment => exact False.elim h
  | segment x s l r => cases b <;> exact False.elim h

/--
---
conclusion: Lax552819.GridEdges.covers
---
Choose the actual variable, line, interval, gate and state indices as the corresponding digits. Every radix exceeds their ranges, so taking the required remainders recovers the designated indices.
-/
theorem covers {H n m q : ℕ} (hH : 0<H) (hq : 0<q) (hn : 0<n) (hm : 0<m) :
    Function.Surjective (readDraw hH hq hn hm) := by
  intro w
  let B := bound H q n m
  let put {a : ℕ} (z : Fin a) (h : a ≤ B) : Fin B := z.castLE h
  let raw : Fin 11 → Fin B := ![
    put w.x (by unfold B bound; omega),
    ⟨if w.sign then 1 else 0,by unfold B bound; split <;> omega⟩,
    put w.i (by unfold B bound; omega),put w.j (by unfold B bound; omega),
    put w.r (by unfold B bound; omega),put w.test (by unfold B bound; omega),
    put w.clause (by unfold B bound; omega),put w.arg (by unfold B bound; omega),
    put w.depth (by unfold B bound; omega),put w.u (by unfold B bound; omega),
    put w.v (by unfold B bound; omega)]
  refine ⟨raw,?_⟩
  cases w with | mk x s i j r test clause arg depth u v =>
    cases s <;> simp [raw,put,readDraw,residue,Nat.mod_eq_of_lt]

end Lax552819Proofs.GridEdges
