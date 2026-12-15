import Lax552819Proofs.StrandTime
import Lax552819.StateModel

namespace Lax552819Proofs.StateGraph
open Lax552819.WireNetwork Lax552819.StateModel
open Lax552819.MCP Lax552819.Widths Lax552819Proofs.WireBoard Lax552819Proofs.Strands
open Lax552819Proofs.Monotone
variable {C : Circuit} {s m y : ℕ}

open Labels in
def labelCode (m y : ℕ) : Labels (Label m y) := prod (prod flag (basic m)) (basic y)

def slice (j : J m) (w : Fin y × Label m y) : State m y := ((j,w.1),w.2)

theorem slice_inj (j : J m) : Function.Injective (slice (y:=y) j) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa [slice] using h

theorem size_label (m y : ℕ) : Fintype.card (Label m y) = side m y := by
  simp [Label,J,side]

theorem size_slot (d : Scale m y) : 2*y^2+1 < Fintype.card (Fin y × Label m y) := by
  rw [Fintype.card_prod,Fintype.card_fin,size_label,side]
  have h := d.types
  have big : 4*y^2 ≤ y*(2*m*y) := by
    calc
      _ = y*(2*2*y) := by ring
      _ ≤ _ := by gcongr
  have := d.rows
  nlinarith

theorem small (d : Scale m y) (a : Label m y) : (place a).val+1 < 2^m :=
  lt_of_le_of_lt (place a).isLt d.room

theorem injective (d : Scale m y) : Function.Injective (bit (m:=m) (y:=y)) := by
  intro a b h
  have eq : (place a).val+1 = (place b).val+1 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases h' : j < m
    · exact congrFun h ⟨j,h'⟩
    have le : 2^m ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt ((small d a).trans_le le),
      Nat.testBit_eq_false_of_lt ((small d b).trans_le le)]
  exact (labelCode m y).code.injective (Fin.ext (Nat.succ.inj eq))

theorem difference (d : Scale m y) {a b : Label m y} (h : a ≠ b) :
    ∃ j, bit a j ≠ bit b j :=
  not_forall.mp fun e => h (injective d (funext e))

theorem varies (d : Scale m y) {a b : State m y} (h : a ≠ b) :
    ∃ t : J m, bit (field a t.1) t.2 ≠ bit (field b t.1) t.2 := by
  by_cases e : a.1 = b.1
  · obtain ⟨j,hj⟩ := difference d (a:=a.2) (b:=b.2) (fun f => h (Prod.ext e f))
    exact ⟨(false,j),hj⟩
  · obtain ⟨j,hj⟩ := difference d e
    exact ⟨(true,j),hj⟩

theorem nonzero (d : Scale m y) (a : Label m y) : ∃ j, bit a j = true := by
  by_contra! h
  have e : (place a).val+1 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit]
    by_cases e : j < m
    · simpa [bit] using h ⟨j,e⟩
    exact Nat.testBit_eq_false_of_lt ((small d a).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  omega

theorem raw_eq {u : Site C s} {i : C.I} : raw u = some i ↔ u=inputSite s i := by
  cases u with
  | strand => simp [raw,inputSite]
  | core v => cases v <;> simp [raw,inputSite]

theorem ordinary {u : Site C s} : Ordinary u ↔ raw u = none := by
  unfold Ordinary
  simp only [Ne,← raw_eq]
  cases raw u <;> simp

theorem reads_of_cover {d : Seg C s} {j : J m} (a : State m y) (h : Ordinary (head d))
    (c : covers (face d) j.1) : reads d j a = bit (field a j.1) j.2 := by
  rcases c with e|e <;> simp [reads,ordinary.mp h,e]

theorem reads_raw {d : Seg C s} {j : J m} (a : State m y) {i : C.I}
    (h : head d = inputSite s i) : reads d j a = bit a.1 j.2 := by
  simp [reads,raw_eq.mpr h,field]

open Vertex

theorem node_ne {u v : Site C s} (a b : State m y) (h : u ≠ v) :
    node u a ≠ node v b := fun e => h (Vertex.node.inj e).1

theorem arc (hs : 2 ≤ s) (d : Seg C s) (a b : State m y) :
    (graph C s m y).Adj (.node (tail d) a) (.node (head d) b) ↔ reads d (slot a) b = true := by
  rw [graph,SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_,⟨e,he,ge,h⟩|⟨e,he,ge,_⟩⟩
    · obtain rfl := segment_unique (by omega) e d he ge
      exact h
    · exact (oriented hs e d he ge).elim
  · exact fun h => ⟨node_ne a b (distinct hs d),Or.inl ⟨d,rfl,rfl,h⟩⟩

theorem pins (l : Fin C.lists) (j : Fin m) (u : Site C s) (a : State m y) :
    (graph C s m y).Adj (.pin l j) (.node u a) ↔
      ∃ i, raw u = some i ∧ i.1 = l ∧ bit a.2 j = true := by
  simp [graph,SimpleGraph.fromRel_adj,relation]

theorem guard_arc (hs : 2 ≤ s) (i k : C.I) (a b : State m y) :
    (graph C s m y).Adj (.node (tail (.back i,Fin.last s)) a) (.node (inputSite s k) b) ↔
      i=k ∧ bit b.1 (slot a).2 = true := by
  by_cases h : i=k
  · subst k
    have eq : head (.back i,Fin.last s) = inputSite s i := head_last _
    rw [← eq,arc hs,reads_raw b eq]
    simp
  · rw [graph,SimpleGraph.fromRel_adj]
    have t : Fin.last s = (⟨s-1,by omega⟩ : Fin s).succ := Fin.ext (by simp; omega)
    rw [t,tail_step]
    refine iff_of_false ?_ fun k => h k.1
    rintro ⟨_,⟨e,he,ge,_⟩|⟨e,he,ge,_⟩⟩
    · rw [enters_input] at ge
      rw [tail_strand] at he
      exact h (Link.back.inj (congrArg Prod.fst (he.symm.trans ge)))
    · rw [leaves_input] at he
      rw [head_strand] at ge
      cases he.symm.trans ge

end Lax552819Proofs.StateGraph
