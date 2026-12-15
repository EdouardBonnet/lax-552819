import Lax552819Proofs.CircuitWriter
import Lax552819Proofs.GridNormal
import Lax429075.SATHard
import Lax434930Proofs.PolynomialComposition

namespace Lax552819Proofs.ListInstance

open Lax552819 Lax552819.MCP Lax552819.Algorithms Lax552819.GridNormal
open Lax429075.Satisfiability
open Lax552819Proofs.TableWriter Lax552819Proofs.ListTime Lax552819Proofs.ListCode
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity

theorem large (x : Bits) : 2 ≤ nvars x := by unfold nvars; omega

theorem ntime : UnaryFn nvars :=
  (CircuitWriter.dims (UnaryFn.const 0) (UnaryFn.const 0) id_mem_FP).vn

def smallBound (x : Bits) (p : ℕ) := 4*(nvars x+1)*p

def bigBound (x : Bits) (p : ℕ) := nvars x*(4*p*(4*p*(nvars x+1)))

variable (p : Bits → ℕ) (hp : ∀ x, 0 < p x)
include hp

theorem positive_q (x : Bits) : 0 < smallBound x (p x) := by
  have := hp x
  unfold smallBound
  positivity

theorem positive_Q (x : Bits) : 0 < bigBound x (p x) := by
  have := hp x
  have := large x
  unfold bigBound
  positivity

def small (x : Bits) := primeAbove _ (positive_q p hp x)
def big (x : Bits) := primeAbove _ (positive_Q p hp x)

instance small_prime (x : Bits) : Fact (small p hp x).Prime :=
  ⟨(primeAbove_spec _ (positive_q p hp x)).1⟩
instance big_prime (x : Bits) : Fact (big p hp x).Prime :=
  ⟨(primeAbove_spec _ (positive_Q p hp x)).1⟩

noncomputable def family := CircuitWriter.form (small p hp) (big p hp)

theorem printed (time : UnaryFn p) : CircuitWriter.Print (family p hp) := by
  have offset := ntime.add (UnaryFn.const 1)
  have four := (UnaryFn.const 4).mul time
  exact CircuitWriter.uniform (prime_time (((UnaryFn.const 4).mul offset).mul time) (positive_q p hp))
    (prime_time (ntime.mul (four.mul (four.mul offset))) (positive_Q p hp))

theorem word (time : UnaryFn p) : Poly id Circuit.bits (family p hp) :=
  Writes.poly ⟨_,(printed p hp time).bits,fun _ => rfl⟩

theorem range_q (x : Bits) : 4*(nvars x+1)*p x < small p hp x ∧ small p hp x ≤ 16*nvars x*p x := by
  have h := (primeAbove_spec _ (positive_q p hp x)).2
  refine ⟨h.1,h.2.trans ?_⟩
  unfold smallBound
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by have := large x; omega)

theorem range_Q (x : Bits) : nvars x*(4*p x*(4*p x*(nvars x+1))) < big p hp x ∧
    big p hp x ≤ 64*(nvars x)^2*(p x)^2 := by
  have h := (primeAbove_spec _ (positive_Q p hp x)).2
  refine ⟨h.1,h.2.trans ?_⟩
  unfold bigBound
  calc
    _ ≤ 2*(nvars x*(4*p x*(4*p x*(2*nvars x)))) := by
      gcongr; have := large x; omega
    _ = _ := by ring

theorem arity (x : Bits) : (family p hp x).arity ≤ 16*nvars x*p x := (range_q p hp x).2

theorem lists (x : Bits) : (family p hp x).lists = nvars x * small p hp x := rfl

theorem order (x : Bits) : (family p hp x).size ≤ 2^28 * (nvars x)^7 * (p x)^6 := by
  have h : nvars x + nclauses x + 1 ≤ 5*nvars x := by unfold nvars nclauses; omega
  have hn : 0 < nvars x := by have := large x; omega
  have hm : 0 < nclauses x := by unfold nclauses; omega
  refine (size_bound (normalized x) hn hm (q:=small p hp x) (Q:=big p hp x)).trans ?_
  calc
    _ ≤ 40*(5*nvars x)*(64*(nvars x)^2*(p x)^2)^2*(16*nvars x*p x)^2 := by
      have := (range_q p hp x).2
      have := (range_Q p hp x).2
      gcongr
    _ = 209715200 * (nvars x)^7 * (p x)^6 := by ring
    _ ≤ _ := by gcongr; norm_num

theorem number (x : Bits) : (family p hp x).inputs ≤ 2^8 * (nvars x)^3 * (p x)^2 := by
  change nvars x * small p hp x * small p hp x ≤ _
  calc
    _ ≤ nvars x * (16*nvars x*p x) * (16*nvars x*p x) := by
      have := (range_q p hp x).2
      gcongr
    _ = _ := by ring

theorem sat (x : Bits) (hx : x ∈ SAT) :
    ∃ X, (family p hp x).Accepts X ∧ ∀ i, (X i).card = 1 := by
  obtain ⟨a,ha⟩ := (GridNormal.correct x).mp hx
  have h : nvars x ≤ small p hp x := by
    have := (range_q p hp x).1
    have := hp x
    nlinarith
  exact yes (normalized x) (by unfold nvars; omega) (by unfold nclauses; omega) h ha

theorem unsat (x : Bits) (hx : x ∉ SAT) {X : (family p hp x).Choice}
    (h : (family p hp x).Accepts X) :
    (∃ i, p x < (X i).card) ∧ small p hp x * p x < (family p hp x).cost X := by
  have bad := mt (GridNormal.correct x).mpr hx
  have hn : 0 < nvars x := by unfold nvars; omega
  have hm : 0 < nclauses x := by unfold nclauses; omega
  exact ⟨list_gap _ hn hm (hp x) (range_q p hp x).1 (range_Q p hp x).1 h bad,
    cost_gap _ hn hm (hp x) (range_q p hp x).1 (range_Q p hp x).1 h bad⟩

end Lax552819Proofs.ListInstance
