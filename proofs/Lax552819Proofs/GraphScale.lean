import Lax552819.OrderConstruction
import Lax552819Proofs.GroupProof
import Lax552819.StatePrinting
import Lax552819.StateWidths

namespace Lax552819Proofs.GraphScale
open Lax552819 Lax552819.MCP Lax552819.Widths Lax552819.StateModel Lax552819.GridNormal
open Lax552819.OrderConstruction Lax552819.Algorithms Lax552819.CircuitAccess
open Lax429075.Satisfiability Lax434930.PolynomialTime
open Lax552819Proofs.TableWriter (Bits)
open Lax552819Proofs.ListTime
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity

variable {C : Circuit} {r A M : ℕ}

def height (A : ℕ) := 6*A+54
def length (A r : ℕ) := 2*height A + 2*r + 2

theorem side_le (b : 2 ≤ M) (A : ℕ) : side (M^2) (M^A) ≤ M^(A+3) := by
  unfold side
  calc
    _ ≤ M*M^2*M^A := by gcongr
    _ = _ := by rw [pow_add]; ring

theorem enough (b : A+100 ≤ M) : Scale (M^2) (M^A) := by
  have hm : 2 ≤ M := by omega
  have mp : 0 < M := by omega
  refine ⟨by nlinarith,by positivity,(side_le hm A).trans_lt ?_⟩
  calc
    _ < (2^M)^(A+3) := Nat.pow_lt_pow_left (Nat.lt_two_pow_self) (by omega)
    _ = 2^(M*(A+3)) := (pow_mul ..).symm
    _ ≤ 2^(M^2) := Nat.pow_le_pow_right (by decide) (by rw [sq]; gcongr; omega)

theorem seg_bound (b : A+r+100 ≤ M) : length A r + 1 ≤ M^2 := by
  unfold length height
  have l : 12 * M ≤ M^2 := by nlinarith
  omega

theorem pad {a : ℕ} (b : 2 ≤ M) : M^a+M^a ≤ M^(a+1) := by
  rw [pow_succ,← mul_two]
  gcongr

theorem enlarge {a b c : ℕ} (h : 2 ≤ M) (e : b ≤ c) (p : a ≤ M^b) : a ≤ M^c :=
  p.trans (Nat.pow_le_pow_right (by omega) e)

theorem circuit {n : ℕ} {yes : Prop} (h : 100 ≤ M) (hn : n ≤ M)
    (spec : Lax552819.Grouped.Bounds C n (side (M^2) (M^A)) yes) :
    C.size ≤ M^(6*A+53) ∧ C.arity ≤ M^(A+5) := by
  have hb := side_le (M:=M) (by omega) A
  constructor
  · refine spec.size.trans ?_
    calc
      _ ≤ M^28 * M^7 * (M^(A+3))^6 := by gcongr; omega
      _ = _ := by rw [← pow_mul,← pow_add,← pow_add,show 28+7+(A+3)*6=6*A+53 by omega]
  · refine spec.width.trans ?_
    calc
      _ ≤ M*M*M^(A+3) := by gcongr; omega
      _ = _ := by rw [← sq,← pow_add,show 2+(A+3)=A+5 by omega]

theorem space (h : 100 ≤ M) (s : C.size ≤ M^(6*A+53)) :
    4*C.size ≤ M^(height A) := by
  unfold height
  rw [show 6*A+54 = 6*A+53+1 by omega,pow_succ,mul_comm 4]
  gcongr
  omega

theorem graph_size (b : A+r+100 ≤ M) (s : C.size ≤ M^(6*A+53)) :
    3*C.size*(length A r+1)*side (M^2) (M^A)^2 + C.lists*M^2 ≤ M^(8*A+63) := by
  have h : 100 ≤ M := by omega
  have hm : 2 ≤ M := by omega
  have hl : C.lists ≤ C.size := by
    have := Nat.le_mul_of_pos_right C.lists C.positive
    unfold Circuit.size Circuit.inputs
    omega
  have first : 3*C.size ≤ M^(6*A+54) :=
    (Nat.mul_le_mul_right _ (by decide : 3 ≤ 4)).trans (space h s)
  refine le_trans ?_ (pad (a:=8*A+62) hm)
  apply Nat.add_le_add
  · calc
      _ ≤ M^(6*A+54)*M^2*(M^(A+3))^2 := by
        have := seg_bound b
        have := side_le hm A
        gcongr
      _ = _ := by rw [← pow_mul,← pow_add,← pow_add,show (6*A+54+2)+(A+3)*2=8*A+62 by omega]
  · calc
      _ ≤ M^(6*A+53)*M^2 := by gcongr; exact hl.trans s
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)

theorem widths (h : 100 ≤ M) (f : coefficient r ≤ M) (ar : C.arity ≤ M^(A+5)) :
    radiusLimit C r (M^2) (M^A) + 1 ≤ M^(A+10) ∧ budget C (M^2) M ≤ M^(A+10) := by
  have hm : 2 ≤ M := by omega
  have b : M^2 ≤ M^(A+6) := Nat.pow_le_pow_right (by omega) (by omega)
  have a : C.arity ≤ M^(A+6) := enlarge hm (by omega) ar
  have c : M ≤ M^(A+6) := by
    exact (show M ≤ M^2 by nlinarith).trans b
  have p : 2 * M^2 * side (M^2) (M^A) ≤ M^(A+6) := by
    calc
      _ ≤ M*M^2*M^(A+3) := by have := side_le hm A; gcongr
      _ = _ := by rw [pow_add,pow_add]; ring
  have lim : 4*M^(A+6) ≤ M^(A+7) := by
    rw [show A+7=A+6+1 by omega,pow_succ M (A+6),mul_comm 4]
    gcongr
    omega
  constructor
  · have e : cap C (M^2) (M^A) ≤ M^(A+7) := by
      unfold cap
      omega
    have y : radiusLimit C r (M^2) (M^A) ≤ M^(A+8) := by
      calc
        _ ≤ M*M^(A+7) := Nat.mul_le_mul f e
        _ = _ := by rw [mul_comm,← pow_succ]
    have step : M^(A+8) + M^(A+8) ≤ M^(A+9) := pad (a:=A+8) hm
    have unit : 0 < M^(A+8) := by positivity
    exact enlarge hm (b:=A+9) (by omega) (by omega)
  · apply enlarge hm (b:=A+7) (by omega)
    unfold budget
    omega

theorem base_large (A r : ℕ) (x : Bits) : A+r+100 ≤ base A r x := by unfold base; omega

theorem base_time (A r : ℕ) : UnaryFn (base A r) :=
  (((ListInstance.ntime.add (UnaryFn.const A)).add (UnaryFn.const r)).add
    (UnaryFn.const (coefficient r))).add (UnaryFn.const 100)

theorem side_pos (A r : ℕ) (x : Bits) :
    0 < side ((base A r x)^2) ((base A r x)^A) := by
  have h : 0 < base A r x := by have := base_large A r x; omega
  unfold side
  positivity

theorem time_side (A r : ℕ) :
    Time fun x => side ((base A r x)^2) ((base A r x)^A) :=
  Grouped.timing.mp (((UnaryFn.const 2).mul (fixed_power (base_time A r) 2)).mul
    (fixed_power (base_time A r) A))


/--
---
conclusion: Lax552819.OrderConstruction.state_bounds
---
Let $m=M^2$ and $y=M^A$. Use the grouped circuit at $p=2my$ and
subdivide the links enough for the radius bound and a routing tree of
height $6A+54$. The circuit contributes a factor $M^{6A+O(1)}$ to the
order and its state sets contribute another $M^{2A+O(1)}$.
-/
theorem state_bounds (A r : ℕ) (hr : 0 < r) : ∃ f, OrderConstruction.Bounds A r f := by
  let M := base A r
  have b (x) : A+r+100 ≤ M x := base_large A r x
  have h (x) : 100 ≤ M x := by have := b x; omega
  have pos (x) : 0 < M x := by have := h x; omega
  have d (x) : Scale ((M x)^2) ((M x)^A) := enough (by have := b x; omega)
  let p := fun x => side ((M x)^2) ((M x)^A)
  obtain ⟨C,access,_,spec⟩ := Lax552819.Grouped.grouped p (side_pos A r) (time_side A r)
  have gap : 2*r ≤ length A r := by unfold length; omega
  have long : 2 ≤ length A r := by omega
  have mt := base_time A r
  obtain ⟨f,poly,query,graph⟩ := StatePrinting.print_graph (s:=fun _ => length A r)
    (m:=fun x => (M x)^2) (y:=fun x => (M x)^A) access
    (Grouped.timing.mp (UnaryFn.const _))
    (Grouped.timing.mp (fixed_power mt 2)) (Grouped.timing.mp (fixed_power mt A))
    (fun _ => by omega) (fun x => pow_pos (pos x) _) (fun x => pow_pos (pos x) _)
  have cb (x) := circuit (h x) (show nvars x ≤ M x by unfold M OrderConstruction.base; omega) (spec x)
  refine ⟨f,poly,query _ (Grouped.timing.mp (fixed_power mt (A+10))),
    query _ (Grouped.timing.mp ((fixed_power mt (2*A)).sub (UnaryFn.const 2))),
    fun x => StateWidths.positive (graph x).1 long (d x),
    fun x => (graph x).2.trans (graph_size (b x) (cb x).1),?_,?_⟩
  · intro x hx
    obtain ⟨X,pass,one⟩ := (spec x).sat hx
    have thin : Thin X := fun i => (one i).le
    have cf : coefficient r ≤ M x := by unfold M OrderConstruction.base; omega
    obtain ⟨merge,twin⟩ := widths (h x) cf (cb x).2
    exact max_le ((StateWidths.merge (graph x).1 hr gap (d x) thin pass).trans merge)
      (StateWidths.twin (graph x).1 hr gap (M:=M x) (H:=height A)
        (by have := h x; omega) (by unfold length; omega) (space (h x) (cb x).1)
        (Nat.le_of_succ_le merge) twin thin pass)
  · intro x hx
    rw [mul_comm 2 A,pow_mul]
    by_contra! narrow
    obtain ⟨X,pass,all⟩ := StateWidths.decode (graph x).1 long (d x) narrow
    obtain ⟨i,large⟩ := ((spec x).unsat hx X pass).1
    exact large.not_ge (all i)


end Lax552819Proofs.GraphScale
