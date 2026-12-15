import Lax552819Proofs.StateLayout
import Lax552819Proofs.CircuitWriter

namespace Lax552819Proofs.GraphWriter
open Lax552819.WireNetwork Lax552819.StateModel
open Lax552819Proofs.TableWriter
open Lax552819.MCP Lax552819.Widths Lax552819.Algorithms Lax429075.Encoding
open Lax552819Proofs.ListTime Lax552819Proofs.Monotone Lax552819Proofs.Monotone.Labels
open Lax552819.WireOrder Lax552819Proofs.WireBoard Lax552819Proofs.Strands
open Lax552819Proofs.StateGraph Lax552819Proofs.CircuitWriter
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity

variable {A B : Bits → Type} {l : (z : Bits) → Labels (A z)} {r : (z : Bits) → Labels (B z)}
variable {x : Bits → Bits} {C : Bits → Circuit} {s m y : Bits → ℕ}

theorem existsCode (h : Good l) {P : (z : Bits) → A z → Prop}
    (check : ∀ {x : Bits → Bits} {a : (z : Bits) → A (x z)}, x ∈ FP →
      Fast (fun z => l (x z)) a → FPPred fun z => P (x z) (a z)) :
    FPPred fun z => ∃ a, P z a := by
  have good : Good (fun z => l (pairFst z)) := ⟨h.sz.lift,fun _ => h.pos _⟩
  let test (z : Bits) (i : ℕ) := P z (pick (l z) (h.pos z) i)
  have pc : FPPred (fun z => test (pairFst z) (pairSnd z).length) :=
    check pairFst_mem_FP (good.pick UnaryFn.index)
  apply (FPPred.exists_lt h.sz pc).of_iff
  intro z
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
  unfold test
  exact ⟨fun ⟨_,_,p⟩ => ⟨_,p⟩,fun ⟨a,p⟩ =>
    ⟨((l z).code a).val,(Fin.isLt _),by rwa [pick_same]⟩⟩

theorem maxCode (h : Good l) {P : (z : Bits) → A z → Prop}
    (check : ∀ {x : Bits → Bits} {a : (z : Bits) → A (x z)}, x ∈ FP →
      Fast (fun z => l (x z)) a → FPPred fun z => P (x z) (a z))
    {f : Bits → ℕ} (upper : ∀ z a, P z a → ((l z).code a).val+1 ≤ f z)
    (attained : ∀ z, f z ≠ 0 → ∃ a, P z a ∧ ((l z).code a).val+1 = f z) :
    UnaryFn f := by
  classical
  have good : Good (fun z => l (pairFst z)) := ⟨h.sz.lift,fun _ => h.pos _⟩
  let test (z : Bits) (i : ℕ) := P z (pick (l z) (h.pos z) i)
  have pc : FPPred (fun z => test (pairFst z) (pairSnd z).length) :=
    check pairFst_mem_FP (good.pick UnaryFn.index)
  let score := UnaryFn.ite pc
    (UnaryFn.index.add (UnaryFn.const 1)) (UnaryFn.const 0)
  apply (h.sz.bmax score).of_eq
  intro z
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
  unfold test
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    split
    · rename_i test
      have g := upper _ _ test
      simpa [ListTime.pick,Nat.mod_eq_of_lt (Finset.mem_range.mp hi)] using g
    · omega
  by_cases zero : f z = 0
  · rw [zero]; exact Nat.zero_le _
  obtain ⟨a,ha,eq⟩ := attained z zero
  refine le_trans ?_ (Finset.le_sup (b:=((l z).code a).val) (Finset.mem_range.mpr (Fin.isLt _)))
  rw [pick_same,if_pos ha,eq]

theorem eqCode {a b : (z : Bits) → A z} (ha : Fast l a) (hb : Fast l b) :
    FPPred fun z => a z = b z :=
  (FPPred.eq ha hb).of_iff fun z => (Fin.val_injective.comp (l z).code.injective).eq_iff

def number {T : Type} (c : Labels T) (a : Option T) :=
  a.elim 0 fun t => (c.code t).val + 1

theorem previous [∀ z, Fintype (A z)] (h : Good l) (t : (z : Bits) → Thread (A z) (B z))
    (num : ∀ z a, (t z).num a = ((l z).code a).val)
    {a : (z : Bits) → A z} (ha : Fast l a)
    (key : ∀ {x : Bits → Bits} {b : (z : Bits) → A (x z)}, x ∈ FP →
      Fast (fun z => l (x z)) b → FPPred fun z => (t (x z)).key (b z) = (t (x z)).key (a (x z))) :
    UnaryFn fun z => number (l z) ((t z).prev (a z)) := by
  refine maxCode h (P:=fun z b => (t z).Before b (a z)) ?_ ?_ ?_
  · intro x b hx hb
    apply ((key hx hb).and (FPPred.lt hb (UnaryFn.comp ha hx))).of_iff
    intro z
    simp only [Thread.Before,num]
  · intro z b p
    obtain ⟨i,hi,_,bound⟩ := (t z).adjacent p
    rw [hi,number,Option.elim_some]
    rw [num,num] at bound
    exact Nat.succ_le_succ bound
  · intro z nz
    cases e : (t z).prev (a z) with
    | none => exact (nz (by rw [e]; rfl)).elim
    | some i => exact ⟨i,((t z).prev_some.mp e).1,rfl⟩

theorem useOption {w : (z : Bits) → Option (A z)}
    (h : Good l) (hw : UnaryFn fun z => number (l z) (w z))
    {b : (z : Bits) → B z} {g : (z : Bits) → A z → B z} (hb : Fast r b)
    (hg : ∀ a, Fast l a → Fast r (fun z => g z (a z))) :
    Fast r fun z => (w z).elim (b z) (g z) := by
  unfold Fast at *
  apply (UnaryFn.ite (FPPred.eq hw (UnaryFn.const 0)) hb
    (hg _ (h.pick (hw.sub (UnaryFn.const 1))))).of_eq
  intro z
  dsimp only
  cases w z with
  | none => simp [number]
  | some a => simp [number,pick_same]

end Lax552819Proofs.GraphWriter
