import Lax552819Proofs.Strands

namespace Lax552819Proofs.Strands
open Lax552819.WireNetwork
open Lax552819.MCP Lax552819Proofs.WireBoard
variable {C : Circuit} {s : ℕ}

open Site

def Ordinary (u : Site C s) := ∀ i, u ≠ inputSite s i

def Strict (t : Site C s → ℕ) := ∀ u, Ordinary u →
  ∃ h, ∀ d : Seg C s, head d = u → covers (face d) h → t (tail d) < t u

variable {t : Site C s → ℕ}

theorem rising (h : Strict t) (a : Link C) :
    StrictMono (fun j : Fin (s+1) => t (tail (a,j))) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  have ordinary : Ordinary (.strand (s:=s) a j) := by intro i; simp [inputSite]
  obtain ⟨b,hb⟩ := h _ ordinary
  simpa only [tail_step] using hb _ (head_step a j) (Or.inl (face_step _ _))

theorem through (h : Strict t) (a : Link C) :
    t (.core (src a)) ≤ t (tail (a,Fin.last s)) := by
  simpa only [tail_first] using (rising h a).monotone (Fin.zero_le (Fin.last s))

theorem core_time (h : Strict t) {u : Core C} (hu : ∀ i, u ≠ .raw i) :
    ∃ b, ∀ a : Link C, dst a = u → covers (mask a) b →
      t (tail (a,Fin.last s)) < t (.core u) := by
  obtain ⟨b,hb⟩ := h (.core u) (fun i e => hu _ (Site.core.inj e))
  refine ⟨b,?_⟩
  intro a eq use
  exact hb (a,Fin.last s) (by rw [head_last,eq]) (by rwa [face_last])

def deadline (t : Site C s → ℕ) := t (.core (root C))

theorem early_free (h : Strict t) :
    ∀ u, t (.core u) < deadline t → free u := by
  suffices ∀ n : ℕ, ∀ u, t (.core u) < n → t (.core u) < deadline t → free u from
    fun u => this _ u (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ e => (Nat.not_lt_zero _ e).elim
  | succ n ih =>
    intro u hu early
    by_cases raw : ∃ i, u = .raw i
    · obtain ⟨i,rfl⟩ := raw; trivial
    have ne : u ≠ root C := by intro e; rw [e] at early; exact (lt_irrefl _ early)
    obtain ⟨b,hb⟩ := core_time h (not_exists.mp raw)
    apply free_of_ready u ne
    refine ⟨b,?_⟩
    intro a eq use
    have lt := (through h a).trans_lt (hb a eq use)
    exact ih _ (by omega) (lt.trans early)

theorem locked (h : Strict t) (i : C.I) :
    deadline t ≤ t (tail (.back i,Fin.last s)) := by
  have late : deadline t ≤ t (.core (.guard i)) :=
    le_of_not_gt fun a => early_free h _ a
  exact late.trans (through h (.back i))

def first (hs : 0 < s) (i : C.I) : Site C s := .strand (.exit i) ⟨0,hs⟩

def selected (hs : 0 < s) (t : Site C s → ℕ) : C.Choice := fun i =>
  Finset.univ.filter (fun j => t (first hs (i,j)) < deadline t)

theorem chosen {hs : 0 < s} {i : C.I} :
    Enabled (selected hs t) i ↔ t (first hs i) < deadline t := by
  simp [Enabled,selected]

theorem selected_before (h : Strict t) {hs : 0 < s} {i : C.I}
    (early : t (tail (.exit i,Fin.last s)) < deadline t) :
    Enabled (selected hs t) i := by
  have top : (⟨0,hs⟩ : Fin s).succ ≤ Fin.last s := Fin.le_last _
  have le := (rising h (.exit i)).monotone top
  rw [tail_step] at le
  exact chosen.mpr (le.trans_lt early)

theorem trace_input (h : Strict t) (hs : 0 < s) :
    C.Accepts (selected hs t) := by
  by_contra no
  obtain ⟨S,cl,dead⟩ := no_feed no
  have live (n : ℕ) (u : Core C) (hu : t (.core u) < n)
      (early : t (.core u) ≤ deadline t) (normal : ∀ i, u ≠ .raw i) : S u := by
    induction n generalizing u with
    | zero => omega
    | succ n ih =>
      obtain ⟨b,hb⟩ := core_time h normal
      apply cl.gates
      refine ⟨b,?_⟩
      intro a eq use
      have lt := hb a eq use
      by_cases raw : ∃ i, src a = .raw i
      · obtain ⟨i,hi⟩ := raw
        rw [hi]
        obtain rfl := (raw_src a i).mp hi
        exact cl.inputs _ (selected_before h (lt.trans_le early))
      have le := through h a
      exact ih _ (by omega) (by omega) (not_exists.mp raw)
  exact dead (live _ _ (Nat.lt_succ_self _) le_rfl root_nonraw)

end Lax552819Proofs.Strands
