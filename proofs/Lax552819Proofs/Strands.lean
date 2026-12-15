import Lax552819Proofs.WireDegrees

namespace Lax552819Proofs.Strands
open Lax552819.WireNetwork
open Lax552819.MCP Lax552819Proofs.WireBoard
variable {C : Circuit} {s : ℕ}

open Site

@[simp] theorem tail_first (a : Link C) : tail (s:=s) (a,0) = .core (src a) := by simp [tail]
@[simp] theorem tail_step (a : Link C) (i : Fin s) : tail (a,i.succ) = .strand a i := by
  simp [tail]
@[simp] theorem head_step (a : Link C) (i : Fin s) : head (a,i.castSucc) = .strand a i := by
  simp [head]
@[simp] theorem head_last (a : Link C) : head (a,Fin.last s) = .core (dst a) := by simp [head]
@[simp] theorem face_step (a : Link C) (i : Fin s) : face (a,i.castSucc) = none := by simp [face]
@[simp] theorem face_last (a : Link C) : face (a,Fin.last s) = mask a := by simp [face]

theorem head_core (d : Seg C s) (u : Core C) :
    head d = .core u ↔ dst d.1 = u ∧ d.2 = Fin.last s := by
  unfold head
  split <;> simp [Fin.ext_iff] <;> omega

theorem head_strand (d : Seg C s) (a : Link C) (j : Fin s) :
    head d = .strand a j ↔ d = (a,j.castSucc) := by
  constructor
  · unfold head
    split <;> simp only [Site.strand.injEq,reduceCtorEq]
    · exact fun h => Prod.ext h.1 (Fin.ext (congrArg (@Fin.val s) h.2))
    · exact False.elim
  · rintro rfl; exact head_step a j

theorem tail_core (d : Seg C s) (u : Core C) :
    tail d = .core u ↔ src d.1 = u ∧ d.2 = 0 := by
  constructor
  · unfold tail
    split
    · rename_i h
      exact fun e => ⟨Site.core.inj e,Fin.ext h⟩
    · simp
  · rintro ⟨e,h⟩; rw [tail,dif_pos (show d.2.val = 0 by rw [h];rfl),e]

theorem tail_strand (d : Seg C s) (a : Link C) (j : Fin s) :
    tail d = .strand a j ↔ d = (a,j.succ) := by
  constructor
  · unfold tail
    split
    · simp
    · intro eq
      obtain ⟨p,k⟩ := Site.strand.inj eq
      have e : d.2.val-1=j.val := congrArg Fin.val k
      exact Prod.ext p (Fin.ext (by simp; omega))
  · rintro rfl; exact tail_step a j


theorem enters_input (d : Seg C s) (i : C.I) :
    head d = inputSite s i ↔ d = (.back i,Fin.last s) := by
  rw [inputSite,head_core,raw_dst]
  exact ⟨fun h => Prod.ext h.1 h.2,fun e => by rw [e]; exact ⟨rfl,rfl⟩⟩

theorem leaves_input (d : Seg C s) (i : C.I) :
    tail d = inputSite s i ↔ d = (.exit i,0) := by
  rw [inputSite,tail_core,raw_src]
  exact ⟨fun h => Prod.ext h.1 h.2,fun e => by rw [e]; exact ⟨rfl,rfl⟩⟩

theorem segment_unique (hs : 0 < s) (a b : Seg C s)
    (x : tail a = tail b) (y : head a = head b) : a=b := by
  by_cases h : b.2.val < s
  · rw [show head b = .strand b.1 ⟨b.2.val,h⟩ by rw [head,dif_pos h]] at y
    exact ((head_strand ..).mp y).trans (Prod.ext rfl (Fin.ext rfl))
  · have pos : b.2.val ≠ 0 := by omega
    rw [show tail b = .strand b.1 ⟨b.2.val-1,by omega⟩ by rw [tail,dif_neg pos]] at x
    exact ((tail_strand ..).mp x).trans (Prod.ext rfl (Fin.ext (by simp; omega)))

theorem oriented (hs : 2 ≤ s) (a b : Seg C s) (x : tail a = head b) (y : head a = tail b) :
    False := by
  unfold tail head at x y
  split_ifs at x y <;> simp [Fin.ext_iff] at x y <;> omega

theorem distinct (hs : 2 ≤ s) (a : Seg C s) : tail a ≠ head a :=
  fun e => oriented hs a a e e.symm

theorem ends_injective (u : Site C s) (f : Seg C s → Site C s) (hf : f = head ∨ f = tail)
    {a b : Seg C s} (x : f a = u) (y : f b = u) (eq : port a.1 = port b.1) : a = b := by
  cases u with
  | core v =>
    rcases hf with rfl|rfl
    · rw [head_core] at x y
      exact Prod.ext (port_dst (x.1.trans y.1.symm) eq) (x.2.trans y.2.symm)
    · rw [tail_core] at x y
      exact Prod.ext (port_src (x.1.trans y.1.symm) eq) (x.2.trans y.2.symm)
  | strand a j =>
    rcases hf with rfl|rfl
    · rw [head_strand] at x y; exact x.trans y.symm
    · rw [tail_strand] at x y; exact x.trans y.symm

theorem segment_bound (u : Site C s) (f : Seg C s → Site C s) (hf : f = head ∨ f = tail) :
    (Finset.univ.filter (fun d => f d = u)).card ≤ 7 := by
  have hi : Set.InjOn (fun d : Seg C s => port d.1)
      ↑(Finset.univ.filter (fun d => f d = u)) :=
    fun _ ha _ hb => ends_injective u f hf (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  rw [← Finset.card_image_of_injOn hi]
  exact (Finset.card_le_univ _).trans (by simp)

def Can (S : Site C s → Prop) (u : Site C s) :=
  ∃ h, ∀ d : Seg C s, head d = u → covers (face d) h → S (tail d)

theorem line {S : Site C s → Prop} (a : Link C) (j : Fin s) :
    Can S (.strand a j) ↔ S (tail (a,j.castSucc)) := by
  constructor
  · rintro ⟨h,hj⟩
    exact hj _ (head_step a j) (Or.inl (face_step a j))
  · intro y
    refine ⟨false,?_⟩
    intro d e _
    obtain rfl := (head_strand ..).mp e
    exact y

theorem transport {S : Site C s → Prop} (a : Link C)
    (init : S (.core (src a)))
    (push : ∀ j, Can S (.strand a j) → S (.strand a j)) :
    ∀ j, S (tail (a,j)) := by
  intro j
  induction j using Fin.induction with
  | zero => simpa using init
  | succ j ih => rw [tail_step]; exact push j ((line a j).mpr ih)

theorem completed {X : C.Choice} {S : Site C s → Prop} (sat : C.Accepts X)
    (chosen : ∀ i, Enabled X i → S (inputSite s i))
    (closed : ∀ u, Can S u → S u) : ∀ u, S u := by
  have through (a : Link C) (h : S (.core (src a))) := transport a h (fun _ => closed _)
  have h : Closed X (fun a => S (.core a)) := by
    refine ⟨chosen,?_⟩
    rintro u ⟨bit,h⟩
    refine closed _ ⟨bit,?_⟩
    rintro ⟨a,j⟩ eq use
    obtain ⟨target,l⟩ := (head_core ..).mp eq
    change j = _ at l
    subst j
    rw [face_last] at use
    exact through _ (h _ target use) _
  have all := all_live h sat
  intro u
  cases u with
  | core u => exact all u
  | strand a j => exact closed _ ((line a j).mpr (through a (all _) _))

end Lax552819Proofs.Strands
