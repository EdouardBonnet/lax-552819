import Lax552819.GridTime
import Mathlib.Tactic

namespace Lax552819Proofs.GridTime

open Lax552819.Widths Lax552819.GridSnapshot Lax552819.GridTime Lax228581.TwinWidth

theorem monotone {G : Graph} {D : ℕ} (s : PartitionSequence G.edges D) {a b : ℕ} (ab : a ≤ b)
    (valid : b ≤ s.stepCount) {u v : Fin G.n} (old : Common s a u v) : Common s b u v := by
  classical
  induction b,ab using Nat.le_induction with
  | base => exact old
  | succ b _ ih =>
    obtain ⟨P,hP,pu,pv⟩ := ih (by omega)
    obtain ⟨A,ha,B,hb,ne,step⟩ := s.step_merges b (by omega)
    unfold Common; rw [step]
    by_cases left : P = A
    · subst P; exact ⟨_,Finset.mem_insert_self _ _,Finset.mem_union_left _ pu,Finset.mem_union_left _ pv⟩
    by_cases right : P = B
    · subst P; exact ⟨_,Finset.mem_insert_self _ _,Finset.mem_union_right _ pu,Finset.mem_union_right _ pv⟩
    exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨right,Finset.mem_erase.mpr ⟨left,hP⟩⟩),pu,pv⟩

private lemma zero {G : Graph} {D : ℕ} (s : PartitionSequence G.edges D) {u v : Fin G.n}
    (h : Common s 0 u v) : u = v := by
  obtain ⟨B,hB,hu,hv⟩ := h
  rw [s.starts] at hB
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hB
  exact (Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm

/--
---
conclusion: Lax552819.GridTime.before
---
A single contraction merges two old blocks. If no two source states
were together, at most one source state lies in the first of those
blocks. The others still have distinct colors after the step. As
distinguishers they all lie in a closed red neighborhood of size
at most $D+1$.
-/
theorem before {G : Graph} {D : ℕ} (s : PartitionSequence G.edges D) (k : ℕ) (valid : k ≤ s.stepCount)
    {u v : Fin G.n} (ne : u ≠ v) (same : Common s k u v) {I : Type} [Fintype I]
    (src : I → Fin G.n) (large : D+2 < Fintype.card I)
    (diff : ∀ i, ¬(G.edges.Adj u (src i) ↔ G.edges.Adj v (src i))) :
    ∃ j < k, Touch s j src := by
  classical
  cases k with
  | zero => exact (ne (zero s same)).elim
  | succ k =>
    obtain ⟨A,ha,B,hb,_,step⟩ := s.step_merges k (by omega)
    obtain ⟨H,color⟩ := of_partition s (k+1) valid
    have eq := (color u v).mpr same
    refine ⟨k,by omega,?_⟩
    by_contra no
    have unique {a b : I} (h : Common s k (src a) (src b)) : a = b :=
      Classical.byContradiction fun ab => no ⟨a,b,ab,h⟩
    let old := Finset.univ.filter (fun i => src i ∈ A)
    let rest := oldᶜ
    have atmost : old.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
      unique ⟨A,ha,(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2⟩
    have outside (i) (hi : i ∈ rest) : src i ∉ A := by simpa [rest,old] using hi
    have inj : (rest : Set I).InjOn (H.color ∘ src) := by
      intro x hx y hy samecolor
      obtain ⟨T,ht,tx,ty⟩ := (color _ _).mp samecolor
      rw [step] at ht
      obtain merged | untouched := Finset.mem_insert.mp ht
      · subst T
        exact unique ⟨B,hb,(Finset.mem_union.mp tx).resolve_left (outside x hx),
          (Finset.mem_union.mp ty).resolve_left (outside y hy)⟩
      · exact unique ⟨T,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase untouched),tx,ty⟩
    have sub : rest.image (H.color ∘ src) ⊆ H.contacts (H.color u) := by
      intro c hc; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc; exact H.mixed eq (diff i)
    have cap := (Finset.card_le_card sub).trans (H.bound _)
    rw [Finset.card_image_of_injOn inj] at cap
    have all : rest.card + old.card = Fintype.card I := Finset.card_compl_add_card _
    omega

private theorem fiber_source {q K : ℕ} (c : Fin K) : ∃ f : Fin (q/K) ↪ Fin q,
    ∀ i, (f i).val % K = c.val := by
  let f (i : Fin (q/K)) : Fin q :=
    (finProdFinEquiv (i,c)).castLE (Nat.div_mul_le_self q K)
  have inj : Function.Injective f := by
    intro i j eq
    have h : finProdFinEquiv (i,c) = finProdFinEquiv (j,c) := Fin.ext (congrArg (fun z : Fin q => z.val) eq)
    exact congrArg (Prod.fst : Fin (q/K) × Fin K → Fin (q/K)) (finProdFinEquiv.injective h)
  exact ⟨⟨f,inj⟩,fun i => by
    change (c.val+K*i.val)%K = c.val; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt c.isLt]⟩

/--
---
conclusion: Lax552819.GridTime.gate
---
At a pair of target states with different code coordinates, each source
state whose index has that residue modulo $K$ distinguishes the pair.
Each residue has at least $\lfloor q/K\rfloor$ representatives, forcing
an earlier collision in that particular source gate.
-/
theorem gate {G : Graph} {D q K : ℕ} {T : Type} (s : PartitionSequence G.edges D)
    (src : Fin q → Fin G.n) (dst : T ↪ Fin G.n) (hk : 0 < K) (word : T → Fin K → Bool)
    (inc : ∀ v i, G.edges.Adj (dst v) (src i) ↔ word v ⟨i.val%K,Nat.mod_lt _ hk⟩ = true)
    {u v : T} {j : Fin K} (different : word u j ≠ word v j)
    {k : ℕ} (valid : k ≤ s.stepCount) (same : Common s k (dst u) (dst v))
    (size : D+3 ≤ q/K) : ∃ t < k, Touch s t src := by
  obtain ⟨f,residue⟩ := fiber_source (q := q) j
  obtain ⟨t,tk,i,l,ne,hit⟩ := Lax552819.GridTime.before s k valid
    (fun e => different (congrArg (fun z => word z j) (dst.injective e))) same (src ∘ f)
    (by rw [Fintype.card_fin]; omega) (fun i => by
      simp only [Function.comp_apply,inc]
      rw [show (⟨(f i).val%K,Nat.mod_lt _ hk⟩ : Fin K) = j from Fin.ext (residue i)]
      simpa using different)
  exact ⟨t,tk,f i,f l,fun eq => ne (f.injective eq),hit⟩

end Lax552819Proofs.GridTime
