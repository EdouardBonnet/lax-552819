import Lax552819Proofs.ListTable

namespace Lax552819Proofs.ListCode
open Finset Lax552819.GridCircuit

variable {q Q n m p : ℕ} [Fact q.Prime] [Fact Q.Prime] {L : Lists q} {z : ZMod Q}
  {F : Formula n m}

theorem no_all (hn : 0 < n) (hq : p < q)
    (cost : ∀ i < n, ∑ x, #(L i x) ≤ q*p) : ¬ allEntries n L := by
  intro h
  have full (x : ZMod q) : L 0 x = univ := eq_univ_of_forall (h ⟨0,hn⟩ x)
  have b := cost 0 hn
  simp only [full,card_univ,ZMod.card,sum_const,smul_eq_mul] at b
  exact (Nat.mul_lt_mul_of_pos_left hq (by omega)).not_ge b

theorem read_table (incomplete : ¬ allEntries n L)
    (sep : ∀ i < n, Set.InjOn (fun a => hash a z) ↑(extend (alive L i)))
    {i : ℕ} (hi : i ≤ n) {v : ZMod Q} {r : Bool} {x u : ZMod q}
    (h : table n L z i v r x u) :
    ∃ a ∈ alive L i, hash a z = v ∧ probe a r x = u := by
  induction i generalizing v r x u with
  | zero =>
    simp only [table] at h
    split at h
    · rename_i e
      exact ⟨[],by simp [alive],(hash_nil _).trans e.1.symm,(probe_nil _ _).trans e.2.symm⟩
    · exact (incomplete h).elim
  | succ i ih =>
    have extend_one {d : Bool} {y w : ZMod q} (hit : before z i (table n L z i) v d y w) :
        ∃ a ∈ extend (alive L i), hash a z = v ∧ probe a d y = w := by
      obtain ⟨b,hb⟩ := hit
      obtain ⟨c,hc,hz,hx⟩ := ih (by omega) hb
      exact ⟨b :: c,extend_iff.mpr ⟨b,c,hc,rfl⟩,(back_hash b _ _).mp hz,
        (back_probe (alive_len hc) b d _ _).mp hx⟩
    rw [table] at h
    obtain ⟨a,ha,hz,hx⟩ := extend_one h.1
    refine ⟨a,alive_succ.mpr ⟨ha,?_⟩,hz,hx⟩
    intro y
    obtain ⟨w,hw,pass⟩ := h.2 y
    obtain ⟨c,hc,he,hp⟩ := extend_one hw
    have e : a = c := sep i hi ha hc (hz.trans he.symm)
    subst c
    change hash a y = w at hp
    exact hp.symm ▸ pass

theorem probe_read (a : Prefix) (ht : n ≤ q) (j : Fin n) :
    probe a true (j.val : ZMod q) = digit (q:=q) (a.reverse[j.val]?.getD false) := by
  simp [probe,ZMod.val_cast_of_lt (j.isLt.trans_le ht)]

theorem sound (hn : 0 < n) (hm : 0 < m) (hp : 0 < p)
    (hq : 4*(n+1)*p < q) (hQ : n*(4*p*(4*p*(n+1))) < Q)
    (cost : ∀ i < n, ∑ x, #(L i x) ≤ q*p)
    (accepted : accepts Q F L) : ∃ a, Satisfies F a := by
  have qlarge : n ≤ q := by nlinarith
  have incomplete := no_all hn (show p < q by nlinarith) cost
  obtain ⟨z,sep⟩ := separator hp hq hQ L cost
  obtain ⟨v,all⟩ := accepted z
  obtain ⟨j₀,h₀⟩ := all ⟨0,hm⟩
  obtain ⟨a,ha,hz,_⟩ := read_table incomplete sep le_rfl h₀
  refine ⟨fun j => a.reverse[j.val]?.getD false,?_⟩
  intro c
  obtain ⟨j,hj⟩ := all c
  obtain ⟨b,hb,he,hx⟩ := read_table incomplete sep le_rfl hj
  have same : b = a := by
    cases n with
    | zero => omega
    | succ i => exact sep i (by omega) (alive_succ.mp hb).1 (alive_succ.mp ha).1 (he.trans hz.symm)
  subst b
  rw [probe_read a qlarge] at hx
  exact ⟨j,digit_inj hx⟩

def takeBits (a : Fin n → Bool) (i : ℕ) : Prefix := ((List.ofFn a).take i).reverse

theorem pref_len {a : Fin n → Bool} {i : ℕ} (hi : i ≤ n) : (takeBits a i).length = i := by
  simp [takeBits, Nat.min_eq_left hi]

theorem pref_succ (a : Fin n → Bool) {i : ℕ} (hi : i < n) :
    takeBits a (i+1) = a ⟨i,hi⟩ :: takeBits a i := by
  simp [takeBits,List.take_succ_eq_append_getElem (l:=List.ofFn a) (by simpa using hi : i < _)]

noncomputable def singletons (q : ℕ) [Fact q.Prime] (a : Fin n → Bool) : Lists q :=
  fun i x => {hash (takeBits a (i+1)) x}

theorem write_table (hn : 0 < n) (a : Fin n → Bool) (z : ZMod Q)
    {i : ℕ} (hi : i ≤ n) (r : Bool) (x : ZMod q) :
    table n (singletons q a) z i (hash (takeBits a i) z) r x (probe (takeBits a i) r x) := by
  induction i generalizing r x with
  | zero =>
    have he : someEntry n (singletons q a) :=
      ⟨⟨0,hn⟩,0,_,mem_singleton_self _⟩
    simp [table,takeBits,probe_nil,he]
  | succ i ih =>
    have go (d : Bool) (y : ZMod q) : before z i (table n (singletons q a) z i)
        (hash (takeBits a (i+1)) z) d y (probe (takeBits a (i+1)) d y) := by
      rw [pref_succ a hi]
      refine ⟨a ⟨i,hi⟩,?_⟩
      rw [← (back_hash (a ⟨i,hi⟩) z (hash (a ⟨i,hi⟩ :: takeBits a i) z) (i:=i)).mpr rfl,
          ← (back_probe (pref_len (a:=a) (by omega : i ≤ n)) (a ⟨i,hi⟩) d y
            (probe (a ⟨i,hi⟩ :: takeBits a i) d y)).mpr rfl]
      exact ih (by omega) d y
    rw [table]
    exact ⟨go r x,fun y => ⟨_,go false y,mem_singleton_self _⟩⟩

theorem complete (hn : 0 < n) (hq : n ≤ q) (a : Fin n → Bool) (h : Satisfies F a) :
    accepts Q F (singletons q a) := by
  intro z
  refine ⟨hash (takeBits a n) z,?_⟩
  intro c
  obtain ⟨j,hj⟩ := h c
  have hit := write_table hn a z (le_refl n) true ((F.variableAt c j).val : ZMod q)
  rw [probe_read _ hq] at hit
  have bits : (takeBits a n).reverse[(F.variableAt c j).val]?.getD false = F.sign c j := by
    simp [takeBits,hj]
  rw [bits] at hit
  exact ⟨j,hit⟩

end Lax552819Proofs.ListCode
