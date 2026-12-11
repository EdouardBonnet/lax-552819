import Lax552819.VariableHistory
import Lax552819Proofs.PortWindows
import Lax552819Proofs.RawStart

namespace Lax552819Proofs.RawHistory
open Lax552819 PortPaths PortPhysical PortEvents BankModel BankNetwork PortIncidence GridStrips ContractionStages
variable {P X K S E J : Type} {m l q d : ℕ}
variable [DecidableEq X]
def silent (past : Finset (X×Fin l)) : Family K X l m→Bool
  | .ordinary ..=>false
  | .raw x b _=>decide ((x,b)∈past)

noncomputable def remaining (D : Net P X K m l) (q : ℕ) (past : Finset (X×Fin l)) : System (Place P X m) (Family K X l m) m :=
  {system D q with role:=fun f n=>if silent past f then .absent else role D f n}

def working (past : Finset (X×Fin l)) (A : Cut (Place P X m) (Family K X l m) m) :=
  {A with group:=fun f=>if silent past f then 0 else A.group f}

abbrev Active (past : Finset (X×Fin l)) (pick : X→Fin l) (A : Cut (Place P X m) (Family K X l m) m) := Lax552819.VariableHistory.Active past pick A

theorem incidence_eq [Fintype K] [Fintype X] [DecidableEq K]
    (D : Net P X K m l) (past : Finset (X×Fin l)) (A : Cut (Place P X m) (Family K X l m) m) (n : Place P X m) (q:ℕ) :
    incident (remaining D q past) A n=incident (system D q) (working past A) n:=by
  ext f
  simp only [incident,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases used:silent past f=true
  · simp [incident,remaining,working,used,dynamic]
  · simp [incident,remaining,working,used,system]

theorem agree (D : Net P X K m l) (past : Finset (X×Fin l)) (x y : Points D q)
    (freeX : ∀f j w,x≠.bank f j w ∨ silent past f=false) (freeY : ∀f j w,y≠.bank f j w ∨ silent past f=false) :
    (BankNetwork.graph (system D q) q).Adj x y ↔ (BankNetwork.graph (remaining D q past) q).Adj x y:=by
  cases x with
  | port n u=>cases y with
    | port n v=>rfl
    | bank f j w=>
      have on:=(freeY f j w).resolve_left (not_not_intro rfl)
      simp [BankNetwork.graph,SimpleGraph.fromRel,rel,remaining,system,on]
  | bank f j w=>cases y with
    | bank e k z=>rfl
    | port n u=>
      have on:=(freeX f j w).resolve_left (not_not_intro rfl)
      simp [BankNetwork.graph,SimpleGraph.fromRel,rel,remaining,system,on]

theorem inputs [Fintype P] [Fintype X] [DecidableEq P]
    (D : Net P X K m l) (past : Finset (X×Fin l)) (f : Family K X l m) (q:ℕ) :
    sources (remaining D q past) f⊆sources (system D q) f ∧ targets (remaining D q past) f⊆targets (system D q) f:=by
  classical
  by_cases processed:silent past f=true
  · simp [remaining,sources,targets,processed,sourceRole]
  · simp only [remaining,sources,targets,if_neg processed,system];exact ⟨fun _ h=>h,fun _ h=>h⟩

theorem window (D : Net P X K m l) (past : Finset (X×Fin l)) (A B : Cut (Place P X m) (Family K X l m) m)
    (forced : Family K X l m→Bool) (q:ℕ) (win : Window (system D q) A B forced) :
    Window (remaining D q past) A B forced:=by
  have transfer (f n r) (nr:r≠Role.absent) (eq:(remaining D q past).role f n=r) : (system D q).role f n=r:=by
    by_cases on:silent past f=true
    · simp only [remaining,on,if_true] at eq;exact (nr eq.symm).elim
    · simpa [remaining,on,system] using eq
  exact ⟨win.banks,win.ports,win.words,fun f n r=>win.ahead f n (transfer _ _ _ (by simp) r),
    fun f n r=>win.behind f n (transfer _ _ _ (by simp) r),fun f n i r=>win.inputs f n i (transfer _ _ _ (by simp) r)⟩

variable [DecidableEq E] [DecidableEq S] [DecidableEq J] [Fintype E] [Fintype J] [Fintype X] [Fintype S]
theorem budget (p:Plan S X J E m l) (hm:0<m) (bounded:Bounded p) (q : ℕ) (past:Finset (X×Fin l)) (pick:X→Fin l)
    (A : NetworkCut S X J E m l d) (act:Active past pick A) (n:Position S X J E m l d) :
    (incident (remaining (net p hm d) q past) A n).card ≤ 6*groups m:=by
  classical
  rw [incidence_eq]
  apply Lax552819.PortIncidence.incidence p bounded hm q _ pick _ n
  intro x b g yes
  by_cases used:(x,b)∈past
  · simp [working,silent,used] at yes
  · exact (act x b g (by simpa [working,silent,used] using yes)).resolve_left used


variable (p:Plan S X J E m l) (hm:0<m) (bounded:Bounded p) (q:ℕ) (past:Finset (X×Fin l))
local notation "D" => net p hm d
local notation "W" => system D q
local notation "R" => remaining D q past

private theorem transfers (f n r) (nr:r≠Role.absent) (eq:(R).role f n=r) : (W).role f n=r:=by
  by_cases on:silent past f=true
  · simp only [remaining,on,if_true] at eq;exact (nr eq.symm).elim
  · simpa [remaining,on,system] using eq

theorem ordered (t:Times (Position S X J E m l d) (Family (Link E J d) X l m) m) (T:ℕ) (ok:Ordered W t q T) :
    Ordered R t q T:=
  ⟨ok.size,fun f n e=>ok.target f n (transfers p hm q past f n _ (by simp) e),
   fun f n i e=>ok.source f n i (transfers p hm q past f n _ (by simp) e)⟩

private theorem nextCut (t:Times (Position S X J E m l d) (Family (Link E J d) X l m) m) (k:ℕ):
    sweepCut (atTime t q k) (due t k) q q=atTime t q (k+1):=by
  classical
  unfold sweepCut atTime due
  congr 1 <;> funext a <;> simp <;> split_ifs <;> omega

include bounded in
theorem interval (old:X→Fin l) (t:Times (Position S X J E m l d) (Family (Link E J d) X l m) m) (T K:ℕ)
    (within:T≤K) (good:Ordered W t q K) (live:Active past old (atTime t q K)) :
    Relation.ReflTransGen (Step (BankNetwork.graph R q) (m+65))
      (parts (color R (atTime t q T))) (parts (color R (atTime t q K))):=by
  classical
  have valid:=ordered p hm q past t K good
  have slice (k:ℕ) (before:k<K) : Relation.ReflTransGen (Step (BankNetwork.graph R q) (m+65))
      (parts (color R (atTime t q k))) (parts (color R (atTime t q (k+1)))):=by
    have can:=PortIncidence.timeBatch valid k before
    have stage:Active past old (atTime t q (k+1)):=by
      intro x b g on
      apply live x b g
      by_cases early:t.bank (.raw x b g)<k+1
      · simpa only [atTime,if_pos (early.trans_le before)] using (show 0<q by simpa only [atTime,if_pos early] using on)
      · simp only [atTime,if_neg early,Nat.lt_irrefl] at on
    have run:=Lax552819.BankNetwork.sweep (q:=q) R (atTime t q k) (due t k) (fun _=>false) can q (m+65) (by
      intro n
      rw [nextCut]
      have b:=budget (d:=d) p hm bounded q past old (atTime t q (k+1)) stage n
      unfold groups at b;omega) (by
      intro f
      have sets:=inputs D past f q
      have a:=(Finset.card_le_card sets.1).trans (Lax552819.BankModel.source_size D q f)
      have b:=(Finset.card_le_card sets.2).trans (Lax552819.BankModel.target_size D q f)
      simp only [Bool.false_eq_true,if_false];omega)
    simpa only [nextCut] using run
  have stages (b:ℕ) (room:T+b≤K): Relation.ReflTransGen (Step (BankNetwork.graph R q) (m+65))
      (parts (color R (atTime t q T))) (parts (color R (atTime t q (T+b)))):=by
    induction b with
    | zero=>exact .refl
    | succ b ih=>exact (ih (by omega)).trans (slice (T+b) (by omega))
  simpa only [Nat.add_sub_of_le within] using stages (K-T) (by omega)

end Lax552819Proofs.RawHistory
