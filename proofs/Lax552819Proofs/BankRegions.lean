import Lax552819.BankRegions
import Lax552819Proofs.RedSupport
import Lax552819Proofs.BankNetwork
import Mathlib.Tactic

namespace Lax552819Proofs.BankRegions
open Lax552819 Lax552819.BankRegions ContractionStages Lax228581.TwinWidth BankNetwork RedSupport
open GridStrips (parts bag)
open Lax552819Proofs.BankNetwork Lax552819Proofs.RedSupport
variable {P F X : Type} [Fintype P] [Fintype F] [DecidableEq P] [DecidableEq F] {m q : ℕ}
variable (W : System P F m) (A B : Cut P F m) (forced : F→Bool) (w : Window W A B forced)
variable {b p : ℕ} (R : Region W A B X b p)

def own : Vert W q→Option X
  | .bank f _ _=>R.bank f
  | .port z _=>R.port z

noncomputable def bin (T : Cut P F m) (x : X) : Finset (Finset (Vert W q)) :=
  ((R.families x×ˢ(Finset.univ : Finset Bool)).image fun z=>fiber W (.bank z.1 (.inl z.2)) T) ∪
  ((R.signals x).image fun z=>fiber W (.port z none) T)

theorem bin_size (T : Cut P F m) (x : X) : (bin (q:=q) W A B R T x).card≤2*b+p := by
  apply (Finset.card_union_le ..).trans
  exact Nat.add_le_add (Finset.card_image_le.trans (by simp;have h:=R.bankSize x;omega)) (Finset.card_image_le.trans (R.portSize x))

theorem bag_at {V K : Type} [Fintype V] [DecidableEq V] [DecidableEq K] (f : V→K) (Q : Blocks V)
    (refines : Refines Q (parts f)) {D : Finset V} (hD : D∈Q) {v : V} (hv : v∈D) : D⊆bag f v := by
  obtain ⟨C,hC,sub⟩:=refines D hD
  obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hC
  have a:= (Finset.mem_filter.mp (sub hv)).2
  intro z hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp (sub hz)).2).trans a.symm⟩

theorem exact_bag {V K : Type} [Fintype V] [DecidableEq V] [DecidableEq K] (f : V→K)
    {D : Finset V} (hD : D∈parts f) {v : V} (hv : v∈D) : D=bag f v := by
  obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hD
  have e: f v=f u:=(Finset.mem_filter.mp hv).2
  ext z;simp [bag,e]


/--
---
conclusion: Lax552819.BankRegions.bounded
---
Untouched bank words are homogeneous to every port prefix. A mixed bank has already joined one of at most 2 blocks per group and can see only prepared source ports or target prefixes in its region. Count these blocks at both ends of the interpolation, then include the single exceptional partial block.
-/
theorem bounded (w : Window W A B forced) (R : Region W A B X b p) (S : Blocks (Vert W q)) (partition : Partition S)
    (sub : Refines S (parts (color W B)))
    (exception : ∃E,∀C∈S,C∈parts (color W A) ∨ C∈parts (color W B) ∨ C=E) :
    Components (graph W q) S (4*b+2*p+1) := by
  classical
  obtain ⟨E,except⟩:=exception
  let cells (x : X) := insert E (bin (q:=q) W A B R A x∪bin W A B R B x)
  have cap (x : X):(cells x).card≤4*b+2*p+1 := by
    have l:=bin_size (q:=q) W A B R A x
    have r:=bin_size (q:=q) W A B R B x
    exact (Finset.card_insert_le ..).trans (by have h:=Finset.card_union_le (bin (q:=q) W A B R A x) (bin W A B R B x);omega)
  have onePair (D K : Finset (Vert W q)) (hD : D∈S) (hK : K∈S) (z : P) (u : Fin (W.size z))
      (f : F) (j : Fin q) (a : PortEvents.Bits m) (vd : V.port z u∈D) (vk : V.bank f j a∈K)
      (mixed : ¬Homogeneous (graph W q) D K) :
      ∃x,(∀v∈D,own W A B R v=some x) ∧ (∀v∈K,own W A B R v=some x) ∧ D∈cells x ∧ K∈cells x := by
    have ds:=bag_at (color W B) S sub hD vd
    have ks:=bag_at (color W B) S sub hK vk
    have bad:=enlarge ds ks mixed
    have early : j.val<B.group f := by
      by_contra! h
      exact bad (single_word W B B z f u j a h (fun role=>(w.behind _ _ role).trans ((w.banks _).trans h)))
    have active:0<B.group f:=by omega
    have dyn : dynamic (W.role f z)=true:=by
      by_contra! no
      exact bad (fixed_role W B B z f u j a (by simpa using no))
    obtain ⟨x,fx,zx,fc,zc⟩:=R.same f z active dyn
    refine ⟨x,?_,?_,?_,?_⟩
    · intro v hv
      obtain ⟨i,rfl,_⟩:=port_member W B z u (ds hv)
      exact zx
    · intro v hv
      obtain ⟨k,h,rfl,_⟩:=bank_member W B f j a (ks hv)
      exact fx
    · have tracked (T : Cut P F m) (hT : T=A ∨ T=B) (mem : D∈parts (color W T)) : D∈bin W A B R T x := by
        have eq:=exact_bag (color W T) mem vd
        have mbad:=enlarge (Finset.Subset.refl D) ks mixed
        rw [eq] at mbad
        have lowA : A.take z≤T.take z := by rcases hT with rfl|rfl;exact le_rfl;exact w.ports _
        have first : u.val<T.take z := by
          cases kind:W.role f z with
          | source i=>exact u.isLt.trans_le ((R.ready f z i active kind).trans lowA)
          | target=>
            by_contra! late
            have h:=w.ahead f z kind
            exact mbad (single_target W T B z f u j a kind late (by omega))
          | absent | uniform=>simp [kind,dynamic] at dyn
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨z,zc,by rw [eq];apply congrArg (fun k=>fiber W k T);simp [BankNetwork.color,first]⟩
      rcases except D hD with h|h|rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (tracked A (.inl rfl) h))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (tracked B (.inr rfl) h))
      · exact Finset.mem_insert_self ..
    · have tracked (T : Cut P F m) (hT : T=A ∨ T=B) (mem : K∈parts (color W T)) : K∈bin W A B R T x := by
        have eq:=exact_bag (color W T) mem vk
        have mbad:=enlarge ds (Finset.Subset.refl K) mixed
        rw [eq] at mbad
        have lowA : A.group f≤T.group f:=by rcases hT with rfl|rfl;exact le_rfl;exact w.banks _
        have first:j.val<T.group f:=by
          by_contra! late
          exact mbad (single_word W B T z f u j a late (fun role=>(w.behind f z role).trans (lowA.trans late)))
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨(f,T.mask f a),Finset.mem_product.mpr ⟨fc,Finset.mem_univ _⟩,by rw [eq];apply congrArg (fun k=>fiber W k T);simp [BankNetwork.color,first]⟩
      rcases except K hK with h|h|rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (tracked A (.inl rfl) h))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (tracked B (.inr rfl) h))
      · exact Finset.mem_insert_self ..
  have proof:=within (graph W q) S partition (own W A B R) cells _ cap
  rw [max_eq_left (by omega)] at proof
  apply proof
  intro D hD K hK mixed
  obtain ⟨u,du⟩:=partition.1 hD
  obtain ⟨v,kv⟩:=partition.1 hK
  have ds:=bag_at (color W B) S sub hD du
  have ks:=bag_at (color W B) S sub hK kv
  cases u with
  | port z l=>cases v with
    | port y i=>exact ((enlarge ds ks mixed) (same_ports W B B z y l i)).elim
    | bank f j a=>exact onePair D K hD hK z l f j a du kv mixed
  | bank f j a=>cases v with
    | bank g h e=>exact ((enlarge ds ks mixed) (same_banks W B B f g j h a e)).elim
    | port z l=>
      obtain ⟨x,oa,ob,ca,cb⟩:=onePair K D hK hD z l f j a kv du (fun h=>mixed (turn W h))
      exact ⟨x,ob,oa,cb,ca⟩
end Lax552819Proofs.BankRegions
