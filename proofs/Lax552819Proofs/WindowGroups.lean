import Lax552819.WindowGroups
import Lax552819Proofs.BankRegions
import Lax552819Proofs.GroupBalls

namespace Lax552819Proofs.WindowGroups
open Lax552819 ContractionStages BankNetwork RedSupport GroupBalls Lax228581.TwinWidth
open Lax552819Proofs.BankNetwork Lax552819Proofs.RedSupport
open Lax552819.GridStrips (parts bag)
open Lax552819.WindowGroups
open scoped Classical
variable {P F:Type} [Fintype P] [Fintype F] [DecidableEq P] [DecidableEq F] {m q:ℕ}
variable (W:System P F m) (A B:Cut P F m)
variable (win:Window W A B (fun _=>false))

include win in
/-- Identify the only port and bank fibers that can touch by a red edge in a binary window. -/
theorem pair {S:Blocks (Vert W q)} (sub:Refines S (parts (color W B)))
    {D K:Finset (Vert W q)} (hD:D∈S) (hK:K∈S) (p:P) (u:Fin (W.size p)) (f:F) (j:Fin q) (w:PortEvents.Bits m)
    (port:V.port p u∈D) (bank:V.bank f j w∈K) (mixed:¬Homogeneous (graph W q) D K):
    0<B.group f ∧ dynamic (W.role f p)=true ∧
    (∀i,W.role f p=.source i→W.size p≤A.take p) ∧
    ∀T:Cut P F m,T=A ∨ T=B →
      (D∈parts (color W T)→D=fiber W (.port p none) T) ∧
      (K∈parts (color W T)→K=fiber W (.bank f (.inl (T.mask f w))) T):=by
  have ds:=BankRegions.bag_at (color W B) S sub hD port
  have ks:=BankRegions.bag_at (color W B) S sub hK bank
  have bad:=enlarge ds ks mixed
  have early:j.val<B.group f:=by
    by_contra! late
    exact bad (single_word W B B p f u j w late (fun role=>(win.behind _ _ role).trans ((win.banks _).trans late)))
  have changing:dynamic (W.role f p)=true:=by
    by_contra! fixed
    exact bad (fixed_role W B B p f u j w (by simpa using fixed))
  have prepared (i:Fin m) (role:W.role f p=.source i):W.size p≤A.take p:=by
    rcases win.inputs f p i role rfl with zero|mask|done
    · omega
    · exact False.elim (bad (masked_source W B B p f u j w i role (.inr mask)))
    · exact done
  refine ⟨by omega,changing,prepared,?_⟩
  intro T during
  have take:A.take p≤T.take p:=by rcases during with rfl|rfl;exact le_rfl;exact win.ports _
  have group:A.group f≤T.group f:=by rcases during with rfl|rfl;exact le_rfl;exact win.banks _
  constructor
  · intro exactly
    have eq:=BankRegions.exact_bag (color W T) exactly port
    have cross:=enlarge (Finset.Subset.refl D) ks mixed
    rw [eq] at cross
    have low:u.val<T.take p:=by
      cases role:W.role f p with
      | source i=>exact u.isLt.trans_le ((prepared i role).trans take)
      | target=>
        by_contra! late
        exact cross (single_target W T B p f u j w role late (by have b:=win.ahead f p role;omega))
      | absent|uniform=>simp [role,dynamic] at changing
    rw [eq];apply congrArg (fun k=>fiber W k T);simp [color,low]
  · intro exactly
    have eq:=BankRegions.exact_bag (color W T) exactly bank
    have cross:=enlarge ds (Finset.Subset.refl K) mixed
    rw [eq] at cross
    have low:j.val<T.group f:=by
      by_contra! late
      exact cross (single_word W B T p f u j w late (fun role=>(win.behind f p role).trans (group.trans late)))
    rw [eq];apply congrArg (fun k=>fiber W k T);simp [color,low]

theorem carryPort {D:Finset (Vert W q)} {p:P} {u:Fin (W.size p)}
    (sub:D⊆bag (color W B) (.port p u)):carries W D (.inl p):=by
  intro y hy;obtain ⟨_,rfl,_⟩:=port_member W B p u (sub hy);rfl
theorem carryBank {K:Finset (Vert W q)} {f:F} {j:Fin q} {w:PortEvents.Bits m}
    (sub:K⊆bag (color W B) (.bank f j w)):carries W K (.inr f):=by
  intro y hy;obtain ⟨_,_,rfl,_⟩:=bank_member W B f j w (sub hy);rfl

noncomputable def fibers (T:Cut P F m):P⊕F→Finset (Finset (Vert W q))
  | .inl p=>{fiber W (.port p none) T}
  | .inr f=>Finset.univ.image (fun t:Bool=>fiber W (.bank f (.inl t)) T)

noncomputable def possible (E:Finset (Vert W q)) (i:P⊕F):Finset (Finset (Vert W q)):=
  insert E (fibers (q:=q) W A i ∪ fibers W B i)

theorem possibleSize (E:Finset (Vert W q)) (i:P⊕F):(possible W A B E i).card≤5:=by
  have size (T:Cut P F m):(fibers (q:=q) W T i).card≤2:=by
    cases i with | inl p=>simp [fibers] | inr f=>exact Finset.card_image_le.trans_eq (by decide : Finset.card (Finset.univ:Finset Bool)=2)
  exact (Finset.card_insert_le ..).trans ((Nat.add_le_add_right ((Finset.card_union_le ..).trans (Nat.add_le_add (size A) (size B))) 1).trans (by decide))

include win in
theorem pairCover {S:Blocks (Vert W q)} (sub:Refines S (parts (color W B))) (E:Finset (Vert W q))
    (exception:∀D∈S,D∈parts (color W A) ∨ D∈parts (color W B) ∨ D=E)
    {D K:Finset (Vert W q)} (hD:D∈S) (hK:K∈S) (p:P) (u:Fin (W.size p)) (f:F) (j:Fin q) (w:PortEvents.Bits m)
    (port:V.port p u∈D) (bank:V.bank f j w∈K) (mixed:¬Homogeneous (graph W q) D K):
    0<B.group f ∧ dynamic (W.role f p)=true ∧ carries W D (.inl p) ∧ carries W K (.inr f) ∧
    D∈possible W A B E (.inl p) ∧ K∈possible W A B E (.inr f):=by
  obtain ⟨on,dyn,_,tracked⟩:=pair W A B win sub hD hK p u f j w port bank mixed
  refine ⟨on,dyn,carryPort W B (BankRegions.bag_at _ _ sub hD port),carryBank W B (BankRegions.bag_at _ _ sub hK bank),?_,?_⟩
  · rcases exception D hD with yes|yes|rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_singleton.mpr ((tracked A (.inl rfl)).1 yes)))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_singleton.mpr ((tracked B (.inr rfl)).1 yes)))
    · exact Finset.mem_insert_self ..
  · rcases exception K hK with yes|yes|rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨A.mask f w,Finset.mem_univ _,((tracked A (.inl rfl)).2 yes).symm⟩))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨B.mask f w,Finset.mem_univ _,((tracked B (.inr rfl)).2 yes).symm⟩))
    · exact Finset.mem_insert_self ..


theorem owned {D:Finset (Vert W q)} (h:D.Nonempty) (i:P⊕F) (all:carries W D i):owner W D=some i:=by
  simp only [owner,dif_pos h,all _ h.choose_spec]

include win in
theorem classify (S:Blocks (Vert W q)) (part:Partition S) (sub:Refines S (parts (color W B))) (E:Finset (Vert W q))
    (exception:∀D∈S,D∈parts (color W A) ∨ D∈parts (color W B) ∨ D=E)
    {D K:Finset (Vert W q)} (redEdge:(red (graph W q) S).Adj D K):
    ∃p f,0<B.group f ∧ dynamic (W.role f p)=true ∧
      ((owner W D=some (.inl p) ∧ owner W K=some (.inr f) ∧ D∈possible W A B E (.inl p) ∧ K∈possible W A B E (.inr f)) ∨
       (owner W K=some (.inl p) ∧ owner W D=some (.inr f) ∧ K∈possible W A B E (.inl p) ∧ D∈possible W A B E (.inr f))):=by
  obtain ⟨hD,hK,bad⟩:=RedSupport.edge_mixed redEdge
  obtain ⟨u,du⟩:=part.1 hD
  obtain ⟨v,kv⟩:=part.1 hK
  have ds:=BankRegions.bag_at (color W B) S sub hD du
  have ks:=BankRegions.bag_at (color W B) S sub hK kv
  cases u with
  | port x i=>cases v with
    | port y j=>exact False.elim ((enlarge ds ks bad) (same_ports W B B x y i j))
    | bank f j w=>
      obtain ⟨on,dyn,partD,partK,inD,inK⟩:=pairCover W A B win sub E exception hD hK x i f j w du kv bad
      exact ⟨x,f,on,dyn,.inl ⟨owned W (part.1 hD) _ partD,owned W (part.1 hK) _ partK,inD,inK⟩⟩
  | bank f j w=>cases v with
    | bank g k a=>exact False.elim ((enlarge ds ks bad) (same_banks W B B f g j k w a))
    | port x i=>
      obtain ⟨on,dyn,partK,partD,inK,inD⟩:=pairCover W A B win sub E exception hK hD x i f j w kv du (fun h=>bad (turn W h))
      exact ⟨x,f,on,dyn,.inr ⟨owned W (part.1 hK) _ partK,owned W (part.1 hD) _ partD,inK,inD⟩⟩
include win in
/--
---
conclusion: Lax552819.WindowGroups.window
---
At either end of a threshold window a mixed port block is its accumulated prefix, and a mixed bank block is one of its 2 masked fibers. Add the one block being assembled. The port and bank containing representatives of the red edge identify its two indices.
-/
theorem window (S:Blocks (Vert W q)) (part:Partition S) (sub:Refines S (parts (color W B))) (E:Finset (Vert W q))
    (exception:∀D∈S,D∈parts (color W A) ∨ D∈parts (color W B) ∨ D=E)
    : ∃cell:(P⊕F)→Finset (Finset (Vert W q)),(∀i,(cell i).card≤5) ∧
      ∀ {D K:Finset (Vert W q)},(red (graph W q) S).Adj D K →
    ∃p f,0<B.group f ∧ dynamic (W.role f p)=true ∧
      ((owner W D=some (.inl p) ∧ owner W K=some (.inr f) ∧ D∈cell (.inl p) ∧ K∈cell (.inr f)) ∨
       (owner W K=some (.inl p) ∧ owner W D=some (.inr f) ∧ K∈cell (.inl p) ∧ D∈cell (.inr f))):=by
  exact ⟨possible W A B E,possibleSize W A B E,fun h=>classify W A B win S part sub E exception h⟩
end Lax552819Proofs.WindowGroups
