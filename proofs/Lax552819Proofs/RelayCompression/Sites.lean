import Lax552819Proofs.ContractionStages
import Lax552819Proofs.GridStrips
import Lax552819.LabelSteps
import Lax552819Proofs.BankNetwork

namespace Lax552819Proofs.SiteCompression
open Lax552819 ContractionStages GridStrips LabelSteps Lax228581.TwinWidth
variable {V K I : Type} [Fintype V] [DecidableEq V] [DecidableEq K] [DecidableEq I]
variable (G : SimpleGraph V) (key : V→K) (zone : K→Option I)

def pack (zone : K→Option I) (k : K) : I⊕K :=
  match zone k with
  | some i=>.inl i
  | none=>.inr k

noncomputable def pool (key : V→K) (zone : K→Option I) (i : I) :=
  Finset.univ.filter (fun v=>zone (key v)=some i)

theorem ungrouped (x : V) (none : zone (key x)=none) :
    bag (pack zone ∘ key) x=bag key x := by
  ext y
  simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply]
  constructor
  · intro h
    cases eq:zone (key y) <;> simp [pack,none,eq] at h <;> assumption
  · exact fun eq=>congrArg (pack zone) eq

private theorem grouped (x : V) {i : I} (some : zone (key x)=Option.some i) :
    bag (pack zone ∘ key) x=pool key zone i := by
  ext y
  simp only [bag,pool,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply]
  cases eq:zone (key y) <;> simp [pack,eq,some]

private theorem keyOf {x y : V} (h : y∈bag key x) : key y=key x := (Finset.mem_filter.mp h).2

theorem clusters (support : I→Finset K) (joined : I→Finset I) (affected : K→Finset I) (d : ℕ)
    (hit : ∀x y i,zone (key x)=some i → G.Adj x y → key y∈support i ∧ ∀j,zone (key y)=some j → j∈joined i)
    (see : ∀x y i,zone (key x)=none → G.Adj x y → zone (key y)=some i → i∈affected (key x))
    (groupBound : ∀i,(support i).card+(joined i).card+1≤d)
    (oldBound : ∀x,zone (key x)=none →
      (mixed G (bag key x) (parts key)).ncard+(affected (key x)).card+1≤d) :
    Relation.ReflTransGen (Step G d) (parts key) (parts (pack zone ∘ key)) := by
  classical
  let newer:=pack zone ∘ key
  apply ContractionStages.interpolate_union G (parts key) (parts newer) d (GridStrips.partition_parts key) (GridStrips.partition_parts newer)
  · intro C hc
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hc
    exact ⟨bag newer x,Finset.mem_image_of_mem _ (Finset.mem_univ x),fun y hy=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg (pack zone) (keyOf key hy)⟩⟩
  intro C hc
  obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hc
  cases ex:zone (key x) with
  | none=>
    change (mixed G (bag (pack zone ∘ key) x) (parts key) ∪ mixed G (bag (pack zone ∘ key) x) (parts newer)).ncard+1≤d
    rw [ungrouped key zone x ex]
    let extra:=(affected (key x)).image (pool key zone)
    have sub : mixed G (bag key x) (parts key) ∪ mixed G (bag key x) (parts newer) ⊆
        mixed G (bag key x) (parts key) ∪ (extra:Set (Finset V)):=by
      rintro B (old|⟨mem,bad⟩)
      · exact .inl old
      obtain ⟨y,_,rfl⟩:=Finset.mem_image.mp mem
      cases ey:zone (key y) with
      | none=>
        have eq:bag newer y=bag key y:=ungrouped key zone y ey
        exact .inl ⟨eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ y),bad⟩
      | some i=>
        have eq:bag newer y=pool key zone i:=grouped key zone y ey
        obtain ⟨u,hu,v,hv,adj⟩:=ContractionStages.touches G bad
        rw [eq] at hv
        have ku:=keyOf key hu
        have belongs:=see u v i (ku ▸ ex) adj (Finset.mem_filter.mp hv).2
        exact .inr (Finset.mem_image.mpr ⟨i,ku ▸ belongs,eq.symm⟩)
    have a:=(Set.ncard_le_ncard sub).trans (Set.ncard_union_le ..)
    rw [Set.ncard_coe_finset] at a
    have b:extra.card≤(affected (key x)).card:=Finset.card_image_le
    have c:=oldBound x ex
    omega
  | some i=>
    have eq:bag newer x=pool key zone i:=grouped key zone x ex
    rw [eq]
    let old:=(support i).image (fiber key)
    let extra:=(joined i).image (pool key zone)
    let neighbors:=old∪extra
    have touch {u v : V} (hu:u∈pool key zone i) (adj:G.Adj u v) :=
      hit u v i (Finset.mem_filter.mp hu).2 adj
    have sub : mixed G (pool key zone i) (parts key) ∪ mixed G (pool key zone i) (parts newer) ⊆ (neighbors:Set (Finset V)):=by
      rintro B (⟨mem,bad⟩|⟨mem,bad⟩)
      · obtain ⟨y,_,rfl⟩:=Finset.mem_image.mp mem
        obtain ⟨u,hu,v,hv,adj⟩:=ContractionStages.touches G bad
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨key y,keyOf key hv ▸ (touch hu adj).1,rfl⟩)
      · obtain ⟨y,_,rfl⟩:=Finset.mem_image.mp mem
        obtain ⟨u,hu,v,hv,adj⟩:=ContractionStages.touches G bad
        obtain ⟨bel,covered⟩:=touch hu adj
        have eqbag : bag newer v=bag newer y:=by
          ext a;simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and];rw [keyOf newer hv]
        cases ev:zone (key v) with
        | none=>
          have same:bag newer y=bag key v:=eqbag.symm.trans (ungrouped key zone v ev)
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨key v,bel,same.symm⟩)
        | some j=>
          have same:bag newer y=pool key zone j:=eqbag.symm.trans (grouped key zone v ev)
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,covered j ev,same.symm⟩)
    have a:=(Set.ncard_le_ncard sub).trans_eq (Set.ncard_coe_finset _)
    have size:neighbors.card≤(support i).card+(joined i).card:=(Finset.card_union_le old extra).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    exact (Nat.add_le_add_right (a.trans size) 1).trans (groupBound i)

theorem compress (support : I→Finset K) (affected : K→Finset I) (d : ℕ)
    (hit : ∀x y i,zone (key x)=some i → G.Adj x y → zone (key y)=none ∧ key y∈support i)
    (see : ∀x y i,zone (key x)=none → G.Adj x y → zone (key y)=some i → i∈affected (key x))
    (groupBound : ∀i,(support i).card+1≤d)
    (oldBound : ∀x,zone (key x)=none →
      (mixed G (bag key x) (parts key)).ncard+(affected (key x)).card+1≤d) :
    Relation.ReflTransGen (Step G d) (parts key) (parts (pack zone ∘ key)) :=by
  apply clusters G key zone support (fun _=>∅) affected d _ see _ oldBound
  · intro x y i own edge
    obtain ⟨free,place⟩:=hit x y i own edge
    exact ⟨place,fun j member=>by rw [free] at member;contradiction⟩
  · simpa using groupBound

section Network
open Lax552819.BankNetwork Lax552819.PortEvents
variable {P F : Type} [Fintype P] [Fintype F] [DecidableEq P] [DecidableEq F] {m q : ℕ}
variable (W : System P F m) (s : Cut P F m) (site : P→Option I)
def zoneAt (site : P→Option I) : Key P F m q W.size→Option I
  | .port p _=>site p
  | .bank ..=>none

include W s in
theorem signals (supply : I→Finset F) (sites : F→Finset I) (n e b : ℕ)
    (touch : ∀p i,site p=some i → ∀f,W.role f p≠.absent → f∈supply i ∧ q≤s.group f ∧ i∈sites f)
    (fan : ∀i,(supply i).card≤n) (ends : ∀f,(sites f).card≤e)
    (old : ∀v,(mixed (graph W q) (bag (color W s) v) (parts (color W s))).ncard+1≤b) :
    Relation.ReflTransGen (Step (graph W q) (max (2*n+1) (b+e)))
      (parts (color W s)) (parts (pack (zoneAt (q:=q) W site) ∘ color W s)) := by
  classical
  let support (i : I):Finset (Key P F m q W.size):=((supply i) ×ˢ (Finset.univ : Finset Bool)).image
    (fun a=>Key.bank a.1 (.inl a.2))
  let affected : Key P F m q W.size→Finset I
    | .port ..=>∅
    | .bank f _=>sites f
  have possible {p : P} {f : F} {j : Fin q} {w : Bits m} {u : Fin (W.size p)}
      (adj : (graph W q).Adj (.port p u) (.bank f j w)) : W.role f p≠.absent:=by
    intro eq
    have h:=(BankNetwork.incidence W p u f j w).mp adj
    simp [eq,reads] at h
  apply compress (graph W q) (color W s) (zoneAt W site) support affected
  · intro x y i z adj
    cases x with
    | bank f j w=>cases z
    | port p u=>
      cases y with
      | port p' v=>simp [graph,SimpleGraph.fromRel,rel] at adj
      | bank f j w=>
        obtain ⟨hf,full,_⟩:=touch p i z f (possible adj)
        refine ⟨rfl,Finset.mem_image.mpr ⟨(f,s.mask f w),Finset.mem_product.mpr ⟨hf,Finset.mem_univ _⟩,?_⟩⟩
        simp only [Lax552819.BankNetwork.color,if_pos (j.isLt.trans_le full)]
  · intro x y i empty adj z
    cases y with
    | bank f j w=>cases z
    | port p u=>
      cases x with
      | port p' v=>simp [graph,SimpleGraph.fromRel,rel] at adj
      | bank f j w=>exact (touch p i z f (possible adj.symm)).2.2
  · intro i
    have h:(support i).card≤(supply i).card*2:=Finset.card_image_le.trans (by simp)
    exact (Nat.add_le_add_right (h.trans (by have:=fan i;omega)) 1).trans (le_max_left ..)
  · intro x _
    have cap:(affected (color W s x)).card≤e:=by cases x with
      | port _ _=>exact (Nat.zero_le _)
      | bank f _ _=>exact ends f
    have baseline:=old x
    exact (show _≤b+e by omega).trans (le_max_right ..)

end Network
end Lax552819Proofs.SiteCompression
