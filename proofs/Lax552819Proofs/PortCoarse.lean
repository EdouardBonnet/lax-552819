import Lax552819.PortCoarse
import Lax552819Proofs.BankCoarse
import Lax552819Proofs.PortPhysical
import Mathlib.Tactic

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.PortCoarse
open Lax552819 Lax552819.PortCoarse
open PortPhysical PortPaths PortForward BankCoarse PortIncidence
open Lax228581.TwinWidth ContractionStages
open GridStrips (parts)
variable {S X J E : Type} {m l d q N : ℕ} (p : Plan S X J E m l) (hm : 0<m)

def representative : Site S X J E m l d→Fin m→Name S X J E m l d
  | .inl (.full s),i => .full s i
  | .inl (.pin j k),_ => .pin j k
  | .inl (.guard x b),_ => .guard x b
  | .inr (e,t),i => .relay e t i

include hm in
theorem named (n : Name S X J E m l d) : ∃i,representative (site n) i=n := by
  cases n with
  | full s i => exact ⟨i,rfl⟩
  | relay e t i => exact ⟨i,rfl⟩
  | pin | guard => exact ⟨⟨0,hm⟩,rfl⟩

variable [Fintype E] [Fintype J] [DecidableEq E] [DecidableEq J] [DecidableEq S] [DecidableEq X]

private theorem raw_names (bounded : Bounded p) (n : Name S X J E m l d) :
    ∃ Z : Finset (X×Fin l),Z.card≤2 ∧
      (∀x b i,(net p hm d).source x b i=n → (x,b)∈Z) ∧
      (∀x b,(net p hm d).guard x b=n → (x,b)∈Z) := by
  classical
  cases n with
  | full s i =>
    by_cases hit : ∃x b,p.rawOut x b=s
    · obtain ⟨x,b,h⟩:=hit
      refine ⟨{(x,b)},by simp,?_,by intros;contradiction⟩
      intro y a j ht
      have eq:=bounded.raws y a x b ((Name.full.inj ht).1.trans h.symm)
      simp [eq.1,eq.2]
    · exact ⟨∅,by simp,fun x b j ht=>(hit ⟨x,b,(Name.full.inj ht).1⟩).elim,by intros;contradiction⟩
  | guard x b =>
    refine ⟨{(x,b)},by simp,by intros;contradiction,?_⟩
    intro y a h
    obtain ⟨rfl,rfl⟩:=Name.guard.inj h;simp
  | pin | relay => exact ⟨∅,by simp,by intros;contradiction,by intros;contradiction⟩

private theorem at_name (bounded : Bounded p) (n : Name S X J E m l d) :
    ∃ Z : Finset (Banks E J X d l),Z.card≤7 ∧
      (∀e i,(net p hm d).input e i=n → Sum.inl e∈Z) ∧
      (∀e i,(net p hm d).target e i=n → Sum.inl e∈Z) ∧
      (∀x b i,(net p hm d).source x b i=n → Sum.inr (x,b)∈Z) ∧
      (∀x b,(net p hm d).guard x b=n → Sum.inr (x,b)∈Z) := by
  classical
  obtain ⟨ordinary,oc,source,target⟩:=PortIncidence.neighbors p bounded hm n
  obtain ⟨raw,rc,out,guard⟩:=raw_names p hm bounded n
  refine ⟨ordinary.image Sum.inl ∪ raw.image Sum.inr,?_,?_,?_,?_,?_⟩
  · exact (Finset.card_union_le ..).trans (Nat.add_le_add (Finset.card_image_le.trans oc) (Finset.card_image_le.trans rc))
  · intro e i h;exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (source e i h))
  · intro e i h;exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (target e i h))
  · intro x b i h;exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (out x b i h))
  · intro x b h;exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (guard x b h))

def State (s : Name S X J E m l d) (i : Fin q) : VertexName S X J E m l d q := .state s i

noncomputable def bankNeighbors (q : ℕ) : Banks E J X d l→Finset (VertexName S X J E m l d q)
  | .inl e =>
    (Finset.univ.image (fun a : Fin m×Fin q=> State ((net p hm d).input e a.1) a.2)) ∪
    (Finset.univ.image (fun a : Fin ((net p hm d).arity e)×Fin q=>State ((net p hm d).target e a.1) a.2))
  | .inr (x,b) =>
    (Finset.univ.image (fun a : Fin m×Fin q=>State ((net p hm d).source x b a.1) a.2)) ∪
    (Finset.univ.image (State (q:=q) ((net p hm d).guard x b))) ∪
    (Finset.univ.image (fun i : Fin m=>(Vertex.coordinate x i : VertexName S X J E m l d q)))

private theorem bank_size (b : Banks E J X d l) : (bankNeighbors p hm q b).card≤2*m*q+q+m := by
  classical
  cases b with
  | inl e =>
    apply (Finset.card_union_le ..).trans
    have small:=Nat.mul_le_mul_right q ((net p hm d).bound e)
    have total := Nat.add_le_add (Finset.card_image_le (s:=Finset.univ) (f:=fun a : Fin m×Fin q=>State ((net p hm d).input e a.1) a.2))
      (Finset.card_image_le (s:=Finset.univ) (f:=fun a : Fin ((net p hm d).arity e)×Fin q=>State ((net p hm d).target e a.1) a.2))
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at total
    rw [Nat.mul_assoc 2 m q,two_mul];omega
  | inr a =>
    obtain ⟨x,b⟩:=a
    apply (Finset.card_union_le ..).trans
    apply (Nat.add_le_add_right (Finset.card_union_le ..) _).trans
    have ar (fn : Fin m×Fin q→VertexName S X J E m l d q) : (Finset.univ.image fn).card≤m*q := by simpa using Finset.card_image_le (s:=Finset.univ) (f:=fn)
    have single (n) (fn : Fin n→VertexName S X J E m l d q) : (Finset.univ.image fn).card≤n := by simpa using Finset.card_image_le (s:=Finset.univ) (f:=fn)
    exact (Nat.add_le_add (Nat.add_le_add (ar _) (single q _)) (single m _)).trans (by rw [Nat.mul_assoc,two_mul];omega)

variable (bounded : Bounded p)
noncomputable def active (n : Name S X J E m l d) := (at_name p hm bounded n).choose

noncomputable def portBanks : Ports (Site S X J E m l d) X→Finset (Banks E J X d l)
  | .site z => Finset.univ.biUnion (fun i : Fin m=> active p hm bounded (representative z i))
  | .coordinate x => Finset.univ.image (fun b : Fin l=>Sum.inr (x,b))
  | .spare => ∅

private theorem site_mem (n : Name S X J E m l d) {b : Banks E J X d l} (hit : b∈active p hm bounded n) :
    b∈portBanks p hm bounded (.site (site n)) := by
  obtain ⟨i,eq⟩:=named hm n
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by rw [eq];exact hit⟩

private theorem port_size (s : Ports (Site S X J E m l d) X) : (portBanks p hm bounded s).card≤7*m+l := by
  classical
  cases s with
  | site z =>
    have bound:=Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin m))
      (fun i=>active p hm bounded (representative z i)) 7 (fun i _=>(at_name p hm bounded (representative z i)).choose_spec.1)
    simpa [portBanks,Nat.mul_comm] using (bound.trans (by simp) :
      (portBanks p hm bounded (.site z)).card≤m*7+l)
  | coordinate x => apply Finset.card_image_le.trans;simp
  | spare => simp [portBanks]


variable [Fintype S] [Fintype X]
variable (num : VertexName S X J E m l d q ≃ Fin N)

private theorem bank_contact {v w : VertexName S X J E m l d q} {b : Banks E J X d l}
    (eq : label v=.inl b) (h : relation (net p hm d) v w ∨ relation (net p hm d) w v) :
    w∈bankNeighbors p hm q b := by
  classical
  let D:=net p hm d
  cases v with
  | bank e g j word =>
    obtain rfl : Sum.inl e=b := Sum.inl.inj eq
    cases w with
    | state n u =>
      rcases h with (⟨_,i,src,_⟩|⟨i,tgt,_,_⟩)|none
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i,u),Finset.mem_univ _,by rw [src];rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,u),Finset.mem_univ _,by rw [tgt];rfl⟩)
      · contradiction
    | bank | raw | coordinate | spare => rcases h with h|h <;> contradiction
  | raw x b t word =>
    obtain rfl : Sum.inr (x,b)=_ := Sum.inl.inj eq
    cases w with
    | state n u =>
      rcases h with (guard|⟨i,src,_,_⟩)|none
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,by rw [guard];rfl⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i,u),Finset.mem_univ _,by rw [src];rfl⟩))
      · contradiction
    | coordinate y i =>
      rcases h with ⟨rfl,_⟩|none
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · contradiction
    | bank | raw | spare => rcases h with h|h <;> contradiction
  | state | coordinate | spare => contradiction

private theorem port_contact {v w : VertexName S X J E m l d q} {s : Ports (Site S X J E m l d) X}
    (eq : label v=.inr s) (h : relation (net p hm d) v w ∨ relation (net p hm d) w v) :
    ∃b∈portBanks p hm bounded s,label w=.inl b := by
  classical
  cases v with
  | state n u =>
    obtain rfl : Ports.site (site n)=s := Sum.inr.inj eq
    rcases h with never|h
    · contradiction
    obtain ⟨_,src,tgt,raw,guard⟩:=(at_name p hm bounded n).choose_spec
    cases w with
    | bank e g j word =>
      rcases h with ⟨_,i,hs,_⟩|⟨i,ht,_,_⟩
      · exact ⟨_,site_mem p hm bounded n (src e i hs.symm),rfl⟩
      · exact ⟨_,site_mem p hm bounded n (tgt e i ht.symm),rfl⟩
    | raw x b t word =>
      rcases h with hg|⟨i,hs,_,_⟩
      · exact ⟨_,site_mem p hm bounded n (guard x b hg.symm),rfl⟩
      · exact ⟨_,site_mem p hm bounded n (raw x b i hs.symm),rfl⟩
    | state | coordinate | spare => contradiction
  | coordinate x i =>
    obtain rfl : Ports.coordinate x=s := Sum.inr.inj eq
    rcases h with never|h
    · contradiction
    cases w with
    | raw y b t word =>
      obtain ⟨rfl,_⟩:=h
      exact ⟨_,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩,rfl⟩
    | bank | state | coordinate | spare => contradiction
  | spare =>
    rcases h with never|h
    · contradiction
    cases w <;> contradiction
  | bank | raw => contradiction

noncomputable def physicalBounds (bounded : Bounded p) :
    BankCoarse.Bounds ((PortPhysical.graph (net p hm d) num).edges.comap num)
      (label (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (d:=d) (q:=q)) (2*m*q+q+m+7*m+l) := by
  classical
  refine ⟨bankNeighbors p hm q,portBanks p hm bounded,?_,?_,?_,?_⟩
  · intro b;exact (bank_size p hm b).trans (by omega)
  · intro s;exact (port_size p hm bounded s).trans (by omega)
  · intro v w b eq h
    exact bank_contact p hm eq ((Lax552819Proofs.PortPhysical.numbered (net p hm d) num v w).mp h).2
  · intro v w s eq h
    exact port_contact p hm bounded eq ((Lax552819Proofs.PortPhysical.numbered (net p hm d) num v w).mp h).2


/--
---
conclusion: Lax552819.PortCoarse.physical
---
For an ordinary bank owner all possible adjacent vertices lie among the input and target ports. For a raw owner add its guard and coordinates. A signal port is incident with at most 5 ordinary links and at most 2 raw labels. At one variable the grouped coordinates see only its own label owners.
-/
theorem physical (bounded : Bounded p) :
    Relation.ReflTransGen (Step ((PortPhysical.graph (net p hm d) num).edges.comap num)
      (2*(2*m*q+q+m+7*m+l)+1)) (singletonPartition _)
      (parts (label (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (d:=d) (q:=q))) := by
  exact Lax552819.BankCoarse.coalesce _ _ (physicalBounds p hm num bounded)


variable {g : ProjectionGames.Game}
open PortAssembly PortConstruction
/--
---
conclusion: Lax552819.PortCoarse.all_inputs
---
For the actual forest use $q=2^m$ and $L=m(2^{m-2}+1)$. The explicit counts give width at most $32m2^m$ all the way from singleton vertices to one part per signal, link, raw label and variable coordinate set.
-/
theorem all_inputs (o : Order g m (labelBound m)) (hm : 3≤m) (num : Vertices o d (2^m)≃Fin N) :
    Portion o hm num := by
  have sweep:=physical (PortForward.forestPlan o) (Nat.lt_of_lt_of_le (by decide : 0<3) hm) num
    (PortIncidence.program_bounded (program o) o.atoms (PortParents.forest_edges o))
  have qp:=Nat.two_pow_pos m
  have qle:2^(m-2)≤2^m:=Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have hp : m*2^(m-2)≤m*2^m:=Nat.mul_le_mul_left _ qle
  have msmall : m≤m*2^m:=Nat.le_mul_of_pos_right _ qp
  have qsmall : 2^m≤m*2^m:=Nat.le_mul_of_pos_left _ (by omega)
  have cap : 2*(2*m*2^m+2^m+m+7*m+(labelBound m+1))+1≤32*m*2^m := by
    simp only [labelBound,Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_assoc 2 m (2^m),Nat.mul_assoc 32 m (2^m)]
    omega
  refine Relation.ReflTransGen.mono ?_ _ _ sweep
  rintro A B ⟨change,red⟩
  exact ⟨change,fun C hC=>(red C hC).trans cap⟩

end Lax552819Proofs.PortCoarse


