import Lax552819Proofs.ContractionStages
import Lax552819Proofs.BankRegions
import Lax552819Proofs.RedSupport
import Lax552819.RadiusFinish

namespace Lax552819Proofs.Between
open Lax552819 ContractionStages GridStrips Lax228581.TwinWidth
open scoped Classical

variable {V I J:Type} [Fintype V] [DecidableEq V]
theorem refl (P:Blocks V):Refines P P:=fun A h=>⟨A,h,fun _ h=>h⟩
theorem trans {P Q S:Blocks V} (a:Refines P Q) (b:Refines Q S):Refines P S:=by
  intro D h
  obtain ⟨E,hE,start⟩:=a D h
  obtain ⟨F,hF,finish⟩:=b E hE
  exact ⟨F,hF,start.trans finish⟩

theorem merge {P Q:Blocks V} (s:∃A∈P,∃B∈P,A≠B ∧ Q=insert (A∪B) ((P.erase A).erase B)):
    Refines P Q:=by
  obtain ⟨A,hA,B,hB,_,rfl⟩:=s
  intro C hC
  by_cases l:C=A
  · exact ⟨_,Finset.mem_insert_self ..,l ▸ Finset.subset_union_left⟩
  by_cases r:C=B
  · exact ⟨_,Finset.mem_insert_self ..,r ▸ Finset.subset_union_right⟩
  exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨r,Finset.mem_erase.mpr ⟨l,hC⟩⟩),fun _ h=>h⟩

theorem chain (G:SimpleGraph V) (d:ℕ) {P Q:Blocks V} (run:Relation.ReflTransGen (Step G d) P Q):Refines P Q:=by
  induction run with | refl=>exact refl _ | tail _ h ih=>exact trans ih (merge h.1)

theorem check (G:SimpleGraph V) (d:ℕ) (P Q:Blocks V) (test:Blocks V→Prop) (isPart:Partition P)
    (check:∀S,Partition S→Refines P S→Refines S Q→test S) (run:Relation.ReflTransGen (Step G d) P Q):
    Relation.ReflTransGen (fun S T=>Step G d S T ∧ test T) P Q:=by
  have carry {S:Blocks V} (h:Relation.ReflTransGen (Step G d) P S) (upper:Refines S Q):
      Relation.ReflTransGen (fun U T=>Step G d U T ∧ test T) P S ∧ Partition S:=by
    induction h with
    | refl=>exact ⟨.refl,isPart⟩
    | tail previous step ih=>
      obtain ⟨stages,part⟩:=ih (trans (merge step.1) upper)
      obtain ⟨a,ha,b,hb,ne,eq⟩:=step.1
      have valid:=eq ▸ Lax228581Proofs.Main.isPartitionFamily_merge part ha hb ne
      exact ⟨stages.tail ⟨step,check _ valid (trans (chain G d previous) (merge step.1)) upper⟩,valid⟩
  exact (carry run (refl _)).1

noncomputable def point (base:V) (C:Finset V):V:=if h:C.Nonempty then h.choose else base

theorem inBlock (base:V) {S:Blocks V} (p:Partition S) {C:Finset V} (mem:C∈S):
    point base C∈C:=by simp only [point,dif_pos (p.1 mem),(p.1 mem).choose_spec]

theorem sameBlock {S:Blocks V} (p:Partition S) {C D:Finset V} (a:C∈S) (b:D∈S) {x:V} (hx:x∈C) (hy:x∈D):C=D:=by
  by_contra ne;exact Finset.disjoint_left.mp (p.2.1 a b ne) hx hy

variable [DecidableEq I] [DecidableEq J]
noncomputable def cells (base:V) (f:V→I) (S:Blocks V) (i:I):Finset (Finset V):=S.filter (fun D=>f (point base D)=i)

theorem cellSize (base:V) (fine:V→J) (f:V→I) (S:Blocks V) (p:Partition S) (lo:Refines (parts fine) S) (i:I)
    (available:Finset J) (covers:∀x,f x=i→fine x∈available):
    (cells base f S i).card≤available.card:=by
  let code:=fun D:Finset V=>fine (point base D)
  apply Finset.card_le_card_of_injOn code
  · intro C h;exact covers _ (Finset.mem_filter.mp h).2
  · intro C c D d eq
    have inC:point base C∈C:=inBlock base p (Finset.mem_filter.mp c).1
    have inD:point base D∈D:=inBlock base p (Finset.mem_filter.mp d).1
    obtain ⟨A,hA,within⟩:=lo (bag fine (point base C)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have left:point base C∈A:=within (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
    have right:point base D∈A:=within (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm⟩)
    exact (sameBlock p (Finset.mem_filter.mp c).1 hA inC left).trans (sameBlock p hA (Finset.mem_filter.mp d).1 right inD)

theorem tagAt (base:V) (f:V→I) {S:Blocks V} (hi:Refines S (parts f)) (p:Partition S) {D:Finset V} (hd:D∈S) {x:V} (hx:x∈D):
    f (point base D)=f x:=by
  obtain ⟨C,hC,sub⟩:=hi D hd
  obtain ⟨y,_,rfl⟩:=Finset.mem_image.mp hC
  have all (v:V) (hv:v∈D):f v=f y:=by simpa only [bag,Finset.mem_filter,Finset.mem_univ,true_and] using sub hv
  exact (all _ (inBlock base p hd)).trans (all _ hx).symm

theorem project (base:V) (H:SimpleGraph V) (K:SimpleGraph I) (f:V→I) (S:Blocks V)
    (points:∀x y,H.Adj x y→f x=f y ∨ K.Adj (f x) (f y)) (p:Partition S) (hi:Refines S (parts f)) :
    ∀A B,(RedSupport.red H S).Adj A B →
      (f (point base A)=f (point base B) ∨ K.Adj (f (point base A)) (f (point base B))) ∧
      B∈cells base f S (f (point base B)):=by
  intro A B e
  obtain ⟨ha,hb,bad⟩:=RedSupport.edge_mixed e
  obtain ⟨x,hx,y,hy,adj⟩:=ContractionStages.touches H bad
  refine ⟨?_,Finset.mem_filter.mpr ⟨hb,rfl⟩⟩
  rw [tagAt base f hi p ha hx,tagAt base f hi p hb hy]
  exact points x y adj

end Lax552819Proofs.Between
