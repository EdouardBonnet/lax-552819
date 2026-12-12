import Lax552819Proofs.SweepTrace.Balls
namespace Lax552819Proofs.PackingBounds
open Lax552819 ContractionStages GridStrips Lax228581.TwinWidth
open scoped Classical
variable {V I J K:Type} [Fintype V] [DecidableEq V] [DecidableEq I] [DecidableEq J] [DecidableEq K]
variable (base:V) (H:SimpleGraph V) (fine:V→J) (coarse:V→K) (location:Finset V→I)
noncomputable def host (D:Finset V):Finset V:=bag coarse (Between.point base D)
noncomputable def mixedAt (S:Blocks V) (tag:Finset V→I) (i:I):Finset (Finset V):=
  S.filter (fun D=>tag D=i ∧ ∃E,(RedSupport.red H S).Adj D E)
noncomputable def splitAt (S:Blocks V) (i:I):Finset (Finset V):=
  S.filter (fun D=>location (host base coarse D)=i ∧ D≠host base coarse D)
theorem member (D:Finset V):host base coarse D∈parts coarse:=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)
theorem sits {S:Blocks V} (p:Partition S) (hi:Refines S (parts coarse)) {D:Finset V} (hd:D∈S):D⊆host base coarse D:=by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Between.tagAt base coarse hi p hd hx).symm⟩
theorem agrees (x y:V) (eq:coarse x=coarse y):bag coarse x=bag coarse y:=by
  ext a;simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and,eq]
theorem redAbove {S:Blocks V} (p:Partition S) (hi:Refines S (parts coarse)) {D E:Finset V}
    (ed:(RedSupport.red H S).Adj D E) (diff:host base coarse D≠host base coarse E):
    (RedSupport.red H (parts coarse)).Adj (host base coarse D) (host base coarse E):=by
  obtain ⟨d,e,bad⟩:=RedSupport.edge_mixed ed
  exact ⟨diff,.inl ⟨member base coarse D,member base coarse E,RedSupport.enlarge (sits base coarse p hi d) (sits base coarse p hi e) bad⟩⟩
theorem project {S:Blocks V} (p:Partition S) (hi:Refines S (parts coarse)) {D E:Finset V}
    (ed:(RedSupport.red H S).Adj D E):
    location (host base coarse D)=location (host base coarse E) ∨
      (SweepBalls.projection (RedSupport.red H (parts coarse)) location).Adj (location (host base coarse D)) (location (host base coarse E)):=by
  by_cases eq:host base coarse D=host base coarse E
  · exact .inl (congrArg location eq)
  · exact SweepBalls.projects _ _ (redAbove base H coarse p hi ed eq)

theorem splitSize {S:Blocks V} (p:Partition S) (lo:Refines (parts fine) S) (hi:Refines S (parts coarse)) (i:I) (palette:Finset J)
    (active:∀x y,coarse y=coarse x→fine y≠fine x→location (bag coarse x)=i→fine x∈palette):
    (splitAt base coarse location S i).card≤palette.card:=by
  let point:=Between.point base
  let id:=fun D:Finset V=>fine (point D)
  have packed {D:Finset V} (hd:D∈S):bag fine (point D)⊆D:=by
    obtain ⟨C,hC,sub⟩:=lo (bag fine (point D)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have eq:C=D:=Between.sameBlock p hC hd (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)) (Between.inBlock base p hd)
    exact eq ▸ sub
  apply Finset.card_le_card_of_injOn id
  · intro D inS
    obtain ⟨hd,atI,split⟩:=Finset.mem_filter.mp inS
    by_contra absent
    have sub:host base coarse D⊆D:=by
      intro y hy
      have same:coarse y=coarse (point D):=(Finset.mem_filter.mp hy).2
      have eq:fine y=fine (point D):=by
        by_contra ne;exact absent (active (point D) y same ne atI)
      exact packed hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
    exact split (Finset.Subset.antisymm (sits base coarse p hi hd) sub)
  · intro C hc D hd eq
    have cm: C∈S:=(Finset.mem_filter.mp hc).1
    have dm: D∈S:=(Finset.mem_filter.mp hd).1
    exact Between.sameBlock p cm dm (Between.inBlock base p cm)
      (packed dm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩))

theorem stable {S:Blocks V} (p:Partition S) (hi:Refines S (parts coarse)) (i:I):
    mixedAt H S (location∘host base coarse) i ⊆ mixedAt H (parts coarse) location i ∪ splitAt base coarse location S i:=by
  intro D here
  obtain ⟨hd,atI,E,ed⟩:=Finset.mem_filter.mp here
  by_cases self:D=host base coarse D
  · have ne:host base coarse D≠host base coarse E:=by
      intro same
      have he: E∈S:=(RedSupport.edge_mixed ed).2.1
      have sub:E⊆D:=by rw [self,same];exact sits base coarse p hi he
      obtain ⟨x,hx⟩:=p.1 he
      exact ed.1 (Between.sameBlock p hd he (sub hx) hx)
    apply Finset.mem_union_left
    rw [self]
    exact Finset.mem_filter.mpr ⟨member base coarse D,atI,_,redAbove base H coarse p hi ed ne⟩
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd,atI,self⟩)

theorem bound {S:Blocks V} (p:Partition S) (lo:Refines (parts fine) S) (hi:Refines S (parts coarse))
    (i:I) (palette:Finset J) (active:∀x y,coarse y=coarse x→fine y≠fine x→location (bag coarse x)=i→fine x∈palette):
    (mixedAt H S (location∘host base coarse) i).card≤(mixedAt H (parts coarse) location i).card+palette.card:=by
  exact (Finset.card_le_card (stable base H coarse location p hi i)).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add_left (splitSize base fine coarse location p lo hi i palette active) _))
end Lax552819Proofs.PackingBounds
