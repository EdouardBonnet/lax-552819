import Lax552819.RestorationBalls
import Lax552819Proofs.GroupBalls

namespace Lax552819Proofs.RestorationBalls
open Lax552819.GroupBalls Lax552819.RestorationBalls
variable {C E : Type} {L r : ℕ}
variable (G : SimpleGraph C) (s t : E→C)
def location (a : C) (dist : ℕ) : Vertex C E L→Prop
  | .inl b=>b∈ball G a dist
  | .inr (e,i)=>(s e∈ball G a dist ∧ i.val+1 ≤ dist) ∨ (t e∈ball G a dist ∧ L-i.val ≤ dist)

private theorem grow {a b : C} {v w : ℕ} (le:v ≤ w) (h:b∈ball G a v):b∈ball G a w:=by
  obtain ⟨path,short⟩:=h;exact ⟨path,short.trans le⟩

variable (H : SimpleGraph (Vertex C E L)) (ok : ∀x y,H.Adj x y → edge G s t x y)
include ok in
theorem locate (space:r<L) {x y : Vertex C E L} (path:H.Walk x y) (a:C) (endAt:y=.inl a) (le:path.length ≤ r):
    location G s t a path.length x:=by
  induction path with
  | nil=>rw [endAt];exact ⟨.nil,le_rfl⟩
  | @cons x y z near w ih=>
    have h:=ih endAt (by simpa using (Nat.le_of_succ_le le))
    have adj:=ok x y near
    let n:=w.length
    change location G s t a n y at h
    change location G s t a (n+1) x
    have less:n<L:=by change n+1 ≤ r at le;omega
    cases x with
    | inl b=>cases y with
      | inl c=>
        obtain ⟨q,hq⟩:=h
        exact ⟨q.append (.cons adj.symm .nil),by simp;omega⟩
      | inr pair=>
        obtain ⟨e,j⟩:=pair
        rcases adj with ⟨rfl,left⟩|⟨rfl,right⟩
        · rcases h with ⟨center,_⟩|⟨_,far⟩
          · exact grow G (Nat.le_succ n) center
          · omega
        · rcases h with ⟨_,far⟩|⟨center,_⟩
          · omega
          · exact grow G (Nat.le_succ n) center
    | inr pair=>
      obtain ⟨e,i⟩:=pair
      cases y with
      | inl b=>
        rcases adj with ⟨rfl,left⟩|⟨rfl,right⟩
        · exact .inl ⟨grow G (Nat.le_succ n) h,by omega⟩
        · exact .inr ⟨grow G (Nat.le_succ n) h,by omega⟩
      | inr pair=>
        obtain ⟨f,j⟩:=pair
        obtain ⟨rfl,ij,ji⟩:=adj
        rcases h with ⟨center,left⟩|⟨center,right⟩
        · exact .inl ⟨grow G (Nat.le_succ n) center,by omega⟩
        · exact .inr ⟨grow G (Nat.le_succ n) center,by omega⟩

variable [Fintype C] [Fintype E] [DecidableEq C] [DecidableEq E]
def rangePart (r L : ℕ) (last : Bool) : Finset (Fin L):=Finset.univ.filter (fun i=>if last then L-i.val ≤ r else i.val+1 ≤ r)
private theorem endCount (last : Bool) : (rangePart r L last).card ≤ r:=by
  classical
  let rank (i:Fin L):=if last then L-1-i.val else i.val
  have inject : Function.Injective rank:=by
    intro i j h;apply Fin.ext
    have a:=i.isLt;have b:=j.isLt
    cases last <;> simp [rank] at h <;> omega
  have incl:(rangePart r L last).image rank ⊆ Finset.range r:=by
    intro x hx;obtain ⟨i,mem,rfl⟩:=Finset.mem_image.mp hx
    have test:=(Finset.mem_filter.mp mem).2
    have hi:=i.isLt
    apply Finset.mem_range.mpr
    cases last <;> simp [rank] at test ⊢ <;> omega
  rw [←Finset.card_image_of_injective _ inject]
  exact (Finset.card_le_card incl).trans_eq (Finset.card_range r)

variable (hubs : C→Finset (E×Bool)) (N emax r : ℕ)
include ok in
theorem coreBall (space : r<L) (rBound:∀a,(ball G a r).ncard ≤ N)
    (fromS:∀e,(e,false)∈hubs (s e)) (fromT:∀e,(e,true)∈hubs (t e))
    (degree:∀a,(hubs a).card ≤ emax) (a:C) :
    (ball H (.inl a) r).ncard ≤ N*(1+emax*r):=by
  classical
  let B:Finset C:=(ball G a r).toFinite.toFinset
  let arc (z:E×Bool):Finset (Vertex C E L):=(rangePart r L z.2).image (fun j=>Sum.inr (z.1,j))
  let portion (b:C):Finset (Vertex C E L):=insert (.inl b) ((hubs b).biUnion arc)
  have sizeArc (z:E×Bool):(arc z).card ≤ r:=Finset.card_image_le.trans (endCount z.2)
  have size (b:C): (portion b).card ≤ 1+emax*r:=by
    have sum:=Finset.sum_le_sum (s:=hubs b) (fun z _=>sizeArc z)
    simp only [Finset.sum_const,nsmul_eq_mul] at sum
    have total:=Finset.card_biUnion_le (s:=hubs b) (t:=arc)
    have base:=Nat.mul_le_mul_right r (degree b)
    exact (Finset.card_insert_le ..).trans ((Nat.add_le_add_right (total.trans (sum.trans base)) 1).trans_eq (Nat.add_comm ..))
  have sub:ball H (.inl a) r⊆((B.biUnion portion):Set (Vertex C E L)):=by
    intro x hx
    obtain ⟨w,le⟩:=hx
    have whereAt:=locate G s t H ok space w.reverse a rfl (by simpa using le)
    rw [SimpleGraph.Walk.length_reverse] at whereAt
    cases x with
    | inl b=>
      have inside:b∈B:=by simpa [B] using grow G le whereAt
      exact Finset.mem_biUnion.mpr ⟨b,inside,Finset.mem_insert_self ..⟩
    | inr v=>
      obtain ⟨e,j⟩:=v
      have place (b:C) (last:Bool) (here:b∈ball G a r) (endHere:(e,last)∈hubs b) (visible:j∈rangePart r L last) :
          Sum.inr (e,j)∈B.biUnion portion:=by
        refine Finset.mem_biUnion.mpr ⟨b,by simpa [B] using here,Finset.mem_insert_of_mem ?_⟩
        exact Finset.mem_biUnion.mpr ⟨(e,last),endHere,Finset.mem_image_of_mem _ visible⟩
      rcases whereAt with ⟨reach,visible⟩|⟨reach,visible⟩
      · exact place (s e) false (grow G le reach) (fromS e) (by simpa [rangePart] using visible.trans le)
      · exact place (t e) true (grow G le reach) (fromT e) (by simpa [rangePart] using visible.trans le)
  have count:=(Set.ncard_le_ncard sub).trans_eq (Set.ncard_coe_finset _)
  have sum:=Finset.sum_le_sum (s:=B) (fun b _=>size b)
  simp only [Finset.sum_const,nsmul_eq_mul] at sum
  have small:B.card ≤ N:=(Set.ncard_eq_toFinset_card (ball G a r) (ball G a r).toFinite).symm.le.trans (rBound a)
  exact (count.trans Finset.card_biUnion_le).trans (sum.trans (Nat.mul_le_mul_right _ small))


include ok in
private theorem fromPath {x y : Vertex C E L} (w : H.Walk x y) (e : E) (j : Fin L) (atStart:x=.inr (e,j)) :
    (∃i:Fin L,y=.inr (e,i) ∧ j.val ≤ i.val+w.length ∧ i.val ≤ j.val+w.length) ∨
      ∃a:C,(a=s e ∨ a=t e) ∧ y∈ball H (.inl a) w.length := by
  induction w generalizing e j with
  | nil=>exact .inl ⟨j,atStart,by simp,by simp⟩
  | @cons x y z adj w ih=>
    subst x
    have near:=ok _ _ adj
    change (∃i:Fin L,z=.inr (e,i) ∧ j.val ≤ i.val+(w.length+1) ∧ i.val ≤ j.val+(w.length+1)) ∨
      ∃a:C,(a=s e ∨ a=t e) ∧ z∈ball H (.inl a) (w.length+1)
    cases y with
    | inl b=>
      apply Or.inr
      exact ⟨b,near.elim (fun eq=>.inl eq.1) (fun eq=>.inr eq.1),w,Nat.le_succ _⟩
    | inr v=>
      obtain ⟨f,k⟩:=v
      obtain ⟨rfl,jk,kj⟩:=near
      rcases ih _ k rfl with ⟨i,eq,ki,ik⟩|⟨a,endAt,wit⟩
      · exact .inl ⟨i,eq,by omega,by omega⟩
      · exact .inr ⟨a,endAt,grow H (Nat.le_succ _) wit⟩

def band (r : ℕ) (j : Fin L) := Finset.univ.filter (fun i:Fin L=>j.val ≤ i.val+r ∧ i.val ≤ j.val+r)
private theorem bandSize (j : Fin L) : (band r j).card ≤ 2*r+1 := by
  classical
  let code (i:Fin L):=i.val+r-j.val
  apply (Finset.card_le_card_of_injOn code (t:=Finset.range (2*r+1)) ?_ ?_).trans_eq (Finset.card_range _)
  · intro i hi
    obtain ⟨a,b⟩:=(Finset.mem_filter.mp hi).2
    apply Finset.mem_range.mpr
    dsimp [code];omega
  · intro i hi k hk eq
    obtain ⟨a,b⟩:=(Finset.mem_filter.mp hi).2
    obtain ⟨c,d⟩:=(Finset.mem_filter.mp hk).2
    apply Fin.ext
    dsimp only [code] at eq;omega

include ok in
private theorem changeCenter (K r : ℕ) (core : ∀a:C,(ball H (.inl a) r).ncard ≤ K) (x : Vertex C E L) :
    (ball H x r).ncard ≤ 2*K+2*r+1 := by
  classical
  cases x with
  | inl a=>exact (core a).trans (by omega)
  | inr p=>
    obtain ⟨e,j⟩:=p
    let middle:Finset (Vertex C E L):=(band r j).image (fun i=>Sum.inr (e,i))
    let first:Finset (Vertex C E L):=(ball H (.inl (s e)) r).toFinite.toFinset
    let last:Finset (Vertex C E L):=(ball H (.inl (t e)) r).toFinite.toFinset
    have sub:ball H (.inr (e,j)) r⊆((middle ∪ first ∪ last):Finset (Vertex C E L)):=by
      intro y hy
      obtain ⟨w,le⟩:=hy
      rcases fromPath G s t H ok w e j rfl with ⟨i,rfl,lo,hi⟩|⟨a,choice,reach⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,by omega⟩,rfl⟩
      · obtain rfl|rfl:=choice
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simpa [first] using grow H le reach))
        · exact Finset.mem_union_right _ (by simpa [last] using grow H le reach)
    have count:=(Set.ncard_le_ncard sub).trans_eq (Set.ncard_coe_finset _)
    have mid:middle.card ≤ 2*r+1:=Finset.card_image_le.trans (bandSize r j)
    have a:first.card ≤ K:=(Set.ncard_eq_toFinset_card _ _).symm.le.trans (core _)
    have b:last.card ≤ K:=(Set.ncard_eq_toFinset_card _ _).symm.le.trans (core _)
    have u:=Finset.card_union_le middle first
    have v:=Finset.card_union_le (middle∪first) last
    exact count.trans (by omega)

include ok in
/--
---
conclusion: Lax552819.RestorationBalls.allBalls
---
Reverse a walk from a core center. At radius $r$ it cannot reach the other end of a path with more than $r$ interior vertices. Each core vertex in the old ball contributes itself and at most $r$ positions per incident end. From an interior center one can also see at most $2r+1$ positions on its own path and the balls at its 2 ends.
-/
theorem allBalls (space : r<L) (rBound:∀a,(ball G a r).ncard ≤ N)
    (fromS:∀e,(e,false)∈hubs (s e)) (fromT:∀e,(e,true)∈hubs (t e))
    (degree:∀a,(hubs a).card ≤ emax) (x:Vertex C E L) :
    (ball H x r).ncard ≤ 2*N*(1+emax*r)+2*r+1 := by
  rw [Nat.mul_assoc 2 N]
  exact changeCenter G s t H ok _ r (coreBall G s t H ok hubs N emax r space rBound fromS fromT degree) x

section OnePath
variable (s₀ t₀ : C) (H₀ : SimpleGraph (Vertex C Unit L))
variable (allowed : ∀x y,H₀.Adj x y → edge G (fun _:Unit=>s₀) (fun _=>t₀) x y)
def onePlace (a s₀ t₀ : C) (k : ℕ) : Vertex C Unit L→Prop
  | .inl b=>b∈ball G a k ∨ b∈ball G s₀ k ∨ b∈ball G t₀ k
  | .inr (_,i)=>i.val+1 ≤ k ∨ L-i.val ≤ k

private theorem extend {a b c:C} {k:ℕ} (ab:b∈ball G a k) (bc:G.Adj b c) : c∈ball G a (k+1):=by
  obtain ⟨q,le⟩:=ab
  exact ⟨q.append (.cons bc .nil),by simp;omega⟩

include allowed in
private theorem shortWhere {x y : Vertex C Unit L} (w:H₀.Walk x y) (a:C) (finish:y=.inl a) :
    onePlace G a s₀ t₀ w.length x:=by
  induction w with
  | nil=>rw [finish];exact .inl ⟨.nil,le_rfl⟩
  | @cons x y z h w ih=>
    have reach:=ih finish
    have adj:=allowed x y h
    change onePlace G a s₀ t₀ (w.length+1) x
    cases x with
    | inl b=>cases y with
      | inl c=>
        rcases reach with atA|atS|atT
        · exact .inl (extend G atA adj.symm)
        · exact .inr (.inl (extend G atS adj.symm))
        · exact .inr (.inr (extend G atT adj.symm))
      | inr p=>
        obtain ⟨e,j⟩:=p
        rcases adj with ⟨rfl,_⟩|⟨rfl,_⟩
        · exact .inr (.inl ⟨.nil,Nat.zero_le _⟩)
        · exact .inr (.inr ⟨.nil,Nat.zero_le _⟩)
    | inr p=>
      obtain ⟨e,j⟩:=p
      cases y with
      | inl c=>
        rcases adj with ⟨_,left⟩|⟨_,right⟩
        · exact .inl (by omega)
        · exact .inr (by omega)
      | inr p=>
        obtain ⟨f,i⟩:=p
        obtain ⟨_,a,b⟩:=adj
        rcases reach with lo|hi
        · exact .inl (by omega)
        · exact .inr (by omega)

include allowed in
private theorem shortCore (base:∀a,(ball G a r).ncard ≤ N) (a:C) :
    (ball H₀ (.inl a) r).ncard ≤ 3*N+2*r:=by
  classical
  let core (b:C):Finset (Vertex C Unit L):=(ball G b r).toFinite.toFinset.image Sum.inl
  let endBand (last:Bool):Finset (Vertex C Unit L):=(rangePart r L last).image (fun j=>Sum.inr ((),j))
  let inside:=core a ∪ core s₀ ∪ core t₀
  let outside:=endBand false ∪ endBand true
  have cap (b:C):(core b).card ≤ N:=Finset.card_image_le.trans ((Set.ncard_eq_toFinset_card _ _).symm.le.trans (base _))
  have ecap (b:Bool):(endBand b).card ≤ r:=Finset.card_image_le.trans (endCount b)
  have incl:ball H₀ (.inl a) r⊆((inside∪outside):Finset (Vertex C Unit L)):=by
    intro x hx
    obtain ⟨w,le⟩:=hx
    have loc:=shortWhere G s₀ t₀ H₀ allowed w.reverse a rfl
    rw [SimpleGraph.Walk.length_reverse] at loc
    cases x with
    | inl b=>
      apply Finset.mem_union_left
      have jump (z:C) (mem:b∈ball G z w.length):Sum.inl b∈core z:=Finset.mem_image.mpr ⟨b,by simpa using grow G le mem,rfl⟩
      rcases loc with z|z|z
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (jump _ z))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (jump _ z))
      · exact Finset.mem_union_right _ (jump _ z)
    | inr p=>
      obtain ⟨⟨⟩,j⟩:=p
      apply Finset.mem_union_right
      rcases loc with l|h
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (show j∈rangePart r L false by simpa [rangePart] using l.trans le))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (show j∈rangePart r L true by simpa [rangePart] using h.trans le))
  have a0:=cap a;have a1:=cap s₀;have a2:=cap t₀
  have b0:=ecap false;have b1:=ecap true
  have c0:=Finset.card_union_le (core a) (core s₀)
  have c1:inside.card ≤ (core a∪core s₀).card+(core t₀).card:=Finset.card_union_le .. 
  have c2:outside.card ≤ (endBand false).card+(endBand true).card:=Finset.card_union_le ..
  have c3:=Finset.card_union_le inside outside
  have endAt:=(Set.ncard_le_ncard incl).trans_eq (Set.ncard_coe_finset _)
  omega

include allowed in
/--
---
conclusion: Lax552819.RestorationBalls.shortBall
---
For a walk from a core center, each segment in the old graph starts at the center or at one of the 2 attachment points. Visible positions on the added path lie in its first or last $r$ positions. A walk from an interior center can also stay on its own interval of at most $2r+1$ positions.
-/
theorem shortBall (base:∀a,(ball G a r).ncard ≤ N) (x:Vertex C Unit L) :
    (ball H₀ x r).ncard ≤ 6*N+6*r+1:=by
  have bounded:=changeCenter G (fun _:Unit=>s₀) (fun _=>t₀) H₀ allowed (3*N+2*r) r
    (shortCore G N r s₀ t₀ H₀ allowed base) x
  omega
end OnePath
end Lax552819Proofs.RestorationBalls
