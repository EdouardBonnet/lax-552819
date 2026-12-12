import Lax552819Proofs.PortWindows

namespace Lax552819Proofs.HoldChain
open Lax552819 Lax552819.PortWindows ContractionStages GridStrips Lax228581.TwinWidth
variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
variable (held : V→Option I)
def free (C : Finset V) := ∀v∈C,held v=none
instance (C : Finset V) : Decidable (free held C):=inferInstanceAs (Decidable (∀v∈C,held v=none))
def allHeld := (Finset.univ.filter (fun x:V=>(held x).isSome)).image (bag held)
def keep (P : Blocks V) := P.filter (free held) ∪ allHeld held
def uniform (Q : Blocks V) := ∀C∈Q,∀x∈C,∀y∈C,held x=held y

private theorem fixed {C : Finset V} (h:C∈allHeld held) : ∃i,C=FrozenSweep.cell held i ∧ C.Nonempty:=by
  obtain ⟨x,on,rfl⟩:=Finset.mem_image.mp h
  cases eq:held x with
  | none=>simp [eq] at on
  | some i=>
    refine ⟨i,?_,x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    ext y;simp [bag,FrozenSweep.cell,eq]
private theorem exclusive {C : Finset V} (h:free held C) : C∉allHeld held:=by
  intro already
  obtain ⟨i,eq,⟨x,hx⟩⟩:=fixed held already
  have a:=h x hx
  rw [eq] at hx
  have b:held x=some i:=(Finset.mem_filter.mp hx).2
  simp [a] at b

omit [Fintype V] [DecidableEq I] in
private theorem mergeRef {S T : Blocks V} (merge:∃A∈S,∃B∈S,A≠B ∧ T=insert (A∪B) ((S.erase A).erase B)) :
    Refines S T:=by
  obtain ⟨A,hA,B,hB,ne,rfl⟩:=merge
  intro C hc
  by_cases a:C=A
  · exact ⟨_,Finset.mem_insert_self ..,a ▸ Finset.subset_union_left⟩
  by_cases b:C=B
  · exact ⟨_,Finset.mem_insert_self ..,b ▸ Finset.subset_union_right⟩
  exact ⟨C,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨b,Finset.mem_erase.mpr ⟨a,hc⟩⟩),fun _ h=>h⟩

private theorem follows {P Q S : Blocks V} (a:Refines P Q) (b:Refines Q S) : Refines P S:=by
  intro C hc
  obtain ⟨D,hd,cd⟩:=a C hc
  obtain ⟨E,he,de⟩:=b D hd
  exact ⟨E,he,fun _ h=>de (cd h)⟩

private theorem allRef (G : SimpleGraph V) (d : ℕ) {S T : Blocks V} (run : Relation.ReflTransGen (Step G d) S T) :
    Refines S T:=by
  induction run with
  | refl=>exact fun C hc=>⟨C,hc,fun _ h=>h⟩
  | tail _ step ih=>exact follows ih (mergeRef step.1)

private theorem earlier {P Q : Blocks V} (u:uniform held Q) (refine:Refines P Q) : uniform held P:=by
  intro C hc x hx y hy
  obtain ⟨D,hd,sub⟩:=refine C hc
  exact u D hd x (sub hx) y (sub hy)

private theorem move {S T : Blocks V} (part:Partition S) (uni:uniform held T)
    (merge:∃A∈S,∃B∈S,A≠B ∧ T=insert (A∪B) ((S.erase A).erase B)) :
    keep held S=keep held T ∨ ∃A∈keep held S,∃B∈keep held S,A≠B ∧
      keep held T=insert (A∪B) (((keep held S).erase A).erase B):=by
  classical
  obtain ⟨A,hA,B,hB,ne,rfl⟩:=merge
  have common:∀x∈A∪B,∀y∈A∪B,held x=held y:=uni _ (Finset.mem_insert_self ..)
  obtain ⟨x,hx⟩:=part.1 hA
  have eq {y:V} (hy:y∈A∪B) : held y=held x:=common y hy x (Finset.mem_union_left _ hx)
  by_cases f:held x=none
  · have ab:free held (A∪B):=fun _ h=>(eq h).trans f
    have a:free held A:=fun _ h=>ab _ (Finset.mem_union_left _ h)
    have b:free held B:=fun _ h=>ab _ (Finset.mem_union_right _ h)
    refine .inr ⟨A,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA,a⟩),B,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hB,b⟩),ne,?_⟩
    ext C
    by_cases ca:C=A <;> by_cases cb:C=B <;> by_cases big:C=A∪B <;>
      simp_all only [keep,Finset.mem_union,Finset.mem_filter,Finset.mem_insert,Finset.mem_erase,ne_eq,
        exclusive held a,exclusive held b] <;> tauto
  · have a:¬free held A:=fun u=>f (u x hx)
    have ab:¬free held (A∪B):=fun u=>f (u x (Finset.mem_union_left _ hx))
    obtain ⟨y,hy⟩:=part.1 hB
    have b:¬free held B:=fun u=>f ((eq (Finset.mem_union_right _ hy)).symm.trans (u y hy))
    left
    ext C
    by_cases ca:C=A <;> by_cases cb:C=B <;> by_cases big:C=A∪B <;>
      simp_all only [keep,Finset.mem_union,Finset.mem_filter,Finset.mem_insert,Finset.mem_erase,ne_eq] <;> tauto

variable (H G : SimpleGraph V)
theorem staticBound {S : Blocks V} (b e d : ℕ)
    (agree:∀x y,held x=none → held y=none → (H.Adj x y ↔ G.Adj x y))
    (boundary:∀C∈S,free held C → ∃Z:Finset I,Z.card≤e ∧
      ∀x∈C,∀y i,H.Adj x y → held y=some i → i∈Z)
    (permanent:∀i,(mixed H (FrozenSweep.cell held i) (keep held S)).ncard≤d)
    (old:∀A∈S,redDegree G S A≤b) (A:Finset V) (ha:A∈keep held S):redDegree H (keep held S) A≤max (b+e) d:=by
  classical
  rcases Finset.mem_union.mp ha with moving|fixedA
  · obtain ⟨hA,fa⟩:=Finset.mem_filter.mp moving
    obtain ⟨Z,cap,edges⟩:=boundary A hA fa
    let M:=Z.image (FrozenSweep.cell held)
    let oldRed:={B | B∈S ∧ B≠A ∧ ¬Homogeneous G A B}
    have reach : {B | B∈keep held S ∧ B≠A ∧ ¬Homogeneous H A B} ⊆ oldRed ∪ (M:Set (Finset V)):=by
      rintro B ⟨inB,ne,bad⟩
      rcases Finset.mem_union.mp inB with bfree|bfixed
      · obtain ⟨hB,fb⟩:=Finset.mem_filter.mp bfree
        refine .inl ⟨hB,ne,?_⟩
        rintro (yes|no)
        · exact bad (.inl fun u hu v hv=>(agree u v (fa u hu) (fb v hv)).mpr (yes _ hu _ hv))
        · exact bad (.inr fun u hu v hv adj=>no _ hu _ hv ((agree u v (fa u hu) (fb v hv)).mp adj))
      · obtain ⟨i,eq,_⟩:=fixed held bfixed
        obtain ⟨u,hu,v,hv,adj⟩:=ContractionStages.touches H bad
        rw [eq] at hv
        exact .inr (Finset.mem_image.mpr ⟨i,edges u hu v i adj (Finset.mem_filter.mp hv).2,eq.symm⟩)
    have size:=(Set.ncard_le_ncard reach).trans (Set.ncard_union_le ..)
    rw [Set.ncard_coe_finset] at size
    exact (size.trans (Nat.add_le_add (old A hA) (Finset.card_image_le.trans cap))).trans (le_max_left ..)
  · obtain ⟨i,rfl,_⟩:=fixed held fixedA
    have sub : {B | B∈keep held S ∧ B≠FrozenSweep.cell held i ∧ ¬Homogeneous H (FrozenSweep.cell held i) B}
        ⊆mixed H (FrozenSweep.cell held i) (keep held S):=fun _ h=>⟨h.1,h.2.2⟩
    exact ((Set.ncard_le_ncard sub).trans (permanent i)).trans (le_max_right ..)

theorem liftChecked {P Q : Blocks V} (b e d : ℕ) (part:Partition P) (hQ:uniform held Q)
    (agree:∀x y,held x=none → held y=none → (H.Adj x y ↔ G.Adj x y))
    (boundary : ∀C∈Q,free held C → ∃Z:Finset I,Z.card≤e ∧
      ∀x∈C,∀y i,H.Adj x y → held y=some i → i∈Z)
    (permanent : ∀S,Partition S → Refines P S → Refines S Q → ∀i,
      (mixed H (FrozenSweep.cell held i) (keep held S)).ncard≤d)
    (fromTest toTest:Blocks V→Prop)
    (check:∀S,Partition S→Refines P S→Refines S Q→fromTest S→toTest (keep held S))
    (run : Relation.ReflTransGen (fun S T=>Step G b S T ∧ fromTest T) P Q) :
    Relation.ReflTransGen (fun S T=>Step H (max (b+e) d) S T ∧ toTest T) (keep held P) (keep held Q):=by
  classical
  have bounded {S : Blocks V} (pS:Partition S) (lo:Refines P S) (hi:Refines S Q)
      (old:∀A∈S,redDegree G S A≤b) (A : Finset V) (ha:A∈keep held S) : redDegree H (keep held S) A≤max (b+e) d:=by
    apply staticBound held H G b e d agree _ (permanent S pS lo hi) old A ha
    intro B hB fa
    obtain ⟨C,hC,sub⟩:=hi B hB
    obtain ⟨x,hx⟩:=pS.1 hB
    have fC:free held C:=fun y hy=>(hQ C hC y hy x (sub hx)).trans (fa x hx)
    obtain ⟨Z,cap,edges⟩:=boundary C hC fC
    exact ⟨Z,cap,fun u hu=>edges u (sub hu)⟩
  have travel {A B : Blocks V} (path:Relation.ReflTransGen (fun S T=>Step G b S T ∧ fromTest T) A B) (pA:Partition A) (start:Refines P A) (stop:Refines B Q) :
      Relation.ReflTransGen (fun S T=>Step H (max (b+e) d) S T ∧ toTest T) (keep held A) (keep held B) ∧ Partition B:=by
    induction path with
    | refl=>exact ⟨.refl,pA⟩
    | tail prev last ih=>
      have refine:=mergeRef last.1.1
      obtain ⟨preparedRun,pS⟩:=ih (follows refine stop)
      obtain ⟨a,ha,c,hc,ne,eq⟩:=last.1.1
      have pB:=eq ▸ Lax228581Proofs.Main.isPartitionFamily_merge pS ha hc ne
      refine ⟨?_,pB⟩
      rcases move held pS (earlier held hQ stop) last.1.1 with skip|merge
      · exact skip ▸ preparedRun
      · have lo:=follows (follows start (allRef G b (Relation.ReflTransGen.mono (fun _ _ h=>h.1) _ _ prev))) refine
        exact preparedRun.tail ⟨⟨merge,bounded pB lo stop last.1.2⟩,check _ pB lo stop last.2⟩
  exact (travel run part (fun C h=>⟨C,h,fun _ h=>h⟩) (fun C h=>⟨C,h,fun _ h=>h⟩)).1

theorem lift {P Q : Blocks V} (b e d : ℕ) (part:Partition P) (hQ:uniform held Q)
    (agree:∀x y,held x=none → held y=none → (H.Adj x y ↔ G.Adj x y))
    (boundary : ∀C∈Q,free held C → ∃Z:Finset I,Z.card≤e ∧
      ∀x∈C,∀y i,H.Adj x y → held y=some i → i∈Z)
    (permanent : ∀S,Partition S → Refines P S → Refines S Q → ∀i,
      (mixed H (FrozenSweep.cell held i) (keep held S)).ncard≤d)
    (run : Relation.ReflTransGen (Step G b) P Q) :
    Relation.ReflTransGen (Step H (max (b+e) d)) (keep held P) (keep held Q):=by
  have marked:=liftChecked held H G b e d part hQ agree boundary permanent (fun _=>True) (fun _=>True)
    (fun _ _ _ _ _=>trivial) (Relation.ReflTransGen.mono (fun _ _ h=>⟨h,trivial⟩) _ _ run)
  exact Relation.ReflTransGen.mono (fun _ _ h=>h.1) _ _ marked

private theorem uniqueBlock {S : Blocks V} (part:Partition S) {C D : Finset V} (hc:C∈S) (hd:D∈S) {x:V} (cx:x∈C) (dx:x∈D) : C=D:=by
  by_contra ne
  exact Finset.disjoint_left.mp (part.2.1 hc hd ne) cx dx

theorem stable {P Q S : Blocks V} (pP:Partition P) (pQ:Partition Q) (a:Refines P S) (b:Refines S Q)
    {C : Finset V} (hc:C∈P) (hQ:C∈Q) : C∈S:=by
  obtain ⟨x,hx⟩:=pP.1 hc
  obtain ⟨D,hD,cd⟩:=a C hc
  obtain ⟨E,hE,de⟩:=b D hD
  obtain rfl:=uniqueBlock pQ hE hQ (de (cd hx)) hx
  exact Finset.Subset.antisymm cd de ▸ hD

theorem represents {K : Type} [DecidableEq K] (key : V→K) (ok:uniform held (parts key)) :
    keep held (parts key)=parts (heldLabel held key):=by
  classical
  have split (x : V) (h : held x=none) : bag (heldLabel held key) x=bag key x:=by
    rw [show bag (heldLabel held key) x=FrozenSweep.active held (bag key x) from FrozenSweep.cutActive held key x h]
    ext y;simp only [FrozenSweep.active,Finset.mem_filter,and_iff_left_iff_imp];intro mem
    exact (ok _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)) y mem x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)).trans h
  ext C
  constructor
  · intro mem
    rcases Finset.mem_union.mp mem with live|past
    · obtain ⟨hC,f⟩:=Finset.mem_filter.mp live
      obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hC
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,split x (f x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩))⟩
    · obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp past
      cases eq:held x with
      | none=>simp [eq] at hx
      | some i=>
        refine Finset.mem_image.mpr ⟨x,Finset.mem_univ _,?_⟩
        rw [show bag (heldLabel held key) x=FrozenSweep.cell held i from FrozenSweep.cutHeld held key x eq]
        ext y;simp [bag,FrozenSweep.cell,eq]
  · intro mem
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp mem
    cases eq:held x with
    | none=>
      rw [split x eq]
      have e:=Finset.mem_image_of_mem (bag key) (Finset.mem_univ x)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨e,fun y hy=>(ok _ e y hy x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)).trans eq⟩)
    | some i=>
      rw [show bag (heldLabel held key) x=FrozenSweep.cell held i from FrozenSweep.cutHeld held key x eq]
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [eq]⟩,?_⟩)
      ext y;simp [bag,FrozenSweep.cell,eq]

theorem protectAcross {P Q : Blocks V} (b e d : ℕ) (pP:Partition P) (pQ:Partition Q) (uQ:uniform held Q)
    (agree:∀x y,held x=none → held y=none → (H.Adj x y ↔ G.Adj x y))
    (boundary : ∀C∈P,free held C → ∃Z:Finset I,Z.card≤e ∧
      ∀x∈C,∀y i,H.Adj x y → held y=some i → i∈Z)
    (cells : ∀i,∃M:Finset (Finset V),M.card≤d ∧
      ∀x y,held x=some i → H.Adj x y → ∀C∈keep held P,y∈C → C∈M)
    (retained : ∀x y i,held x=none → held y=some i → H.Adj x y → ∀C∈P,x∈C → C∈Q)
    (run : Relation.ReflTransGen (Step G b) P Q) :
    Relation.ReflTransGen (Step H (max (b+e) d)) (keep held P) (keep held Q):=by
  classical
  have uP:=earlier held uQ (allRef G b run)
  apply lift held H G b e d pP uQ agree _ _ run
  · intro C hC active
    by_cases touch:∃x∈C,∃y i,H.Adj x y ∧ held y=some i
    · obtain ⟨x,hx,y,i,adj,hy⟩:=touch
      obtain ⟨D,hD,dx⟩:=pP.2.2 x
      obtain rfl:=uniqueBlock pQ (retained x y i (active x hx) hy adj D hD dx) hC dx hx
      exact boundary _ hD active
    · exact ⟨∅,Nat.zero_le _,fun x hx y i adj hy=>(touch ⟨x,hx,y,i,adj,hy⟩).elim⟩
  · intro S pS lo hi i
    obtain ⟨M,cap,covers⟩:=cells i
    have sub : mixed H (FrozenSweep.cell held i) (keep held S)⊆(M:Set (Finset V)):=by
      rintro C ⟨now,bad⟩
      obtain ⟨x,hx,y,hy,adj⟩:=ContractionStages.touches H bad
      have own:held x=some i:=(Finset.mem_filter.mp hx).2
      apply covers x y own adj C _ hy
      rcases Finset.mem_union.mp now with active|frozen
      · obtain ⟨hC,freeC⟩:=Finset.mem_filter.mp active
        obtain ⟨D,hD,dy⟩:=pP.2.2 y
        have finalD:=retained y x i (freeC y hy) own adj.symm D hD dy
        have currentD:=stable pP pQ lo hi hD finalD
        obtain rfl:=uniqueBlock pS currentD hC dy hy
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hD,freeC⟩)
      · exact Finset.mem_union_right _ frozen
    exact ((Set.ncard_le_ncard sub).trans_eq (Set.ncard_coe_finset _)).trans cap

theorem protect {P Q : Blocks V} (b e d : ℕ) (pP:Partition P) (pQ:Partition Q) (uQ:uniform held Q)
    (boundary : ∀C∈P,free held C → ∃Z:Finset I,Z.card≤e ∧
      ∀x∈C,∀y i,G.Adj x y → held y=some i → i∈Z)
    (cells : ∀i,∃M:Finset (Finset V),M.card≤d ∧
      ∀x y,held x=some i → G.Adj x y → ∀C∈keep held P,y∈C → C∈M)
    (retained : ∀x y i,held x=none → held y=some i → G.Adj x y → ∀C∈P,x∈C → C∈Q)
    (run : Relation.ReflTransGen (Step G b) P Q) :
    Relation.ReflTransGen (Step G (max (b+e) d)) (keep held P) (keep held Q):=
  protectAcross held G G b e d pP pQ uQ (fun _ _ _ _=>Iff.rfl) boundary cells retained run

end Lax552819Proofs.HoldChain
