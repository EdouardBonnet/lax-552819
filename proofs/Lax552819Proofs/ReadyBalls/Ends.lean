import Lax552819Proofs.ReadyBalls.Shape
import Lax552819Proofs.ReadyBalls.Line
import Lax552819Proofs.FormulaFan

namespace Lax552819Proofs.ReadyEnds
open Lax552819 PortProgram PortPhysical PortPaths PortIncidence PortParents RestorationBalls
open SweepGroups (Site Core Group)
open ReadyShape
open scoped Classical
variable {X:Type} {m l v f n d:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n)

noncomputable def starts:Core X l v f n d→Finset (Wire c n)
  | .signal s=>Finset.univ.filter (fun e=>(plan c ix).start e=s)
  | _=>∅
noncomputable def stops (s:Sink (SignalName X l v f n) X (Gate c) m l):Finset (Wire c n):=
  Finset.univ.filter (fun e=>(plan c ix).stop e=s)
noncomputable def ordinary:Core X l v f n d→Finset (Wire c n)
  | .signal s=>stops c ix (.full s)
  | .guard a=>stops c ix (.guard a.1 a.2)
  | _=>∅
noncomputable def ends (a:Core X l v f n d):Finset (Wire c n×Fin (2*d+3)):=
  ((starts c ix a).image (fun e=>(e,0))) ∪ ((ordinary c ix a).image (fun e=>(e,Fin.last (2*d+2))))
theorem startSize (tree:TreeEdges c) (a:Core X l v f n d):(starts c ix a).card≤2:=by
  cases a with
  | signal s=>exact Lax552819.PortParents.starts_bound c ix tree s
  | _=>simp [starts]
theorem stopSize (a:Core X l v f n d):(ordinary c ix a).card≤2:=by
  cases a with
  | signal s|guard s=>exact Lax552819.PortParents.stops_bound c ix _
  | _=>simp [ordinary]
theorem few (tree:TreeEdges c) (a:Core X l v f n d):(ends c ix a).card≤4:=
  (Finset.card_union_le ..).trans (Nat.add_le_add (Finset.card_image_le.trans (startSize c ix tree a)) (Finset.card_image_le.trans (stopSize c ix a)))
theorem front (a:Core X l v f n d) (e:Wire c n) (eq:a=src c ix e):e∈starts c ix a:=by
  rw [eq];exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
theorem back (a:Core X l v f n d) (e:Wire c n) (no:¬SweepGroups.major c a) (eq:a=dst c ix e):
    e∈ordinary c ix a:=by
  subst a
  cases val:(plan c ix).stop e with
  | full s=>simpa only [dst,val,ordinary,stops,Finset.mem_filter,Finset.mem_univ,true_and] using val
  | guard x b=>simpa only [dst,val,ordinary,stops,Finset.mem_filter,Finset.mem_univ,true_and] using val
  | pin g i=>exact (no (by simp only [dst,val,SweepGroups.major];exact ⟨g,rfl⟩)).elim
theorem endpoints (a:Core X l v f n d) (e:Wire c n) (j:Fin (2*d+3)) (no:¬SweepGroups.major c a)
    (adj:(a=src c ix e ∧ j.val=0) ∨ (a=dst c ix e ∧ j.val+1=2*d+3)):(e,j)∈ends c ix a:=by
  rcases adj with ⟨eq,z⟩|⟨eq,z⟩
  · obtain rfl:j=0:=Fin.ext z;exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (front c ix a e eq))
  · obtain rfl:j=Fin.last (2*d+2):=Fin.ext (by change j.val=2*d+2;omega)
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (back c ix a e no eq))

noncomputable def gate:Core X l v f n d→Option (Gate c)
  | .signal (.expr j)=>Lax552819Proofs.FinishSignals.gateAt c j
  | _=>none
noncomputable def finished (a:Core X l v f n d):Finset (Wire c n):=match gate c a with
  | some g=>Lax552819.FormulaFan.children c g
  | none=>∅
noncomputable def extra (a:Core X l v f n d):Finset (Group c n d):=insert (.inl a) ((starts c ix a).image (fun e=>.inr (e,0)))
theorem node (a:Core X l v f n d) (yes:SweepGroups.major c a):∃g:Gate c,a=.signal (.expr g.val.1):=by
  cases a with
  | signal s=>cases s with
    | expr j=>obtain ⟨g,rfl⟩:=yes;exact ⟨g,rfl⟩
    | _=>contradiction
  | _=>contradiction

theorem atNode (a:Core X l v f n d) (yes:SweepGroups.major c a) (e:Wire c n) (mem:e∈finished c a):dst c ix e=a:=by
  obtain ⟨g,rfl⟩:=node c a yes
  simp only [finished,gate,Lax552819Proofs.FinishSignals.ownGate,Lax552819.FormulaFan.children] at mem
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp mem
  rfl

theorem counts (tree:TreeEdges c) (a:Core X l v f n d) (yes:SweepGroups.major c a):
    (finished c a).card≤m ∧ (extra c ix a).card≤3:=by
  refine ⟨?_,(Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_image_le.trans (startSize c ix tree a)) 1)⟩
  obtain ⟨g,rfl⟩:=node c a yes
  simpa only [finished,gate,Lax552819Proofs.FinishSignals.ownGate] using FormulaFan.childCount (n:=n) c g

theorem arms (K:SimpleGraph (Group c n d)) (cover:∀a b,K.Adj a b→edge CoreLine.graph (src c ix) (dst c ix) a b)
    (a:Core X l v f n d) (yes:SweepGroups.major c a) (z:Group c n d)
    (hit:z=.inl a ∨ K.Adj (.inl a) z):
    (∃e∈finished c a,z=.inr (e,Fin.last (2*d+2))) ∨ z∈extra c ix a:=by
  rcases hit with rfl|ed
  · exact .inr (Finset.mem_insert_self ..)
  have support:=cover _ _ ed
  cases z with
  | inl b=>exact False.elim (CoreLine.isolated yes b support)
  | inr pos=>
    obtain ⟨e,j⟩:=pos
    rcases support with ⟨s,start⟩|⟨t,stop⟩
    · obtain rfl:j=0:=Fin.ext start
      exact .inr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (front c ix a e s)))
    · obtain rfl:j=Fin.last (2*d+2):=Fin.ext (by change j.val=2*d+2;omega)
      obtain ⟨g,rfl⟩:=node c a yes
      refine .inl ⟨e,?_,rfl⟩
      cases v:(plan c ix).stop e with
      | guard x b=>simp [dst,v] at t
      | full s=>
        have h:SignalName.expr g.val.1=s:=by apply Site.signal.inj;simpa only [dst,v] using t
        exact (FormulaFan.nodeReceives c ix g e (h.symm ▸ v)).elim
      | pin h i=>
        have hsame:g=h:=SweepGroups.sameGate c (SignalName.expr.inj (Site.signal.inj (by simpa only [dst,v] using t)))
        subst h
        have same:=FormulaFan.pinWire c ix e g i v
        simpa only [same,finished,gate,Lax552819Proofs.FinishSignals.ownGate] using FormulaFan.child_mem (n:=n) c g i
end Lax552819Proofs.ReadyEnds
