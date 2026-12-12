import Lax552819Proofs.ReadyBalls.Line
import Lax552819Proofs.ReadyBalls.Ends

namespace Lax552819Proofs.LocalSupport
open Lax552819 PortProgram PortPhysical PortPaths PortIncidence RestorationBalls Lax552819.VariableHistory
open SweepGroups (Site Core Group capPos)
open scoped Classical
variable {X:Type} {m l v f n d:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (pick:X→Fin l)
abbrev Node:=Core X l v f n d

def clamp (h j:ℕ):Fin (h+1):=⟨min j h,by omega⟩
noncomputable def lineNeighbors (a:Atom X l) (b:Bool) (j:Fin (2*d+3)):Finset (Core X l v f n d):=
  (Finset.Icc (j.val-1) (j.val+1)).image (fun t=>.localPath a b (clamp (2*d+2) t))
def ends (a:Atom X l) (b:Bool):Finset (Core X l v f n d):=if b then
    {.hub a.1,.guard a,.signal (.entry a)}
  else {.hub a.1,.signal (.raw a),.signal (.copy a 0)}
noncomputable def paths : Core X l v f n d→Finset (Core X l v f n d)
  | .localPath a b j=>lineNeighbors a b j∪ends a b
  | .hub x=>{.localPath (x,pick x) false 0,.localPath (x,pick x) true (Fin.last (2*d+2))}
  | .guard a=>{.localPath a true (Fin.last (2*d+2))}
  | .signal (.entry a)=>{.localPath a true 0}
  | .signal (.raw a)=>{.localPath a false 0}
  | .signal (.copy a t)=>if t.val=0 then {.localPath a false (Fin.last (2*d+2))} else ∅
  | _=>∅

variable (cut:Option (Core X l v f n d×Core X l v f n d))
def bridge (s:Core X l v f n d):Finset (Core X l v f n d):=match cut with
  | none=>∅
  | some (a,b)=>if s=a then {b} else if s=b then {a} else ∅

noncomputable def neighbors (s:Core X l v f n d):Finset (Core X l v f n d):=
  (CoreLine.neighbors s∪paths pick s)∪bridge cut s
noncomputable def graph:SimpleGraph (Core X l v f n d) where
  Adj a b:=a≠b ∧ ¬SweepGroups.major c a ∧ ¬SweepGroups.major c b ∧ b∈neighbors pick cut a ∧ a∈neighbors pick cut b
  symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.2,h.2.2.2.1⟩⟩
  loopless:=⟨fun _ h=>h.1 rfl⟩

theorem small (s:Core X l v f n d):(neighbors pick cut s).card≤19:=by
  have capCut:(bridge cut s).card≤1:=by unfold bridge;split <;> first | simp | (split_ifs <;> simp)
  have one (a:Atom X l) (b:Bool):(ends (v:=v) (f:=f) (n:=n) (d:=d) a b).card≤3:=by
    cases b <;> exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right ((Finset.card_insert_le ..).trans (by simp)) _)
  have capPath:(paths pick s).card≤6:=by
    cases s with
    | localPath a b j=>
      have cnt:(Finset.Icc (j.val-1) (j.val+1)).card≤3:=by rw [Nat.card_Icc];omega
      exact (Finset.card_union_le ..).trans (Nat.add_le_add (Finset.card_image_le.trans cnt) (one a b))
    | signal t=>cases t <;> simp [paths] <;> split_ifs <;> simp
    | hub x=>exact (Finset.card_insert_le ..).trans (by simp)
    | _=>simp [paths]
  exact (Finset.card_union_le ..).trans (Nat.add_le_add ((Finset.card_union_le ..).trans (Nat.add_le_add (CoreLine.small s) capPath)) capCut)

theorem isolated {a:Core X l v f n d} (yes:SweepGroups.major c a) (b):¬(graph c pick cut).Adj a b:=fun e=>e.2.1 yes
theorem contains {a b:Core X l v f n d} (e:(graph c pick cut).Adj a b):b∈neighbors pick cut a:=e.2.2.2.1

abbrev Allows (a b:Core X l v f n d):=a=b ∨ (graph c pick cut).Adj a b
theorem symmetry {a b:Core X l v f n d} (e:Allows c pick cut a b):Allows c pick cut b a:=e.elim (fun h=>.inl h.symm) (fun h=>.inr h.symm)
theorem followsLine {a b:Core X l v f n d} (line:CoreLine.line a b):Allows c pick cut a b:=by
  rcases CoreLine.allowed line with same|edge
  · exact .inl same
  · exact .inr ⟨edge.1,fun y=>CoreLine.isolated y b edge,fun y=>CoreLine.isolated y a edge.symm,
      Finset.mem_union_left _ (Finset.mem_union_left _ (CoreLine.contains edge)),Finset.mem_union_left _ (Finset.mem_union_left _ (CoreLine.contains edge.symm))⟩
theorem path {a b:Core X l v f n d} (A:¬SweepGroups.major c a) (B:¬SweepGroups.major c b)
    (left:b∈paths pick a) (right:a∈paths pick b):Allows c pick cut a b:=by
  by_cases h:a=b
  · exact .inl h
  · exact .inr ⟨h,A,B,Finset.mem_union_left _ (Finset.mem_union_right _ left),Finset.mem_union_left _ (Finset.mem_union_right _ right)⟩
theorem thruCut {a b:Core X l v f n d} (atCut:cut=some (a,b)) (A:¬SweepGroups.major c a) (B:¬SweepGroups.major c b):Allows c pick cut a b:=by
  by_cases h:a=b
  · exact .inl h
  · refine .inr ⟨h,A,B,Finset.mem_union_right _ ?_,Finset.mem_union_right _ ?_⟩ <;> simp [bridge,atCut,h,Ne.symm h]

theorem localStep (a:Atom X l) (bit:Bool) (i j:Fin (2*d+3)) (le:RoutedPaths.near i.val j.val):
    Allows c pick cut (.localPath a bit i) (.localPath a bit j):=by
  have reach (i j:Fin (2*d+3)) (w:RoutedPaths.near i.val j.val):Site.localPath (S:=SignalName X l v f n) a bit j∈lineNeighbors a bit i:=by
    change _∈Finset.image _ _
    apply Finset.mem_image.mpr
    refine ⟨j.val,Finset.mem_Icc.mpr ⟨by dsimp [RoutedPaths.near] at w;omega,w.2⟩,?_⟩
    have equal:clamp (2*d+2) j.val=j:=Fin.ext (Nat.min_eq_left (by have b:=j.isLt;omega))
    rw [equal]
  apply path c pick cut
  · exact fun z=>z
  · exact fun z=>z
  · exact Finset.mem_union_left _ (reach i j le)
  · exact Finset.mem_union_left _ (reach j i ⟨le.2,le.1⟩)

theorem rawStart (a:Atom X l):Allows c pick cut (.signal (.raw a)) (.localPath a false 0):=by
  apply path c pick cut <;> simp [SweepGroups.major,paths,ends]
theorem rawEnd (a:Atom X l):Allows c pick cut (.localPath a false (Fin.last (2*d+2))) (.signal (.copy a 0)):=by
  apply path c pick cut <;> simp [SweepGroups.major,paths,ends]
theorem guardStart (a:Atom X l):Allows c pick cut (.signal (.entry a)) (.localPath a true 0):=by
  apply path c pick cut <;> simp [SweepGroups.major,paths,ends]
theorem guardEnd (a:Atom X l):Allows c pick cut (.localPath a true (Fin.last (2*d+2))) (.guard a):=by
  apply path c pick cut <;> simp [SweepGroups.major,paths,ends]
theorem rawHub (x:X):Allows c pick cut (.hub x) (.localPath (x,pick x) false 0):=by
  apply path c pick cut <;> simp [SweepGroups.major,paths,ends]
theorem guardHub (x:X):Allows c pick cut (.localPath (x,pick x) true (Fin.last (2*d+2))) (.hub x):=by
  apply path c pick cut <;> simp [SweepGroups.major,paths,ends]
end Lax552819Proofs.LocalSupport
