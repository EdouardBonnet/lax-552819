import Lax552819Proofs.PrefixRadius.Growth
import Lax552819Proofs.VariableSpine
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.RouteWalk
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork Lax552819.VariableHistory Lax552819.RestorationBalls
open SweepGroups (Site Core Group capPos)
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (labels:Finset (Atom X l)) (pick:X→Fin l)
variable (seen:Finset (Wire c n)) (now:Option (Wire c n)) (k:ℕ)

def localWire (a:Atom X l) (bit:Bool):Wire c n:=if bit then .guard a else .raw a
def marked (e:Wire c n) (j:ℕ):Prop:=e∈seen ∨ now=some e ∧ j<k
instance (e:Wire c n) (j:ℕ):Decidable (marked c seen now k e j):=inferInstanceAs (Decidable (_ ∨ _))
def spine (a:Atom X l) (bit:Bool) (j:ℕ):Core X l v f n d:=.spine a.1 (capPos (m:=m) (position a bit j))
def localPos (a:Atom X l) (bit:Bool) (j:Fin (2*d+3)):Core X l v f n d:=
  if a∈labels ∧ marked c seen now k (localWire c a bit) j.val then spine (m:=m) a bit j.val else .localPath a bit j
def pos (e:Wire c n) (j:Fin (2*d+3)):Group c n d:=match e with
  | .raw a=>.inl (localPos c labels seen now k a false j)
  | .guard a=>.inl (localPos c labels seen now k a true j)
  | _=>.inr (e,j)
def crossing (a:Atom X l) (b:Bool) (k:ℕ):Core X l v f n d×Core X l v f n d:=
  (spine (m:=m) a b (k-1),.localPath a b (LocalSupport.clamp (2*d+2) k))
def cut:Option (Core X l v f n d×Core X l v f n d):=match now with
  | some (.raw a)=>some (crossing (m:=m) a false k)
  | some (.guard a)=>some (crossing (m:=m) a true k)
  | _=>none
local notation "slice" => cut (d:=d) c now k
local notation "atWire" => pos (d:=d) c labels seen now k

theorem cross (a:Atom X l) (b:Bool) (i j:Fin (2*d+3)) (before:marked c seen now k (localWire c a b) i.val)
    (after:¬marked c seen now k (localWire c a b) j.val) (near:RoutedPaths.near i.val j.val):
    LocalSupport.Allows c pick slice (spine (m:=m) a b i.val) (.localPath a b j):=by
  rcases before with completed|⟨working,lo⟩
  · exact (after (.inl completed)).elim
  have upper:k≤j.val:=by by_contra! bad;exact after (.inr ⟨working,bad⟩)
  have orders:=near.2
  have prev:i.val=k-1:=by omega
  have here:j.val=k:=by omega
  have same:LocalSupport.clamp (2*d+2) k=j:=Fin.ext (by simp only [LocalSupport.clamp,←here];have h:=j.isLt;omega)
  apply LocalSupport.thruCut c pick slice
  · cases b <;> simp only [working,localWire,cut,crossing,prev,same,Bool.false_eq_true,if_false,if_true]
  · exact fun h=>h
  · exact fun h=>h

theorem localStep (a:Atom X l) (b:Bool) (i j:Fin (2*d+3)) (near:RoutedPaths.near i.val j.val):
    LocalSupport.Allows c pick slice (localPos c labels seen now k a b i) (localPos c labels seen now k a b j):=by
  by_cases used:a∈labels
  · by_cases left:marked c seen now k (localWire c a b) i.val <;> by_cases right:marked c seen now k (localWire c a b) j.val <;>
      simp only [localPos,used,left,right,true_and,if_true,if_false]
    · exact LocalSupport.followsLine c pick slice (CoreLine.spines a.1 _ _ (SharpCore.zig a b _ _ near))
    · exact cross c pick seen now k a b i j left right near
    · exact LocalSupport.symmetry c pick slice (cross c pick seen now k a b j i right left ⟨near.2,near.1⟩)
    · exact LocalSupport.localStep c pick slice a b i j near
  · simpa only [localPos,used,false_and,if_false] using LocalSupport.localStep c pick slice a b i j near

abbrev Allows (a b:Group c n d):=a=b ∨ edge (LocalSupport.graph c pick slice) (ReadyShape.src c ix) (ReadyShape.dst c ix) a b
theorem fromCore {a b:Core X l v f n d} (h:LocalSupport.Allows c pick slice a b):Allows c ix pick now k (.inl a) (.inl b):=
  h.elim (fun eq=>.inl (congrArg Sum.inl eq)) (fun step=>.inr step)
theorem symm {a b:Group c n d} (h:Allows c ix pick now k a b):Allows c ix pick now k b a:=by
  rcases h with eq|e
  · exact .inl eq.symm
  · right;cases a with
    | inl a=>cases b with | inl b=>exact SimpleGraph.Adj.symm e | inr=>exact e
    | inr a=>cases b with | inl=>exact e | inr b=>exact ⟨e.1.symm,e.2.2,e.2.1⟩
theorem wireStep (e:Wire c n) (i j:Fin (2*d+3)) (near:RoutedPaths.near i.val j.val):
    Allows c ix pick now k (atWire e i) (atWire e j):=by
  cases e with
  | guard a|raw a=>exact fromCore c ix pick now k (localStep c labels pick seen now k a _ i j near)
  | _=>exact .inr ⟨rfl,near⟩

theorem atStart (old:VariableSpine.Previously c labels pick seen) (e:Wire c n):
    Allows c ix pick now k (.inl (SweepGroups.nearName labels ((plan c ix).start e))) (atWire e 0):=by
  cases e with
  | raw a=>
    by_cases active:a∈labels
    · by_cases done:marked c seen now k (Routes.raw a) 0
      · simpa [pos,localPos,localWire,active,done,plan,start,SweepGroups.nearName,spine,position] using
          fromCore c ix pick now k (LocalSupport.followsLine c pick slice (CoreLine.root (m:=m) (d:=d) a.1))
      · have chosen:a.2=pick a.1:=by by_contra neq;exact done (.inl (old a active neq).1)
        obtain ⟨x,b⟩:=a;obtain rfl:b=pick x:=chosen
        simpa [pos,localPos,localWire,active,done,plan,start,SweepGroups.nearName] using fromCore c ix pick now k (LocalSupport.rawHub c pick slice x)
    · simpa [pos,localPos,active,plan,start,SweepGroups.nearName] using fromCore c ix pick now k (LocalSupport.rawStart c pick slice a)
  | guard a=>
    by_cases done:a∈labels ∧ marked c seen now k (Routes.guard a) 0
    · simpa [pos,localPos,localWire,done,plan,start,SweepGroups.nearName,spine,position] using
        fromCore c ix pick now k (LocalSupport.followsLine c pick slice (CoreLine.entry (m:=m) (d:=d) a))
    · simpa [pos,localPos,localWire,done,plan,start,SweepGroups.nearName] using fromCore c ix pick now k (LocalSupport.guardStart c pick slice a)
  | _=>exact .inr (.inl ⟨rfl,rfl⟩)

theorem atEnd (room:2*l≤2*d+2) (old:VariableSpine.Previously c labels pick seen) (e:Wire c n):
    Allows c ix pick now k (atWire e (Fin.last (2*d+2))) (.inl (SweepGroups.sink c labels ((plan c ix).stop e))):=by
  cases e with
  | raw a=>
    have reach:far a false≤2*d+2:=by have z:=a.2.isLt;simp [far];omega
    by_cases done:a∈labels ∧ marked c seen now k (Routes.raw a) (2*d+2)
    · simpa [pos,localPos,localWire,done,plan,SweepGroups.sink,SweepGroups.nearName,spine,position,Nat.min_eq_left reach] using
        fromCore c ix pick now k (LocalSupport.followsLine c pick slice (CoreLine.copy (m:=m) (d:=d) a))
    · simpa [pos,localPos,localWire,done,plan,SweepGroups.sink,SweepGroups.nearName] using fromCore c ix pick now k (LocalSupport.rawEnd c pick slice a)
  | guard a=>
    by_cases active:a∈labels
    · by_cases done:marked c seen now k (Routes.guard a) (2*d+2)
      · have reach:far a true≤2*d+2:=by have z:=a.2.isLt;simp [far];omega
        simpa [pos,localPos,localWire,active,done,plan,SweepGroups.sink,SweepGroups.guardName,spine,position,Nat.sub_eq_zero_of_le reach] using
          symm c ix pick now k (fromCore c ix pick now k (LocalSupport.followsLine c pick slice (CoreLine.root (m:=m) (d:=d) a.1)))
      · have chosen:a.2=pick a.1:=by by_contra neq;exact done (.inl (old a active neq).2)
        obtain ⟨x,b⟩:=a;obtain rfl:b=pick x:=chosen
        simpa [pos,localPos,localWire,active,done,plan,SweepGroups.sink,SweepGroups.guardName] using fromCore c ix pick now k (LocalSupport.guardHub c pick slice x)
    · simpa [pos,localPos,active,plan,SweepGroups.sink,SweepGroups.guardName] using fromCore c ix pick now k (LocalSupport.guardEnd c pick slice a)
  | _=>exact .inr (.inr ⟨rfl,rfl⟩)

end Lax552819Proofs.RouteWalk
