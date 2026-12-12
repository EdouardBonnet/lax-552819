import Lax552819Proofs.SweepTrace.Map
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.SweepEdges
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork
open Lax552819.VariableHistory Lax552819.PortWindows Lax552819.WireBanks Lax552819.RestorationBalls
open SweepGroups (Core Site Group capPos)
open ReadyShape (src dst)
open SweepMap (wire link)
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n)) (pick:X→Fin l)
local notation "W" => system (net (plan c ix) hm d) q
local notation "near" => Lax552819.VariableSpine.nextLabels past pick
local notation "place" => SweepCells.place (q:=q) c ix hm past wires pick
abbrev Allowed (u v:Group c n d):=u=v ∨ edge (LocalSupport.graph c pick none) (src c ix) (dst c ix) u v

theorem core {a b:Core X l v f n d} (h:LocalSupport.Allows c pick none a b):Allowed c ix pick (.inl a) (.inl b):=
  h.elim (fun eq=>.inl (congrArg Sum.inl eq)) (fun step=>.inr step)
theorem symm {a b:Group c n d} (h:Allowed c ix pick a b):Allowed c ix pick b a:=by
  rcases h with eq|e
  · exact .inl eq.symm
  · right;cases a with
    | inl a=>cases b with | inl b=>exact SimpleGraph.Adj.symm e | inr=>exact e
    | inr a=>cases b with | inl=>exact e | inr b=>exact ⟨e.1.symm,e.2.2,e.2.1⟩

theorem wireStep (e:Wire c n) (i j:Fin (2*d+3)) (walk:RoutedPaths.near i.val j.val):
    Allowed c ix pick (wire c past e i) (wire c past e j):=by
  cases e with
  | raw a|guard a=>
    by_cases old:a∈past
    · simp only [wire,if_pos old]
      exact core c ix pick (LocalSupport.followsLine c pick none (CoreLine.spines a.1 _ _ (SharpCore.zig a _ _ _ walk)))
    · simp only [wire,if_neg old];exact core c ix pick (LocalSupport.localStep c pick none a _ i j walk)
  | _=>exact .inr ⟨rfl,walk⟩

theorem startStep (e:Wire c n):
    Allowed c ix pick (.inl (SweepGroups.nearName near ((plan c ix).start e))) (wire (d:=d) c past e 0):=by
  cases e with
  | raw a=>
    by_cases old:a∈past
    · have seen:a∈near:=Finset.mem_union_left _ old
      simp only [plan,start,SweepGroups.nearName,wire,if_pos seen,if_pos old,position,Bool.false_eq_true,if_false,Nat.min_zero]
      exact core c ix pick (LocalSupport.followsLine c pick none (CoreLine.root (m:=m) a.1))
    · by_cases chosen:a∈near
      · obtain ⟨x,b⟩:=a
        obtain rfl:b=pick x:=SweepSlots.fresh past pick _ old chosen
        simp only [plan,start,SweepGroups.nearName,wire,if_pos chosen,if_neg old]
        exact core c ix pick (LocalSupport.rawHub c pick none x)
      · simp only [plan,start,SweepGroups.nearName,wire,if_neg chosen,if_neg old]
        exact core c ix pick (LocalSupport.rawStart c pick none a)
  | guard a=>
    by_cases old:a∈past
    · simp only [plan,start,SweepGroups.nearName,wire,if_pos old,position,if_true,Fin.val_zero,Nat.sub_zero]
      exact core c ix pick (LocalSupport.followsLine c pick none (CoreLine.entry (m:=m) a))
    · simp only [plan,start,SweepGroups.nearName,wire,if_neg old]
      exact core c ix pick (LocalSupport.guardStart c pick none a)
  | _=>exact .inr (.inl ⟨rfl,rfl⟩)

theorem endStep (room:2*l≤2*d+2) (e:Wire c n):
    Allowed c ix pick (wire (d:=d) c past e (Fin.last (2*d+2))) (.inl (SweepGroups.sink c near ((plan c ix).stop e))):=by
  cases e with
  | raw a=>
    by_cases old:a∈past
    · have reached:far a false≤2*d+2:=by have h:=a.2.isLt;simp [far] <;> omega
      simp [plan,wire,old,position,Nat.min_eq_left reached,SweepGroups.sink,SweepGroups.nearName]
      exact core c ix pick (LocalSupport.followsLine c pick none (CoreLine.copy (m:=m) a))
    · simp only [plan,wire,if_neg old,SweepGroups.sink,SweepGroups.nearName]
      exact core c ix pick (LocalSupport.rawEnd c pick none a)
  | guard a=>
    by_cases old:a∈past
    · have seen:a∈near:=Finset.mem_union_left _ old
      have reached:far a true≤2*d+2:=by have h:=a.2.isLt;simp [far] <;> omega
      simp [plan,wire,old,position,Nat.sub_eq_zero_of_le reached,SweepGroups.sink,SweepGroups.guardName,seen]
      exact symm c ix pick (core c ix pick (LocalSupport.followsLine c pick none (CoreLine.root (m:=m) a.1)))
    · by_cases chosen:a∈near
      · obtain ⟨x,b⟩:=a
        obtain rfl:b=pick x:=SweepSlots.fresh past pick _ old chosen
        simp only [plan,wire,if_neg old,SweepGroups.sink,SweepGroups.guardName,if_pos chosen]
        exact core c ix pick (LocalSupport.guardHub c pick none x)
      · simp only [plan,wire,if_neg old,SweepGroups.sink,SweepGroups.guardName,Prod.mk.eta,if_neg chosen]
        exact core c ix pick (LocalSupport.guardEnd c pick none a)
  | _=>exact .inr (.inr ⟨rfl,rfl⟩)

theorem inputHit (done:Prepared c past wires) (k:Link (Wire c n) (Gate c) d) (i:Fin m) (z:Fin q):
    Allowed c ix pick (link c past k) (place (.port (.signal ((net (plan c ix) hm d).input k i)) z)):=by
  cases k with
  | enter e=>
    change Allowed _ _ _ _ (place (.port (.signal (.full _ i)) z))
    rw [SweepMap.full (d:=d) c ix hm past wires pick _ i z];exact symm c ix pick (startStep c ix past pick e)
  | next e j=>
    change Allowed _ _ _ _ (place (.port (.signal (.relay e j.castSucc i)) z))
    rw [SweepMap.row c ix hm past wires pick done];apply wireStep c ix past pick;dsimp [link,SharpCore.linkIx,SharpCore.rowIx,RoutedPaths.near];omega
  | leave e=>
    change Allowed _ _ _ _ (place (.port (.signal (.relay e (Fin.last d) i)) z))
    rw [SweepMap.row c ix hm past wires pick done];apply wireStep c ix past pick;dsimp [SharpCore.rowIx,RoutedPaths.near];omega
  | formula j=>exact .inl rfl

theorem targetHit (done:Prepared c past wires) (room:2*l≤2*d+2) (k:Link (Wire c n) (Gate c) d)
    (i:Fin ((net (plan c ix) hm d).arity k)) (z:Fin q):
    Allowed c ix pick (link c past k) (place (.port (.signal ((net (plan c ix) hm d).target k i)) z)):=by
  cases k with
  | enter e=>
    change Fin m at i
    change Allowed _ _ _ _ (place (.port (.signal (.relay e 0 i)) z))
    rw [SweepMap.row c ix hm past wires pick done]
    exact wireStep c ix past pick e 0 (SharpCore.rowIx (0:Fin (d+1))) (by simp [RoutedPaths.near,SharpCore.rowIx])
  | next e j=>
    change Fin m at i
    change Allowed _ _ _ _ (place (.port (.signal (.relay e j.succ i)) z))
    rw [SweepMap.row c ix hm past wires pick done];apply wireStep c ix past pick;dsimp [SharpCore.linkIx,SharpCore.rowIx,RoutedPaths.near];omega
  | leave e=>
    change Fin (slots ((plan c ix).stop e)) at i
    change Allowed _ _ _ _ (place (.port (.signal (terminal d ((plan c ix).stop e) i)) z))
    rw [SweepMap.target (d:=d) c ix hm past wires pick];exact endStep c ix past pick room e
  | formula j=>exact .inl rfl

theorem crossEdge (done:Prepared c past wires) (room:2*l≤2*d+2) (family:F c n d) (j:Fin q) (w:Bits m) (p:P c n d) (z:Fin ((W).size p))
    (active:∀x b k,family=.raw x b k→(x,b)∈near)
    (h:(BankNetwork.graph W q).Adj (.bank family j w) (.port p z)):Allowed c ix pick (place (.bank family j w)) (place (.port p z)):=by
  cases family with
  | ordinary k b=>
    rw [SweepMap.bank c ix hm past wires pick done]
    obtain ⟨name,rfl,ends⟩:=WireBanks.fromPort (plan c ix) hm h.symm
    rcases ends with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact inputHit c ix hm past wires pick done k i z
    · exact targetHit c ix hm past wires pick done room k i z
  | raw x b g=>
    have seen:((x,b):Atom X l)∈near:=active x b g rfl
    rw [SweepMap.raw c ix hm past wires pick]
    rcases VariableEnds.rawEnds c ix hm h.symm with ⟨i,rfl⟩|⟨i,rfl⟩|rfl
    · exact .inl rfl
    · left
      exact (SweepMap.full (d:=d) c ix hm past wires pick (.raw (x,b)) i z).trans (by simp [SweepGroups.nearName,seen]) |>.symm
    · left
      exact (SweepMap.guard (d:=d) c ix hm past wires pick x b z).trans (by simp [SweepGroups.guardName,seen]) |>.symm

end Lax552819Proofs.SweepEdges
