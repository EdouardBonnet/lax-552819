import Lax552819Proofs.PrefixRadius.Map
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.RouteEdges
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork
open Lax552819.VariableHistory Lax552819.PortWindows Lax552819.WireBanks Lax552819.RestorationBalls
open SweepGroups (Core Site Group capPos)
open RouteWalk (Allows)
open RouteMap (link)
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (labels:Finset (Atom X l)) (wires seen:Finset (Wire c n)) (now:Option (Wire c n)) (time:ℕ) (pick:X→Fin l)
local notation "W" => system (net (plan c ix) hm d) q
local notation "place" => RoutePaint.place (q:=q) c ix hm labels wires seen now time
theorem inputHit (done:Prepared c labels wires) (old:VariableSpine.Previously c labels pick seen) (k:Link (Wire c n) (Gate c) d) (i:Fin m) (z:Fin q):
    Allows c ix pick now time (link c labels seen now time k) (place (.port (.signal ((net (plan c ix) hm d).input k i)) z)):=by
  cases k with
  | enter e=>
    change Allows _ _ _ _ _ _ (place (.port (.signal (.full _ i)) z))
    rw [RouteMap.full (d:=d) c ix hm labels wires seen now time _ i z];exact RouteWalk.symm c ix pick now time (RouteWalk.atStart c ix labels pick seen now time old e)
  | next e j=>
    change Allows _ _ _ _ _ _ (place (.port (.signal (.relay e j.castSucc i)) z))
    rw [RouteMap.row c ix hm labels wires seen now time done];apply RouteWalk.wireStep c ix labels pick seen now time;dsimp [link,SharpCore.linkIx,SharpCore.rowIx,RoutedPaths.near];omega
  | leave e=>
    change Allows _ _ _ _ _ _ (place (.port (.signal (.relay e (Fin.last d) i)) z))
    rw [RouteMap.row c ix hm labels wires seen now time done];apply RouteWalk.wireStep c ix labels pick seen now time;dsimp [SharpCore.rowIx,RoutedPaths.near];omega
  | formula j=>exact .inl rfl

theorem targetHit (done:Prepared c labels wires) (old:VariableSpine.Previously c labels pick seen) (room:2*l≤2*d+2) (k:Link (Wire c n) (Gate c) d)
    (i:Fin ((net (plan c ix) hm d).arity k)) (z:Fin q):
    Allows c ix pick now time (link c labels seen now time k) (place (.port (.signal ((net (plan c ix) hm d).target k i)) z)):=by
  cases k with
  | enter e=>
    change Fin m at i
    change Allows _ _ _ _ _ _ (place (.port (.signal (.relay e 0 i)) z))
    rw [RouteMap.row c ix hm labels wires seen now time done]
    exact RouteWalk.wireStep c ix labels pick seen now time e 0 (SharpCore.rowIx (0:Fin (d+1))) (by simp [RoutedPaths.near,SharpCore.rowIx])
  | next e j=>
    change Fin m at i
    change Allows _ _ _ _ _ _ (place (.port (.signal (.relay e j.succ i)) z))
    rw [RouteMap.row c ix hm labels wires seen now time done];apply RouteWalk.wireStep c ix labels pick seen now time;dsimp [SharpCore.linkIx,SharpCore.rowIx,RoutedPaths.near];omega
  | leave e=>
    change Fin (slots ((plan c ix).stop e)) at i
    change Allows _ _ _ _ _ _ (place (.port (.signal (terminal d ((plan c ix).stop e) i)) z))
    rw [RouteMap.target (d:=d) c ix hm labels wires seen now time];exact RouteWalk.atEnd c ix labels pick seen now time room old e
  | formula j=>exact .inl rfl

theorem crossEdge (done:Prepared c labels wires) (old:VariableSpine.Previously c labels pick seen) (room:2*l≤2*d+2) (family:F c n d) (j:Fin q) (w:Bits m) (p:P c n d) (z:Fin ((W).size p))
    (active:∀x b k,family=.raw x b k→(x,b)∈labels)
    (h:(BankNetwork.graph W q).Adj (.bank family j w) (.port p z)):Allows c ix pick now time (place (.bank family j w)) (place (.port p z)):=by
  cases family with
  | ordinary k b=>
    rw [RouteMap.bank c ix hm labels wires seen now time done]
    obtain ⟨name,rfl,ends⟩:=WireBanks.fromPort (plan c ix) hm h.symm
    rcases ends with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact inputHit c ix hm labels wires seen now time pick done old k i z
    · exact targetHit c ix hm labels wires seen now time pick done old room k i z
  | raw x b g=>
    have arrived:((x,b):Atom X l)∈labels:=active x b g rfl
    rw [RouteMap.raw c ix hm labels wires seen now time]
    rcases VariableEnds.rawEnds c ix hm h.symm with ⟨i,rfl⟩|⟨i,rfl⟩|rfl
    · exact .inl rfl
    · left
      exact (RouteMap.full (d:=d) c ix hm labels wires seen now time (.raw (x,b)) i z).trans (by simp [SweepGroups.nearName,arrived]) |>.symm
    · left
      exact (RouteMap.guard (d:=d) c ix hm labels wires seen now time x b z).trans (by simp [SweepGroups.guardName,arrived]) |>.symm

end Lax552819Proofs.RouteEdges
