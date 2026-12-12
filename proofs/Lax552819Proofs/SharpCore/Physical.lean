import Lax552819Proofs.SharpCore.Edges
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.SharpCore
open Lax552819 PortProgram PortPhysical PortPaths PortEvents BankModel BankNetwork GridStrips ContractionStages Lax228581.TwinWidth
open Lax552819.VariableHistory Lax552819.FinishSignals Lax552819.RoutedPaths Lax552819.BandwidthPaths
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)

variable (space:2*Lax552819.PortCore.length X l v f n m≤2*d+2)
local notation "chart" => tag (d:=d) c ∘ label (q:=q) c ix hm
local notation "R" => pathMap (d:=d) c ix space
theorem inputHit (k:Link (Wire c n) (Gate c) d) (i:Fin m) (z:Fin q):
    allowed R (band (span m)) (edgeLabel (d:=d) c k) (chart (.port (.signal ((net (plan c ix) hm d).input k i)) z)):=by
  cases k with
  | enter e=>
    change allowed _ _ _ (chart (.port (.signal (.full _ i)) z))
    rw [fullValue];exact symmetric c _ _ (startStep c ix space e)
  | next e j=>
    change allowed _ _ _ (chart (.port (.signal (.relay e j.castSucc i)) z))
    rw [rowValue];apply wireStep c ix space;dsimp [linkIx,rowIx,near];omega
  | leave e=>
    change allowed _ _ _ (chart (.port (.signal (.relay e (Fin.last d) i)) z))
    rw [rowValue];apply wireStep c ix space;dsimp [rowIx,near];omega
  | formula j=>exact gatePin c j i

theorem targetHit (room:2*l≤2*d+2) (k:Link (Wire c n) (Gate c) d)
    (i:Fin ((net (plan c ix) hm d).arity k)) (z:Fin q):
    allowed R (band (span m)) (edgeLabel (d:=d) c k) (chart (.port (.signal ((net (plan c ix) hm d).target k i)) z)):=by
  cases k with
  | enter e=>
    change Fin m at i
    change allowed _ _ _ (chart (.port (.signal (.relay e 0 i)) z))
    rw [rowValue];exact wireStep c ix space e 0 (rowIx (0:Fin (d+1))) (by change near 0 (2*(0:Fin (d+1)).val+1);simp [near])
  | next e j=>
    change Fin m at i
    change allowed _ _ _ (chart (.port (.signal (.relay e j.succ i)) z))
    rw [rowValue];apply wireStep c ix space;dsimp [linkIx,rowIx,near];omega
  | leave e=>
    change Fin (slots ((plan c ix).stop e)) at i
    change allowed _ _ _ (chart (.port (.signal (terminal d ((plan c ix).stop e) i)) z))
    rw [sinkValue];exact endStep c ix space room e
  | formula j=>
    change Fin m at i
    change allowed _ _ _ (chart (.port (.signal (.full (.expr j.val.1) i)) z))
    rw [fullValue];exact gateOut c j

local notation "W" => system (net (plan c ix) hm d) q

theorem crossEdge (room:2*l≤2*d+2) (family:Family (Link (Wire c n) (Gate c) d) X l m) (j:Fin q) (w:Bits m)
    (p:PortIncidence.Position (SignalName X l v f n) X (Gate c) (Wire c n) m l d) (z:Fin ((system (net (plan c ix) hm d) q).size p))
    (h:(BankNetwork.graph W q).Adj (.bank family j w) (.port p z)):
    allowed R (band (span m)) (chart (.bank family j w)) (chart (.port p z)):=by
  cases family with
  | ordinary k g=>
    rw [wireValue]
    obtain ⟨name,rfl,ends⟩:=WireBanks.fromPort (plan c ix) hm h.symm
    rcases ends with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact inputHit c ix hm space k i z
    · exact targetHit c ix hm space room k i z
  | raw x b g=>
    rcases VariableEnds.rawEnds c ix hm h.symm with ⟨i,rfl⟩|⟨i,rfl⟩|rfl <;>
      exact ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩

theorem physical (room:2*l≤2*d+2) (x y:VariableHistory.V c ix hm d q) (h:(BankNetwork.graph W q).Adj x y):
    allowed R (band (span m)) (chart x) (chart y):=by
  cases x with
  | port p z=>cases y with
    | bank a i w=>exact symmetric c _ _ (crossEdge c ix hm space room a i w p z h.symm)
    | port=>simp [BankNetwork.graph,SimpleGraph.fromRel,BankNetwork.rel] at h
  | bank a i w=>cases y with
    | port p z=>exact crossEdge c ix hm space room a i w p z h
    | bank=>simp [BankNetwork.graph,SimpleGraph.fromRel,BankNetwork.rel] at h


end Lax552819Proofs.SharpCore
