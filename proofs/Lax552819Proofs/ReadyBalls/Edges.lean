import Lax552819Proofs.ReadyBalls.Shape
import Lax552819Proofs.ReadyBalls.Line
import Lax552819Proofs.FormulaFan
namespace Lax552819Proofs.ReadyEdges
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.VariableHistory Lax552819.PortWindows Lax552819.WireBanks Lax552819.FinishSignals Lax552819.RestorationBalls
open SweepGroups (Site Core Group capPos)
open ReadyShape
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)

local notation "W" => system (net (plan c ix) hm d) q
local notation "chart" => group (d:=d) c ∘ label (q:=q) c ix hm

def graph : SimpleGraph (Group c n d) where
  Adj a b:=a≠b ∧ edge CoreLine.graph (src c ix) (dst c ix) a b
  symm:=⟨by
    rintro a b ⟨diff,e⟩
    refine ⟨diff.symm,?_⟩
    cases a with
    | inl a=>cases b with | inl b=>exact SimpleGraph.Adj.symm e | inr=>exact e
    | inr a=>cases b with | inl=>exact e | inr b=>exact ⟨e.1.symm,e.2.2,e.2.1⟩⟩
  loopless:=⟨fun _ e=>e.1 rfl⟩

local notation "K" => graph (d:=d) c ix
abbrev Allowed (a b:Group c n d):=a=b ∨ (K).Adj a b
theorem ofEdge {a b:Group c n d} (e:edge CoreLine.graph (src c ix) (dst c ix) a b):Allowed c ix a b:=by
  by_cases h:a=b;exact .inl h;exact .inr ⟨h,e⟩
theorem symm {a b:Group c n d} (h:Allowed c ix a b):Allowed c ix b a:=h.elim (fun e=>.inl e.symm) (fun e=>.inr e.symm)
theorem ofLine {a b:Core X l v f n d} (h:CoreLine.line a b):Allowed c ix (.inl a) (.inl b):=by
  rcases CoreLine.allowed h with rfl|e
  · exact Or.inl rfl
  · exact ofEdge c ix e

theorem wireStep (e:Wire c n) (i j:Fin (2*d+3)) (walk:RoutedPaths.near i.val j.val):
    Allowed c ix (atWire c e i) (atWire c e j):=by
  cases e with
  | raw a|guard a=>exact ofLine c ix (CoreLine.spines a.1 _ _ (SharpCore.zig a _ _ _ walk))
  | _=>exact ofEdge c ix ⟨rfl,walk⟩

theorem startStep (e:Wire c n):
    Allowed c ix (.inl (full ((plan c ix).start e))) (atWire (d:=d) c e 0):=by
  cases e with
  | raw a=>simpa [ReadyShape.full,atWire,plan,start,position] using ofLine c ix (CoreLine.root (m:=m) (d:=d) a.1)
  | guard a=>simpa [ReadyShape.full,atWire,plan,start,position] using ofLine c ix (CoreLine.entry (m:=m) (d:=d) a)
  | _=>exact ofEdge c ix (Or.inl ⟨rfl,rfl⟩)

theorem endStep (room:2*l≤2*d+2) (e:Wire c n):
    Allowed c ix (atWire (d:=d) c e (Fin.last (2*d+2))) (.inl (ReadyShape.target c ((plan c ix).stop e))):=by
  cases e with
  | raw a=>
    have reach:far a false≤2*d+2:=by have h:=a.2.isLt;simp [far];omega
    simpa [ReadyShape.full,atWire,ReadyShape.target,plan,position,Nat.min_eq_left reach] using ofLine c ix (CoreLine.copy (m:=m) (d:=d) a)
  | guard a=>
    have reach:far a true≤2*d+2:=by have h:=a.2.isLt;simp [far];omega
    simpa [ReadyShape.full,atWire,ReadyShape.target,plan,position,Nat.sub_eq_zero_of_le reach] using symm c ix (ofLine c ix (CoreLine.root (m:=m) (d:=d) a.1))
  | _=>exact ofEdge c ix (Or.inr ⟨rfl,rfl⟩)

theorem inputHit (k:Link (Wire c n) (Gate c) d) (i:Fin m) (z:Fin q):
    Allowed c ix (link c k) (chart (.port (.signal ((net (plan c ix) hm d).input k i)) z)):=by
  cases k with
  | enter e=>
    change Allowed _ _ _ (chart (.port (.signal (.full _ i)) z))
    rw [fullVal (d:=d) c ix hm _ i z];exact symm c ix (startStep c ix e)
  | next e j=>
    change Allowed _ _ _ (chart (.port (.signal (.relay e j.castSucc i)) z))
    rw [rowVal c ix hm];apply wireStep c ix;dsimp [link,SharpCore.linkIx,SharpCore.rowIx,RoutedPaths.near];omega
  | leave e=>
    change Allowed _ _ _ (chart (.port (.signal (.relay e (Fin.last d) i)) z))
    rw [rowVal c ix hm];apply wireStep c ix;dsimp [SharpCore.rowIx,RoutedPaths.near];omega
  | formula j=>exact .inl rfl

theorem targetHit (room:2*l≤2*d+2) (k:Link (Wire c n) (Gate c) d)
    (i:Fin ((net (plan c ix) hm d).arity k)) (z:Fin q):
    Allowed c ix (link c k) (chart (.port (.signal ((net (plan c ix) hm d).target k i)) z)):=by
  cases k with
  | enter e=>
    change Fin m at i
    change Allowed _ _ _ (chart (.port (.signal (.relay e 0 i)) z))
    rw [rowVal c ix hm]
    exact wireStep c ix e 0 (SharpCore.rowIx (0:Fin (d+1))) (by simp [RoutedPaths.near,SharpCore.rowIx])
  | next e j=>
    change Fin m at i
    change Allowed _ _ _ (chart (.port (.signal (.relay e j.succ i)) z))
    rw [rowVal c ix hm];apply wireStep c ix;dsimp [SharpCore.linkIx,SharpCore.rowIx,RoutedPaths.near];omega
  | leave e=>
    change Fin (slots ((plan c ix).stop e)) at i
    change Allowed _ _ _ (chart (.port (.signal (terminal d ((plan c ix).stop e) i)) z))
    rw [targetVal (d:=d) c ix hm];exact endStep c ix room e
  | formula j=>exact .inl rfl

theorem crossEdge (room:2*l≤2*d+2) (family:F c n d) (j:Fin q) (w:Bits m) (p:P c n d) (z:Fin ((W).size p))
    (h:(BankNetwork.graph W q).Adj (.bank family j w) (.port p z)):Allowed c ix (chart (.bank family j w)) (chart (.port p z)):=by
  cases family with
  | ordinary k b=>
    rw [linkVal c ix hm]
    obtain ⟨name,rfl,ends⟩:=WireBanks.fromPort (plan c ix) hm h.symm
    rcases ends with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact inputHit c ix hm k i z
    · exact targetHit c ix hm room k i z
  | raw x b g=>
    rcases VariableEnds.rawEnds c ix hm h.symm with ⟨i,rfl⟩|⟨i,rfl⟩|rfl <;> exact .inl rfl

theorem physical (room:2*l≤2*d+2) (u w:VariableHistory.V c ix hm d q) (h:(BankNetwork.graph W q).Adj u w):
    Allowed c ix (chart u) (chart w):=by
  cases u with
  | port p z=>cases w with
    | bank b j v=>exact symm c ix (crossEdge c ix hm room b j v p z h.symm)
    | port=>simp [BankNetwork.graph,SimpleGraph.fromRel,BankNetwork.rel] at h
  | bank b j v=>cases w with
    | port p z=>exact crossEdge c ix hm room b j v p z h
    | bank=>simp [BankNetwork.graph,SimpleGraph.fromRel,BankNetwork.rel] at h

end Lax552819Proofs.ReadyEdges
