import Lax552819Proofs.SweepTrace.Window

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.SweepTrace
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.VariableHistory Lax552819.PortWindows Lax552819.WireBanks Lax552819.SweepTrace
open scoped Classical
section Clock
variable {P F:Type} [Fintype P] [Fintype F] [DecidableEq P] [DecidableEq F] {m q:ℕ}
variable (t:Times P F m) (k:ℕ)
theorem lower (b j:ℕ) (p:P):(atTime t q k).take p≤(sweepCut (atTime t q k) (due t k) b j).take p:=by
  simp only [sweepCut,due,Finset.mem_filter,Finset.mem_univ,true_and,atTime]
  split_ifs <;> omega
theorem upperP (b j:ℕ) (cap:j≤q) (p:P):(sweepCut (atTime t q k) (due t k) b j).take p≤(atTime t q (k+1)).take p:=by
  simp only [sweepCut,due,Finset.mem_filter,Finset.mem_univ,true_and,atTime]
  split_ifs <;> omega
theorem upperF (b j:ℕ) (cap:b≤q) (f:F):(sweepCut (atTime t q k) (due t k) b j).group f≤(atTime t q (k+1)).group f:=by
  simp only [sweepCut,due,Finset.mem_filter,Finset.mem_univ,true_and,atTime]
  split_ifs <;> omega
theorem previous (i j:ℕ) (h:i≤j) (p:P):(atTime t q i).take p≤(atTime t q j).take p:=by simp only [atTime];split_ifs <;> omega
theorem previousF (i j:ℕ) (h:i≤j) (f:F):(atTime t q i).group f≤(atTime t q j).group f:=by simp only [atTime];split_ifs <;> omega
theorem firstCut:sweepCut (atTime t q k) (due t k) 0 0=atTime t q k:=by
  unfold sweepCut atTime due
  congr 1 <;> funext a <;> simp <;> omega
theorem finalCut:sweepCut (atTime t q k) (due t k) q q=atTime t q (k+1):=by
  unfold sweepCut atTime due
  congr 1 <;> funext a <;> simp <;> split_ifs <;> omega
end Clock

variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n))
local notation "W" => system (net (plan c ix) hm d) q
local notation "H" => BankNetwork.graph W q
local notation "keyOf" => key (q:=q) c ix hm past wires

set_option maxHeartbeats 1500000 in
/--
---
conclusion: Lax552819.SweepTrace.interval
---
At each tick increase the bank threshold before the target-port threshold. Lift the two binary interpolations to the original graph while keeping every previously compressed cell fixed. A moving block belongs to an endpoint partition or is the single block under assembly. The upper thresholds remain bounded by the clock at the next tick. Concatenating the steps preserves these witnesses at every merger.
-/
theorem interval (bd:Bounded (plan c ix)) (pick:X→Fin l)
    (t:Times (P c n d) (F c n d) m) (T K:ℕ) (le:T≤K) (ord:Ordered W t q K)
    (live:Active past pick (atTime t q K)) (done:Prepared c past wires) (room:2*l≤2*d+2)
    (ready:Needs (plan c ix) hm wires q (atTime t q T)) (coords:∀x i,1≤(atTime t q T).take (.coordinate x i)):
    Relation.ReflTransGen (fun S U=>Step H (m+70) S U ∧ During c ix hm past wires t T K U)
      (parts (keyOf (atTime t q T))) (parts (keyOf (atTime t q K))):=by
  classical
  let path:=fun (A B:CutOf c n d)=>Relation.ReflTransGen (fun S U=>Step H (m+70) S U ∧ During c ix hm past wires t T K U)
    (parts (keyOf A)) (parts (keyOf B))
  have slice (k:ℕ) (lo:T≤k) (hi:k<K):path (atTime t q k) (atTime t q (k+1)):=by
    let cut:=sweepCut (atTime t q k) (due t k)
    have can:=PortIncidence.timeBatch ord k hi
    have hop (b j b' j':ℕ) (cb:b'≤q) (cj:j'≤q) (wb:b≤b') (wp:j≤j') (ahead:b'≤j+1) (behind:j'≤b):
        path (cut b j) (cut b' j'):=by
      have win:=BankNetwork.sweep_window W (atTime t q k) (due t k) (fun _=>false) can wb wp ahead behind
      have start p:(atTime t q T).take p≤(cut b j).take p:=(previous t T k lo p).trans (lower t k b j p)
      have act:Active past pick (cut b' j'):=by
        intro x s g lit
        exact live x s g (lit.trans_le ((upperF t k b' j' cb _).trans (previousF t (k+1) K hi _)))
      have raw:=window c ix hm past wires (cut b j) (cut b' j') bd pick act done room
        (fun e used i hit=>(ready e used i hit).trans (start _)) (fun x i=>(coords x i).trans (start _)) win
      apply Relation.ReflTransGen.mono _ _ _ raw
      rintro S U ⟨step,stage⟩
      exact ⟨step,k,lo,hi,cut b j,cut b' j',win,fun p=>⟨lower t k b j p,upperP t k b' j' cj p⟩,upperF t k b' j' cb,stage⟩
    have levels (j:ℕ) (cap:j≤q):path (cut 0 0) (cut j j):=by
      induction j with
      | zero=>exact Relation.ReflTransGen.refl
      | succ j ih=>
        have bank:=hop j j (j+1) j cap (by omega) (by omega) le_rfl le_rfl le_rfl
        exact ((ih (by omega)).trans bank).trans (hop (j+1) j (j+1) (j+1) cap cap le_rfl (by omega) le_rfl le_rfl)
    have whole:=levels q le_rfl
    simpa only [cut,firstCut,finalCut] using whole
  have many (j:ℕ) (cap:T+j≤K):path (atTime t q T) (atTime t q (T+j)):=by
    induction j with
    | zero=>exact Relation.ReflTransGen.refl
    | succ j ih=>exact (ih (by omega)).trans (slice (T+j) (by omega) (by omega))
  simpa only [Nat.add_sub_of_le le] using many (K-T) (by omega)
set_option maxHeartbeats 1000000 in
/--
---
conclusion: Lax552819.SweepTrace.formulaParts
---
At each recorded merger, the clock lower bound preserves the prepared endpoints and variable coordinates. Apply the physical formula count to its two cuts. Each earlier relay row or link still occupies at most 1 part.
-/
theorem formulaParts (bd:Bounded (plan c ix)) (pick:X→Fin l)
    (t:Times (P c n d) (F c n d) m) (T K:ℕ) (le:T≤K) (ord:Ordered W t q K)
    (live:Active past pick (atTime t q K)) (done:Prepared c past wires) (room:2*l≤2*d+2)
    (ready:Needs (plan c ix) hm wires q (atTime t q T)) (coords:∀x i,1≤(atTime t q T).take (.coordinate x i)):
    Relation.ReflTransGen (fun S U=>Step H (m+70) S U ∧
      (∀g:Gate c,{D | (∃x∈D,SweepMass.belongs c ix hm g x) ∧ ∃B,(RedSupport.red H U).Adj D B}.ncard≤18*m) ∧
      (∀h:VariableHistory.H c n d,{D | D∈U ∧ ∃x∈D,zone (plan c ix) hm wires x=some h}.ncard≤1))
      (parts (key (q:=q) c ix hm past wires (atTime t q T))) (parts (key c ix hm past wires (atTime t q K))):=by
  have path:=Lax552819.SweepTrace.interval c ix hm past wires bd pick t T K le ord live done room ready coords
  apply Relation.ReflTransGen.mono _ _ _ path
  rintro S U ⟨step,k,lo,_,A,B,win,bounds,_,V,part,lower,upper,⟨E,exception⟩,rfl⟩
  have start p:(atTime t q T).take p≤A.take p:=(previous t T k lo p).trans (bounds p).1
  exact ⟨step,Lax552819.SweepMass.gate c ix hm past wires A B room done (fun e h n z=>(ready e h n z).trans (start _))
    (fun x i=>(coords x i).trans (start _)) win V part lower upper E exception,
    Lax552819.SweepMass.compressed c ix hm past wires V⟩
end Lax552819Proofs.SweepTrace
