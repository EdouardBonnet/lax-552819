import Lax552819Proofs.VariableHistory
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.VariableDelivery
open Lax552819 PortProgram PortPhysical PortPaths PortForward PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (hq:0<q)
variable (past:Finset (Atom X l)) (kept fresh:Finset (Wire c n)) (bd:Bounded (plan c ix))
local notation "sys" => system (net (plan c ix) hm d) q
local notation "reduced" => RawHistory.remaining (net (plan c ix) hm d) q past
local notation "hold" => frozen (q:=q) c ix hm past kept

theorem allowed (f:F c n d) (n:P c n d) (nonzero:(reduced).role f n≠.absent) :
    role (net (plan c ix) hm d) f n≠.absent:=by
  by_cases on:RawHistory.silent past f=true
  · simp [RawHistory.remaining,on] at nonzero
  · simpa [RawHistory.remaining,on,system] using nonzero

theorem smaller : BankNetwork.graph reduced q≤BankNetwork.graph sys q:=by
  intro x y edge
  cases x with
  | port p u=>cases y with
    | port n v=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at edge
    | bank f j w=>
      apply (BankNetwork.incidence _ _ _ _ _ _).mpr
      have hit:=(BankNetwork.incidence _ _ _ _ _ _).mp edge
      by_cases on:RawHistory.silent past f=true <;> simp_all [RawHistory.remaining,on,system,reads]
  | bank f j w=>cases y with
    | bank=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at edge
    | port p u=>
      apply SimpleGraph.Adj.symm
      apply (BankNetwork.incidence _ _ _ _ _ _).mpr
      have hit:=(BankNetwork.incidence _ _ _ _ _ _).mp edge.symm
      by_cases on:RawHistory.silent past f=true <;> simp_all [RawHistory.remaining,on,system,reads]

open scoped Classical in
include hq bd in
theorem packed (pick:X→Fin l) (t:Times (P c n d) (F c n d) m) (K:ℕ) (order:Ordered sys t q K)
    (act:Active past pick (atTime t q K)) (ready:Needs (plan c ix) hm fresh q (atTime t q K))
    (banks:∀k:Link (Wire c n) (Gate c) d,enabled fresh k=true → ∀g,q≤(atTime t q K).group (.ordinary k g)) :
    Relation.ReflTransGen (Step (BankNetwork.graph reduced q) (m+74)) (parts (color (q:=q) sys (atTime t q K)))
      (parts (WireBanks.combined (plan c ix) hm (atTime t q K) fresh q)):=by
  classical
  let A:=atTime t q K
  let G:=BankNetwork.graph reduced q
  let rows:=WireBanks.rowsFor d fresh
  have eq:(color (q:=q) reduced A)=(color (q:=q) sys A):=by funext x;cases x <;> rfl
  have win:=RawHistory.window (net (plan c ix) hm d) past A A (fun _=>false) q (RelayCompression.known t q K sys order)
  have budget (p:P c n d):4*(incident reduced A p).card+1≤m+65:=by
    have b:=RawHistory.budget (d:=d) (plan c ix) hm bd q past pick A act p
    unfold groups at b;omega
  have bound (x:V c ix hm d q) : (mixed G (bag (color reduced A) x) (parts (color reduced A))).ncard+1≤m+65:=by
    have complete:=BankNetwork.mixedBudget (q:=q) reduced A A (fun _=>false) win (m+65) budget (fun f=>by
      have inc:=RawHistory.inputs (net (plan c ix) hm d) past f q
      have i:=(Finset.card_le_card inc.1).trans (Lax552819.BankModel.source_size (net (plan c ix) hm d) q f)
      have o:=(Finset.card_le_card inc.2).trans (Lax552819.BankModel.target_size (net (plan c ix) hm d) q f)
      simp only [Bool.false_eq_true,if_false];omega)
    simpa only [Set.union_self] using complete (bag (color reduced A) x) (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have prepared (z:Wire c n×Fin (d+1)) (hz:z∈rows) (k:Link (Wire c n) (Gate c) d)
      (near:k=RelayCompression.incoming z ∨ k=RelayCompression.outgoing z) (g:Fin (groups m)) : q≤A.group (.ordinary k g):=by
    obtain ⟨e,j⟩:=z
    have mem:e∈fresh:=(Finset.mem_product.mp hz).1
    apply banks
    rcases near with rfl|rfl
    · induction j using Fin.cases with
      | zero=>simpa [RelayCompression.incoming,enabled] using mem
      | succ i=>simpa [RelayCompression.incoming,enabled] using mem
    · induction j using Fin.lastCases with
      | last=>simpa [RelayCompression.outgoing,enabled] using mem
      | cast i=>simpa [RelayCompression.outgoing,enabled] using mem
  have compressed:=RelayCompression.compactSignals (plan c ix) hm reduced (allowed (q:=q) c ix hm past) A rows prepared bound
  have base:=RawHistory.interval (d:=d) (plan c ix) hm bd q past pick t 0 K (Nat.zero_le _) order act
  rw [PortIncidence.zeroParts] at base
  change Relation.ReflTransGen (Step G (m+65)) (singletonPartition _) (parts (color reduced A)) at base
  rw [eq] at base
  let mid:=WireBanks.fine (plan c ix) hm A fresh q
  let maskedRow:=SiteCompression.pack (SiteCompression.zoneAt (q:=q) reduced (RelayCompression.atRow rows)) ∘ color reduced A
  have sameMid:maskedRow=mid:=by
    let oldZone:=SiteCompression.zoneAt (q:=q) reduced (RelayCompression.atRow rows)
    let newZone:=SiteCompression.zoneAt (q:=q) sys (RelayCompression.atRow rows)
    have zones:oldZone=newZone:=by funext k;cases k <;> rfl
    funext x
    change SiteCompression.pack oldZone (color reduced A x)=SiteCompression.pack newZone (color sys A x)
    exact (congrArg (fun z=>SiteCompression.pack z (color reduced A x)) zones).trans (congrArg (SiteCompression.pack newZone) (congrFun eq x))
  have maskedRun : Relation.ReflTransGen (Step G (m+67)) (parts (color reduced A)) (parts maskedRow):=
    VariableHistory.retype G _ (color reduced A) maskedRow compressed
  have compress : Relation.ReflTransGen (Step G (m+67)) (parts (color sys A)) (parts mid):=by
    have r:=maskedRun
    rw [sameMid,eq] at r
    exact VariableHistory.retype G _ (color sys A) mid r
  have high:Relation.ReflTransGen (Step G (m+67)) (singletonPartition _) (parts mid):=
    (Relation.ReflTransGen.mono (fun U V (s:Step G (m+65) U V)=>show Step G (m+67) U V from
      ⟨s.1,fun a ha=>(s.2 a ha).trans (by omega)⟩) _ _ base).trans compress
  have finish:=WireBanks.collapseIn (plan c ix) hm A fresh hq bd G (smaller c ix hm past) ready (VariableEnds.changeInstances G _ mid high)
  have close : Relation.ReflTransGen (Step G (m+74)) (parts mid) (parts (WireBanks.combined (plan c ix) hm A fresh q)):=
    VariableHistory.retype G _ mid _ finish
  apply VariableHistory.retype G _ (color sys A) _
  exact (Relation.ReflTransGen.mono (fun U V (s:Step G (m+67) U V)=>show Step G (m+74) U V from
    ⟨s.1,fun a ha=>(s.2 a ha).trans (by omega)⟩) _ _ compress).trans close
end Lax552819Proofs.VariableDelivery
