import Lax552819Proofs.VariableRounds.Round
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.VariableRounds
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.VariableRounds
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.VariableSpine
open Lax552819.PortForward Lax552819.InterleavedDelivery Lax552819.SerialDelivery
open scoped Classical
section Network
variable {X:Type} {m l v f n d q N:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
local notation "sys" => system (net (plan c ix) hm d) q
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n))
variable (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)

def prefixSet (perm:X→Fin l≃Fin l) (F:Finset (Fin l)):Finset (Atom X l):=
  Finset.univ.filter (fun a=>(perm a.1).symm a.2∈F)

theorem insertRound (perm:X→Fin l≃Fin l) (F:Finset (Fin l)) (b:Fin l):
    prefixSet perm (insert b F)=nextLabels (prefixSet perm F) (fun x=>perm x b):=by
  ext a
  rw [VariableJoin.pickedIff]
  simp only [prefixSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
  have eq: (perm a.1).symm a.2=b ↔ a.2=perm a.1 b:=by
    constructor
    · intro e;simpa using congrArg (perm a.1) e
    · intro e;simpa using congrArg (perm a.1).symm e
  simp only [eq,or_comm]

theorem enumerate (hq:0<q) (bd:Bounded (plan c ix)) (room:2*l≤2*d+2) (first:Fin l) (pick:X→Fin l)
    (init:Nonempty (Round c ix hm d q (nextLabels ∅ pick))):
    Nonempty (Round c ix hm d q Finset.univ):=by
  classical
  let perm (x:X):Fin l≃Fin l:=Equiv.swap first (pick x)
  have initial:prefixSet perm {first}=nextLabels ∅ pick:=by
    rw [show ({first}:Finset (Fin l))=insert first ∅ by rfl,insertRound]
    have empty:prefixSet perm ∅=∅:=by ext;simp [prefixSet]
    have choose:(fun x=>perm x first)=pick:=funext (fun x=>Equiv.swap_apply_left first (pick x))
    rw [empty,choose]
  have all (F:Finset (Fin l)):Nonempty (Round c ix hm d q (prefixSet perm (F∪{first}))) :=by
    induction F using Finset.induction_on with
    | empty=>simpa only [Finset.empty_union,initial] using init
    | insert b F hb ih=>
      rw [Finset.insert_union]
      by_cases old:b∈F∪{first}
      · rwa [Finset.insert_eq_of_mem old]
      · rw [insertRound]
        exact append c ix hm _ hq bd room ih.some (fun x=>perm x b) (fun x=>by simpa [prefixSet] using old)
  have full:prefixSet perm Finset.univ=Finset.univ:=by ext;simp [prefixSet]
  have result:=all Finset.univ
  have cover:(Finset.univ:Finset (Fin l))∪{first}=Finset.univ:=by ext;simp
  rwa [cover,full] at result

theorem complete (hq:0<q) (bd:Bounded (plan c ix)) (room:2*l≤2*d+2) (pick:X→Fin l)
    (clock:ForwardCompletion.Continued (plan c ix) hm d q) (r:Round c ix hm d q Finset.univ):
    AllReady c ix hm d q:=by
  classical
  obtain ⟨t,K,ord,atT,ports,banks,sweep⟩:=Lax552819.VariableHistory.completeAfter c ix hm r.wires bd clock pick r.t r.K
    r.ordered r.routed room r.ready r.coords
  let A:=atTime t q K
  have ready (W:Finset (Wire c n)):Needs (plan c ix) hm W q A:=fun _ _ s _=>(ports (.signal s)).symm.le
  have active:VariableHistory.Active Finset.univ pick A:=fun _ _ _ _=>.inl (Finset.mem_univ _)
  have coords:∀x i,1≤A.take (.coordinate x i):=fun x i=>(ports (.coordinate x i)).symm ▸ hq
  have last:=Lax552819.VariableDelivery.compress c ix hm Finset.univ r.wires Finset.univ hq bd pick t K ord active r.routed room
    (ready _) (ready _) coords (fun k _ g=>(banks (.ordinary k g)).symm.le)
  have cover:r.wires∪(Finset.univ:Finset (Wire c n))=Finset.univ:=by ext;simp
  rw [cover] at last
  refine ⟨t,K,ord,ports,banks,?_⟩
  apply r.chain.trans
  exact Relation.ReflTransGen.trans (b:=parts (key (q:=q) c ix hm Finset.univ r.wires A))
    (VariableJoin.liftCap (by omega) (VariableHistory.retype _ _ _ _ sweep))
    (VariableJoin.liftCap (by omega) (VariableHistory.retype _ _ _ _ last))

end Network

section Forest
open PortAssembly ProjectionGames
variable {g:Game} {m L d N:ℕ} (o:Order g m L) (hm:2≤m) (num:Vertices o d (2^m)≃Fin N)

include num in
/--
---
conclusion: Lax552819.VariableRounds.perfect
---
Start with the selected label of the perfect solution at each variable. Its raw path and all guard and entry paths have already been delivered. Route it, then permute the same label order separately at each variable so that its selected label comes first. Each ensuing round sweeps and routes one fresh label while retaining every earlier route. Induction exhausts every label. Append the forward completion timetable and group every remaining external relay row and link bank, preserving the routed variable blocks. The entire concatenation has red degree at most $m+88$.
-/
theorem perfect (room:2*(L+1)≤2*d+2) (yes:Perfect g):
    AllReady (program o) o.atoms (Nat.lt_of_lt_of_le (by decide:0<2) hm) d (2^m):=by
  classical
  obtain ⟨pick,⟨z,chain,one⟩,front,_,raw⟩:=Lax552819.InterleavedDelivery.perfect o hm num yes
  let c:=program o
  let ix:=o.atoms
  have mpos:0<m:=by omega
  have bd:=Lax552819.PortIncidence.program_bounded (program o) o.atoms (PortParents.forest_edges o)
  have run:=chain z.cutoff le_rfl
  rw [Lax552819.BankModel.numbered] at run
  have out:PortForward.Active (d:=d) c ix pick (.full .output):=front _ (Finset.mem_insert_self ..)
  have initial:=start c ix mpos bd room pick z out raw (VariableEnds.changeInstances _ _ _ run)
  have every:=enumerate c ix mpos (Nat.two_pow_pos _) bd room 0 pick initial
  exact complete c ix mpos (Nat.two_pow_pos _) bd room pick (Lax552819.ForwardCompletion.allForward o mpos (Nat.two_pow_pos _)) every.some

end Forest
section Numbered
open PortAssembly ProjectionGames

open PortNumber ForestOrder PortConstruction in
theorem layoutRoom {g:Game} {m a:ℕ} [Catalogues m a] (hm:3≤m) (hl:g.leftAlphabet≤a) (hr:g.rightAlphabet≤a) (r:ℕ):
    2*(labelBound m+1)≤2*(PortNumber.layout hm hl hr r).length+2:=by
  let s:=PortNumber.layout hm hl hr r
  let L:=labelBound m
  let x:=g.leftSize*(L+1)^a
  let f:=g.rightSize*g.edgeCount^m*PortSize.treeCap m L a
  let v:=f*(m+1)^PortSize.tupleCap m a
  let b:=x+PortSize.maxSignals (x*(L+1)) v f
  have room:2*(L+1)≤2*s.length+2:=by
    change 2*(L+1)≤2*((b+1)*(3*(L+1)+m+2)+8*r+10)+2
    rw [Nat.add_mul,Nat.one_mul];omega
  exact room

open PortNumber ForestOrder PortConstruction in
/--
---
conclusion: Lax552819.VariableRounds.canonical
---
The explicit path length of the numbered reduction exceeds the number of positions required by every variable. Apply the complete variable and forward prefix to its specified ordering and numbering.
-/
theorem canonical {g:Game} {m a:ℕ} [Catalogues m a] (hm:3≤m) (hl:g.leftAlphabet≤a) (hr:g.rightAlphabet≤a) (r:ℕ) (yes:Perfect g):
    let s:=PortNumber.layout hm hl hr r
    AllReady (program s.order) s.order.atoms (by omega) s.length (2^m):=by
  intro s
  have room:=layoutRoom hm hl hr r
  exact perfect s.order (by omega) s.numbering room yes

end Numbered

end Lax552819Proofs.VariableRounds
