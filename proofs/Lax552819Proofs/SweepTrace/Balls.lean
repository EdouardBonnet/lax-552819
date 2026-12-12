import Lax552819Proofs.SweepTrace.Pins
import Lax552819Proofs.SweepTrace.Thin
import Lax552819.SweepRadius
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.SweepBalls
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.VariableHistory Lax552819.PortWindows Lax552819.WireBanks Lax552819.SweepTrace Lax552819.RestorationBalls Lax552819.RadiusFinish
open SweepGroups (Site Core Group)
open ReadyShape (src dst)
open scoped Classical

def projection {U I:Type} (H:SimpleGraph U) (tag:U→I):SimpleGraph I where
  Adj a b:=a≠b ∧ ∃x y,H.Adj x y ∧ tag x=a ∧ tag y=b
  symm:=⟨by rintro a b ⟨diff,x,y,ed,px,py⟩;exact ⟨diff.symm,y,x,ed.symm,py,px⟩⟩
  loopless:=⟨fun _ h=>h.1 rfl⟩
theorem projects {U I:Type} (H:SimpleGraph U) (tag:U→I) {u v:U} (h:H.Adj u v):
    tag u=tag v ∨ (projection H tag).Adj (tag u) (tag v):=by
  by_cases same:tag u=tag v;exact .inl same;exact .inr ⟨same,u,v,h,rfl,rfl⟩

variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (wires:Finset (Wire c n)) (frontier:Gate c→Finset (Fin m))
local notation "tip" => Fin.last (2*d+2)

noncomputable def outgoing (a:Core X l v f n d):Finset (Group c n d):=
  insert (.inl a) ((ReadyEnds.starts c ix a).image (fun e=>.inr (e,0)))
noncomputable def exceptional (a:Core X l v f n d):Finset (Group c n d):=
  outgoing c ix a ∪ match ReadyEnds.gate c a with
    | none=>∅
    | some g=>(frontier g).image (fun i=>.inr (.child g i,tip))
theorem counts (tree:PortParents.TreeEdges c) (one:∀g,(frontier g).card≤1)
    (a:Core X l v f n d) (yes:SweepGroups.major c a):
    ((ReadyEnds.finished (n:=n) c a)∩wires).card≤m ∧ (exceptional c ix frontier a).card≤4:=by
  have small:=ReadyEnds.counts c ix tree a yes
  refine ⟨(Finset.card_le_card Finset.inter_subset_left).trans small.1,?_⟩
  obtain ⟨g,rfl⟩:=ReadyEnds.node c a yes
  unfold exceptional;rw [ReadyEnds.gate,Lax552819Proofs.FinishSignals.ownGate]
  have out:(outgoing (d:=d) c ix (.signal (.expr g.val.1))).card≤3:=(Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_image_le.trans (ReadyEnds.startSize c ix tree _)) 1)
  exact (Finset.card_union_le ..).trans (Nat.add_le_add out (Finset.card_image_le.trans (one g)))

theorem arms (pick:X→Fin l) (cut:Option (Core X l v f n d×Core X l v f n d))
    (K:SimpleGraph (Group c n d))
    (edges:∀a b,K.Adj a b→edge (LocalSupport.graph c pick cut) (src c ix) (dst c ix) a b)
    (due:∀(g:Gate c)(i:Fin m),K.Adj (.inl (.signal (.expr g.val.1))) (.inr (.child g i,tip)) →
      Routes.child g i∈wires ∨ i∈frontier g)
    (a:Core X l v f n d) (yes:SweepGroups.major c a) (z:Group c n d)
    (hit:z=.inl a ∨ K.Adj (.inl a) z):
    (∃e∈ReadyEnds.finished c a∩wires,z=.inr (e,tip)) ∨ z∈exceptional c ix frontier a:=by
  rcases hit with rfl|adj
  · right;unfold exceptional;rw [Finset.mem_union];left;simp [outgoing]
  have support:=edges _ _ adj
  cases z with
  | inl b=>exact False.elim (LocalSupport.isolated c pick cut yes b support)
  | inr pos=>
    obtain ⟨e,j⟩:=pos
    rcases support with ⟨source,zero⟩|⟨dest,last⟩
    · obtain rfl:j=0:=Fin.ext zero
      right;unfold exceptional;rw [Finset.mem_union];left
      unfold outgoing;rw [Finset.mem_insert];right
      exact Finset.mem_image_of_mem _ (ReadyEnds.front c ix a e source)
    · obtain rfl:j=tip:=Fin.ext (by change j.val=2*d+2;omega)
      obtain ⟨g,rfl⟩:=ReadyEnds.node c a yes
      cases eq:(plan c ix).stop e with
      | guard=>simp [dst,eq] at dest
      | full s=>
        have h:SignalName.expr g.val.1=s:=Site.signal.inj (by simpa only [dst,eq] using dest)
        exact (FormulaFan.nodeReceives c ix g e (h.symm ▸ eq)).elim
      | pin h i=>
        obtain rfl:g=h:=SweepGroups.sameGate c (SignalName.expr.inj (Site.signal.inj (by simpa only [dst,eq] using dest)))
        obtain rfl:e=Routes.child _ i:=FormulaFan.pinWire c ix e _ i eq
        rcases due _ i adj with kept|waiting
        · left;refine ⟨_,Finset.mem_inter.mpr ⟨?_,kept⟩,rfl⟩
          simpa only [ReadyEnds.finished,ReadyEnds.gate,Lax552819Proofs.FinishSignals.ownGate] using FormulaFan.child_mem (n:=n) c _ i
        · right;apply Finset.mem_union_right
          simp only [ReadyEnds.gate,Lax552819Proofs.FinishSignals.ownGate]
          exact Finset.mem_image_of_mem _ waiting

variable (past:Finset (Atom X l)) (pick:X→Fin l)
local notation "W" => system (net (plan c ix) hm d) q
local notation "R" => RawHistory.remaining (net (plan c ix) hm d) q past
local notation "H" => BankNetwork.graph W q
local notation "V₀" => VariableHistory.V c ix hm d q
local notation "hold" => frozen (d:=d) (q:=q) c ix hm past wires
local notation "tag" => SweepCells.tag (q:=q) c ix hm past wires pick
variable (A B:CutOf c n d)

theorem good (r:ℕ) (space:2*r+1<2*d+3) (room:2*l≤2*d+2) (tree:PortParents.TreeEdges c)
    (done:Prepared c past wires) (ready:Needs (plan c ix) hm wires q A) (coords:∀x i,1≤A.take (.coordinate x i))
    (win:Window R A B (fun _=>false)) (live:Active past pick B)
    (one:∀g,(frontier g).card≤1) (visible:∀(g:Gate c)(i:Fin m)(b:Fin (groups m)),
      0<B.group (.ordinary (.leave (.child g i)) b) → (W).role (.ordinary (.leave (.child g i)) b) (.signal (.pin g i))=.target →
      Routes.child g i∈wires ∨ i∈frontier g)
    (S:Blocks V₀) (part:Partition S) (lo:Refines (parts (color (q:=q) R A)) S) (hi:Refines S (parts (color (q:=q) R B)))
    (E:Finset V₀) (exc:∀D∈S,D∈parts (color (q:=q) R A) ∨ D∈parts (color (q:=q) R B) ∨ D=E):
    Good H r (Lax552819.SweepRadius.budget r*m) (HoldChain.keep hold S):=by
  let U:=HoldChain.keep hold S
  let red:=RedSupport.red H U
  let K:=projection red tag
  let cells:=SweepBlocks.occupied c ix hm past wires pick U
  have edges (a b)(adj:K.Adj a b):edge (LocalSupport.graph c pick none) (src c ix) (dst c ix) a b:=by
    obtain ⟨ne,D,Z,ed,rfl,rfl⟩:=adj
    exact (SweepCross.projected c ix hm past wires pick A B S room done win hi live ed).resolve_left ne
  have due (g:Gate c) (i:Fin m) (adj:K.Adj (.inl (.signal (.expr g.val.1))) (.inr (.child g i,tip))):
      Routes.child g i∈wires ∨ i∈frontier g:=by
    by_cases kept:Routes.child g i∈wires
    · exact .inl kept
    · obtain ⟨_,D,Z,red,gD,gZ⟩:=adj
      obtain ⟨b,group,role⟩:=SweepPins.lastContact c ix hm past wires pick A B S done win hi g i red gD gZ kept
      exact visible g i b group role
  intro D _
  exact Lax552819.InputArms.linear (LocalSupport.graph c pick none) (src c ix) (dst c ix) K edges red tag cells
    (SweepGroups.major c) r m 19 4 25 1 4 hm space tip rfl (LocalSupport.neighbors pick none) (ReadyEnds.ends c ix)
    (fun _ y=>LocalSupport.isolated c pick none y) (fun a _=>LocalSupport.small pick none a)
    (fun a _=>ReadyEnds.few c ix tree a) (fun _ _ _ _ e=>LocalSupport.contains c pick none e)
    (ReadyEnds.endpoints c ix) (fun x y e=>⟨projects red tag e,SweepBlocks.inOccupied c ix hm past wires pick U x y e⟩)
    (SweepBlocks.mass c ix hm past wires pick A B room done ready coords win live S part lo hi E exc)
    (fun a=>ReadyEnds.finished c a∩wires) (exceptional c ix frontier)
    (fun a y e mem=>ReadyEnds.atNode c ix a y e (Finset.mem_inter.mp mem).1) (counts c ix wires frontier tree one)
    (arms c ix wires frontier pick none K edges due)
    (fun _ _ e mem j _=>SweepBlocks.thin c ix hm past wires pick S part e j (Finset.mem_inter.mp mem).2) D

end Lax552819Proofs.SweepBalls
