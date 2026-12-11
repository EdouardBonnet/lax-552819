import Lax552819.RawRegions
import Lax552819.BankRegions
import Lax552819Proofs.BankNetwork
import Lax552819Proofs.RawStart
import Mathlib.Tactic

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.RawRegions
open Lax552819 Lax552819.RawRegions
open BankNetwork BankModel BankRegions RawStart PortPhysical ContractionStages PortEvents RedSupport
open GridStrips (parts)
open Lax228581.TwinWidth
variable {P E X : Type} {l m q N : ℕ} [Fintype P] [Fintype X] [Fintype E] [DecidableEq P] [DecidableEq X] [DecidableEq E]
variable (net : Net P X E m l) (pick : X→Fin l)

noncomputable def portOwner : Place P X m→Option X := by
  classical
  exact fun
    | .coordinate x _=>some x
    | .signal u=>if h : ∃x,∃i,u=net.source x (pick x) i then some h.choose else none
    | .spare=>none

theorem owns_signal (dis : Separate net) (x : X) (i : Fin m) :
    portOwner net pick (.signal (net.source x (pick x) i))=some x := by
  classical
  have h:∃y,∃j,net.source x (pick x) i=net.source y (pick y) j:=⟨x,i,rfl⟩
  simp only [portOwner,dif_pos h]
  have w:=h.choose_spec
  obtain ⟨j,eq⟩:=w
  exact congrArg some (dis.distinct _ _ _ _ _ _ eq).1.symm

noncomputable def region (dis : Separate net) (hq : 0<q) (a s b t : ℕ) :
    Region (system net q) (sweepCut initial (batch net pick) a s) (sweepCut initial (batch net pick) b t)
      X (groups m) (2*m) := by
  classical
  let D:=batch net pick
  let W:=system net q
  let banks (x : X):=Finset.univ.image (Family.raw (E:=E) x (pick x) : Fin (groups m)→_)
  let coords (x : X):=Finset.univ.image (Place.coordinate (P:=P) x : Fin m→_)
  let ports (x : X):=Finset.univ.image (fun i : Fin m=>Place.signal (X:=X) (m:=m) (net.source x (pick x) i))
  have on (f : Family E X l m) (pos : 0<(sweepCut initial D b t).group f) : 0<(sweepCut initial D q q).group f := by
    by_cases mem:f∈D.banks <;> simp [sweepCut,mem,initial] at pos ⊢ <;> exact hq
  refine {
    bank := fun | .raw x _ _=>some x | _=>none
    port := portOwner net pick
    families := banks
    signals := fun x=>coords x∪ports x
    bankSize:=fun _=>Finset.card_image_le.trans (by simp)
    portSize:=fun x=>(Finset.card_union_le ..).trans (by
      have c:(coords x).card≤m:=Finset.card_image_le.trans (by simp)
      have p:(ports x).card≤m:=Finset.card_image_le.trans (by simp)
      omega)
    same:=?_
    ready:=?_ }
  · intro f p pos dyn
    have hit : f∈incident W (sweepCut initial D q q) p:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,on f pos,dyn⟩
    obtain ⟨x,g,rfl,whereP⟩:=Lax552819Proofs.RawStart.owner net pick p f hit
    refine ⟨x,rfl,?_,Finset.mem_image_of_mem _ (Finset.mem_univ g),?_⟩
    · rcases whereP with ⟨i,rfl⟩|⟨i,rfl⟩
      · rfl
      · exact owns_signal net pick dis x i
    · rcases whereP with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · intro f p i pos eq
    have dyn : dynamic (W.role f p)=true:=by rw [show W.role f p=.source i from eq];rfl
    have hit : f∈incident W (sweepCut initial D q q) p:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,on f pos,dyn⟩
    obtain ⟨x,g,rfl,_⟩:=Lax552819Proofs.RawStart.owner net pick p f hit
    obtain rfl:=Lax552819Proofs.RawStart.bit_raw net x (pick x) g p i eq
    have off : Place.coordinate x i∉D.ports:=by simp [D,batch,selectedPort]
    change (1 : ℕ) ≤ (if Place.coordinate x i∈D.ports then s else 1)
    rw [if_neg off]

/--
---
conclusion: Lax552819.RawRegions.full_start
---
Assign the selected raw banks and their coordinates and target ports to their own variable. Each variable has at most the number of target groups in bank families and at most $2m$ port positions. Apply the region estimate during each bank and port sweep, on the same binary chain that gives the degree bound.
-/
theorem full_start (dis : Separate net) (num : Vertex P X E m q l≃Fin N) (hq : 0<q) : SelectedStage net pick num := by
  classical
  unfold SelectedStage
  rw [BankModel.numbered net num,←Lax552819Proofs.RawStart.singleton_start net q]
  let D:=batch net pick
  let W:=system net q
  let no:=fun _ : Family E X l m=>false
  let atCut (b t : ℕ) := sweepCut initial D b t
  have ok:=Lax552819Proofs.RawStart.can net q dis pick
  have baseZero {P F : Type} [Fintype P] [Fintype F] [DecidableEq P] [DecidableEq F] {m : ℕ} (W : System P F m) (A : Cut P F m) (D : Batch P F)
      (ok : CanSweep W A D (fun _=>false)) : sweepCut A D 0 0=A := by
    cases A with
    | mk take group mask =>
      unfold sweepCut
      congr 1 <;> funext z <;> dsimp <;> split_ifs with mem
      all_goals first | rfl | exact (ok.portZero _ mem).symm | exact (ok.bankZero _ mem).symm
  have zero : atCut 0 0=initial:=baseZero W initial D ok
  have banks (f : Family E X l m) : (if no f then 2*(∑p∈sources W f,W.size p) else (sources W f).card)+2*(targets W f).card+1≤m+65 := by
    have a:=Lax552819Proofs.BankModel.source_size net q f
    have b:=Lax552819Proofs.BankModel.target_size net q f
    change (sources (system net q) f).card+2*(targets (system net q) f).card+1≤_
    omega
  have ports (b t : ℕ) (hb : b≤q) (p : Place P X m) : 4*(incident W (atCut b t) p).card+1≤m+65 := by
    have sub : incident W (atCut b t) p⊆incident W (atCut q q) p := by
      intro f hf
      obtain ⟨_,pos,dyn⟩:=Finset.mem_filter.mp hf
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,dyn⟩
      by_cases on:f∈D.banks <;> simp [atCut,sweepCut,on,initial] at pos ⊢ <;> exact hq
    have bound := (Finset.card_le_card sub).trans (Lax552819Proofs.RawStart.incidence_bound net pick dis p)
    unfold groups at bound
    omega
  have run (a s b t : ℕ) (hb : b≤q) (win : Window W (atCut a s) (atCut b t) no) :
      Relation.ReflTransGen (StepWithComponents (graph W q) (m+65) (5*m+5))
        (parts (color W (atCut a s))) (parts (color W (atCut b t))) := by
    apply Lax552819.ContractionStages.tracked _ _ _ _ (Lax552819Proofs.GridStrips.partition_parts _) (Lax552819Proofs.GridStrips.partition_parts _)
      (Lax552819Proofs.BankNetwork.refine_colors W _ _ no win) (Lax552819Proofs.BankNetwork.mixedBudget W _ _ no win _ (ports b t hb) banks)
    intro S hs sub ex v hv
    have c:=Lax552819.BankRegions.bounded W (atCut a s) (atCut b t) no win (region net pick dis hq a s b t) S hs sub ex v hv
    unfold groups at c
    omega
  have path (j : ℕ) (le : j≤q) : Relation.ReflTransGen (StepWithComponents (graph W q) (m+65) (5*m+5))
      (parts (color W (atCut 0 0))) (parts (color W (atCut j j))) := by
    induction j with
    | zero=>exact .refl
    | succ j ih=>
      have left:=Lax552819Proofs.BankNetwork.sweep_window W initial D no ok (b:=j) (t:=j) (b':=j+1) (t':=j) (by omega) le_rfl le_rfl le_rfl
      have right:=Lax552819Proofs.BankNetwork.sweep_window W initial D no ok (b:=j+1) (t:=j) (b':=j+1) (t':=j+1) le_rfl (by omega) le_rfl le_rfl
      exact ((ih (by omega)).trans (run _ _ _ _ le left)).trans (run _ _ _ _ le right)
  simpa only [zero] using path q le_rfl

open PortAssembly ProjectionGames
/--
---
conclusion: Lax552819.RawRegions.perfect
---
Select the raw values from a single perfect game labeling. These values activate all the formula roots and have the full raw-stage component and degree bounds on the assembled physical graph.
-/
theorem perfect {g : Game} {m L len N : ℕ} (o : Order g m L) (hm : 0<m) (num : Vertices o len (2^m)≃Fin N)
    (yes : Perfect g) : ∃ pick : Var g L→Fin (L+1),
      (∀i : Root g m L,PortActivation.round (program o) (fun a=>pick a.1=a.2) (height i.1+1) ((program o).root (o.roots i))) ∧
      SelectedStage (RawStart.forest (d:=len) o hm) pick num := by
  obtain ⟨pick,ready⟩:=PortActivation.ready o yes
  exact ⟨pick,ready,full_start _ pick (RawStart.program_separate (program o) o.atoms hm len) num (Nat.two_pow_pos _)⟩
end Lax552819Proofs.RawRegions
