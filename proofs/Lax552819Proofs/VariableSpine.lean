import Lax552819Proofs.VariableSpine.Width
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.VariableSpine
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.RoutedPaths Lax552819.LabelSteps
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (labels:Finset (Atom X l)) (wires:Finset (Wire c n))
local notation "sys" => system (net (plan c ix) hm d) q


open Lax552819.VariableSpine Lax552819.PortForward

private theorem startAssigned (seen:Finset (Wire c n)) (e:Wire c n) :
    assigned (d:=d) c labels seen (some e) 0=assigned c labels seen none 0:=by
  funext h;cases w:info c h with
  | none=>simp [assigned,w]
  | some z=>obtain ⟨v,j⟩:=z;simp [assigned,w]

private theorem endAssigned (seen:Finset (Wire c n)) (e:Wire c n):
    assigned (d:=d) c labels seen (some e) (2*d+3)=assigned c labels (insert e seen) none 0:=by
  funext h
  cases w:info c h with
  | none=>simp [assigned,w]
  | some z=>
    obtain ⟨v,i⟩:=z
    obtain ⟨j,eq,_⟩:=atInterior c h v i w
    have room:i<2*d+3:=eq ▸ j.isLt
    by_cases same:e=v
    · subst v;simp [assigned,w,room]
    · simp [assigned,w,same,Ne.symm same,room]

def previous (past:Finset (Atom X l)):Finset (Wire c n):=past.image Routes.raw∪past.image Routes.guard

private theorem beforeNext (past:Finset (Atom X l)) (pick:X→Fin l) (h:H c n d):
    assigned c (nextLabels past pick) (previous c past) none 0 h=route c past h:=by
  cases w:info c h with
  | none=>simp [assigned,route,w]
  | some z=>
    obtain ⟨e,j⟩:=z
    cases e with
    | raw a|guard a=>by_cases mem:a∈past <;> simp [assigned,previous,route,nextLabels,w,mem]
    | _=>simp [assigned,previous,route,w]

private theorem pastIncluded (past:Finset (Atom X l)) (pick:X→Fin l) (S:Finset (Wire c n)) (take:previous c past⊆S):
    Previously c (nextLabels past pick) pick S:=by
  intro a mem ne
  have old:a∈past:=by
    rcases Finset.mem_union.mp mem with m|fresh
    · exact m
    · obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp fresh;exact (ne rfl).elim
  exact ⟨take (Finset.mem_union_left _ (Finset.mem_image_of_mem _ old)),take (Finset.mem_union_right _ (Finset.mem_image_of_mem _ old))⟩

private theorem restored (h:H c n d):assigned c labels Finset.univ none 0 h=route c labels h:=by
  cases eq:info c h with
  | none=>simp [assigned,route,eq]
  | some z=>obtain ⟨e,j⟩:=z;simp [assigned,eq]

/--
---
conclusion: Lax552819.VariableSpine.absorb
---
Route the two compressed local paths of each newly selected label through their variables' numbered positions. Absorb each interior in path order. Every step changes one label. A spine position can see at most one unabsorbed interior at the current cut in addition to its at most $m+3$ final contacts. A near hub can see the coordinates and at most two ends from its current label. The separate active classes retain the bound from the masked sweep, with at most 5 additional fixed contacts.
-/
theorem absorb (past:Finset (Atom X l)) (wires:Finset (Wire c n)) (bd:Bounded (plan c ix)) (pick:X→Fin l) (t:Times (P c n d) (F c n d) m) (K:ℕ) (ord:Ordered sys t q K)
    (active:Active (nextLabels past pick) pick (atTime t q K)) (room:2*l≤2*d+2)
    (done:Prepared c (nextLabels past pick) wires) (ready:Needs (plan c ix) hm wires q (atTime t q K))
    (coords:∀x i,1≤(atTime t q K).take (.coordinate x i)):
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+70)) (parts (pendingKey (q:=q) c ix hm past wires pick (atTime t q K)))
      (parts (key c ix hm (nextLabels past pick) wires (atTime t q K))):=by
  classical
  let labels:=nextLabels past pick
  let seen:=previous (n:=n) c past
  let A:=atTime t q K
  let H:=BankNetwork.graph sys q
  let R:=RawHistory.remaining (net (plan c ix) hm d) q labels
  let G:=BankNetwork.graph R q
  let f:=paint (q:=q) c ix hm labels wires A
  have eq:color (q:=q) R A=color (q:=q) sys A:=by funext x;cases x <;> rfl
  have r:=RawHistory.interval (d:=d) (plan c ix) hm bd q labels pick t 0 K (Nat.zero_le _) ord active
  rw [PortIncidence.zeroParts] at r
  change Relation.ReflTransGen (Step G (m+65)) (singletonPartition _) (parts (color R A)) at r
  rw [eq] at r
  have base:∀B∈parts (color (q:=q) sys A),redDegree G (parts (color sys A)) B≤m+65:=
    WireBanks.endDegree G (VariableEnds.changeInstances G (m+65) (color sys A) r)
  have width (S:Finset (Wire c n)) (old:seen⊆S) (now:Option (Wire c n)) (k:ℕ):
      ∀B∈parts (f S now k),redDegree H (parts (f S now k)) B≤m+70:=
    stageWidth c ix hm labels wires A bd room done ready coords pick S (pastIncluded c past pick S old) now k base
  have walk (S:Finset (Wire c n)) (e:Wire c n) (old:seen⊆S) (off:e∉S):
      Relation.ReflTransGen (Step H (m+70)) (parts (f S none 0)) (parts (f (insert e S) none 0)):=by
    have segment (k:ℕ) (le:k≤2*d+3):Relation.ReflTransGen (Step H (m+70))
        (parts (f S (some e) 0)) (parts (f S (some e) k)):=by
      induction k with
      | zero=>exact .refl
      | succ i ih=>
        let j:Fin (2*d+3):=⟨i,by omega⟩
        have next:=absorptionStep (q:=q) c ix hm labels wires A S e off j
        change f S (some e) (i+1)=changeKey _ _ ∘ f S (some e) i at next
        apply (ih (by omega)).trans
        rw [next];apply Lax552819.LabelSteps.move;rw [←next]
        exact width _ old _ _
    have first:f S (some e) 0=f S none 0:=congrArg (fun s=>heldLabel (holdAt (q:=q) c ix hm labels wires s) (color sys A)) (startAssigned c labels S e)
    have last:f S (some e) (2*d+3)=f (insert e S) none 0:=congrArg (fun s=>heldLabel (holdAt (q:=q) c ix hm labels wires s) (color sys A)) (endAssigned c labels S e)
    simpa only [first,last] using segment (2*d+3) le_rfl
  have all (F:Finset (Wire c n)):Relation.ReflTransGen (Step H (m+70)) (parts (f seen none 0)) (parts (f (F∪seen) none 0)):=by
    induction F using Finset.induction_on with
    | empty=>rw [Finset.empty_union]
    | insert e F off ih=>
      by_cases old:e∈F∪seen
      · simpa only [Finset.insert_union,Finset.insert_eq_of_mem old] using ih
      · simpa only [Finset.insert_union] using ih.trans (walk (F∪seen) e (Finset.subset_union_right) old)
  have first:f seen none 0=pendingKey (q:=q) c ix hm past wires pick A:=by
    have start:assigned (d:=d) c labels seen none 0=route c past:=funext (beforeNext c past pick)
    funext x
    cases z:zone (plan c ix) hm wires x <;>
      simp only [f,paint,start,pendingKey,holdAt,heldLabel,labels,z]
  have last:f Finset.univ none 0=key (q:=q) c ix hm labels wires A:=by
    have complete:assigned (n:=n) (d:=d) c labels Finset.univ none 0=route c labels:=funext (restored c labels)
    funext x
    simp only [f,paint,complete,key,heldLabel,finalHold]
  have run:=all Finset.univ
  have fullSet:((Finset.univ:Finset (Wire c n))∪seen)=Finset.univ:=by ext; simp
  rw [fullSet,first,last] at run
  exact VariableHistory.retype H (m+70) (pendingKey c ix hm past wires pick A) (key c ix hm labels wires A) run

end Lax552819Proofs.VariableSpine
