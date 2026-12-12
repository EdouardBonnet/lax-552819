import Lax552819Proofs.VariableJoin.Partitions
import Lax552819Proofs.VariableSpine
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.VariableJoin
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.VariableSpine
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n)) (pick:X→Fin l)
variable (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)
local notation "sys" => system (net (plan c ix) hm d) q

theorem settledWidth (bd:Bounded (plan c ix)) (t:Times (P c n d) (F c n d) m) (K:ℕ)
    (ord:Ordered sys t q K) (act:Active past pick (atTime t q K)) (room:2*l≤2*d+2)
    (done:Prepared c past wires) (ready:Needs (plan c ix) hm wires q (atTime t q K))
    (coords:∀x i,1≤(atTime t q K).take (.coordinate x i)):
    ∀B∈parts (key (q:=q) c ix hm past wires (atTime t q K)),
      redDegree (BankNetwork.graph sys q) (parts (key c ix hm past wires (atTime t q K))) B≤m+70:=by
  classical
  let A:=atTime t q K
  let R:=RawHistory.remaining (net (plan c ix) hm d) q past
  let G:=BankNetwork.graph R q
  have eq:color (q:=q) R A=color (q:=q) sys A:=by funext x;cases x <;> rfl
  have run:=RawHistory.interval (d:=d) (plan c ix) hm bd q past pick t 0 K (Nat.zero_le _) ord act
  rw [PortIncidence.zeroParts] at run
  change Relation.ReflTransGen (Step G (m+65)) (singletonPartition _) (parts (color R A)) at run
  rw [eq] at run
  have base:∀B∈parts (color (q:=q) sys A),redDegree G (parts (color sys A)) B≤m+65:=
    WireBanks.endDegree G (VariableEnds.changeInstances G (m+65) (color sys A) run)
  have included:VariableSpine.Previously c past pick (Finset.univ:Finset (Wire c n)):=fun _ _ _=>⟨Finset.mem_univ _,Finset.mem_univ _⟩
  have rank:=VariableSpine.stageWidth c ix hm past wires A bd room done ready coords pick Finset.univ included none 0 base
  have completed:VariableSpine.assigned (n:=n) (d:=d) c past Finset.univ none 0=route c past:=by
    funext h
    cases eq:info c h with
    | none=>simp [VariableSpine.assigned,route,eq]
    | some z=>obtain ⟨e,j⟩:=z;simp [VariableSpine.assigned,eq]
  have fixed:VariableSpine.paint (q:=q) c ix hm past wires A Finset.univ none 0=key c ix hm past wires A:=by
    funext x;simp only [VariableSpine.paint,completed,key,heldLabel,VariableSpine.finalHold]
  rw [fixed] at rank
  exact rank

theorem finalBound {U:Type} [DecidableEq U] (G:SimpleGraph U) (b:ℕ) {P Q:Blocks U}
    (run:Relation.ReflTransGen (Step G b) P Q) (first:∀B∈P,redDegree G P B≤b):
    ∀B∈Q,redDegree G Q B≤b:=by
  cases run with
  | refl=>exact first
  | tail prev step=>exact step.2

theorem liftCap {U:Type} [DecidableEq U] {G:SimpleGraph U} {P Q:Blocks U} {a b:ℕ} (le:a≤b)
    (run:Relation.ReflTransGen (Step G a) P Q):Relation.ReflTransGen (Step G b) P Q:=
  Relation.ReflTransGen.mono (fun _ _ s=>⟨s.1,fun B hB=>(s.2 B hB).trans le⟩) _ _ run

theorem gather (past:Finset (Atom X l)) (wires:Finset (Wire c n)) (bd:Bounded (plan c ix)) (pick:X→Fin l)
    (t:Times (P c n d) (F c n d) m) (K:ℕ) (ord:Ordered sys t q K)
    (fresh:∀x:X,(x,pick x)∉past) (active:Active past pick (atTime t q K)) (room:2*l≤2*d+2)
    (done:Prepared c (nextLabels past pick) wires) (ready:Needs (plan c ix) hm wires q (atTime t q K))
    (coords:∀x i,1≤(atTime t q K).take (.coordinate x i))
    (banks:∀x g,q≤(atTime t q K).group (.raw x (pick x) g))
    (guards:∀x,q≤(atTime t q K).take (.signal (.guard x (pick x)))):
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+88))
      (parts (key (q:=q) c ix hm past wires (atTime t q K)))
      (parts (pendingKey c ix hm past wires pick (atTime t q K))):=by
  classical
  let A:=atTime t q K
  let H:=BankNetwork.graph sys q
  let start:=key (q:=q) c ix hm past wires A
  let ends:=endsKey (q:=q) c ix hm past wires pick A
  let bank:=bankKey (q:=q) c ix hm past wires pick A
  have old:Prepared c past wires:=fun a ha=>done a (Finset.mem_union_left _ ha)
  have held:VariableEnds.prepared c pick wires:=fun x=>done (x,pick x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  have w₀:∀B∈parts start,redDegree H (parts start) B≤m+70:=settledWidth c ix hm past wires pick bd t K ord active room old ready coords
  have red {I:Type} [DecidableEq I] (tag:V c ix hm d q→I) (k:ℕ) (bound:∀B∈parts tag,redDegree H (parts tag) B≤k) (u:V c ix hm d q):
      (mixed H (bag tag u) (parts tag)).ncard≤k+1:=by
    have cap:=bound _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
    exact (WireBanks.mass (G:=H) (C:=bag tag u) (P:=parts tag)).trans (by omega)
  have s₁:Relation.ReflTransGen (Step H (m+82)) (parts start) (parts ends):=
    nextEnds c ix hm past wires pick A fresh held banks (fun u=>(red start _ w₀ u).trans (by omega))
  have w₁:=finalBound H (m+82) s₁ (fun B h=>(w₀ B h).trans (by omega))
  have s₂:Relation.ReflTransGen (Step H (m+85)) (parts ends) (parts bank):=
    nextRaw c ix hm past wires pick A fresh coords guards (red ends _ w₁)
  have w₂:=finalBound H (m+85) s₂ (fun B h=>(w₁ B h).trans (by omega))
  have s₃:=nextHub c ix hm past wires pick A fresh room old ready held coords guards (red bank _ w₂)
  rw [joinedParts c ix hm past wires pick A fresh] at s₃
  exact VariableHistory.retype H (m+88) start (pendingKey c ix hm past wires pick A)
    (((liftCap (by omega) s₁).trans (liftCap (by omega) s₂)).trans s₃)

/--
---
conclusion: Lax552819.VariableJoin.route
---
After the new raw paths are delivered, their output and entry ports can be grouped, followed by their raw banks. An old variable block can meet only its coordinates and its first path position. Joining it to the new raw bank, output and private guard adds at most 2 possible neighbors to the bound for gathering a single label. The resulting partition is the starting partition for absorbing the new paths. Concatenate the binary sequences, retaining every previous route.
-/
theorem routeLabels (past:Finset (Atom X l)) (wires:Finset (Wire c n)) (bd:Bounded (plan c ix)) (pick:X→Fin l)
    (t:Times (P c n d) (F c n d) m) (K:ℕ) (ord:Ordered sys t q K)
    (fresh:∀x:X,(x,pick x)∉past) (active:Active past pick (atTime t q K)) (room:2*l≤2*d+2)
    (done:Prepared c (nextLabels past pick) wires) (ready:Needs (plan c ix) hm wires q (atTime t q K))
    (coords:∀x i,1≤(atTime t q K).take (.coordinate x i))
    (banks:∀x g,q≤(atTime t q K).group (.raw x (pick x) g))
    (guards:∀x,q≤(atTime t q K).take (.signal (.guard x (pick x)))):
    Relation.ReflTransGen (Step (BankNetwork.graph sys q) (m+88))
      (parts (key (q:=q) c ix hm past wires (atTime t q K)))
      (parts (key c ix hm (nextLabels past pick) wires (atTime t q K))):=by
  classical
  let A:=atTime t q K
  let H:=BankNetwork.graph sys q
  have start:=gather c ix hm past wires bd pick t K ord fresh active room done ready coords banks guards
  have current:Active (nextLabels past pick) pick A:=by
    intro x b g positive
    rcases active x b g positive with h|e
    · exact .inl (Finset.mem_union_left _ h)
    · exact .inr e
  have finish:=Lax552819.VariableSpine.absorb c ix hm past wires bd pick t K ord current room done ready coords
  exact start.trans (liftCap (by omega) (VariableHistory.retype H _ _ _ finish))
end Lax552819Proofs.VariableJoin
