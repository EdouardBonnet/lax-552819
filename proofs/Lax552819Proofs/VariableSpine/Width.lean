import Lax552819Proofs.VariableSpine.Endpoints
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.VariableSpine
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.RoutedPaths Lax552819.LabelSteps
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (labels:Finset (Atom X l)) (wires:Finset (Wire c n))
local notation "sys" => system (net (plan c ix) hm d) q

variable (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)

theorem unchangedFree (stage:H c n d→C c n d) (x:V c ix hm d q):
    holdAt c ix hm labels wires stage x=none ↔ frozen c ix hm labels wires x=none:=by
  cases z:zone (plan c ix) hm wires x with
  | none=>simp [holdAt,z]
  | some h=>simp [holdAt,z,VariableHistory.fromWire c ix hm labels wires x h z]

theorem fixedTargets (room:2*l≤2*d+2) (done:Prepared c labels wires) (ready:Needs (plan c ix) hm wires q A)
    (coords:∀x i,1≤A.take (.coordinate x i)) (pick:X→Fin l) (seen:Finset (Wire c n))
    (old:Previously c labels pick seen) (now:Option (Wire c n)) (k:ℕ) (v:C c n d):
    ∃N:Finset (C c n d ⊕ Base c ix hm d q),N.card≤m+4 ∧ ∀x y:V c ix hm d q,
      holdAt c ix hm labels wires (assigned c labels seen now k) x=some v → (BankNetwork.graph sys q).Adj x y →
      paint c ix hm labels wires A seen now k y∈N:=by
  classical
  let stage:=assigned (d:=d) c labels seen now k
  have near (i:C c n d) (kind:(∃x,i=.hub x) ∨ ∃a,i=.entry a) :=by
    let N:=nearContacts (q:=q) c ix hm pick stage i
    exact show ∃N:Finset (C c n d ⊕ Base c ix hm d q),N.card≤m+4 ∧ ∀x y:V c ix hm d q,
        holdAt c ix hm labels wires stage x=some i → (BankNetwork.graph sys q).Adj x y → paint c ix hm labels wires A seen now k y∈N from by
      refine ⟨N,nearSize c ix hm pick stage i,?_⟩
      intro x y own edge
      cases z:zone (plan c ix) hm wires x with
      | none=>
        have fixed:frozen c ix hm labels wires x=some i:=by simpa [holdAt,z] using own
        exact physicalNear c ix hm labels wires A room done coords pick seen old now k x y i z fixed edge
      | some h=>
        have eq:stage h=i:=by simpa [holdAt,z] using own
        rcases kind with ⟨w,rfl⟩|⟨a,rfl⟩ <;> rcases choice c labels seen now k h with h'|⟨w,j,h'⟩ <;>
          have bad:=h'.symm.trans eq <;> cases bad
  cases v with
  | hub x=>exact near _ (.inl ⟨x,rfl⟩)
  | entry a=>exact near _ (.inr ⟨a,rfl⟩)
  | wire h=>
    obtain ⟨N,cap,hit⟩:=wireNeighbors c ix hm labels wires A ready seen now k h
    exact ⟨N,cap.trans (by omega),fun x y own adj=>hit x y (by simp [paint,heldLabel,own]) adj⟩
  | spine v i=>
    obtain ⟨N,cap,hit⟩:=physicalSpine c ix hm labels wires A room ready seen now k v i
    exact ⟨N,cap,fun x y own adj=>hit x y (by simp [paint,heldLabel,own]) adj⟩

noncomputable def activeBudget (bd:Bounded (plan c ix)) (stage:H c n d→C c n d) : Base c ix hm d q→Finset (C c n d)
  | .port (.coordinate x _) _=>{.hub x}
  | .port (.signal s) _=>(WireBanks.incidence (plan c ix) hm bd s).image (fun e=>stage (.inr e))
  | _=>∅

theorem budgetSize (bd:Bounded (plan c ix)) (stage:H c n d→C c n d) (z:Base c ix hm d q):
    (activeBudget c ix hm bd stage z).card≤5:=by
  cases z with
  | bank=>exact Nat.zero_le _
  | port p _=>cases p with
    | spare=>exact Nat.zero_le _
    | coordinate=>simp [activeBudget]
    | signal s=>exact Finset.card_image_le.trans (Lax552819.PortIncidence.neighbors _ bd hm s).choose_spec.1

theorem wireBorder (bd:Bounded (plan c ix)) (done:Prepared c labels wires) (stage:H c n d→C c n d) (x y:V c ix hm d q) (v:C c n d)
    (free:holdAt c ix hm labels wires stage x=none) (own:holdAt c ix hm labels wires stage y=some v)
    (edge:(BankNetwork.graph sys q).Adj x y):
    v∈activeBudget c ix hm bd stage (color sys A x):=by
  have free':=(unchangedFree c ix hm labels wires stage x).mp free
  cases x with
  | bank f j w=>
    cases final:frozen c ix hm labels wires y with
    | none=>have absent:=(unchangedFree c ix hm labels wires stage y).mpr final;rw [absent] at own;contradiction
    | some p=>
      have impossible:=VariableHistory.boundary c ix hm labels wires bd done A (.bank f j w) y p free' final edge
      simp [VariableHistory.possible,BankNetwork.color] at impossible
  | port p u=>cases y with
    | port=>simp [BankNetwork.graph,SimpleGraph.fromRel,rel] at edge
    | bank f b w=>cases f with
      | ordinary e g=>
        by_cases on:enabled wires e=true
        · have eq:stage (.inr e)=v:=by simpa [holdAt,zone,on] using own
          obtain rfl:=eq
          obtain ⟨s,rfl,hit⟩:=WireBanks.fromPort (plan c ix) hm edge
          apply Finset.mem_image.mpr
          have near:=(Lax552819.PortIncidence.neighbors (plan c ix) bd hm s).choose_spec
          rcases hit with ⟨i,h⟩|⟨i,h⟩
          · exact ⟨e,near.2.1 e i h,rfl⟩
          · exact ⟨e,near.2.2 e i h,rfl⟩
        · simp [holdAt,zone,on,frozen,bankCell] at own
      | raw t a g=>
        by_cases mem:(t,a)∈labels
        · have eq:(Cell.hub t:C c n d)=v:=by simpa [holdAt,zone,frozen,bankCell,mem] using own
          obtain rfl:=eq
          rcases VariableEnds.rawEnds c ix hm edge with ⟨i,rfl⟩|⟨i,rfl⟩|rfl
          · exact Finset.mem_singleton_self _
          · simp [frozen,portCell,endpoint,mem] at free'
          · simp [frozen,portCell,endpoint,mem] at free'
        · simp [holdAt,zone,frozen,bankCell,mem] at own

theorem uniformStage (stage:H c n d→C c n d):
    HoldChain.uniform (holdAt c ix hm labels wires stage) (parts (color (q:=q) sys A)):=by
  intro B hb x hx y hy
  obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hb
  have eq:color sys A x=color sys A y:=(Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  cases x with
  | bank f j w=>cases y with
    | port=>contradiction
    | bank e k z=>obtain rfl:f=e:=(Key.bank.inj eq).1;cases f <;> rfl
  | port p i=>cases y with
    | bank=>contradiction
    | port n j=>
      obtain rfl:p=n:=(Key.port.inj eq).1
      cases p with
      | coordinate|spare=>rfl
      | signal s=>cases s <;> rfl

private theorem fixedMass {U I K:Type} [Fintype U] [DecidableEq U] [DecidableEq I] [DecidableEq K]
    (H:SimpleGraph U) (held:U→Option I) (f:U→K) (i:I) (N:Finset K)
    (cover:∀x y,held x=some i → H.Adj x y → f y∈N):
    (mixed H (FrozenSweep.cell held i) (parts f)).ncard≤N.card:=by
  have sub:mixed H (FrozenSweep.cell held i) (parts f)⊆(N.image (fiber f):Set (Finset U)):=by
    rintro B ⟨inSet,bad⟩
    obtain ⟨x,hx,y,hy,edge⟩:=ContractionStages.touches H bad
    have owned:held x=some i:=(Finset.mem_filter.mp hx).2
    obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp inSet
    have eq:f y=f v:=(LabelSteps.fiber_mem f).mp hy
    exact Finset.mem_image.mpr ⟨f y,cover x y owned edge,congrArg (fiber f) eq⟩
  exact ((Set.ncard_le_ncard sub).trans_eq (Set.ncard_coe_finset _)).trans Finset.card_image_le

private theorem keptMass {U I J:Type} [Fintype U] [DecidableEq U] [DecidableEq I] [DecidableEq J]
    (H:SimpleGraph U) (held:U→Option I) (base:U→J) (ok:HoldChain.uniform held (parts base)) (i:I) (N:Finset (I⊕J))
    (cover:∀x y,held x=some i → H.Adj x y → heldLabel held base y∈N):
    (mixed H (FrozenSweep.cell held i) (HoldChain.keep held (parts base))).ncard≤N.card:=by
  rw [HoldChain.represents held base ok]
  exact fixedMass H held (heldLabel held base) i N cover

private theorem widthRetype {U K:Type} {F₁ F₂:Fintype U} {D₁ D₂:DecidableEq U} {K₁ K₂:DecidableEq K}
    (G:SimpleGraph U) (f:U→K) (b:ℕ)
    (old:∀B∈@parts U K F₁ D₁ K₁ f,redDegree G (@parts U K F₁ D₁ K₁ f) B≤b):
    ∀B∈@parts U K F₂ D₂ K₂ f,redDegree G (@parts U K F₂ D₂ K₂ f) B≤b:=by
  obtain rfl:F₁=F₂:=Subsingleton.elim _ _
  obtain rfl:D₁=D₂:=Subsingleton.elim _ _
  obtain rfl:K₁=K₂:=Subsingleton.elim _ _
  exact old

theorem stageWidth (bd:Bounded (plan c ix)) (room:2*l≤2*d+2) (done:Prepared c labels wires)
    (ready:Needs (plan c ix) hm wires q A) (coords:∀x i,1≤A.take (.coordinate x i))
    (pick:X→Fin l) (seen:Finset (Wire c n)) (old:Previously c labels pick seen) (now:Option (Wire c n)) (k:ℕ)
    (baseWidth:∀B∈parts (color (q:=q) sys A),redDegree (BankNetwork.graph (RawHistory.remaining (net (plan c ix) hm d) q labels) q) (parts (color sys A)) B≤m+65):
    ∀B∈parts (paint (q:=q) c ix hm labels wires A seen now k),redDegree (BankNetwork.graph sys q) (parts (paint c ix hm labels wires A seen now k)) B≤m+70:=by
  classical
  let H:=BankNetwork.graph sys q
  let G:=BankNetwork.graph (RawHistory.remaining (net (plan c ix) hm d) q labels) q
  let stage:=assigned (d:=d) c labels seen now k
  let held:=holdAt (q:=q) c ix hm labels wires stage
  let base:=color (q:=q) sys A
  let f:=paint (q:=q) c ix hm labels wires A seen now k
  have equals:=HoldChain.represents held base (uniformStage c ix hm labels wires A stage)
  let P:=parts base
  have capped:∀B∈HoldChain.keep held P,redDegree H (HoldChain.keep held P) B≤max (m+65+5) (m+4):=by
    apply HoldChain.staticBound held H G (m+65) 5 (m+4) _ _ _ baseWidth
    · intro x y hx hy
      exact VariableHistory.agree c ix hm labels wires x y ((unchangedFree c ix hm labels wires stage x).mp hx) ((unchangedFree c ix hm labels wires stage y).mp hy)
    · intro C hc free
      obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hc
      refine ⟨activeBudget c ix hm bd stage (base v),budgetSize c ix hm bd stage _,?_⟩
      intro x hx y i edge own
      have eq:base x=base v:=(Finset.mem_filter.mp hx).2
      rw [←eq]
      exact wireBorder c ix hm labels wires A bd done stage x y i (free x hx) own edge
    · intro i
      obtain ⟨N,cap,cover⟩:=fixedTargets c ix hm labels wires A room done ready coords pick seen old now k i
      change (mixed H (FrozenSweep.cell held i) (HoldChain.keep held (parts base))).ncard≤m+4
      exact (keptMass H held base (uniformStage c ix hm labels wires A stage) i N cover).trans cap
  change ∀B∈HoldChain.keep held (parts base),_ at capped
  rw [equals,show max (m+65+5) (m+4)=m+70 by omega] at capped
  exact widthRetype H (heldLabel held base) (m+70) capped

end Lax552819Proofs.VariableSpine
