import Lax552819.RawStart
import Lax552819Proofs.BankModel
import Lax552819Proofs.PortActivation
import Mathlib.Tactic

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.RawStart
open Lax552819 Lax552819.RawStart
open BankNetwork BankModel PortPhysical PortEvents ContractionStages Lax228581.TwinWidth
open Lax552819.GridStrips (parts bag)
variable {P X E : Type} {l m q N : ℕ} (d : Net P X E m l)

private theorem target_ordinary (e : E) (g : Fin (groups m)) (p : Place P X m)
    (h : role d (.ordinary e g) p=.target) : ∃i,p=.signal (d.target e i) := by
  classical
  cases p with
  | signal u =>
    by_cases target : ∃t,u=d.target e t ∧ groupOf (d.bound e) t=g
    · obtain ⟨t,rfl,_⟩:=target;exact ⟨t,rfl⟩
    · simp only [role,if_neg target] at h
      split_ifs at h
  | coordinate | spare => simp [role] at h

private theorem target_raw (x : X) (b : Fin l) (g : Fin (groups m)) (p : Place P X m)
    (h : role d (.raw x b g) p=.target) : ∃i,p=.signal (d.source x b i) := by
  classical
  cases p with
  | signal u =>
    by_cases target : ∃i,u=d.source x b i ∧ groupOf le_rfl i=g
    · obtain ⟨i,rfl,_⟩:=target;exact ⟨i,rfl⟩
    · simp only [role,if_neg target] at h
      split_ifs at h
  | coordinate y i => dsimp only [role] at h;split_ifs at h
  | spare => simp [role] at h

private theorem bit_raw (x : X) (b : Fin l) (g : Fin (groups m)) (p : Place P X m) (i : Fin m)
    (h : role d (.raw x b g) p=.source i) : p=.coordinate x i := by
  classical
  cases p with
  | signal u => dsimp only [role] at h;split_ifs at h
  | coordinate y j =>
    by_cases e : x=y
    · subst y;have eq : j=i := by simpa [role] using h
      rw [eq]
    · simp [role,e] at h
  | spare => simp [role] at h

variable [Fintype P] [Fintype X] [Fintype E] [DecidableEq P] [DecidableEq X] [DecidableEq E]
private theorem mem_port (pick : X→Fin l) (p : Place P X m) :
    p∈(batch d pick).ports ↔ selectedPort d pick p := by classical simp [batch]
private theorem mem_bank (pick : X→Fin l) (f : Family E X l m) :
    f∈(batch d pick).banks ↔ selectedBank pick f := by classical simp [batch]

theorem can (q : ℕ) (dis : Separate d) (pick : X→Fin l) :
    CanSweep (system d q) initial (batch d pick) (fun _=>false) := by
  classical
  refine ⟨?_,fun _ _=>rfl,?_,?_,?_⟩
  · intro p hp
    obtain ⟨x,i,rfl⟩:=(mem_port d pick p).mp hp
    rfl
  · intro f p h
    rw [mem_port,mem_bank]
    cases f with
    | ordinary e g =>
      obtain ⟨i,rfl⟩:=target_ordinary d e g p h
      exact ⟨False.elim,fun ⟨x,k,eq⟩=>(dis.external e i x (pick x) k (Place.signal.inj eq)).elim⟩
    | raw x b g =>
      obtain ⟨i,rfl⟩:=target_raw d x b g p h
      change (b=pick x) ↔ _
      constructor
      · rintro rfl;exact ⟨x,i,rfl⟩
      · rintro ⟨y,j,eq⟩
        obtain ⟨rfl,eq⟩:=dis.distinct x b i y (pick y) j (Place.signal.inj eq)
        exact eq
  · intro f p h
    cases f with
    | ordinary e g => obtain ⟨i,rfl⟩:=target_ordinary d e g p h;rfl
    | raw x b g => obtain ⟨i,rfl⟩:=target_raw d x b g p h;rfl
  · intro f p i role _ selected
    obtain h|never:=selected
    · cases f with
      | ordinary e g => exact ((mem_bank d pick _).mp h).elim
      | raw x b g =>
        obtain rfl:=bit_raw d x b g p i role
        exact .inr le_rfl
    · exact (Nat.not_lt_zero _ never).elim

private theorem owner (pick : X→Fin l) (p : Place P X m) (f : Family E X l m)
    (h : f∈incident (system d q) (sweepCut initial (batch d pick) q q) p) :
    ∃ x g, f=.raw x (pick x) g ∧
      ((∃i,p=.coordinate x i) ∨ ∃i,p=.signal (d.source x (pick x) i)) := by
  classical
  obtain ⟨_,on,dyn⟩:=Finset.mem_filter.mp h
  have selected : f∈(batch d pick).banks := by
    by_contra off
    simp [sweepCut,off,initial] at on
  have b:=(mem_bank d pick f).mp selected
  cases f with
  | ordinary e g => exact b.elim
  | raw x v g =>
    change v=pick x at b
    subst v
    refine ⟨x,g,rfl,?_⟩
    cases e : role d (.raw x (pick x) g) p with
    | source i => exact .inl ⟨i,bit_raw d x (pick x) g p i e⟩
    | target => exact .inr (target_raw d x (pick x) g p e)
    | absent | uniform => simp [system,e,dynamic] at dyn

theorem incidence_bound (pick : X→Fin l) (dis : Separate d) (p : Place P X m) :
    (incident (system d q) (sweepCut initial (batch d pick) q q) p).card≤groups m := by
  classical
  let S := incident (system d q) (sweepCut initial (batch d pick) q q) p
  change S.card≤_
  by_cases occupied : S.Nonempty
  · obtain ⟨first,hf⟩:=occupied
    obtain ⟨x,g,_,whereX⟩:=owner d pick p first hf
    let Z := Finset.univ.image (Family.raw (E:=E) x (pick x) : Fin (groups m)→Family E X l m)
    have sub : S⊆Z := by
      intro f hit
      obtain ⟨y,k,rfl,whereY⟩:=owner d pick p f hit
      have eq : x=y := by
        rcases whereX with ⟨i,ex⟩|⟨i,ex⟩ <;> rcases whereY with ⟨j,ey⟩|⟨j,ey⟩
        · exact (Place.coordinate.inj (ex.symm.trans ey)).1
        · have impossible := ex.symm.trans ey;contradiction
        · have impossible := ex.symm.trans ey;contradiction
        · exact (dis.distinct _ _ _ _ _ _ (Place.signal.inj (ex.symm.trans ey))).1
      subst y;exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))
  · rw [Finset.not_nonempty_iff_eq_empty.mp occupied];simp

private theorem singleton_start (q : ℕ) : parts (color (q:=q) (system d q) initial)=singletonPartition _ := by
  classical
  have injective : Function.Injective (color (q:=q) (system d q) initial) := by
    intro x y eq
    cases x with
    | bank f j w => cases y with
      | port p u => simp [color,initial] at eq
      | bank f' j' w' => simpa [color,initial] using eq
    | port p u => cases y with
      | bank f j w => simp [color,initial] at eq
      | port p' v =>
        have places := (Key.port.inj eq).1
        subst p'
        cases p with
        | signal p => simpa [color,initial] using eq
        | coordinate x i =>
          exact congrArg (fun z : Fin 1=>(V.port (Place.coordinate x i) z : Points d q)) (Subsingleton.elim (α:=Fin 1) u v)
        | spare => exact congrArg (fun z : Fin 1=>(V.port Place.spare z : Points d q)) (Subsingleton.elim (α:=Fin 1) u v)
  apply Finset.image_congr
  intro x _
  ext y
  simp [bag,injective.eq_iff]

/--
---
conclusion: Lax552819.RawStart.start
---
At any signal or coordinate all incident grouped banks come from one selected variable. There are at most $\lceil m/32\rceil$ such groups. The starting partition has singleton blocks, so the simultaneous sweep starts on the original graph.
-/
theorem start (num : Vertex P X E m q l≃Fin N) (hq : 0<q) (dis : Separate d) (pick : X→Fin l) :
    Relation.ReflTransGen (Step ((graph d num).edges.comap ((equiv d).trans num)) (m+65))
      (singletonPartition _) (parts (color (system d q) (sweepCut initial (batch d pick) q q))) := by
  have step := BankModel.physical_sweep d num hq initial (batch d pick) (fun _=>false) false
    (fun _ h=>by contradiction) (can d q dis pick) (groups m) (incidence_bound d pick dis)
  have bound : 4*groups m+1≤m+65 := by unfold groups;omega
  simpa only [singleton_start,if_false,max_eq_right bound,Bool.false_eq_true] using step


section Program
open PortProgram PortPaths
variable {v f n : ℕ} (c : Program X m l v f) (ix : Atom X l ≃ Fin n) (hm : 0<m) (len : ℕ)

omit [DecidableEq X] [Fintype X] in
/--
---
conclusion: Lax552819.RawStart.program_separate
---
The raw signal name determines the variable and label. The destination of each external wire is an occurrence, dedicated input, collector, distributor or guard. None can enter a raw output.
-/
theorem program_separate : Separate (net (plan c ix) hm len) := by
  refine ⟨?_,?_⟩
  · intro x b i y b' j eq
    change Name.full (SignalName.raw (x,b)) i=Name.full (SignalName.raw (y,b')) j at eq
    exact Prod.mk.inj (SignalName.raw.inj (Name.full.inj eq).1)
  · intro e t x b i clash
    cases e with
    | enter | next => contradiction
    | formula gate => have bad := (Name.full.inj clash).1;contradiction
    | leave wire =>
      cases wire <;> simp [net,plan,terminal] at clash <;> (have bad := (Name.full.inj clash).1;contradiction)

end Program

section Forest
open ProjectionGames PortConstruction PortAssembly
variable {g : Game} {m L d N : ℕ} (o : Order g m L) (hm : 0<m) (num : Vertices o d (2^m)≃Fin N)
/--
---
conclusion: Lax552819.RawStart.perfect_start
---
Take the values selected by a single perfect game labeling. They activate the retained roots under the formula rules. On the entire graph they admit a binary contraction of width at most $m+65$ that makes every selected raw output port ready.
-/
theorem perfect_start (yes : Perfect g) : ∃ pick : Var g L→Fin (L+1),
    (∀ i : Root g m L, PortActivation.round (program o) (fun a=>pick a.1=a.2) (height i.1+1)
      ((program o).root (o.roots i))) ∧
    Starts (forest (d:=d) o hm) num pick := by
  obtain ⟨pick,active⟩:=PortActivation.ready o yes
  exact ⟨pick,active,start _ num (Nat.two_pow_pos _) (program_separate (program o) o.atoms hm d) pick⟩

end Forest
end Lax552819Proofs.RawStart
