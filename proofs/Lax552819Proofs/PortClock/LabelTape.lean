import Lax552819Proofs.OrderedStage
import Lax552819Proofs.TimedWriter

namespace Lax552819Proofs.LabelTape
open Lax552819 Lax552819.GridStrips Lax552819.ContractionStages Lax228581.TwinWidth
open Lax552819.Widths Lax552819.Algorithms Lax434930.PolynomialTime Lax429075.Encoding
open Lax552819Proofs.TableWriter Lax552819Proofs.CertificateConversion.Checks Lax552819Proofs.Directory
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity Lax253009Proofs.RegisteredBridge
variable {V : Type} [Fintype V] [DecidableEq V]

def different (f g : V→ℕ) := ∃v w,(f v=f w ∧ g v≠g w) ∨ (f v≠f w ∧ g v=g w)

theorem distinct_parts (f g : V→ℕ) : different f g ↔ parts f≠parts g := by
  classical
  constructor
  · rintro ⟨v,w,split⟩ same
    have eq:(f v=f w) ↔ g v=g w:=by
      rw [←OrderedStage.together,←OrderedStage.together g,same]
    exact split.elim (fun h=>h.2 (eq.mp h.1)) (fun h=>h.1 (eq.mpr h.2))
  · intro distinct
    by_contra! no
    apply distinct
    apply Finset.image_congr
    intro v _
    ext w
    simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro e;by_contra bad;exact no ⟨_,_,Or.inl ⟨e,bad⟩⟩
    · intro e;by_contra bad;exact no ⟨_,_,Or.inr ⟨bad,e⟩⟩

variable {G : Graph} {d : ℕ} (key : ℕ→Fin G.n→ℕ) (ticks : ℕ)
  (start : parts (key 0)=singletonPartition _)
  (finish : (parts (key ticks)).card≤1)
  (legal : ∀t<ticks,parts (key t)=parts (key (t+1)) ∨ Step G.edges d (parts (key t)) (parts (key (t+1))))

noncomputable def tape : TimedWriter.Tape G d := by
  classical
  exact {ticks,state:=fun t=>parts (key t),keep:=fun t=>decide (different (key t) (key (t+1))),starts:=start,ends:=finish
         unchanged:=fun t _ h=>Eq.symm ((not_not.mp ∘ mt (distinct_parts ..).mpr) (of_decide_eq_false h))
         merges:=fun t hT keep=>(legal t hT).resolve_left ((distinct_parts ..).mp (of_decide_eq_true keep))}

section Reader
variable {X Y : Type} {enc : X→Word} {src : Y→Word} {n : X→ℕ}
def Reads (enc : X→Word) (key : (x : X)→ℕ→Fin (n x)→ℕ) : Prop :=
  ∀{Z : Type} {input : Z→Word} (base : Z→X), Writes input (enc ∘ base) →
    ∀time : Z→ℕ, Counts input time → ∀v : (z : Z)→Fin (n (base z)), Counts input (fun z=>(v z).val) →
      Counts input (fun z=>key (base z) (time z) (v z))

variable {key : (x : X)→ℕ→Fin (n x)→ℕ}
theorem round (read : Reads enc key) (hn : Counts enc n) (base : Y→X) (hb : Writes src (enc ∘ base)) (time : Y→ℕ)
    (clock : Counts src time) :
    Check src (fun y=>different (key (base y) (time y)) (key (base y) (time y+1))) ∧
    Writes src (fun y=>matrix (n (base y)) (fun i j=>key (base y) (time y) i=key (base y) (time y) j)) := by
  let N y:=n (base y)
  let E:=(y:Y)×Fin (N y)
  let D:=(p:E)×Fin (N p.1)
  let b (p:D):=base p.1.1
  let i (p:D):=p.1.2
  let j (p:D):=p.2
  let e:=indexed (indexed src N) (fun p:E=>N p.1)
  have input:Writes e (enc ∘ b):=hb.lift.lift
  have ri:Counts e (fun p=>(i p).val):=(index (enc:=src) (n:=N)).lift
  have rj:Counts e (fun p=>(j p).val):=index
  have equalAt (t:Y→ℕ) (hc : Counts src t) : Check e (fun p=>key (b p) (t p.1.1) (i p)=key (b p) (t p.1.1) (j p)) :=
    Check.eq (read b input _ hc.lift.lift i ri) (read b input _ hc.lift.lift j rj)
  have old:=equalAt time clock
  have next:=equalAt (fun y=>time y+1) (clock.add (Counts.const 1))
  have dimension:Counts src N:=Counts.comp hb hn
  exact ⟨checked_exists dimension (checked_exists dimension.lift ((old.and next.not).or (old.not.and next))),
    checked_matrix dimension _ old⟩
end Reader

theorem family {graphs : Word→Graph} {d : ℕ} (ticks : Word→ℕ) (key : (x : Word)→ℕ→Fin (graphs x).n→ℕ)
    (hg : Poly id Graph.bits graphs) (clock : Counts id ticks) (read : Reads id key)
    (start : ∀x,parts (key x 0)=singletonPartition _) (finish : ∀x,(parts (key x (ticks x))).card≤1)
    (legal : ∀x t,t<ticks x → parts (key x t)=parts (key x (t+1)) ∨ Step (graphs x).edges d (parts (key x t)) (parts (key x (t+1)))) :
    ∃ f : Family .twin,(∀x,f.graph x=graphs x) ∧ ∀x,width .twin (f.sequence x)≤d := by
  classical
  let T (x : Word):=tape (key x) (ticks x) (start x) (finish x) (legal x)
  have size : Counts id (fun x=>(graphs x).n):=first (Writes.ofPoly hg)
  have near (k : Word→ℕ):=round read size (fun p : (x : Word)×Fin (k x)=>p.1) base (fun p=>p.2.val) index
  apply Lax552819.TimedWriter.compile T hg (Writes.poly clock.encNat)
  · apply Writes.poly
    apply (enumerate (row:=fun x i=>[decide (different (key x i.val) (key x (i.val+1)))]) clock (near ticks).1.flag).congr
    intro x
    rw [List.ofFn_eq_map,←List.flatMap_def]
    change (List.finRange (ticks x)).flatMap (fun i=>[decide (different (key x i.val) (key x (i.val+1)))]) =
      (List.range (ticks x)).map (fun i=>decide (different (key x i) (key x (i+1))))
    let f (i : ℕ):=decide (different (key x i) (key x (i+1)))
    calc
      _=(List.range (ticks x)).flatMap (fun i=>[f i]):=(flatMap_range_finRange _ _ _ (fun _ _=>rfl)).symm
      _=_:=by induction List.range (ticks x) with
              | nil=>rfl
              | cons i xs ih=>simp only [List.flatMap_cons,List.map_cons,List.singleton_append,ih];rfl
  · apply Writes.poly
    let k x:=ticks x+1
    apply (enumerate (row:=fun x i=>matrix (graphs x).n (fun a b=>key x i.val a=key x i.val b)) (clock.add (Counts.const 1)) (near k).2).congr
    intro x
    rw [List.ofFn_eq_map,←List.flatMap_def]
    apply (flatMap_range_finRange _ _ _ ?_).symm
    intro i _
    change matrix _ (fun a b=>∃C∈parts (key x i),a∈C ∧ b∈C)=matrix _ (fun a b=>key x i a=key x i b)
    apply congrArg (matrix _)
    funext a b
    exact propext (OrderedStage.together _ a b)
end Lax552819Proofs.LabelTape
namespace Lax552819Proofs.LabelTape
open Lax552819 GridStrips ContractionStages Lax228581.TwinWidth
variable {V W K H : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [DecidableEq K] [DecidableEq H]
theorem partsBy (f : V→K) (g : V→H) (same : ∀x y,f x=f y ↔ g x=g y) : parts f=parts g := by
  apply Finset.image_congr
  intro v _;ext w;simp [bag,same]

theorem relabelParts (e : V≃W) (k : V→K) : (parts k).image (Finset.image e)=parts (k ∘ e.symm) := by
  classical
  have bagAt (v : V) : (bag k v).image e=bag (k ∘ e.symm) (e v):=by
    ext w
    simp only [Finset.mem_image,bag,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,Equiv.symm_apply_apply]
    constructor
    · rintro ⟨u,eq,rfl⟩;simpa using eq
    · intro eq;exact ⟨e.symm w,eq,e.apply_symm_apply _⟩
  ext A
  constructor
  · rintro h
    obtain ⟨B,hB,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hB
    exact Finset.mem_image.mpr ⟨e v,Finset.mem_univ _,(bagAt v).symm⟩
  · rintro h
    obtain ⟨w,_,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨bag k (e.symm w),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,by simpa using bagAt (e.symm w)⟩

theorem relabelStep {G : SimpleGraph V} {F : SimpleGraph W} (e : G ≃g F) {d : ℕ} {f : V→K} {g : V→H}
    (h : Step G d (parts f) (parts g)) : Step F d (parts (f∘e.toEquiv.symm)) (parts (g∘e.toEquiv.symm)) := by
  classical
  rw [←relabelParts,←relabelParts]
  have inj:=Finset.image_injective e.toEquiv.injective
  obtain ⟨⟨A,ha,B,hb,ne,eq⟩,degree⟩:=h
  constructor
  · refine ⟨A.image e.toEquiv,Finset.mem_image_of_mem _ ha,B.image e.toEquiv,Finset.mem_image_of_mem _ hb,fun h=>ne (inj h),?_⟩
    rw [eq,Finset.image_insert,Finset.image_union,Finset.image_erase inj,Finset.image_erase inj]
  · intro C hc
    obtain ⟨B,hB,rfl⟩:=Finset.mem_image.mp hc
    rw [Lax228581Proofs.Main.redDegree_image]
    exact degree B hB

structure Phase (V : Type) where
  ticks : ℕ
  key : ℕ→V→ℕ

def Phase.append (p q : Phase V) : Phase V :=
  ⟨p.ticks+q.ticks,fun t=>if t<p.ticks then p.key t else q.key (t-p.ticks)⟩

def Phase.Legal (p : Phase V) (G : SimpleGraph V) (d : ℕ) :=
  ∀t<p.ticks,parts (p.key t)=parts (p.key (t+1)) ∨ Step G d (parts (p.key t)) (parts (p.key (t+1)))

theorem Phase.append_pre (p q : Phase V) (seam : parts (p.key p.ticks)=parts (q.key 0)) {t : ℕ} (h : t≤p.ticks) :
    parts ((p.append q).key t)=parts (p.key t) := by
  rcases lt_or_eq_of_le h with low|rfl
  · simp [Phase.append,low]
  · simpa [Phase.append] using seam.symm

theorem Phase.append_post (p q : Phase V) (t : ℕ) : (p.append q).key (p.ticks+t)=q.key t := by
  simp [Phase.append]

theorem Phase.append_legal (p q : Phase V) (G : SimpleGraph V) {d : ℕ} (hp : p.Legal G d) (hq : q.Legal G d)
    (seam : parts (p.key p.ticks)=parts (q.key 0)) : (p.append q).Legal G d := by
  intro t ht
  by_cases low:t<p.ticks
  · rw [p.append_pre q seam low.le,p.append_pre q seam low]
    exact hp t low
  · let j:=t-p.ticks
    have atTime:t=p.ticks+j:=by dsimp [j];omega
    have next:j<q.ticks:=by change t<p.ticks+q.ticks at ht;omega
    rw [atTime,p.append_post,Nat.add_assoc,p.append_post]
    exact hq j next

end Lax552819Proofs.LabelTape
