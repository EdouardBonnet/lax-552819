import Lax552819Proofs.PortClock.Numbered

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.PortClock
open Lax552819 Lax552819.Widths PortProgram PortPaths PortPhysical PortNumber PortAssembly PortCore
open Lax552819Proofs.PortCore Lax552819.RoutedPaths Lax552819.RoutedTimetable Lax552819.GridInstance
open Lax434930.PolynomialTime Lax552819Proofs.PortGraphReader Lax552819Proofs.PortGraphReader.NumericCases
open Lax552819Proofs.TableWriter Lax552819Proofs.CertificateConversion.Checks Lax552819Proofs.PortCatalogTime
open ContractionStages GridStrips Lax228581.TwinWidth Lax552819Proofs.LabelTape
variable {X : Type} {enc : X→Word} {U : X→Type} {m l q : ℕ} {D : Data X m l}

structure Written (enc : X→Word) (num : Numbering U) (p : (x : X)→Phase (U x)) : Prop where
  ticks : Counts enc (fun x=>(p x).ticks)
  row : ∀{Y : Type} {src : Y→Word} (base : Y→X), Writes src (enc ∘ base) →
    ∀t : Y→ℕ, Counts src t → ∀u : (y : Y)→U (base y),Counts src (fun y=>value (num (base y)) (u y)) →
    Counts src (fun y=>(p (base y)).key (t y) (u y))

variable {num : Numbering U} {p s : (x : X)→Phase (U x)}
theorem Written.append (hp : Written enc num p) (hs : Written enc num s) :
    Written enc num (fun x=>(p x).append (s x)) := by
  refine ⟨hp.ticks.add hs.ticks,?_⟩
  intro Y src base wr t rt u ru
  have n:=Counts.comp wr hp.ticks
  have left:=hp.row base wr t rt u ru
  have right:=hs.row base wr _ (rt.sub n) u ru
  apply replace (chooseCount (Check.lt rt n) left right)
  intro y
  change (if t y<(p (base y)).ticks then (p (base y)).key (t y) (u y) else (s (base y)).key (t y-(p (base y)).ticks) (u y))=_
  by_cases early:t y<(p (base y)).ticks <;> simp [Phase.append,early]

theorem coarsen_read {F C : X→ℕ} {fine coarse : ∀x,U x→ℕ}
    (hf : Eval enc num fine) (hc : Eval enc num coarse) (rf : Counts enc F) (rc : Counts enc C) :
    Written enc num (fun x=>coarsen (fine x) (coarse x) (F x) (C x)) := by
  refine ⟨rc.mul rf,?_⟩
  intro Y src base wr t rt u ru
  have a:=hf.run base wr u ru
  have b:=hc.run base wr u ru
  have n:=Counts.comp wr rf
  have early:=Check.lt ((b.mul n).add a) rt
  have two:=Counts.const (enc:=src) 2
  apply replace (chooseCount early ((two.mul b).add (Counts.const 1)) (two.mul a))
  intro y
  dsimp only [coarsen,OrderedStage.key,Function.comp_apply]
  split <;> rfl

variable (h : Access enc D)
include h in
theorem middleRead (q : ℕ) : Eval enc (fun x=>D.num x q) (middle (q:=q) D) := by
  constructor
  intro Y src base wr u ru
  have bit:=(bankRead h q).run base wr u ru
  have own:=(ownerRead h q).run base wr u ru
  let two:=Counts.const (enc:=src) 2
  have test:=Check.eq bit (Counts.const 1)
  apply replace (chooseCount test (two.mul own) ((two.mul ru).add (Counts.const 1)))
  intro y
  cases eq:u y <;> rfl

include h in
theorem timetableRead (hm : 0<m) (q : ℕ) (hn : Counts enc (fun x=>(D.num x q).size)) :
    Written enc (fun x=>D.num x q) (fun x=>tapeAt D x q) := by
  let n x:=(D.num x q).size
  let L x:=2*D.d x+3
  let N x:=(D.wire x).size
  let two:=Counts.const (enc:=enc) 2
  let one:=Counts.const (enc:=enc) 1
  have len:Counts enc L:=(two.mul h.relays).add (Counts.const 3)
  have wires:Counts enc N:=wireSize h
  have C:Counts enc (fun x=>ownerCap (L x) (N x)) :=(two.mul ((len.add (wires.mul len)).add one)).add two
  have B:Counts enc (fun x=>middleCap (n x) (L x) (N x)):=(two.mul ((hn.add C).add one)).add two
  have first:=coarsen_read (Eval.self enc (fun x=>D.num x q)) (middleRead h q) (hn.add one) B
  have second:=coarsen_read (middleRead h q) (ownerRead h q) B C
  apply (first.append second).append
  refine ⟨((wires.mul len).add (two.mul len)).add one,?_⟩
  intro Y src base wr t rt u ru
  change Counts src (fun y=>stretch (owner D (base y) (u y)) (L (base y)) (N (base y)) (L (base y)) (t y)
    (point (D:=D) (base y) (named D (base y) (u y))))
  have pathLength : Counts src (fun y=>L (base y)):=Counts.comp (p:=base) (f:=L) wr len
  have wireCount : Counts src (fun y=>N (base y)):=Counts.comp (p:=base) (f:=N) wr wires
  exact stretchRead ((ownerRead h q).run base wr u ru) pathLength wireCount pathLength rt ((pointRead h q hm).run base wr u ru)

theorem toFamily (D : Data Word m l) (q : ℕ) (hm : 0<m)
    (h : Access id D) (hn : Counts id (fun x=>(D.num x q).size))
    [∀x,Fintype (D.var x)] [∀x,DecidableEq (D.var x)]
    (tree : ∀x,PortParents.TreeEdges (D.c x))
    (long : ∀x,length (D.var x) l (D.v x) (D.f x) (D.n x) m≤2*D.d x+2) :
    let graphs x:=PortPhysical.graph (D.model x hm) (D.num x q).equiv
    ∃ f : Algorithms.Family .twin,(∀x,f.graph x=graphs x) ∧ ∀x,width .twin (f.sequence x)≤budget m q l := by
  intro graphs
  let p x:=tapeAt D x q
  let num x:=(D.num x q).equiv
  let ticks x:=(p x).ticks
  let key (x : Word) (t : ℕ) (i : Fin (graphs x).n):=(p x).key t ((num x).symm i)
  have read:=timetableRead h hm q hn
  have give : Reads id key:=by
    intro Z input base wr t ht v hv
    have r : Counts input (fun z=>value (D.num (base z) q) ((num (base z)).symm (v z))):=by
      apply replace hv;intro z;exact (congrArg Fin.val ((num (base z)).apply_symm_apply (v z))).symm
    exact read.row base wr t ht _ r
  have checked (x : Word):=legal D x q hm (tree x) (long x)
  apply LabelTape.family ticks key (Writes.poly (graphBits h q hm hn)) read.ticks give
  · intro x
    change parts ((p x).key 0 ∘ (num x).symm)=_
    rw [←relabelParts,(checked x).1,Lax228581Proofs.Main.image_singletonPartition]
    rfl
  · intro x
    change (parts ((p x).key (p x).ticks ∘ (num x).symm)).card≤1
    rw [←relabelParts,Finset.card_image_of_injective _ (Finset.image_injective (num x).injective)]
    exact (checked x).2.1
  · intro x t ht
    let e:=SimpleGraph.Iso.comap (num x) (graphs x).edges
    rcases (checked x).2.2 t ht with same|merge
    · left
      change parts ((p x).key t ∘ (num x).symm)=parts ((p x).key (t+1) ∘ (num x).symm)
      rw [←relabelParts,←relabelParts,same]
    · right;exact relabelStep e merge
end Lax552819Proofs.PortClock
