import Lax552819Proofs.PortClock.Fields
import Lax552819Proofs.PortClock.BankPhases
import Lax552819Proofs.PortCoarse

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.PortClock
open Lax552819 PortProgram PortPaths PortPhysical PortNumber PortAssembly PortCore
open Lax552819Proofs.PortCore Lax552819.RoutedPaths Lax552819.RoutedTimetable Lax552819.GridInstance
open Lax434930.PolynomialTime Lax552819Proofs.PortGraphReader Lax552819Proofs.PortGraphReader.NumericCases
open Lax552819Proofs.TableWriter Lax552819Proofs.CertificateConversion.Checks Lax552819Proofs.PortCatalogTime
open ContractionStages GridStrips Lax228581.TwinWidth Lax552819Proofs.LabelTape
variable {X : Type} {enc : X→Word} {m l q : ℕ} (D : Data X m l)
def ownerCap (L N : ℕ) := 2*(L+N*L+1)+2
def middleCap (n L N : ℕ) := 2*(n+ownerCap L N+1)+2
noncomputable def middle (x : X) (v : D.Phys x q) :=
  firstKey PortCoarse.label (value (D.num x q)) (owner D x) v
noncomputable def front (x : X) (q : ℕ) : Phase (D.Phys x q) :=
  let n:=(D.num x q).size
  let L:=2*D.d x+3
  let N:=(D.wire x).size
  banks (value (D.num x q)) (middle D x) (owner D x) (n+1) (middleCap n L N) (ownerCap L N)
noncomputable def back (x : X) (q : ℕ) : Phase (D.Phys x q) :=
  let L:=2*D.d x+3
  let N:=(D.wire x).size
  ⟨clock N L L, fun t u=>stretch (owner D x u) L N L t (point (D:=D) x (named D x u))⟩
noncomputable def tapeAt (x : X) (q : ℕ) := (front D x q).append (back D x q)

private theorem place_bound {S A J E : Type} {m l d k i : ℕ} (f : Core S A J m l→ℕ) (bound : ∀u,f u≤k)
  (z : Block S A J E m l d) (eq : place f z=.core i) : i≤k := by
  rcases z with ((wire|⟨a,b⟩)|port)
  · cases wire <;> simp only [place,Named.core.injEq] at eq <;> first | contradiction | exact eq ▸ bound _
  · exact Named.core.inj eq ▸ bound _
  · cases port with
    | site t=>cases t <;> first | exact Named.core.inj eq ▸ bound _ | contradiction
    | coordinate | spare=>exact Named.core.inj eq ▸ bound _

private theorem owner_lt {E : Type} {L : ℕ} (s : Numbered E) (v : Named E L)
    (bound : ∀i,v=.core i → i≤L) : idOf s v<ownerCap L s.size := by
  cases v with
  | core i=>have h:=bound i rfl;change 2*i<2*(L+s.size*L+1)+2;omega
  | path e j=>
    have hi:=Nat.mul_le_mul_right L (s.equiv e).isLt
    rw [Nat.succ_mul] at hi
    have hj:=j.isLt
    change 2*((s.equiv e).val*L+j.val)+1<2*(L+s.size*L+1)+2
    omega

private theorem widen {V : Type} [Fintype V] [DecidableEq V] {p : Phase V} {G : SimpleGraph V}
    {d w : ℕ} (legal : p.Legal G d) (le : d≤w) : p.Legal G w := by
  intro t ht
  rcases legal t ht with same|⟨step,cap⟩
  · exact .inl same
  · exact .inr ⟨step,fun A ha=>(cap A ha).trans le⟩

noncomputable abbrev budget (m q l : ℕ) := max (2*(2*m*q+q+m+7*m+l)+1) (max (column m l+4+3) 6)

private theorem key_bound {i j n C : ℕ} (hi : i<n+1) (hj : j<C) :
    2*j<2*(n+C+1)+2 ∧ 2*i+1<2*(n+C+1)+2 := by omega

private theorem travel_le {a b k : ℕ} (ha : a≤k) (hb : b≤k) (i : ℕ) : travel a b i≤k := by
  unfold travel
  split
  · exact (min_le_right ..).trans hb
  · exact max_le ((Nat.sub_le ..).trans ha) hb

theorem legal (x : X) (q : ℕ) [Fintype (D.var x)] [DecidableEq (D.var x)] (hm : 0<m)
    (tree : PortParents.TreeEdges (D.c x)) (long : length (D.var x) l (D.v x) (D.f x) (D.n x) m≤2*D.d x+2) :
    let p:=tapeAt D x q
    let num:=(D.num x q).equiv
    let G:=(PortPhysical.graph (D.model x hm) num).edges.comap num
    parts (p.key 0)=singletonPartition _ ∧ (parts (p.key p.ticks)).card≤1 ∧ p.Legal G (budget m q l) := by
  classical
  intro p num G
  let c:=D.c x
  let ix:=D.ix x
  let n:=(D.num x q).size
  let L:=2*D.d x+3
  let N:=(D.wire x).size
  let laneTable:=lanes (D.vars x) (D.sig x)
  have size : laneTable.size=numLanes (D.var x) l (D.v x) (D.f x) (D.n x):=by
    simpa [numLanes] using (Fintype.card_congr laneTable.equiv).symm
  let : LaneOrder (D.var x) l (D.v x) (D.f x) (D.n x):=⟨laneTable.equiv.trans (finCongr size)⟩
  have numberEq : Lax552819Proofs.PortCore.number (n:=D.n x) c=score D x:=by funext z;rfl
  have bound (z) : score D x z≤L:=by
    rw [←numberEq]
    have h:=room (n:=D.n x) c z
    dsimp only [L];omega
  let lab:=PortCoarse.label (S:=PortCore.Signal (D.var x) l (D.v x) (D.f x) (D.n x)) (X:=D.var x)
    (J:=Gate c) (E:=Wire c (D.n x)) (m:=m) (l:=l) (d:=D.d x) (q:=q)
  let tag:=fun v:D.Phys x q=>named D x v
  let rank:=value (D.num x q)
  have inj:Function.Injective rank:=fun _ _ eq=>num.injective (Fin.ext eq)
  have same (v w:D.Phys x q) : owner D x v=owner D x w ↔ lab v=lab w:=
    (id_injective (D.wire x)).eq_iff.trans ((distinct (score D x) (numberEq ▸ number_inj c)).eq_iff)
  have rf (v) : rank v<n+1:=Nat.lt_succ_of_lt (num v).isLt
  have rc (v:D.Phys x q) : owner D x v<ownerCap L N:=owner_lt _ (tag v) (fun i h=>place_bound _ bound (lab v) h)
  have rm (v : D.Phys x q) : middle D x v<middleCap n L N:=by
    have room:=key_bound (rf v) (rc v)
    change firstKey lab rank (owner D x) v<2*(n+ownerCap L N+1)+2
    unfold firstKey;split
    · exact room.1
    · exact room.2
  let plan:=PortProgram.plan c ix
  have bd:=Lax552819Proofs.PortCoarse.physicalBounds plan hm num (PortIncidence.program_bounded c ix tree)
  obtain ⟨first,grouped,valid⟩:=banks_main lab rank (fun v:D.Phys x q=>owner D x v) inj same bd rf rm rc
    (by omega) (by unfold middleCap;omega)
  let routes:=Lax552819Proofs.PortCore.wires c ix (D.d x) long
  let stepGroups:=fun i=>i/column m l
  have placed (v:D.Phys x q) : code c q v=tag v:=by rfl
  have adj (v w:D.Phys x q) (hit : G.Adj v w) (_ : tag v≠tag w) : con routes stepGroups (tag v) (tag w):=by
    rw [←placed,←placed]
    have e:=(Lax552819Proofs.PortPhysical.numbered (D.model x hm) num v w).mp hit
    rcases e.2 with h|h
    · exact arc c ix hm long v w h
    · exact reverse _ _ _ _ (arc c ix hm long w v h)
  have covers (v:D.Phys x q) : match tag v with | .core i=>i≤L | .path e j=>routes.position e j≤L := by
    cases eq:tag v with
    | core i=>exact place_bound _ bound (lab v) eq
    | path e j=>
      have a:=bound (Core.sink (.full (PortProgram.start c ix e)))
      have b:=bound (Core.sink (plan.stop e))
      change travel (score D x _) (score D x _) j.val≤L
      exact travel_le a b j.val
  have tagParts : parts lab=parts tag:=by
    apply partsBy;intro v w
    exact (distinct (score D x) (numberEq ▸ number_inj c)).eq_iff.symm
  have labels (t : ℕ) :
      parts ((back D x q).key t)=parts (colorAt routes (D.wire x).equiv L t ∘ tag) := by
    have loc (v : D.Phys x q) : point (D:=D) x (tag v)=age routes (tag v):=by cases tag v <;> rfl
    have read (v:D.Phys x q) : (back D x q).key t v=inkID (D.wire x) (colorAt routes (D.wire x).equiv L t (tag v)):=by
      change stretch (idOf (D.wire x) (tag v)) L N L t (point (D:=D) x (tag v))=_
      rw [loc];exact stretch_eq ..
    apply partsBy;intro v w;rw [read,read];exact (ink_injective _).eq_iff
  have starts:parts ((back D x q).key 0)=parts tag:=(labels 0).trans (RoutedTimetable.starts ..)
  have seam:parts ((front D x q).key (front D x q).ticks)=parts ((back D x q).key 0):=grouped.trans (tagParts.trans starts.symm)
  have tail : (back D x q).Legal G (max (column m l+4+3) 6):=by
    intro t ht
    rw [labels,labels]
    exact Lax552819.RoutedTimetable.binary (K:=L) routes (D.wire x).equiv stepGroups (pieces c ix tree long) G tag adj
      (fun _ _ h=>Nat.div_le_div_right h) (by change 0<2*D.d x+3;omega) (by
        intro v
        have inRange:=covers v
        cases ev:tag v <;> rw [ev] at inRange <;> exact inRange) t ht
  refine ⟨((front D x q).append_pre (back D x q) seam (Nat.zero_le _)).trans first,?_,
    (front D x q).append_legal (back D x q) G (widen valid (le_max_left ..)) (widen tail (le_max_right ..)) seam⟩
  change (parts (((front D x q).append (back D x q)).key ((front D x q).ticks+(back D x q).ticks))).card≤1
  rw [Phase.append_post,labels]
  exact Lax552819.RoutedTimetable.ends routes (D.wire x).equiv tag L
end Lax552819Proofs.PortClock
