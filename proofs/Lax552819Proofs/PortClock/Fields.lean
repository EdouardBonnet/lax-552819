import Lax552819Proofs.PortClock.Coordinates
import Lax552819Proofs.PortClock.LabelTape

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.PortClock
open Lax552819 Lax552819.PortProgram Lax552819.PortPaths Lax552819.PortPhysical Lax552819.PortNumber
open Lax552819.PortCore Lax552819Proofs.PortCore Lax552819.RoutedPaths Lax552819.RoutedTimetable Lax552819.GridInstance
open Lax434930.PolynomialTime Lax552819Proofs.PortGraphReader Lax552819Proofs.PortGraphReader.NumericCases
open Lax552819Proofs.TableWriter Lax552819Proofs.CertificateConversion.Checks Lax552819Proofs.PortCatalogTime
variable {X Y : Type} {enc : X→Word} {src : Y→Word} {m l q : ℕ} {D : Data X m l} (h : Access enc D)

def readAt {E : Type} (a : Numbered E) (f : E→ℕ) (i : ℕ) := if ok:i<a.size then f (a.equiv.symm ⟨i,ok⟩) else 0

theorem replace {a b : Y→ℕ} (r : Counts src a) (e : ∀y,a y=b y) : Counts src b := by
  obtain ⟨k,t,v⟩:=r;exact ⟨k,t,fun y=>(v y).trans (e y)⟩

private theorem readNumber {U : X→Type} {num : Numbering U} {field : ∀x,U x→ℕ}
    (read : Eval enc num field) (size : Counts enc fun x=>(num x).size) (base : Y→X) (wr : Writes src (enc ∘ base))
    (index : Y→ℕ) (hi : Counts src index) : Counts src (fun y=>readAt (num (base y)) (field (base y)) (index y)) := by
  let P (y:Y):=index y<(num (base y)).size
  apply countCases (P:=P) (Check.lt hi (Counts.comp wr size))
  · let I:={y // P y}
    let addr (i:I):=(num (base i.val)).equiv.symm ⟨index i.val,i.property⟩
    have w:Writes (fun i:I=>src i.val) (enc ∘ fun i:I=>base i.val):=by
      obtain ⟨k,t,e⟩:=wr;exact ⟨k,t,fun i=>e i.val⟩
    have rank : Counts (fun i:I=>src i.val) (fun i=>value (num (base i.val)) (addr i)):=by
      obtain ⟨k,t,e⟩:=hi
      refine ⟨k,t,fun i=>(e i.val).trans ?_⟩
      simp [value,addr]
    apply replace (read.run (fun i:I=>base i.val) w addr rank)
    intro i
    have ok:index i.val<(num (base i.val)).size:=i.property
    simp [readAt,ok,addr]
  · apply replace (Counts.const 0)
    intro i
    have off:¬index i.val<(num (base i.val)).size:=i.property
    simp [readAt,off]

noncomputable def sourceRank (x : X) (e : Wire (D.c x) (D.n x)) :=
  score D x (.sink (.full (PortProgram.start (D.c x) (D.ix x) e)))
noncomputable def destRank (x : X) (e : Wire (D.c x) (D.n x)) :=
  score D x (.sink ((PortProgram.plan (D.c x) (D.ix x)).stop e))

include h in
theorem endReaders (hm : 0<m) : Eval enc D.wire (sourceRank (D:=D)) ∧ Eval enc D.wire (destRank (D:=D)) := by
  refine ⟨(start h).applyMap (fullScore h),?_⟩
  let k : Fin m:=⟨0,hm⟩
  have port:=(wireStop h k).applyMap (portOwner h)
  constructor
  intro Y src base wr u a
  apply replace (count_div (port.run base wr u a) (Counts.const 2))
  intro y
  have siteTag {S A J E : Type} (d : ℕ) (s : Sink S A J m l) :
      PortForward.site (E:=E) (atSink d s k)=.inl s:=by cases s <;> rfl
  simp only [portPlace,siteTag,place,idOf,destRank,Nat.mul_div_cancel_left _ (by decide : 0<2)]

def stretch (code len N K t loc : ℕ) :=
  let a:=code/2
  let core:=code%2=0
  if t<N*len then
    if core then 3*a else if a<t then 3*loc+1 else 3*a+2
  else if t≤N*len+2*K then
    let z:=t-N*len
    if core then 3*(if a≤(z+1)/2 then 0 else a) else 3*(if loc≤z/2 then 0 else loc)+1
  else 0

def inkID {E : Type} {L : ℕ} (ix : Numbered E) : Ink E L→ℕ
  | .core i=>3*i
  | .spine i=>3*i+1
  | .path e j=>3*(value ix e*L+j.val)+2

theorem ink_injective {E : Type} {L : ℕ} (ix : Numbered E) : Function.Injective (inkID (L:=L) ix) := by
  intro a b eq
  have residues:=congrArg (fun z : ℕ=>z%3) eq
  cases a <;> cases b <;> simp [inkID] at residues eq ⊢ <;> try assumption
  rename_i e j f k
  have same : idOf ix (.path e j)=idOf ix (.path f k):=by simp only [idOf,eq]
  exact Named.path.inj (id_injective ix same)

def age {E : Type} {L : ℕ} (r : Routes E L) : Named E L→ℕ
  | .core i=>i
  | .path e j=>r.position e j

theorem stretch_eq {E : Type} {L : ℕ} (ix : Numbered E) (r : Routes E L) (K t : ℕ) (p : Named E L) :
    stretch (idOf ix p) L ix.size K t (age r p)=inkID ix (colorAt r ix.equiv K t p) := by
  have linear (n k : ℕ) : 3*(if n≤k then 0 else n)=(if n≤k then 0 else 3*n):=by by_cases hit:n≤k <;> simp [hit]
  by_cases early : t < ix.size*L <;> by_cases middle : t ≤ ix.size*L+2*K <;> cases p with
  | core i=>simp [stretch,idOf,age,colorAt,early,middle,paintAt,arrived,foldAt,inkID]
  | path e j=>
    by_cases hit:(ix.equiv e).val*L+j.val<t <;>
      simp [stretch,idOf,age,colorAt,early,middle,paintAt,arrived,foldAt,inkID,value,hit,
        Nat.mul_add_div (by decide : 0<2)] <;> exact linear _ _

private theorem lessEq {f g : Y→ℕ} (a : Counts src f) (b : Counts src g) : Check src (fun y=>f y≤g y) :=
  (Check.lt b a).not.of_iff (fun _=>Nat.not_lt)
private theorem travelRead {a b j : Y→ℕ} (s : Counts src a) (t : Counts src b) (dist : Counts src j) :
    Counts src (fun y=>travel (a y) (b y) (j y)) := by
  let delta:=s.sub dist
  have upper:=chooseCount (lessEq delta t) t delta
  apply chooseCount (lessEq s t) (count_min (s.add dist) t)
  apply replace upper
  intro y;split_ifs <;> omega

theorem stretchRead {a len n k t p : Y→ℕ} (ha : Counts src a) (hl : Counts src len) (hn : Counts src n)
    (hk : Counts src k) (ht : Counts src t) (hp : Counts src p) : Counts src (fun y=>stretch (a y) (len y) (n y) (k y) (t y) (p y)) := by
  let zero:=Counts.const (enc:=src) 0
  let one:=Counts.const (enc:=src) 1
  let two:=Counts.const (enc:=src) 2
  let three:=Counts.const (enc:=src) 3
  let id:=count_div ha two
  let core:=Check.eq (count_mod ha two) zero
  let stop:=hn.mul hl
  let time:=ht.sub stop
  apply chooseCount (Check.lt ht stop) (chooseCount core (three.mul id) (chooseCount (Check.lt id ht)
    ((three.mul hp).add one) ((three.mul id).add two)))
  apply chooseCount (lessEq ht (stop.add (two.mul hk))) _ zero
  exact chooseCount core (three.mul (chooseCount (lessEq id (count_div (time.add one) two)) zero id))
    ((three.mul (chooseCount (lessEq hp (count_div time two)) zero hp)).add one)

noncomputable def point (x : X) : Named (Wire (D.c x) (D.n x)) (2*D.d x+3)→ℕ
  | .core i=>i
  | .path e j=>travel (sourceRank (D:=D) x e) (destRank (D:=D) x e) j.val

include h in
theorem pointRead (q : ℕ) (hm : 0<m) : Eval enc (fun x=>D.num x q) (fun x u=>point (D:=D) x (named D x u)) := by
  constructor
  intro Y src base wr u idx
  let v y:=named D (base y) (u y)
  let raw y:=owner D (base y) (u y)
  let L (y:Y):=2*D.d (base y)+3
  let N (y:Y):=D.wire (base y)
  have a:= (ownerRead h q).run base wr u idx
  have hl : Counts src L:=((Counts.const 2).mul (Counts.comp wr h.relays)).add (Counts.const 3)
  have i:=count_div a (Counts.const 2)
  have w:=count_div i hl
  have j:=count_mod i hl
  have s:=readNumber (endReaders h hm).1 (wireSize h) base wr _ w
  have t:=readNumber (endReaders h hm).2 (wireSize h) base wr _ w
  have result:=chooseCount (Check.eq (count_mod a (Counts.const 2)) (Counts.const 0)) i (travelRead s t j)
  apply replace result
  intro y
  change (if idOf (N y) (v y)%2=0 then idOf (N y) (v y)/2 else travel
    (readAt (N y) (sourceRank (D:=D) (base y)) ((idOf (N y) (v y)/2)/(L y)))
    (readAt (N y) (destRank (D:=D) (base y)) ((idOf (N y) (v y)/2)/(L y))) ((idOf (N y) (v y)/2)%(L y)))=point (D:=D) (base y) (v y)
  cases v y with
  | core i=>simp [point,idOf]
  | path e j=>
    have hL:0<L y:=by dsimp [L];omega
    have hj:j.val<L y:=j.isLt
    have div : (value (N y) e*(L y)+j.val)/(L y)=value (N y) e:=by
      rw [Nat.mul_comm (value (N y) e) (L y),Nat.mul_add_div hL,Nat.div_eq_of_lt hj,Nat.add_zero]
    have mod : (value (N y) e*(L y)+j.val)%(L y)=j.val:=by
      rw [Nat.mul_comm (value (N y) e) (L y),Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hj]
    let a:=value (N y) e*L y+j.val
    change (if (2*a+1)%2=0 then (2*a+1)/2 else travel
      (readAt (N y) (sourceRank (D:=D) (base y)) ((2*a+1)/2/L y))
      (readAt (N y) (destRank (D:=D) (base y)) ((2*a+1)/2/L y)) ((2*a+1)/2%L y))=_
    rw [if_neg (by omega),show (2*a+1)/2=a by omega,div,mod]
    simp [readAt,value,point]


end Lax552819Proofs.PortClock
