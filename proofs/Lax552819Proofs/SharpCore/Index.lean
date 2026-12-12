import Lax552819.SharpCore
import Lax552819Proofs.FinishSignals.Formula
import Lax552819Proofs.VariableSpine.Positions
import Lax552819Proofs.PortCore
import Lax552819.BandwidthPaths
import Lax552819Proofs.FinishSignals
import Lax552819Proofs.Restriction
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.SharpCore
open Lax552819 PortProgram PortPhysical PortPaths PortEvents BankModel BankNetwork GridStrips ContractionStages Lax228581.TwinWidth
open Lax552819.VariableHistory Lax552819.FinishSignals Lax552819.RoutedPaths Lax552819.BandwidthPaths
open scoped Classical
def rowIx {d:ℕ} (j:Fin (d+1)):Fin (2*d+3):=⟨2*j.val+1,by have:=j.isLt;omega⟩
def linkIx {d:ℕ} (j:Fin d):Fin (2*d+3):=⟨2*j.val+2,by have:=j.isLt;omega⟩

variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)

inductive Local (X S J:Type) (m l:ℕ)
  | hub (x:X) | spine (x:X) (k:ℕ) | entry (a:Atom X l)
  | signal (s:S) | pin (j:J) (i:Fin m) | gate (j:J) | guard (a:Atom X l) | spare
  deriving DecidableEq
abbrev Loc (c:Program X m l v f) (n:ℕ):=Local X (SignalName X l v f n) (Gate c) m l
abbrev Ln (X:Type) (l v f n:ℕ):=Lax552819.PortCore.Lane (SignalName X l v f n) X

def mid (m:ℕ):=m/2
def pinSlot (i:Fin m):=if i.val<mid m then i.val else i.val+2

def address : Loc c n→Ln X l v f n×ℕ
  | .hub x=>(.variableName x,0)
  | .spine x k=>(.variableName x,1+2*k)
  | .entry a=>(.variableName a.1,4*a.2.val+6)
  | .signal (.copy a j)=>if j.val=0 then (.variableName a.1,4*a.2.val+4) else (.signal (.copy a j),mid m+1)
  | .signal s=>(.signal s,mid m+1)
  | .pin j i=>(.signal (.expr j.val.1),pinSlot i)
  | .gate j=>(.signal (.expr j.val.1),mid m)
  | .guard a=>(.signal (.raw a),mid m+2)
  | .spare=>(.spare,0)

def tipAt (x:X) (i:ℕ) (entry:Bool):Option (Loc c n):=
  let k:=if entry then (i-6)/4 else (i-4)/4
  if h:k<l then
    let a:Atom X l:=(x,⟨k,h⟩)
    if entry then some (.entry a) else some (.signal (.copy a 0))
  else none

def fromLane (x:X) (i:ℕ):Option (Loc c n):=
  if i=0 then some (.hub x) else
  if i%2=1 then some (.spine x ((i-1)/2)) else tipAt c x i (i%4≠0)

noncomputable def fromSignal (s:SignalName X l v f n) (i:ℕ):Option (Loc c n):=
  if i=mid m+1 then some (.signal s) else
  match s with
  | .raw a=>some (.guard a)
  | .expr j=>(FinishSignals.gateAt c j).bind (fun g=>
    if i=mid m then some (.gate g) else
    let z:=if i<mid m then i else i-2
    if h:z<m then some (.pin g ⟨z,h⟩) else none)
  | _=>none

noncomputable def decode : Ln X l v f n×ℕ→Option (Loc c n)
  | (.variableName x,i)=>fromLane c x i
  | (.signal s,i)=>fromSignal c s i
  | (.spare,_)=>some .spare

theorem tipEntry (a:Atom X l):fromLane c a.1 (4*a.2.val+6)=some (Local.entry (S:=SignalName X l v f n) (J:=Gate c) (m:=m) a):=by
  obtain ⟨x,b⟩:=a
  have pos:4*b.val+6≠0:=by omega
  have even:(4*b.val+6)%2≠1:=by omega
  have two:(4*b.val+6)%4≠0:=by omega
  have back:(4*b.val+6-6)/4=b.val:=by omega
  simp [fromLane,tipAt,pos,even,two,back,b.isLt]

theorem tipCopy (a:Atom X l):fromLane c a.1 (4*a.2.val+4)=some (Local.signal (X:=X) (J:=Gate c) (m:=m) (l:=l) (SignalName.copy (f:=f) (n:=n) a (0:Fin (v+1)))):=by
  obtain ⟨x,b⟩:=a
  have pos:4*b.val+4≠0:=by omega
  have even:(4*b.val+4)%2≠1:=by omega
  have four:(4*b.val+4)%4=0:=by omega
  have back:(4*b.val+4-4)/4=b.val:=by omega
  simp [fromLane,tipAt,pos,even,four,back,b.isLt]

theorem pinRead (j:Gate c) (i:Fin m):fromSignal (n:=n) c (.expr j.val.1) (pinSlot i)=some (.pin j i):=by
  by_cases lo:i.val<mid m
  · have occupied:i.val≠mid m+1:=by omega
    simp [fromSignal,pinSlot,lo,occupied,ne_of_lt lo,FinishSignals.ownGate,i.isLt]
  · have middle:i.val+2≠mid m:=by omega
    have out:i.val+2≠mid m+1:=by omega
    have high:¬i.val+2<mid m:=by omega
    simp [fromSignal,pinSlot,lo,middle,out,high,FinishSignals.ownGate,i.isLt]

theorem readAddress (a:Loc c n):decode c (address c a)=some a:=by
  cases a with
  | spare=>rfl
  | hub x=>simp [address,decode,fromLane]
  | spine x k=>
    have pos:1+2*k≠0:=by omega
    have odd:(1+2*k)%2=1:=by omega
    have back:(1+2*k-1)/2=k:=by omega
    simp [address,decode,fromLane,pos,odd,back]
  | entry a=>exact tipEntry c a
  | guard a=>simp [address,decode,fromSignal]
  | pin j i=>exact pinRead c j i
  | gate j=>simp [address,decode,fromSignal,FinishSignals.ownGate]
  | signal s=>cases s with
    | copy a j=>
      by_cases zero:j.val=0
      · obtain rfl:j=0:=Fin.ext zero
        simpa [address,decode] using (tipCopy (n:=n) c a)
      · simp [address,decode,fromSignal,zero]
    | _=>simp [address,decode,fromSignal]

theorem addressInj:Function.Injective (address (n:=n) c):=by
  intro a b eq
  exact Option.some.inj ((readAddress c a).symm.trans ((congrArg (decode c) eq).trans (readAddress c b)))

def finiteLoc : Loc c n→Prop
  | .spine _ k=>k≤2*l
  | _=>True

noncomputable def wide (m l:ℕ):=2*Lax552819.PortCore.column m l

theorem slotBound (a:Loc c n) (valid:finiteLoc c a):(address c a).2<wide m l:=by
  rw [wide,PortCore.column_eq]
  cases a with
  | hub|spare=>simp [address] <;> omega
  | spine x k=>change k≤2*l at valid;simp [address];omega
  | entry a|guard a=>have hb:=a.2.isLt;simp [address,mid];omega
  | gate j=>simp [address,mid];omega
  | pin j i=>have hi:=i.isLt;simp [address,pinSlot];split <;> omega
  | signal s=>cases s with
    | copy a j=>have hb:=a.2.isLt;by_cases z:j.val=0 <;> simp [address,z,mid] <;> omega
    | _=>simp [address,mid] <;> omega

noncomputable def lane (a:Loc c n):ℕ:=(Fintype.equivFin (Ln X l v f n) (address c a).1).val
noncomputable def number (a:Loc c n):ℕ:=lane c a*wide m l+(address c a).2

theorem divides (a:Loc c n) (valid:finiteLoc c a):number c a / wide m l=lane c a:=by
  have pos:0<wide m l:=by rw [wide,PortCore.column_eq];omega
  unfold number
  rw [Nat.mul_comm (lane c a) (wide m l),Nat.mul_add_div pos,Nat.div_eq_of_lt (slotBound c a valid),Nat.add_zero]

theorem unique (a b:Loc c n) (va:finiteLoc c a) (vb:finiteLoc c b) (eq:number c a=number c b):a=b:=by
  have outer:lane c a=lane c b:=by rw [←divides c a va,←divides c b vb,eq]
  have inner: (address c a).2=(address c b).2:=by simpa only [number,outer,Nat.add_right_inj] using eq
  apply addressInj c
  exact Prod.ext ((Fintype.equivFin _).injective (Fin.ext outer)) inner

theorem limit (a:Loc c n) (valid:finiteLoc c a):number c a<2*Lax552819.PortCore.length X l v f n m:=by
  have next:lane c a+1≤Lax552819.PortCore.numLanes X l v f n:=(Fintype.equivFin (Ln X l v f n) (address c a).1).isLt
  have bound:=Nat.mul_le_mul_right (wide m l) next
  rw [Nat.add_mul,Nat.one_mul] at bound
  have inner:=slotBound c a valid
  have same:Lax552819.PortCore.numLanes X l v f n*wide m l=2*Lax552819.PortCore.length X l v f n m:=by
    simp only [wide,Lax552819.PortCore.length];ring
  rw [same] at bound
  dsimp only [number];omega


def signalLoc : SignalName X l v f n→Loc c n
  | .entry a=>.entry a
  | s=>.signal s

def sinkLoc : Sink (SignalName X l v f n) X (Gate c) m l→Loc c n
  | .full s=>signalLoc c s
  | .pin j i=>.pin j i
  | .guard x b=>.guard (x,b)

theorem signalPossible (s:SignalName X l v f n):finiteLoc c (signalLoc c s):=by cases s <;> trivial
theorem sinkPossible (s:Sink (SignalName X l v f n) X (Gate c) m l):finiteLoc c (sinkLoc c s):=by
  cases s with | full s=>exact signalPossible c s | _=>trivial

def recoverSignal : Loc c n→Option (SignalName X l v f n)
  | .entry a=>some (.entry a)
  | .signal s=>some s
  | _=>none

theorem signalUnique:Function.Injective (signalLoc (n:=n) c):=by
  have rev (s:SignalName X l v f n):recoverSignal c (signalLoc c s)=some s:=by cases s <;> rfl
  intro a b eq;exact Option.some.inj ((rev a).symm.trans ((congrArg _ eq).trans (rev b)))

theorem sinkUnique:Function.Injective (sinkLoc (n:=n) c):=by
  let recover:Loc c n→Option (Sink (SignalName X l v f n) X (Gate c) m l):=fun u=>match u with
    | .pin j i=>some (.pin j i)
    | .guard a=>some (.guard a.1 a.2)
    | x=>(recoverSignal c x).map Sink.full
  have rev (s:Sink (SignalName X l v f n) X (Gate c) m l):recover (sinkLoc c s)=some s:=by
    cases s with | full s=>cases s <;> rfl | _=>rfl
  intro a b eq;exact Option.some.inj ((rev a).symm.trans ((congrArg _ eq).trans (rev b)))


end Lax552819Proofs.SharpCore
