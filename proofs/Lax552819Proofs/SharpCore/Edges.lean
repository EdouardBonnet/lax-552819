import Lax552819Proofs.SharpCore.Chart
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.SharpCore
open Lax552819 PortProgram PortPhysical PortPaths PortEvents BankModel BankNetwork GridStrips ContractionStages Lax228581.TwinWidth
open Lax552819.VariableHistory Lax552819.FinishSignals Lax552819.RoutedPaths Lax552819.BandwidthPaths
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)

def span (m:ℕ):=(m+1)/2+3

theorem sameLane (a b:Loc c n) (h:(address c a).1=(address c b).1) (near:band (span m) (address c a).2 (address c b).2):
    band (span m) (number c a) (number c b):=by
  have identical:lane c a=lane c b:=congrArg (fun t=>(Fintype.equivFin (Ln X l v f n) t).val) h
  dsimp only [number,band] at near ⊢;rw [identical];omega

theorem alongSpine (x:X) (i j:ℕ) (close:near i j):band (span m)
    (number (n:=n) c (.spine x i)) (number (n:=n) c (.spine x j)):=by
  refine sameLane c _ _ ?_ ?_
  · rfl
  · dsimp only [address,band,span,near] at close ⊢;omega

theorem hubRoot (x:X):band (span m) (number (n:=n) c (.hub x)) (number (n:=n) c (.spine x 0)):=by
  refine sameLane c _ _ ?_ ?_
  · rfl
  · dsimp only [address,band,span];omega

theorem entryTip (a:Atom X l):band (span m) (number (n:=n) c (.entry a)) (number (n:=n) c (.spine a.1 (far a true))):=by
  refine sameLane c _ _ ?_ ?_
  · rfl
  · dsimp [address,band,span,far];omega

theorem copyTip (a:Atom X l):band (span m) (number (n:=n) c (.spine a.1 (far a false))) (number (n:=n) c (.signal (.copy a 0))):=by
  refine sameLane c _ _ ?_ ?_
  · simp [address]
  · simp [address,band,span,far];omega

theorem gatePin (j:Gate c) (i:Fin m):band (span m) (number (n:=n) c (.gate j)) (number (n:=n) c (.pin j i)):=by
  refine sameLane c _ _ ?_ ?_
  · rfl
  · have bound:=i.isLt
    dsimp only [address,band,span,pinSlot,mid];by_cases h:i.val<m/2 <;> simp [h] <;> omega

theorem gateOut (j:Gate c):band (span m) (number (n:=n) c (.gate j)) (number (n:=n) c (.signal (.expr j.val.1))):=by
  refine sameLane c _ _ ?_ ?_
  · rfl
  · dsimp only [address,band,span];omega

theorem symmetric {R:Routes (Wire c n) (len d)} (u y:Named (Wire c n) (len d))
    (h:allowed R (band (span m)) u y):allowed R (band (span m)) y u:=by
  cases u with
  | core i=>cases y with | core j=>exact ⟨h.2,h.1⟩ | path=>exact h
  | path e i=>cases y with | core j=>exact h | path f j=>exact ⟨h.1.symm,h.2.2,h.2.1⟩

variable (space:2*Lax552819.PortCore.length X l v f n m≤2*d+2)
local notation "chart" => tag (d:=d) c ∘ label (q:=q) c ix hm
local notation "R" => pathMap (d:=d) c ix space

def fullLoc : SignalName X l v f n→Loc c n
  | .raw a=>.hub a.1
  | s=>signalLoc c s

def actualSink : Sink (SignalName X l v f n) X (Gate c) m l→Loc c n
  | .full s=>fullLoc c s
  | .pin j i=>.pin j i
  | .guard x _=>.hub x

noncomputable def wireAt (e:Wire c n) (i:Fin (len d)):Named (Wire c n) (len d):=match e with
  | .raw a=>.core (number (n:=n) c (.spine a.1 (position a false i.val)))
  | .guard a=>.core (number (n:=n) c (.spine a.1 (position a true i.val)))
  | _=>.path e i

theorem givenWire (h:H c n d) (e:Wire c n) (i:Fin (len d)) (whereAt:pos c h=some (e,i)):
    tag c (.routed (route c Finset.univ h))=wireAt (d:=d) c e i:=by
  have eq:info c h=some (e,i.val):=by
    have a:=VariableSpine.location c e i;rw [restorePos c h e i whereAt] at a;exact a
  cases e <;> simp [route,eq,tag,asLoc,wireAt,whereAt]

theorem zig (a:Atom X l) (bit:Bool) (i j:ℕ) (walk:near i j):near (position a bit i) (position a bit j):=by
  cases bit <;> simp [position,near] at * <;> omega

theorem wireStep (e:Wire c n) (i j:Fin (len d)) (walk:near i.val j.val):
    allowed R (band (span m)) (wireAt (d:=d) c e i) (wireAt (d:=d) c e j):=by
  cases e with
  | raw a|guard a=>exact alongSpine c a.1 _ _ (zig a _ _ _ walk)
  | _=>exact ⟨rfl,walk⟩

theorem startStep (e:Wire c n):
    allowed R (band (span m)) (.core (number (n:=n) c (fullLoc c ((plan c ix).start e)))) (wireAt (d:=d) c e 0):=by
  cases e with
  | raw a=>simpa [wireAt,fullLoc,plan,start,position,allowed] using (hubRoot (n:=n) c a.1)
  | guard a=>simpa [wireAt,fullLoc,signalLoc,plan,start,position,allowed] using (entryTip (n:=n) c a)
  | _=>exact Or.inl ⟨rfl,rfl⟩

theorem endStep (room:2*l≤2*d+2) (e:Wire c n):
    allowed R (band (span m)) (wireAt (d:=d) c e (Fin.last (2*d+2))) (.core (number (n:=n) c (actualSink c ((plan c ix).stop e)))):=by
  cases e with
  | raw a=>
    have reach:far a false≤2*d+2:=by have h:=a.2.isLt;simp [far];omega
    simpa [wireAt,actualSink,fullLoc,signalLoc,plan,position,min_eq_left reach,allowed] using (copyTip (n:=n) c a)
  | guard a=>
    have reach:far a true≤2*d+2:=by have h:=a.2.isLt;simp [far];omega
    have h:=hubRoot (n:=n) c a.1
    simpa [wireAt,actualSink,plan,position,Nat.sub_eq_zero_of_le reach,allowed,band] using And.intro h.2 h.1
  | _=>exact Or.inr ⟨rfl,rfl⟩

theorem fullValue (s:SignalName X l v f n) (i:Fin m) (z:Fin q):
    chart (.port (.signal (.full s i)) z)=.core (number (n:=n) c (fullLoc c s)):=by cases s <;> rfl

theorem sinkValue (s:Sink (SignalName X l v f n) X (Gate c) m l) (i:Fin (slots s)) (z:Fin q):
    chart (.port (.signal (terminal d s i)) z)=.core (number (n:=n) c (actualSink c s)):=by
  cases s with | full a=>exact fullValue c ix hm a i z | pin|guard=>rfl

theorem rowValue (e:Wire c n) (j:Fin (d+1)) (i:Fin m) (z:Fin q):
    chart (.port (.signal (.relay e j i)) z)=wireAt (d:=d) c e (rowIx j):=givenWire (d:=d) c (.inl (e,j)) e (rowIx j) rfl

noncomputable def edgeLabel : Link (Wire c n) (Gate c) d→Named (Wire c n) (len d)
  | .enter e=>wireAt (d:=d) c e 0
  | .next e j=>wireAt (d:=d) c e (linkIx j)
  | .leave e=>wireAt (d:=d) c e (Fin.last (2*d+2))
  | .formula j=>.core (number (n:=n) c (.gate j))

theorem wireValue (k:Link (Wire c n) (Gate c) d) (g:Fin (groups m)) (j:Fin q) (w:Bits m):
    chart (.bank (.ordinary k g) j w)=edgeLabel (d:=d) c k:=by
  cases k with
  | enter e=>exact givenWire (d:=d) c (.inr (.enter e)) e 0 rfl
  | next e j=>exact givenWire (d:=d) c (.inr (.next e j)) e (linkIx j) rfl
  | leave e=>exact givenWire (d:=d) c (.inr (.leave e)) e (Fin.last _) rfl
  | formula=>rfl



end Lax552819Proofs.SharpCore
