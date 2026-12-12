import Lax552819Proofs.SharpCore.Index
import Lax552819Proofs.WindowGroups
import Lax552819.InputArms

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.SweepGroups
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.VariableHistory Lax552819.PortWindows Lax552819.RestorationBalls
open scoped Classical

inductive Site (X S:Type) (l d:ℕ)
  | signal (s:S)
  | guard (a:Atom X l)
  | hub (x:X)
  | spine (x:X) (j:Fin (2*l+1))
  | localPath (a:Atom X l) (guard:Bool) (j:Fin (2*d+3))
  | spare
  deriving Fintype, DecidableEq
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
abbrev Sig (X:Type) (l v f n:ℕ):=SignalName X l v f n
abbrev Core (X:Type) (l v f n d:ℕ):=Site X (Sig X l v f n) l d
abbrev Group (c:Program X m l v f) (n d:ℕ):=RestorationBalls.Vertex (Core X l v f n d) (Wire c n) (2*d+3)
abbrev Slot (c:Program X m l v f) (n d:ℕ):=(P c n d)⊕(F c n d)

def major : Core X l v f n d→Prop
  | .signal (.expr j)=>∃g:Gate c,g.val.1=j
  | _=>False

def nearName (near:Finset (Atom X l)) : Sig X l v f n→Core X l v f n d
  | .raw a=>if a∈near then .hub a.1 else .signal (.raw a)
  | s=>.signal s
def guardName (near:Finset (Atom X l)) (a:Atom X l):Core X l v f n d:=if a∈near then .hub a.1 else .guard a

def sink (near:Finset (Atom X l)):Sink (Sig X l v f n) X (Gate c) m l→Core X l v f n d
  | .full s=>nearName near s
  | .pin g _=>.signal (.expr g.val.1)
  | .guard x b=>guardName near (x,b)

def point (e:Wire c n) (j:Fin (2*d+3)):Group c n d:=match e with
  | .raw a=>.inl (.localPath a false j)
  | .guard a=>.inl (.localPath a true j)
  | _=>.inr (e,j)

def toLink : Link (Wire c n) (Gate c) d→Group c n d
  | .enter e=>point c e 0
  | .next e j=>point c e (SharpCore.linkIx j)
  | .leave e=>point c e (Fin.last (2*d+2))
  | .formula g=>.inl (.signal (.expr g.val.1))

def toPort (near:Finset (Atom X l)) : P c n d→Group c n d
  | .signal (.full s _)=>.inl (nearName near s)
  | .signal (.pin g _)=>.inl (.signal (.expr g.val.1))
  | .signal (.guard x b)=>.inl (guardName near (x,b))
  | .signal (.relay e j _)=>point c e (SharpCore.rowIx j)
  | .coordinate x _=>.inl (.hub x)
  | .spare=>.inl .spare

def slot (near:Finset (Atom X l)) : Slot c n d→Group c n d
  | .inl p=>toPort c near p
  | .inr (.ordinary k _)=>toLink c k
  | .inr (.raw x _ _)=>.inl (.hub x)

def capPos (i:ℕ):Fin (2*l+1):=⟨min i (2*l),by omega⟩
def cellGroup : C c n d→Group c n d
  | .hub x=>.inl (.hub x)
  | .spine x j=>.inl (.spine x (capPos (m:=m) j))
  | .entry a=>.inl (.signal (.entry a))
  | .wire (.inl (e,j))=>point c e (SharpCore.rowIx j)
  | .wire (.inr k)=>toLink c k

def mark (near:Finset (Atom X l)):Mark c n d→Group c n d
  | .inl h=>cellGroup c h
  | .inr p=>toPort c near p

theorem sameGate {g h:Gate c} (eq:g.val.1=h.val.1):g=h:=
  Subtype.ext (Prod.ext eq (PortTrees.Op.node.inj (g.property.symm.trans ((congrArg c.op eq).trans h.property))))

end Lax552819Proofs.SweepGroups
