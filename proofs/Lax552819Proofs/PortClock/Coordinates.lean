import Lax552819Proofs.PortCore
import Lax552819Proofs.PortGraphReader
import Lax552819Proofs.RoutedTimetable

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.PortClock
open Lax552819 Lax552819.PortProgram Lax552819.PortPaths Lax552819.PortPhysical Lax552819.PortNumber
open Lax552819.PortCore Lax552819Proofs.PortCore Lax552819.RoutedPaths Lax552819.GridInstance
open Lax434930.PolynomialTime Lax552819Proofs.PortGraphReader Lax552819Proofs.PortGraphReader.NumericCases
open Lax552819Proofs.TableWriter Lax552819Proofs.CertificateConversion.Checks Lax552819Proofs.PortCatalogTime
variable {X : Type} {enc : X→Word} {m l q : ℕ} (D : Data X m l)
abbrev lanes {S A : Type} (a : Numbered A) (s : Numbered S) : Numbered (Lane S A) :=
  transport (Lane.proxyTypeEquiv S A).symm (add a (add s sole))
noncomputable def score (x : X) (u : CoreOf (D.c x) (D.n x)) :=
  value (lanes (D.vars x) (D.sig x)) (address (D.c x) u).1 * column m l + slotCode (address (D.c x) u).2
def idOf {E : Type} {L : ℕ} (index : Numbered E) : Named E L→ℕ
  | .core i=>2*i
  | .path e j=>2*(value index e*L+j.val)+1
noncomputable def named (x : X) (u : D.Phys x q) := place (score D x) (PortCoarse.label u)
noncomputable def owner (x : X) (u : D.Phys x q) := idOf (D.wire x) (named D x u)

variable {D} (h : Access enc D)
variable {U : X→Type} {a : Numbering U} {f g : (x : X)→U x→ℕ}
theorem cnt (n : ℕ) : Eval enc a (fun _ _=>n):=Eval.parameter (Counts.const n)
theorem codePair (lane : Eval enc a f) (slot : Eval enc a g) :
    Eval enc a (fun x u=>f x u*column m l+g x u):=(lane.times (cnt _)).plus slot
include h in
theorem pathID (wire : Eval enc a f) (loc : Eval enc a g) :
    Eval enc a (fun x u=>2*(f x u*(2*D.d x+3)+g x u)+1) :=
  ((cnt 2).times ((wire.times (((cnt 2).times (Eval.parameter h.relays)).plus (cnt 3))).plus loc)).plus (cnt 1)
theorem double (read : Eval enc a f) : Eval enc a (fun x u=>2*f x u):=(cnt 2).times read

private theorem atomVar : Eval enc D.atom (fun x u=>value (D.vars x) u.1) := by
  constructor;intro Y src base wr u idx
  obtain ⟨v,t,e⟩:=count_div idx (Counts.const l)
  refine ⟨v,t,fun y=>(e y).trans ?_⟩
  change ((D.ix (base y)) (u y)).val/l=_
  rw [D.atomCode]
  have pos:=((u y).2.isLt)
  rw [Nat.add_comm,Nat.mul_add_div (by omega : 0<l),Nat.div_eq_of_lt pos,Nat.add_zero]
private theorem atomLabel : Eval enc D.atom (fun _ u=>u.2.val) := by
  constructor;intro Y src base wr u idx
  obtain ⟨v,t,e⟩:=count_mod idx (Counts.const l)
  refine ⟨v,t,fun y=>(e y).trans ?_⟩
  change ((D.ix (base y)) (u y)).val%l=_
  rw [D.atomCode,Nat.add_comm,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (u y).2.isLt]

include h in
theorem fullScore : Eval enc D.sig (fun x s=>score D x (.sink (.full s))) := by
  apply Eval.transport (fun x=>(SignalName.proxyTypeEquiv _ _ _ _ _).symm)
  apply Eval.bySum h.atoms
  · exact codePair (m:=m) (l:=l) (atomVar (D:=D)) ((cnt 1).plus (atomLabel (D:=D)))
  · let rest (x : X):=add (GridInstance.pair (D.atom x) (digit (D.v x+1)))
       (add (digit (D.v x)) (add (digit (D.f x+1)) (add sole (add (digit (D.n x+1)) (D.atom x)))))
    have val:=skip h.atoms (Eval.self enc rest)
    apply (codePair (m:=m) (l:=l) (skip h.vars val) (cnt 0)).ofEq
    intro x s
    rcases s with _|(_|(_|(_|(_|_)))) <;> rfl

include h in
theorem expressionLane {j : (x : X)→U x→Fin (D.v x)} (rj : Eval enc a (fun x u=>(j x u).val)) :
    Eval enc a (fun x u=>(D.vars x).size+value (D.sig x) (.expr (j x u))) := skip h.vars (signalExpr h rj)

include h in
theorem pinScore : Eval enc (fun x=>GridInstance.pair (D.gate x) (digit m))
    (fun x u=>score D x (.sink (.pin u.1 u.2))) := by
  have w := (Eval.first D.gate (fun _=>digit m) (Counts.const (enc:=enc) m)).applyMap h.gateSite
  exact codePair (m:=m) (l:=l) (expressionLane h w) ((cnt (2+3*l)).plus (Eval.second _ _ (Counts.const m)))

include h in
theorem portField (field : ∀x,Name (Signal (D.var x) l (D.v x) (D.f x) (D.n x)) (D.var x) (Gate (D.c x)) (Wire (D.c x) (D.n x)) m l (D.d x)→ℕ)
    (full : Eval enc (fun x=>GridInstance.pair (D.sig x) (digit m)) (fun x p=>field x (.full p.1 p.2)))
    (pin : Eval enc (fun x=>GridInstance.pair (D.gate x) (digit m)) (fun x p=>field x (.pin p.1 p.2)))
    (guard : Eval enc (fun x=>GridInstance.pair (D.vars x) (digit l)) (fun x p=>field x (.guard p.1 p.2)))
    (relay : Eval enc (fun x=>GridInstance.pair (D.wire x) (GridInstance.pair (digit (D.d x+1)) (digit m)))
      (fun x p=>field x (.relay p.1 p.2.1 p.2.2))) : Eval enc D.port field := by
  apply Eval.transport (fun x=>(Name.proxyTypeEquiv _ _ _ _ _ _ _).symm)
  apply Eval.bySum ((sigSize h).mul (Counts.const m)) full
  apply Eval.bySum (h.gates.mul (Counts.const m)) pin
  exact Eval.bySum (h.vars.mul (Counts.const l)) guard relay

noncomputable def portPlace (x : X) (u : Name (Signal (D.var x) l (D.v x) (D.f x) (D.n x)) (D.var x)
     (Gate (D.c x)) (Wire (D.c x) (D.n x)) m l (D.d x)) : Named (Wire (D.c x) (D.n x)) (2*D.d x+3) :=
  place (score D x) (.inr (.site (PortForward.site u)))

include h in
theorem portOwner : Eval enc D.port (fun x u=>idOf (D.wire x) (portPlace (D:=D) x u)) := by
  apply portField h
  · exact double ((Eval.first D.sig (fun _=>digit m) (Counts.const (enc:=enc) m)).applyMap (fullScore h))
  · exact double (pinScore h)
  · exact double (codePair (m:=m) (l:=l) (Eval.first _ _ (Counts.const l)) ((cnt (1+2*l)).plus (Eval.second _ _ (Counts.const l))))
  · let p (x : X):=GridInstance.pair (digit (D.d x+1)) (digit m)
    have ps:=(h.relays.add (Counts.const 1)).mul (Counts.const m)
    let el:=Eval.second D.wire p ps
    have pos:=el.applyMap (Eval.first (fun x=>digit (D.d x+1)) (fun _=>digit m) (Counts.const (enc:=enc) m))
    exact pathID h (Eval.first D.wire p ps) (((cnt 2).times pos).plus (cnt 1))

noncomputable def linkPlace (x : X) (u : D.EdgeID x) : Named (Wire (D.c x) (D.n x)) (2*D.d x+3) :=
  place (score D x) (.inl (.inl u))

include h in
theorem linkOwner : Eval enc D.link (fun x u=>idOf (D.wire x) (linkPlace (D:=D) x u)) := by
  apply linkCases h
  · exact pathID h (Eval.self enc D.wire) (cnt 0)
  · exact pathID h (Eval.first D.wire (fun x=>digit (D.d x)) h.relays) (((cnt 2).times (Eval.second D.wire (fun x=>digit (D.d x)) h.relays)).plus (cnt 2))
  · exact pathID h (Eval.self enc D.wire) (((cnt 2).times (Eval.parameter h.relays)).plus (cnt 2))
  · exact double (codePair (m:=m) (l:=l) (expressionLane h h.gateSite) (cnt (1+3*l)))

noncomputable abbrev wordCount (m : ℕ) : Numbered (PortEvents.Bits m):=⟨_,Fintype.equivFin _⟩
noncomputable abbrev bankDigits (m q : ℕ) := GridInstance.pair (digit (groups m)) (GridInstance.pair (digit q) (wordCount m))
noncomputable abbrev rawDigits (m q : ℕ) := GridInstance.pair (digit (groups m*q)) (wordCount m)
noncomputable abbrev bankTail (D : Data X m l) (x : X) (q : ℕ):=GridInstance.pair (D.link x) (bankDigits m q)
noncomputable abbrev rawTail (D : Data X m l) (x : X) (q : ℕ):=GridInstance.pair (D.vars x) (GridInstance.pair (digit l) (rawDigits m q))

include h in
theorem vertexField (q : ℕ) (f : (x : X)→D.Phys x q→ℕ)
    (state : Eval enc (fun x=>GridInstance.pair (D.port x) (digit q)) (fun x u=>f x (.state u.1 u.2)))
    (bank : Eval enc (fun x=>bankTail D x q) (fun x u=>f x (.bank u.1 u.2.1 u.2.2.1 u.2.2.2)))
    (coord : Eval enc (fun x=>GridInstance.pair (D.vars x) (digit m)) (fun x u=>f x (.coordinate u.1 u.2)))
    (raw : Eval enc (fun x=>rawTail D x q) (fun x u=>f x (.raw u.1 u.2.1 u.2.2.1 u.2.2.2)))
    (spare : Eval enc (fun _=>sole) (fun x _=>f x .spare)) : Eval enc (fun x=>D.num x q) f := by
  apply Eval.transport (fun x=>(Vertex.proxyTypeEquiv _ _ _ _ _ _).symm)
  apply Eval.bySum ((portSize h).mul (Counts.const q)) state
  apply Eval.bySum ((linkSize h).mul (Counts.const (bankDigits m q).size)) bank
  apply Eval.bySum (h.vars.mul (Counts.const m)) coord
  exact Eval.bySum (h.vars.mul (Counts.const (l*(rawDigits m q).size))) raw spare

include h in
theorem ownerRead (q : ℕ) : Eval enc (fun x=>D.num x q) (fun x u=>owner D x u) := by
  apply vertexField h q
  · exact (Eval.first D.port (fun _=>digit q) (Counts.const (enc:=enc) q)).applyMap (portOwner h)
  · exact (Eval.first D.link (fun _=>bankDigits m q) (Counts.const (enc:=enc) (bankDigits m q).size)).applyMap (linkOwner h)
  · exact double (codePair (m:=m) (l:=l) (Eval.first _ _ (Counts.const m)) (cnt 0))
  · let pairIdx:=GridInstance.pair (digit l) (rawDigits m q)
    have size:=Counts.const (enc:=enc) pairIdx.size
    have var:=Eval.first D.vars (fun _=>pairIdx) size
    have second:=Eval.second D.vars (fun _=>pairIdx) size
    have label:=second.applyMap (Eval.first (fun _=>digit l) (fun _=>rawDigits m q) (Counts.const (enc:=enc) (rawDigits m q).size))
    exact double (codePair (m:=m) (l:=l) var ((cnt (1+l)).plus label))
  · exact double (codePair (m:=m) (l:=l) (skip h.vars (skip (sigSize h) (cnt 0))) (cnt 0))

def isBank {P X E : Type} {m q l : ℕ} : Vertex P X E m q l→Bool
  | .bank .. | .raw ..=>true
  | _=>false
include h in
theorem bankRead (q : ℕ) : Eval enc (fun x=>D.num x q) (fun _ u=>if isBank u then 1 else 0) := by
  apply vertexField h q <;> exact cnt _

theorem id_injective {E : Type} {L : ℕ} (ix : Numbered E) : Function.Injective (idOf (L:=L) ix) := by
  intro a b eq
  cases a with
  | core t=>cases b with
    | core s=>simp [idOf] at eq ⊢;omega
    | path=>simp only [idOf] at eq;omega
  | path e j=>cases b with
    | core=>simp only [idOf] at eq;omega
    | path f k=>
      change 2*(value ix e*L+j.val)+1=2*(value ix f*L+k.val)+1 at eq
      have pair:value ix e*L+j.val=value ix f*L+k.val:=by omega
      have a:=congrArg (fun t=>t/L) pair
      have b:=congrArg (fun t=>t%L) pair
      have pos:=Nat.zero_lt_of_lt j.isLt
      simp only [Nat.mul_comm (value ix e) L,Nat.mul_comm (value ix f) L,Nat.mul_add_div pos,
        Nat.div_eq_of_lt j.isLt,Nat.div_eq_of_lt k.isLt,Nat.add_zero] at a
      simp only [Nat.mul_comm (value ix e) L,Nat.mul_comm (value ix f) L,Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt k.isLt] at b
      exact congrArg₂ Named.path (ix.equiv.injective (Fin.ext a)) (Fin.ext b)


end Lax552819Proofs.PortClock
