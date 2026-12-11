import Lax552819Proofs.PortGraphReader.NumericCases

namespace Lax552819Proofs.PortGraphReader
open Lax552819 Lax552819.PortProgram Lax552819.PortPaths Lax552819.PortPhysical Lax552819.PortNumber
open Lax434930.PolynomialTime Lax552819.GridInstance NumericCases TableWriter
set_option synthInstance.maxSize 2048

structure Data (X : Type) (m l : ℕ) where
  var : X→Type
  vars : (x : X)→Numbered (var x)
  v : X→ℕ
  f : X→ℕ
  n : X→ℕ
  d : X→ℕ
  c : (x : X)→Program (var x) m l (v x) (f x)
  ix : (x : X)→Atom (var x) l≃Fin (n x)
  atomCode : ∀x a,(ix x a).val=a.2.val+l*value (vars x) a.1

variable {X : Type} {enc : X→Word} {m l : ℕ} (D : Data X m l)
namespace Data
abbrev atom (x : X) : Numbered (Atom (D.var x) l):=⟨D.n x,D.ix x⟩
noncomputable abbrev leaf (x : X) := kept _ (PortNumber.leaves (D.c x))
noncomputable abbrev gate (x : X) := kept _ (PortNumber.gates (D.c x))
abbrev sig (x : X) := signals (D.atom x) (D.v x) (D.f x) (D.n x)
noncomputable abbrev wire (x : X) := wires (D.c x) (D.atom x) (D.n x)
noncomputable abbrev port (x : X) := names (D.sig x) (D.vars x) (D.gate x) (D.wire x) m l (D.d x)
noncomputable abbrev link (x : X) := links (D.gate x) (D.wire x) (D.d x)
end Data

structure Access (enc : X→Word) (D : Data X m l) : Prop where
  vars : Counts enc (fun x=>(D.vars x).size)
  nodes : Counts enc D.v
  roots : Counts enc D.f
  atoms : Counts enc D.n
  relays : Counts enc D.d
  leaves : Counts enc fun x=>(D.leaf x).size
  gates : Counts enc fun x=>(D.gate x).size
  leafSite : Eval enc D.leaf fun _ j=>j.val.1.val
  leafAtom : Eval enc D.leaf fun x j=>value (D.atom x) j.val.2
  gateSite : Eval enc D.gate fun _ j=>j.val.1.val
  rootSite : Eval enc (fun x=>digit (D.f x)) fun x i=>((D.c x).root i).val
  gateChild : Eval enc (fun x=>GridInstance.pair (D.gate x) (digit m)) fun _ u=>(u.1.val.2 u.2).val

variable {D} (h : Access enc D)
include h in
theorem sigSize : Counts enc (fun x=>(D.sig x).size) := by
  have one:=Counts.const (enc:=enc) 1
  exact h.atoms.add ((h.atoms.mul (h.nodes.add one)).add (h.nodes.add ((h.roots.add one).add (one.add ((h.atoms.add one).add h.atoms)))))

include h in
theorem wireSize : Counts enc (fun x=>(D.wire x).size) := by
  have one:=Counts.const (enc:=enc) 1
  exact h.atoms.add ((h.atoms.mul h.nodes).add (h.leaves.add ((h.gates.mul (Counts.const m)).add
    (h.roots.add (h.roots.add (one.add (one.add (h.atoms.add (h.atoms.add h.atoms)))))))))

include h in
theorem portSize : Counts enc (fun x=>(D.port x).size) := by
  let m':=Counts.const (enc:=enc) m
  exact ((sigSize h).mul m').add ((h.gates.mul m').add ((h.vars.mul (Counts.const l)).add
    ((wireSize h).mul ((h.relays.add (Counts.const 1)).mul m'))))

variable {U : X→Type} {a : Numbering U} {f g : (x : X)→U x→ℕ} {size : X→ℕ}
theorem skip (n : Counts enc size) (read : Eval enc a f) : Eval enc a (fun x u=>size x+f x u) :=
  (Eval.parameter n).plus read
theorem pack (n : Counts enc size) (left : Eval enc a f) (right : Eval enc a g) : Eval enc a (fun x u=>g x u+size x*f x u) :=
  right.plus ((Eval.parameter n).times left)

include h in
theorem wireCases (field : (x : X)→Wire (D.c x) (D.n x)→ℕ)
    (raw : Eval enc D.atom fun x a=>field x (.raw a))
    (copy : Eval enc (fun x=>GridInstance.pair (D.atom x) (digit (D.v x))) fun x u=>field x (.copy u.1 u.2))
    (leaf : Eval enc D.leaf fun x j=>field x (.leaf j))
    (child : Eval enc (fun x=>GridInstance.pair (D.gate x) (digit m)) fun x u=>field x (.child u.1 u.2))
    (prev : Eval enc (fun x=>digit (D.f x)) fun x i=>field x (.prev i))
    (term : Eval enc (fun x=>digit (D.f x)) fun x i=>field x (.term i))
    (last : Eval enc (fun _=>sole) fun x _=>field x .last)
    (dist : Eval enc (fun _=>sole) fun x _=>field x .distribute)
    (next : Eval enc (fun x=>digit (D.n x)) fun x i=>field x (.next i))
    (entry : Eval enc D.atom fun x a=>field x (.entry a))
    (guard : Eval enc D.atom fun x a=>field x (.guard a)) : Eval enc D.wire field := by
  apply Eval.transport (fun x=>(PortProgram.Routes.proxyTypeEquiv _ _ _ _ _ _ _).symm)
  apply Eval.bySum h.atoms raw
  apply Eval.bySum (h.atoms.mul h.nodes) copy
  apply Eval.bySum h.leaves leaf
  apply Eval.bySum (h.gates.mul (Counts.const m)) child
  apply Eval.bySum h.roots prev
  apply Eval.bySum h.roots term
  apply Eval.bySum (Counts.const 1) last
  apply Eval.bySum (Counts.const 1) dist
  apply Eval.bySum h.atoms next
  exact Eval.bySum h.atoms entry guard

include h in
theorem linkCases (field : (x : X)→Link (Wire (D.c x) (D.n x)) (Gate (D.c x)) (D.d x)→ℕ)
    (enter : Eval enc D.wire fun x w=>field x (.enter w))
    (next : Eval enc (fun x=>GridInstance.pair (D.wire x) (digit (D.d x))) fun x u=>field x (.next u.1 u.2))
    (leave : Eval enc D.wire fun x w=>field x (.leave w))
    (formula : Eval enc D.gate fun x j=>field x (.formula j)) : Eval enc D.link field := by
  apply Eval.transport (fun x=>(Link.proxyTypeEquiv _ _ _).symm)
  apply Eval.bySum (wireSize h) enter
  apply Eval.bySum ((wireSize h).mul h.relays) next
  exact Eval.bySum (wireSize h) leave formula

theorem signalRaw
    {v : (x : X)→U x→Atom (D.var x) l} (rv : Eval enc a (fun x u=>value (D.atom x) (v x u)))
    : Eval enc a (fun x u=>value (D.sig x) (.raw (v x u))) :=
  rv

include h in
theorem signalCopy
    {v : (x : X)→U x→Atom (D.var x) l} (rv : Eval enc a (fun x u=>value (D.atom x) (v x u)))
    {j : (x : X)→U x→Fin (D.v x+1)} (rj : Eval enc a (fun x u=>(j x u).val))
    : Eval enc a (fun x u=>value (D.sig x) (.copy (v x u) (j x u))) :=
  skip h.atoms (pack (h.nodes.add (Counts.const 1)) rv rj)

include h in
theorem signalExpr
    {j : (x : X)→U x→Fin (D.v x)} (rj : Eval enc a (fun x u=>(j x u).val))
    : Eval enc a (fun x u=>value (D.sig x) (.expr (j x u))) :=
  skip h.atoms (skip (h.atoms.mul (h.nodes.add (Counts.const 1))) (rj))

include h in
theorem signalCollect
    {j : (x : X)→U x→Fin (D.f x+1)} (rj : Eval enc a (fun x u=>(j x u).val))
    : Eval enc a (fun x u=>value (D.sig x) (.collect (j x u))) :=
  skip h.atoms (skip (h.atoms.mul (h.nodes.add (Counts.const 1))) (skip h.nodes (rj)))

include h in
theorem signalOutput
    : Eval enc a (fun x _=>value (D.sig x) (.output)) :=
  skip h.atoms (skip (h.atoms.mul (h.nodes.add (Counts.const 1))) (skip h.nodes (skip (h.roots.add (Counts.const 1)) (Eval.parameter (Counts.const 0)))))

include h in
theorem signalSend
    {j : (x : X)→U x→Fin (D.n x+1)} (rj : Eval enc a (fun x u=>(j x u).val))
    : Eval enc a (fun x u=>value (D.sig x) (.send (j x u))) :=
  skip h.atoms (skip (h.atoms.mul (h.nodes.add (Counts.const 1))) (skip h.nodes (skip (h.roots.add (Counts.const 1)) (skip (Counts.const 1) (rj)))))

include h in
theorem signalEntry
    {v : (x : X)→U x→Atom (D.var x) l} (rv : Eval enc a (fun x u=>value (D.atom x) (v x u)))
    : Eval enc a (fun x u=>value (D.sig x) (.entry (v x u))) :=
  skip h.atoms (skip (h.atoms.mul (h.nodes.add (Counts.const 1))) (skip h.nodes (skip (h.roots.add (Counts.const 1)) (skip (Counts.const 1) (skip (h.atoms.add (Counts.const 1)) (rv))))))

theorem nameFull
    {s : (x : X)→U x→SignalName (D.var x) l (D.v x) (D.f x) (D.n x)} (rs : Eval enc a (fun x u=>value (D.sig x) (s x u)))
    {i : (x : X)→U x→Fin m} (ri : Eval enc a (fun x u=>(i x u).val))
    : Eval enc a (fun x u=>value (D.port x) (.full (s x u) (i x u))) :=
  pack (Counts.const m) rs ri

include h in
theorem namePin
    {j : (x : X)→U x→Gate (D.c x)} (rj : Eval enc a (fun x u=>value (D.gate x) (j x u)))
    {i : (x : X)→U x→Fin m} (ri : Eval enc a (fun x u=>(i x u).val))
    : Eval enc a (fun x u=>value (D.port x) (.pin (j x u) (i x u))) :=
  skip ((sigSize h).mul (Counts.const m)) (pack (Counts.const m) rj ri)

include h in
theorem nameGuardAtom
    {v : (x : X)→U x→Atom (D.var x) l} (rv : Eval enc a (fun x u=>value (D.atom x) (v x u)))
    : Eval enc a (fun x u=>value (D.port x) (.guard (v x u).1 (v x u).2)) := by
  apply Eval.ofEq (skip ((sigSize h).mul (Counts.const m)) (skip (h.gates.mul (Counts.const m)) (rv)))
  intro x u
  change _+(_+value (D.atom x) (v x u))=_+(_+((v x u).2.val+l*value (D.vars x) (v x u).1))
  rw [show value (D.atom x) (v x u)=_ from D.atomCode x (v x u)]
  rfl

include h in
theorem nameRelay
    {w : (x : X)→U x→Wire (D.c x) (D.n x)} (rw : Eval enc a (fun x u=>value (D.wire x) (w x u)))
    {t : (x : X)→U x→Fin (D.d x+1)} (rt : Eval enc a (fun x u=>(t x u).val))
    {i : (x : X)→U x→Fin m} (ri : Eval enc a (fun x u=>(i x u).val))
    : Eval enc a (fun x u=>value (D.port x) (.relay (w x u) (t x u) (i x u))) :=
  skip ((sigSize h).mul (Counts.const m)) (skip (h.gates.mul (Counts.const m)) (skip (h.vars.mul (Counts.const l)) (pack ((h.relays.add (Counts.const 1)).mul (Counts.const m)) rw (pack (Counts.const m) rt ri))))

include h in
theorem start : Eval enc D.wire (fun x w=>value (D.sig x) (PortProgram.start (D.c x) (D.ix x) w)) := by
  apply wireCases h
  · exact signalRaw (Eval.self _ _)
  · exact signalCopy h (Eval.first _ _ h.nodes) (Eval.second _ _ h.nodes)
  · exact signalCopy h h.leafAtom h.leafSite
  · exact signalExpr h h.gateChild
  · exact signalCollect h (Eval.self _ _)
  · exact signalExpr h h.rootSite
  · exact signalCollect h (Eval.parameter h.roots)
  · exact signalOutput h
  · exact signalSend h (Eval.self _ _)
  · exact signalSend h (Eval.self _ _)
  · exact signalEntry h (Eval.self _ _)

include h in
theorem wireStop (k : Fin m) : Eval enc D.wire
    (fun x w=>value (D.port x) (atSink (D.d x) ((PortProgram.plan (D.c x) (D.ix x)).stop w) k)) := by
  have ik {T : X→Type} (t : Numbering T) : Eval enc t (fun _ _=>k.val):=Eval.parameter (Counts.const _)
  apply wireCases h
  · exact nameFull (signalCopy h (Eval.self _ _) (Eval.parameter (Counts.const 0))) (ik _)
  · exact nameFull (signalCopy h (Eval.first _ _ h.nodes) ((Eval.second _ _ h.nodes).plus (Eval.parameter (Counts.const 1)))) (ik _)
  · exact nameFull (signalExpr h h.leafSite) (ik _)
  · exact namePin h (Eval.first _ _ (Counts.const m)) (Eval.second _ _ (Counts.const m))
  · exact nameFull (signalCollect h ((Eval.self _ _).plus (Eval.parameter (Counts.const 1)))) (ik _)
  · exact nameFull (signalCollect h ((Eval.self _ _).plus (Eval.parameter (Counts.const 1)))) (ik _)
  · exact nameFull (signalOutput h) (ik _)
  · exact nameFull (signalSend h (Eval.parameter (Counts.const 0))) (ik _)
  · exact nameFull (signalSend h ((Eval.self _ _).plus (Eval.parameter (Counts.const 1)))) (ik _)
  · exact nameFull (signalEntry h (Eval.self _ _)) (ik _)
  · exact nameGuardAtom h (Eval.self _ _)

include h in
theorem wireArity : Eval enc D.wire (fun x w=>slots ((PortProgram.plan (D.c x) (D.ix x)).stop w)) := by
  apply wireCases h <;> exact Eval.parameter (Counts.const _)

def dest (x : X) (e : Link (Wire (D.c x) (D.n x)) (Gate (D.c x)) (D.d x)) (i : Fin m) :=
  match e with
  | .enter w=>Name.relay w 0 i
  | .next w t=>.relay w t.succ i
  | .leave w=>atSink (D.d x) ((PortProgram.plan (D.c x) (D.ix x)).stop w) i
  | .formula j=>.full (.expr j.val.1) i

include h in
theorem source (hm : 0<m) (k : Fin m) : Eval enc D.link
    (fun x e=>value (D.port x) ((net (PortProgram.plan (D.c x) (D.ix x)) hm (D.d x)).input e k)) := by
  have ik {T : X→Type} (t : Numbering T) : Eval enc t (fun _ _=>k.val):=Eval.parameter (Counts.const _)
  apply linkCases h
  · exact nameFull (start h) (ik _)
  · exact nameRelay h (Eval.first _ _ h.relays) (Eval.second _ _ h.relays) (ik _)
  · exact nameRelay h (Eval.self _ _) (Eval.parameter h.relays) (ik _)
  · exact namePin h (Eval.self _ _) (ik _)

include h in
theorem target (k : Fin m) : Eval enc D.link (fun x e=>value (D.port x) (dest (D:=D) x e k)) := by
  have ik {T : X→Type} (t : Numbering T) : Eval enc t (fun _ _=>k.val):=Eval.parameter (Counts.const _)
  apply linkCases h
  · exact nameRelay h (Eval.self _ _) (Eval.parameter (Counts.const 0)) (ik _)
  · exact nameRelay h (Eval.first _ _ h.relays) ((Eval.second _ _ h.relays).plus (Eval.parameter (Counts.const 1))) (ik _)
  · exact wireStop h k
  · exact nameFull (signalExpr h h.gateSite) (ik _)

include h in
theorem arity (hm : 0<m) : Eval enc D.link
    (fun x e=>(net (PortProgram.plan (D.c x) (D.ix x)) hm (D.d x)).arity e) := by
  apply linkCases h
  · exact Eval.parameter (Counts.const m)
  · exact Eval.parameter (Counts.const m)
  · exact wireArity h
  · exact Eval.parameter (Counts.const m)

open Lax552819.ForestOrder Lax552819.PortAssembly Lax552819.ProjectionGames Directory CertificateConversion.Checks
open Lax552819Proofs.ForestOrder Lax552819Proofs.PortCatalogTime Lax552819Proofs.PortNumber
variable {games : X→Game} {A L : ℕ} [Catalogues m A] (hm : 0<m)
   (hl : ∀x,(games x).leftAlphabet≤A) (hr : ∀x,(games x).rightAlphabet≤A)

noncomputable def gameData (len : X→ℕ) : Data X m (L+1) where
  var x:=Var (games x) L
  vars x:=variableOrder (games x) L
  v x:=nsite (games x) m L
  f x:=nroot (games x) m L
  n x:=natom (games x) L
  d:=len
  c x:=program (orderAt hm hl hr (L:=L) x)
  ix x:=(orderAt hm hl hr (L:=L) x).atoms
  atomCode _ _:=rfl

private theorem readKept {T : X→Type} {n : X→ℕ} (s : ∀x,Finset (Fin (n x))) (e : ∀x,T x≃s x)
    (sc : Lax552819Proofs.Directory.Scan enc n s) :
    Eval enc (fun x=>kept (s x) (e x)) (fun x a=>(e x a).val.val) := by
  constructor
  intro Y src base wr u idx
  obtain ⟨k,t,eq⟩:=(sc.comp wr).indexCount (fun y=>(kept _ (e (base y))).equiv (u y)) idx
  refine ⟨k,t,fun y=>(eq y).trans ?_⟩
  let ord:=Lax552819.Directory.atRank (s (base y))
  change (ord (ord.symm ((e _) (u y)))).val.val=_
  rw [ord.apply_symm_apply]

theorem access (len : X→ℕ) (hlen : Counts enc len) (hg : Writes enc (fun x=>(games x).bits)) :
    Access enc (gameData hm hl hr (L:=L) len) := by
  let D:=gameData hm hl hr (L:=L) len
  let o (x : X):=orderAt hm hl hr (L:=L) x
  have lc:=kindScan hm hl hr hg (L:=L) 0
  have gc:=kindScan hm hl hr hg (L:=L) 1
  have leaf : Eval enc D.leaf (fun _ j=>j.val.1.val):=by
    apply (readKept _ (fun x=>PortNumber.leaves ((D.c x))) lc).ofEq
    intro x j;rcases j with ⟨⟨j,a⟩,e⟩;rfl
  have gate : Eval enc D.gate (fun _ j=>j.val.1.val):=by
    apply (readKept _ (fun x=>PortNumber.gates ((D.c x))) gc).ofEq
    intro x j;rcases j with ⟨⟨j,a⟩,e⟩;rfl
  have sites:=forestCounts m A L hm hl hr hg
  refine ⟨varCounts (L:=L) hl hg,sites.2,sites.1,globalCounts (L:=L) hl hg,hlen,lc.total,gc.total,leaf,?_,gate,?_,?_⟩
  · constructor
    intro Y src base wr u idx
    have j:=leaf.run base wr u idx
    have fields:=programFields hm (fun y=>hl (base y)) (fun y=>hr (base y)) (Writes.comp wr hg) (L:=L) (fun y=>(u y).val.1) j
    obtain ⟨k,t,e⟩:=fields.2.2
    refine ⟨k,t,fun y=>(e y).trans ?_⟩
    change atomField (o (base y)) ((D.c (base y)).op (u y).val.1)=_
    rw [(u y).property];rfl
  · constructor
    intro Y src base wr u idx
    let i (y:Y):=(o (base y)).roots.symm (u y)
    have run : Counts src (fun y=>((o (base y)).roots (i y)).val):=by
      obtain ⟨a,t,e⟩:=idx
      exact ⟨a,t,fun y=>(e y).trans (congrArg Fin.val ((o (base y)).roots.apply_symm_apply (u y))).symm⟩
    exact rootCounts hm (fun y=>hl (base y)) (fun y=>hr (base y)) (Writes.comp wr hg) i run
  · constructor
    intro Y src base wr u idx
    have rg:=Eval.first D.gate (fun _=>digit m) (Counts.const (enc:=enc) m)
    have ri:=Eval.second D.gate (fun _=>digit m) (Counts.const (enc:=enc) m)
    have j:=(rg.applyMap gate).run base wr u idx
    have fields:=programFields hm (fun y=>hl (base y)) (fun y=>hr (base y)) (Writes.comp wr hg) (L:=L)
      (fun y=>(u y).1.val.1) j
    have which (k : Fin m) : Check src (fun y=>(u y).2=k):=
      (Check.eq (ri.run base wr u idx) (Counts.const k.val)).of_iff (fun y=>(Fin.ext_iff (a:=(u y).2) (b:=k)).symm)
    apply chooseValue (fun y=>(u y).2) which (fun y k=>((u y).1.val.2 k).val)
    intro i
    obtain ⟨k,t,e⟩:=fields.2.1 i
    refine ⟨k,t,fun y=>(e y).trans ?_⟩
    change (childAt (u y).1.val.1 i ((D.c (base y)).op (u y).1.val.1)).val=_
    rw [(u y).1.property];rfl

end Lax552819Proofs.PortGraphReader
