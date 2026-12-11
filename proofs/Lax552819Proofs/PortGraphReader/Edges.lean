import Lax552819Proofs.PortGraphReader.Coordinates

namespace Lax552819Proofs.PortGraphReader
open Lax552819 Lax552819.PortProgram Lax552819.PortPaths Lax552819.PortPhysical Lax552819.PortNumber Lax552819.PortEvents
open Lax434930.PolynomialTime Lax552819.GridInstance NumericCases TableWriter CertificateConversion.Checks
variable {X : Type} {m l q : ℕ} (D : Data X m l)
namespace Data
abbrev model (x : X) (hm : 0<m) := net (PortProgram.plan (D.c x) (D.ix x)) hm (D.d x)
abbrev EdgeID (x : X) := Link (Wire (D.c x) (D.n x)) (Gate (D.c x)) (D.d x)
abbrev Phys (x : X) (q : ℕ) := PortProgram.V (D.c x) (D.n x) (D.d x) q
noncomputable def num (x : X) (q : ℕ) : Numbered (D.Phys x q) :=
  physical (D.port x) (D.vars x) (D.link x) m q l
end Data

def bankArc (hm : 0<m) (x : X) (e : D.EdgeID x) (u v : D.Phys x q) : Prop :=
  ∃(g : Fin (groups m)) (j : Fin q) (w : PortEvents.Bits m) (s : Fin q),u=.bank e g j w ∧
    (((∃k : Fin m,k.val<(D.model x hm).arity e ∧ groupOf le_rfl k=g) ∧
      ∃i,w i=true ∧ v=.state ((D.model x hm).input e i) s) ∨
     ∃k : Fin m,k.val<(D.model x hm).arity e ∧ groupOf le_rfl k=g ∧ j≤s ∧ v=.state (dest (D:=D) x e k) s)

def rawArc (hm : 0<m) (x : X) (a : D.var x) (u v : D.Phys x q) : Prop :=
  ∃(b : Fin l) (j : Fin (groups m*q)) (w : PortEvents.Bits m),u=.raw a b j w ∧
    ((∃s : Fin q,v=.state ((D.model x hm).guard a b) s ∨ ∃ i : Fin m,
      finProdFinEquiv.symm j=(groupOf le_rfl i,(finProdFinEquiv.symm j).2) ∧
        (finProdFinEquiv.symm j).2≤s ∧ v=.state ((D.model x hm).source a b i) s) ∨
    ∃i,w i=true ∧ v=.coordinate a i)

private theorem slotTerminal {S V J E : Type} (hm : 0<m) (d : ℕ) (s : Sink S V J m l) (k : Fin (slots s)) :
    terminal (E:=E) d s k=atSink d s (k.castLE (slots_le hm s)) := by cases s <;> rfl

theorem target_agrees (hm : 0<m) (x : X) (e : D.EdgeID x) (k : Fin ((D.model x hm).arity e)) :
    (D.model x hm).target e k=dest (D:=D) x e (k.castLE ((D.model x hm).bound e)) := by
  cases e with
  | leave w=>exact slotTerminal hm (D.d x) _ _
  | _=>rfl

theorem arcs (hm : 0<m) (x : X) (u v : D.Phys x q) :
    relation (D.model x hm) u v ↔ (∃e,bankArc D hm x e u v) ∨ ∃a,rawArc D hm x a u v := by
  constructor
  · intro edge
    cases u with
    | bank e g j w=>
      cases v with
      | state p s=>
        refine .inl ⟨e,g,j,w,s,rfl,?_⟩
        rcases edge with ⟨⟨t,grp⟩,i,rfl,bit⟩|⟨t,rfl,grp,th⟩
        · exact .inl ⟨⟨t.castLE ((D.model x hm).bound e),t.isLt,grp⟩,i,bit,rfl⟩
        · exact .inr ⟨t.castLE ((D.model x hm).bound e),t.isLt,grp,th,congrArg (fun n=>Vertex.state n s) (target_agrees D hm x e t)⟩
      | _=>exact edge.elim
    | raw a b j w=>
      refine .inr ⟨a,b,j,w,rfl,?_⟩
      cases v with
      | state p s=>
        left;refine ⟨s,?_⟩
        rcases edge with rfl|⟨i,rfl,h,le⟩
        · exact .inl rfl
        · exact .inr ⟨i,h,le,rfl⟩
      | coordinate z i=>obtain ⟨rfl,bit⟩:=edge;exact .inr ⟨i,bit,rfl⟩
      | _=>exact edge.elim
    | _=>cases v <;> exact edge.elim
  · rintro (⟨e,g,j,w,s,rfl,ed⟩|⟨a,b,j,w,rfl,ed⟩)
    · rcases ed with ⟨⟨t,ok,grp⟩,i,bit,rfl⟩|⟨t,ok,grp,th,rfl⟩
      · exact .inl ⟨⟨⟨t.val,ok⟩,grp⟩,i,rfl,bit⟩
      · exact .inr ⟨⟨t.val,ok⟩,(target_agrees D hm x e ⟨t.val,ok⟩).symm,grp,th⟩
    · rcases ed with ⟨s,rfl|⟨i,h,le,rfl⟩⟩|⟨i,bit,rfl⟩
      · exact .inl rfl
      · exact .inr ⟨i,rfl,h,le⟩
      · exact ⟨rfl,bit⟩

end Lax552819Proofs.PortGraphReader

namespace Lax552819Proofs.PortGraphReader
open Lax552819 Lax552819.PortProgram Lax552819.PortPaths Lax552819.PortPhysical Lax552819.PortNumber
open Lax434930.PolynomialTime Lax552819.GridInstance NumericCases TableWriter CertificateConversion.Checks
variable {X Y : Type} {enc : X→Word} {src : Y→Word} {m l q : ℕ} {D : Data X m l}
   (h : Access enc D) (base : Y→X) (wr : Writes src (enc ∘ base))
noncomputable abbrev wordID (w : PortEvents.Bits m) := ((Fintype.equivFin _) w).val
abbrev words (m : ℕ) := Fintype.card (PortEvents.Bits m)

include h in
theorem linkSize : Counts enc fun x=>(D.link x).size :=
  (wireSize h).add (((wireSize h).mul h.relays).add ((wireSize h).add h.gates))

theorem fixed (p : Prop) [Decidable p] : Check src (fun _=>p) :=
  (Check.eq (Counts.const (if p then 0 else 1)) (Counts.const 0)).of_iff (fun _=>by by_cases ok:p <;> simp [ok])

theorem any {T : Type} [Fintype T] {p : Y→T→Prop} (yes : ∀i,Check src (fun y=>p y i)) : Check src (fun y=>∃i,p y i) :=
  (Lax552819Proofs.PortRead.checksAll (fun i=>(yes i).not)).not.of_iff (by intro y;simp)

theorem packedEqual {T : Y→Type} (a : ∀y,Numbered (T y)) {u v : ∀y,T y}
    (hu : Counts src (fun y=>value (a y) (u y))) (hv : Counts src (fun y=>value (a y) (v y))) :
    Check src (fun y=>u y=v y) :=
  (Check.eq hu hv).of_iff (fun y=>Fin.ext_iff.symm.trans (a y).equiv.injective.eq_iff)

private theorem stateID (s : Fin q) (p : (y : Y)→_) (hp : Counts src (fun y=>value (D.port (base y)) (p y))) :
    Counts src (fun y=>value (D.num (base y) q) (.state (p y) s)) :=
  (Counts.const s.val).add ((Counts.const q).mul hp)

include h wr in
private theorem bankID (g : Fin (groups m)) (j : Fin q) (w : PortEvents.Bits m) (e : ∀y,D.EdgeID (base y))
    (he : Counts src (fun y=>value (D.link (base y)) (e y))) :
    Counts src (fun y=>value (D.num (base y) q) (.bank (e y) g j w)) :=
  ((Counts.comp wr (portSize h)).mul (Counts.const q)).add
    ((Counts.const (wordID w+words m*j.val+(q*words m)*g.val)).add ((Counts.const (groups m*(q*words m))).mul he))

include h wr in
private theorem coordID (i : Fin m) (a : ∀y,D.var (base y)) (ha : Counts src (fun y=>value (D.vars (base y)) (a y))) :
    Counts src (fun y=>value (D.num (base y) q) (.coordinate (a y) i)) :=
  ((Counts.comp wr (portSize h)).mul (Counts.const q)).add
    (((Counts.comp wr (linkSize h)).mul (Counts.const (groups m*(q*words m)))).add
     ((Counts.const i.val).add ((Counts.const m).mul ha)))

include h wr in
private theorem rawID (b : Fin l) (j : Fin (groups m*q)) (w : PortEvents.Bits m) (a : ∀y,D.var (base y))
    (ha : Counts src (fun y=>value (D.vars (base y)) (a y))) :
    Counts src (fun y=>value (D.num (base y) q) (.raw (a y) b j w)) :=
  ((Counts.comp wr (portSize h)).mul (Counts.const q)).add
    (((Counts.comp wr (linkSize h)).mul (Counts.const (groups m*(q*words m)))).add
     (((Counts.comp wr h.vars).mul (Counts.const m)).add
      ((Counts.const (wordID w+words m*j.val+((groups m*q)*words m)*b.val)).add
       ((Counts.const (l*((groups m*q)*words m))).mul ha))))

variable (hm : 0<m) (u v : (y : Y)→D.Phys (base y) q)
   (hu : Counts src fun y=>value (D.num (base y) q) (u y)) (hv : Counts src fun y=>value (D.num (base y) q) (v y))
include h wr hu hv in
theorem bankTest (e : ∀y,D.EdgeID (base y)) (he : Counts src (fun y=>value (D.link (base y)) (e y))) :
    Check src (fun y=>bankArc D hm (base y) (e y) (u y) (v y)) := by
  classical
  have ar:=(arity h hm).run base wr e he
  have valid (i : Fin m):=Check.lt (Counts.const i.val) ar
  let num y:=D.num (base y) q
  unfold bankArc
  apply any;intro g
  apply any;intro j
  apply any;intro w
  apply any;intro s
  apply (packedEqual num hu (bankID h base wr g j w e he)).and
  apply Check.or
  · apply Check.and
    · apply any;intro i
      exact (valid i).and (fixed (groupOf le_rfl i=g))
    · apply any;intro i
      have port:=(source h hm i).run base wr e he
      exact (fixed (w i=true)).and (packedEqual num hv (stateID base s _ port))
  · apply any;intro i
    have port:=(target h i).run base wr e he
    exact (valid i).and ((fixed (groupOf le_rfl i=g)).and ((fixed (j≤s)).and (packedEqual num hv (stateID base s _ port))))

include h wr hu hv in
theorem rawTest (a : ∀y,D.var (base y)) (ha : Counts src (fun y=>value (D.vars (base y)) (a y))) :
    Check src (fun y=>rawArc D hm (base y) (a y) (u y) (v y)) := by
  classical
  let num y:=D.num (base y) q
  unfold rawArc
  apply any;intro b
  apply any;intro j
  apply any;intro w
  apply (packedEqual num hu (rawID h base wr b j w a ha)).and
  apply Check.or
  · apply any;intro s
    apply Check.or
    · have guard : Counts src (fun y=>value (D.port (base y)) ((D.model (base y) hm).guard (a y) b)) :=
        ((Counts.comp wr (sigSize h)).mul (Counts.const m)).add (((Counts.comp wr h.gates).mul (Counts.const m)).add
          ((Counts.const b.val).add ((Counts.const l).mul ha)))
      exact packedEqual num hv (stateID base s _ guard)
    · apply any;intro i
      have atom : Counts src (fun y=>value (D.atom (base y)) (a y,b)) := by
        obtain ⟨k,t,e⟩:=(Counts.const b.val).add ((Counts.const l).mul ha)
        exact ⟨k,t,fun y=>(e y).trans (D.atomCode _ (a y,b)).symm⟩
      have port : Counts src (fun y=>value (D.port (base y)) ((D.model (base y) hm).source (a y) b i)):=
        (Counts.const i.val).add ((Counts.const m).mul atom)
      exact (fixed (finProdFinEquiv.symm j=(groupOf le_rfl i,(finProdFinEquiv.symm j).2))).and
        ((fixed ((finProdFinEquiv.symm j).2≤s)).and (packedEqual num hv (stateID base s _ port)))
  · apply any;intro i
    exact (fixed (w i=true)).and (packedEqual num hv (coordID h base wr i a ha))

end Lax552819Proofs.PortGraphReader

namespace Lax552819Proofs.PortGraphReader
open Lax552819 Lax552819.PortProgram Lax552819.PortPaths Lax552819.PortPhysical Lax552819.PortNumber Lax552819.Widths
open Lax434930.PolynomialTime Lax552819.GridInstance NumericCases TableWriter CertificateConversion.Checks
variable {X Y : Type} {enc : X→Word} {src : Y→Word} {m l q : ℕ} {D : Data X m l}
    (h : Access enc D)

private theorem enumExists {T : Y→Type} (num : ∀y,Numbered (T y)) (size : Counts src (fun y=>(num y).size))
    (p : ∀y,T y→Prop) (row : Check (indexed src (fun y=>(num y).size)) (fun z=>p z.1 ((num z.1).equiv.symm z.2))) :
    Check src (fun y=>∃v,p y v) := by
  apply (checked_exists (p:=fun y i=>p y ((num y).equiv.symm i)) size row).of_iff
  intro y
  constructor
  · rintro ⟨i,hi⟩;exact ⟨_,hi⟩
  · rintro ⟨v,hv⟩;refine ⟨(num y).equiv v,?_⟩;simpa only [Equiv.symm_apply_apply] using hv

theorem readIndex {T : Y→Type} (num : ∀y,Numbered (T y)) :
    Counts (indexed src fun y=>(num y).size) (fun z=>value (num z.1) ((num z.1).equiv.symm z.2)) := by
  obtain ⟨u,t,e⟩:=index (enc:=src) (n:=fun y=>(num y).size)
  exact ⟨u,t,fun p=>(e p).trans (congrArg Fin.val ((num p.1).equiv.apply_symm_apply p.2)).symm⟩

set_option maxHeartbeats 350000 in
include h in
theorem relationTest (base : Y→X) (wr : Writes src (enc ∘ base)) (hm : 0<m) (u v : (y : Y)→D.Phys (base y) q)
    (hu : Counts src fun y=>value (D.num (base y) q) (u y)) (hv : Counts src fun y=>value (D.num (base y) q) (v y)) :
    Check src (fun y=>relation (D.model (base y) hm) (u y) (v y)) := by
  let en y:=D.link (base y)
  let an y:=D.vars (base y)
  have bank : Check src (fun y=>∃e,bankArc D hm (base y) e (u y) (v y)) := by
    apply enumExists en (Counts.comp wr (linkSize h)) (fun y e=>bankArc D hm (base y) e (u y) (v y))
    let n y:=(en y).size
    let ctx:=(y : Y)×Fin (n y)
    let input:=indexed src n
    have copy : Writes input (enc ∘ fun p : ctx=>base p.1):=wr.lift (m:=n)
    have left : Counts input (fun p : ctx=>value (D.num (base p.1) q) (u p.1)):=hu.lift (m:=n)
    have right : Counts input (fun p : ctx=>value (D.num (base p.1) q) (v p.1)):=hv.lift (m:=n)
    exact bankTest (Y:=ctx) (src:=input) (D:=D) (q:=q) h (fun p : ctx=>base p.1) copy hm
      (fun p : ctx=>u p.1) (fun p : ctx=>v p.1) left right
      (fun p : ctx=>(en p.1).equiv.symm p.2) (readIndex (src:=src) en)
  have raw : Check src (fun y=>∃a,rawArc D hm (base y) a (u y) (v y)) := by
    apply enumExists an (Counts.comp wr h.vars) (fun y a=>rawArc D hm (base y) a (u y) (v y))
    let n y:=(an y).size
    let ctx:=(y : Y)×Fin (n y)
    let input:=indexed src n
    have copy : Writes input (enc ∘ fun p : ctx=>base p.1):=wr.lift (m:=n)
    have left : Counts input (fun p : ctx=>value (D.num (base p.1) q) (u p.1)):=hu.lift (m:=n)
    have right : Counts input (fun p : ctx=>value (D.num (base p.1) q) (v p.1)):=hv.lift (m:=n)
    exact rawTest (Y:=ctx) (src:=input) (D:=D) (q:=q) h (fun p : ctx=>base p.1) copy hm
      (fun p : ctx=>u p.1) (fun p : ctx=>v p.1) left right
      (fun p : ctx=>(an p.1).equiv.symm p.2) (readIndex (src:=src) an)
  exact (bank.or raw).of_iff (fun y=>(arcs D hm _ _ _).symm)

include h in
theorem graphBits (q : ℕ) (hm : 0<m) (hn : Counts enc (fun x=>(D.num x q).size)) :
    Writes enc (fun x=>(PortPhysical.graph (D.model x hm) (D.num x q).equiv).bits) := by
  let n (x : X):=(D.num x q).size
  let E:=(x : X)×Fin (n x)
  let T:=(p : E)×Fin (n p.1)
  let b (p : T):=p.1.1
  let num (p : T):=D.num (b p) q
  let u (p:T):=(num p).equiv.symm p.1.2
  let v (p:T):=(num p).equiv.symm p.2
  let src:=indexed (indexed enc n) (fun p : E=>n p.1)
  have wr : Writes src (enc ∘ b):=(TableWriter.base (enc:=enc) (n:=n)).lift
  have hu : Counts src (fun p=>value (num p) (u p)):=(readIndex (src:=enc) (fun x=>D.num x q)).lift
  have hv : Counts src (fun p=>value (num p) (v p)):=readIndex (src:=indexed enc n) (fun p:E=>D.num p.1 q)
  have left:=relationTest h b wr hm u v hu hv
  have right:=relationTest h b wr hm v u hv hu
  have dist:=(packedEqual num hu hv).not
  exact hn.encNat.append (checked_matrix hn _ (dist.and (left.or right)))

end Lax552819Proofs.PortGraphReader
