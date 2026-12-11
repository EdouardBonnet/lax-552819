import Lax552819.PortCore
import Lax552819Proofs.PortSize
import Lax552819.PortCoarse
import Lax552819.RoutedPaths
import Lax552819Proofs.PortPhysical
import Lax552819Proofs.Restriction
import Lax228581Proofs.Main
import Mathlib.Tactic

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.PortCore
open Lax552819 Lax552819.PortCore
open PortPaths PortProgram PortPhysical PortForward PortCoarse PortIncidence RoutedPaths ContractionStages GridStrips Lax228581.TwinWidth
variable {S X J E : Type} {m l d q N : ℕ}

inductive Core (S X J : Type) (m l : ℕ)
  | sink (s : Sink S X J m l)
  | coordinate (x : X) | spare | raw (x : X) (b : Fin l) | formula (j : J)
  deriving DecidableEq,Fintype

abbrev Block (S X J E : Type) (m l d : ℕ) := Banks E J X d l ⊕ Ports (Site S X J E m l d) X

def place (f : Core S X J m l→ℕ) : Block S X J E m l d→Named E (2*d+3)
  | .inl (.inl (.enter e)) => .path e 0
  | .inl (.inl (.next e t)) => .path e ⟨2*t.val+2,by omega⟩
  | .inl (.inl (.leave e)) => .path e ⟨2*d+2,by omega⟩
  | .inl (.inl (.formula j)) => .core (f (.formula j))
  | .inl (.inr (x,b)) => .core (f (.raw x b))
  | .inr (.site (.inl s)) => .core (f (.sink s))
  | .inr (.site (.inr (e,t))) => .path e ⟨2*t.val+1,by omega⟩
  | .inr (.coordinate x) => .core (f (.coordinate x))
  | .inr .spare => .core (f .spare)

private def uncore : Core S X J m l→Block S X J E m l d
  | .sink s=>.inr (.site (.inl s))
  | .coordinate x=>.inr (.coordinate x)
  | .spare=>.inr .spare
  | .raw x b=>.inl (.inr (x,b))
  | .formula j=>.inl (.inl (.formula j))

private def unpath (e : E) (j : Fin (2*d+3)) : Block S X J E m l d :=
  if zero : j.val=0 then .inl (.inl (.enter e)) else
  if endWire : j.val=2*d+2 then .inl (.inl (.leave e)) else
  if odd : j.val%2=1 then .inr (.site (.inr (e,⟨j.val/2,by omega⟩))) else
    .inl (.inl (.next e ⟨(j.val-2)/2,by omega⟩))

theorem distinct (f : Core S X J m l→ℕ) (inj : Function.Injective f) :
    Function.Injective (place (E:=E) (d:=d) f) := by
  classical
  let _ : Nonempty (Core S X J m l):=⟨.spare⟩
  let read : Named E (2*d+3)→Block S X J E m l d := fun
    | .core i=>uncore (Function.invFun f i)
    | .path e j=>unpath e j
  have left (z : Block S X J E m l d):read (place f z)=z := by
    rcases z with ((wire|⟨x,b⟩)|port)
    · cases wire with
      | enter e => rfl
      | formula j => simp [place,read,uncore,Function.leftInverse_invFun inj _]
      | leave e =>
        change unpath e ⟨2*d+2,_⟩=_
        unfold unpath
        simp only [dif_neg (show 2*d+2≠0 by omega),dif_pos trivial]
      | next e i =>
        have a : 2*i.val+2≠0:=by omega
        have b : 2*i.val+2≠2*d+2:=by omega
        have c : (2*i.val+2)%2≠1:=by omega
        change unpath e ⟨2*i.val+2,_⟩=_
        unfold unpath
        simp only [dif_neg a,dif_neg b,dif_neg c,Sum.inl.injEq,Link.next.injEq,true_and,Fin.ext_iff]
        omega
    · simp [place,read,uncore,Function.leftInverse_invFun inj _]
    · cases port with
      | coordinate | spare => simp [place,read,uncore,Function.leftInverse_invFun inj _]
      | site w => cases w with
        | inl t => simp [place,read,uncore,Function.leftInverse_invFun inj _]
        | inr pos =>
          obtain ⟨e,t⟩:=pos
          have a:2*t.val+1≠0:=by omega
          have b:2*t.val+1≠2*d+2:=by omega
          have c:(2*t.val+1)%2=1:=by omega
          change unpath e ⟨2*t.val+1,_⟩=_
          unfold unpath
          simp only [dif_neg a,dif_neg b,dif_pos c,Sum.inr.injEq,Ports.site.injEq,Prod.mk.injEq,true_and,Fin.ext_iff]
          omega
  exact Function.LeftInverse.injective left

variable {v f n : ℕ}
abbrev CoreOf (c : Program X m l v f) (n : ℕ) := Core (Signal X l v f n) X (Gate c) m l

def address (c : Program X m l v f) : CoreOf c n→Lane (Signal X l v f n) X×Slot m l
  | .sink (.full (.raw (x,b))) => (.variableName x,.rawPort b)
  | .sink (.full s) => (.signal s,.main)
  | .sink (.pin j i) => (.signal (.expr j.val.1),.pin i)
  | .sink (.guard x b) => (.variableName x,.guard b)
  | .coordinate x => (.variableName x,.main)
  | .spare => (.spare,.main)
  | .raw x b => (.variableName x,.rawBank b)
  | .formula j => (.signal (.expr j.val.1),.gate)

private theorem gate_inj (c : Program X m l v f) (a b : Gate c) (eq : a.val.1=b.val.1) : a=b := by
  exact Subtype.ext (Prod.ext eq (PortTrees.Op.node.inj (a.property.symm.trans ((congrArg c.op eq).trans b.property))))

private noncomputable def gateAt (c : Program X m l v f) (j : Fin v) : Option (Gate c) := by
  classical
  exact if h : ∃u : Gate c,u.val.1=j then some h.choose else none

private theorem gateAt_val (c : Program X m l v f) (j : Gate c) : gateAt c j.val.1=some j := by
  classical
  have h : ∃u : Gate c,u.val.1=j.val.1:=⟨j,rfl⟩
  simp only [gateAt,dif_pos h]
  exact congrArg some (gate_inj c _ _ h.choose_spec)

private noncomputable def readAddress (c : Program X m l v f) : Lane (Signal X l v f n) X×Slot m l→Option (CoreOf c n)
  | (.variableName x,.rawPort b)=>some (.sink (.full (.raw (x,b))))
  | (.variableName x,.main)=>some (.coordinate x)
  | (.variableName x,.rawBank b)=>some (.raw x b)
  | (.variableName x,.guard b)=>some (.sink (.guard x b))
  | (.signal s,.main)=>some (.sink (.full s))
  | (.signal (.expr j),.pin i)=>(gateAt c j).map (fun u=>.sink (.pin u i))
  | (.signal (.expr j),.gate)=>(gateAt c j).map Core.formula
  | (.spare,.main)=>some .spare
  | _=>none

private theorem address_inj (c : Program X m l v f) : Function.Injective (address (n:=n) c) := by
  have left (z : CoreOf c n):readAddress c (address c z)=some z := by
    cases z with
    | sink w=>cases w with
      | full s=>cases s <;> rfl
      | pin j i=>simp [address,readAddress,gateAt_val]
      | guard=>rfl
    | formula j=>simp [address,readAddress,gateAt_val]
    | coordinate | spare | raw => rfl
  intro a b eq
  exact Option.some.inj ((left a).symm.trans ((congrArg (readAddress c) eq).trans (left b)))

variable [Fintype X] [DecidableEq X]
theorem column_eq : column m l=3*l+m+2 := by
  rw [column,←Fintype.card_congr (Slot.proxyTypeEquiv ..)]
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
  omega

def slotCode : Slot m l→ℕ
  | .main=>0
  | .rawPort b=>1+b.val
  | .rawBank b=>1+l+b.val
  | .guard b=>1+2*l+b.val
  | .gate=>1+3*l
  | .pin i=>2+3*l+i.val

theorem slot_injective : Function.Injective (slotCode (m:=m) (l:=l)) := by
  intro a b eq
  cases a <;> cases b <;> simp [slotCode] at eq ⊢ <;> first | exact Fin.ext (by omega) | omega

class LaneOrder (X : Type) [Fintype X] (l v f n : ℕ) where
  rank : Lane (Signal X l v f n) X ≃ Fin (numLanes X l v f n)

variable [ord : LaneOrder X l v f n]

noncomputable def lane (c : Program X m l v f) (z : CoreOf c n) : ℕ :=
  (ord.rank (address c z).1).val
noncomputable def offset (c : Program X m l v f) (z : CoreOf c n) : Fin (column m l) := ⟨slotCode (address c z).2,by
  rw [column_eq]
  cases (address c z).2 <;> simp only [slotCode] <;> omega⟩
noncomputable def number (c : Program X m l v f) (z : CoreOf c n) := lane c z * column m l + (offset c z).val

omit [DecidableEq X] in
theorem division (c : Program X m l v f) (z : CoreOf c n) : number c z / column m l = lane c z := by
  have pos : 0<column m l:=by rw [column_eq];omega
  unfold number
  rw [Nat.mul_comm (lane c z) (column m l),Nat.mul_add_div pos, Nat.div_eq_of_lt (offset c z).isLt,Nat.add_zero]

omit [DecidableEq X] in
theorem number_inj (c : Program X m l v f) : Function.Injective (number (n:=n) c) := by
  intro a b eq
  have lanes : lane c a=lane c b := by rw [←division c a,←division c b,eq]
  have inner:(offset c a).val=(offset c b).val:= by simpa only [number,lanes,Nat.add_right_inj] using eq
  apply address_inj c
  exact Prod.ext (ord.rank.injective (Fin.ext lanes)) (slot_injective inner)

omit [DecidableEq X] in
theorem room (c : Program X m l v f) (z : CoreOf c n) : number c z<length X l v f n m := by
  have h:lane c z+1≤numLanes X l v f n:=(ord.rank (address c z).1).isLt
  have scaled:=Nat.mul_le_mul_right (column m l) h
  rw [Nat.add_mul,Nat.one_mul] at scaled
  have last:=(offset c z).isLt
  dsimp only [number,length]
  omega


variable (c : Program X m l v f) (ix : Atom X l≃Fin n)
noncomputable def startNumber (e : Wire c n) := number c (.sink (.full (start c ix e)))
noncomputable def stopNumber (e : Wire c n) := number c (.sink ((plan c ix).stop e))
noncomputable def wires (d : ℕ) (long : length X l v f n m≤2*d+2) : Routes (Wire c n) (2*d+3) :=
  along (startNumber c ix) (stopNumber c ix) (by
    intro e
    have a:=room c (Core.sink (Sink.full (start c ix e)))
    have b:=room c (Core.sink ((plan c ix).stop e))
    change number c _+1≤_ ∧ number c _+1≤_
    omega)

private theorem small_fiber {A B : Type} [Fintype A] [DecidableEq B] (map : A→B) (f : B→ℕ)
    (inj : Function.Injective f) (limit : ∀z,(Finset.univ.filter (fun a=>map a=z)).card≤2) (k : ℕ) :
    (Finset.univ.filter (fun a=>f (map a)=k)).card≤2 := by
  classical
  by_cases h:∃z,f z=k
  · obtain ⟨z,rfl⟩:=h
    simpa only [inj.eq_iff] using limit z
  · have empty : (Finset.univ.filter (fun a=>f (map a)=k))=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha;exact h ⟨_,(Finset.mem_filter.mp ha).2⟩
    simp [empty]

noncomputable def pieces (edges : PortParents.TreeEdges c) (long : length X l v f n m≤2*d+2) :
    CoreBounds (wires c ix d long) (fun i=>i/column m l) (column m l) 4 := by
  classical
  let M:=column m l
  let low (i : ℕ) := (Finset.univ.filter (fun e=>startNumber c ix e=i)).image
    (fun e=>(e,(0:Fin (2*d+3))))
  let high (i : ℕ) := (Finset.univ.filter (fun e=>stopNumber c ix e=i)).image
    (fun e=>(e,Fin.last (2*d+2)))
  have startInj : Function.Injective (fun s : Signal X l v f n=>number c (Core.sink (.full s))) := by
    intro x y eq;exact Sink.full.inj (Core.sink.inj (number_inj c eq))
  have stopInj : Function.Injective (fun s : Sink (Signal X l v f n) X (Gate c) m l=>number c (Core.sink s)) :=
    (number_inj c).comp (fun _ _ eq=>Core.sink.inj eq)
  refine ⟨fun i=>(Finset.range M).image (fun t=>t+M*(i/M)),fun i=>low i∪high i,
    fun _=>Finset.card_image_le.trans_eq (Finset.card_range _),?_,?_,?_⟩
  · intro i
    apply (Finset.card_union_le ..).trans
    exact Nat.add_le_add (Finset.card_image_le.trans (small_fiber (start c ix) _ startInj (PortParents.starts_bound c ix edges) i))
      (Finset.card_image_le.trans (small_fiber (plan c ix).stop _ stopInj (PortParents.stops_bound c ix) i))
  · intro i j eq
    have pos : 0<M:=by dsimp [M];rw [column_eq];omega
    exact Finset.mem_image.mpr ⟨j%M,Finset.mem_range.mpr (Nat.mod_lt _ pos),by rw [eq,Nat.mod_add_div]⟩
  · intro i e j eq
    rcases eq with ⟨rfl,h⟩|⟨rfl,h⟩
    · have key:j=0:=Fin.ext h
      subst j
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩)
    · have key:j=Fin.last (2*d+2):=Fin.ext (by change j.val=2*d+2;omega)
      subst j
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩)

variable (hm : 0<m) (long : length X l v f n m≤2*d+2)
noncomputable def code (q : ℕ) : PortProgram.V c n d q→Named (Wire c n) (2*d+3) := place (number (n:=n) c) ∘ PortCoarse.label

omit [DecidableEq X] in
private theorem com (a b : CoreOf c n) (same : (address c a).1=(address c b).1) :
    number c a/column m l=number c b/column m l := by
  rw [division,division]
  exact congrArg (fun z=>(ord.rank z).val) same

private theorem input (e : Link (Wire c n) (Gate c) d) (i : Fin m) :
    con (wires c ix d long) (fun z=>z/column m l)
      (place (number (n:=n) c) (.inl (.inl e))) (place (number (n:=n) c) (.inr (.site (PortForward.site ((net (plan c ix) hm d).input e i))))) := by
  cases e with
  | enter wire => exact .inl ⟨rfl,rfl⟩
  | next wire t => exact ⟨rfl,by change near (2*t.val+2) (2*t.val+1);unfold near;omega⟩
  | leave wire => exact ⟨rfl,by change near (2*d+2) (2*d+1);unfold near;omega⟩
  | formula j => exact com c _ _ rfl

private theorem output (e : Link (Wire c n) (Gate c) d) (i : Fin ((net (plan c ix) hm d).arity e)) :
    con (wires c ix d long) (fun z=>z/column m l)
      (place (number (n:=n) c) (.inl (.inl e))) (place (number (n:=n) c) (.inr (.site (PortForward.site ((net (plan c ix) hm d).target e i))))) := by
  cases e with
  | enter wire => exact ⟨rfl,by change near 0 1;unfold near;omega⟩
  | next wire t => exact ⟨rfl,by change near (2*t.val+2) (2*(t.val+1)+1);unfold near;omega⟩
  | leave wire =>
    have terminalTag (w : Sink (Signal X l v f n) X (Gate c) m l) (u : Fin (slots w)) :
        PortForward.site (terminal (E:=Wire c n) d w u)=Sum.inl w := by cases w <;> rfl
    have eq : PortForward.site ((net (plan c ix) hm d).target (.leave wire) i)=Sum.inl ((plan c ix).stop wire) :=
      terminalTag _ i
    rw [eq]
    exact .inr ⟨rfl,rfl⟩
  | formula j => exact com c _ _ rfl

theorem arc (u z : PortProgram.V c n d q) (hit : relation (net (plan c ix) hm d) u z) :
    con (wires c ix d long) (fun z=>z/column m l) (code c q u) (code c q z) := by
  cases u with
  | bank e g j w =>
    cases z with
    | state a t =>
      rcases hit with ⟨_,i,rfl,_⟩|⟨i,rfl,_,_⟩
      · exact input c ix hm long e i
      · exact output c ix hm long e i
    | coordinate | raw | bank | spare => contradiction
  | raw x b j w =>
    cases z with
    | state a t =>
      rcases hit with rfl|⟨i,rfl,_,_⟩ <;> exact com c _ _ rfl
    | coordinate y i =>
      obtain ⟨rfl,_⟩:=hit
      exact com c _ _ rfl
    | raw | bank | spare => contradiction
  | state | coordinate | spare => contradiction

theorem reverse {Z : Type} {len : ℕ} (r : Routes Z len) (piece : ℕ→ℕ) (a b : Named Z len) (h : con r piece a b) :
    con r piece b a := by
  cases a with
  | core => cases b with
    | core => exact h.symm
    | path => exact h
  | path => cases b with
    | core => exact h
    | path => exact ⟨h.1.symm,h.2.2,h.2.1⟩


omit ord in
/--
---
conclusion: Lax552819.PortCore.finish
---
Assign every core block a position in its piece. The bank and signal blocks of each relay path occupy successive positions on the corresponding wire. At most 4 wire ends meet a core vertex. Apply the ordered-path contraction and identify its initial partition with the partition by bank and signal owners.
-/
theorem finish (long : length X l v f n m≤2*d+2) (edges : PortParents.TreeEdges c) (num : PortProgram.V c n d q ≃ Fin N) :
    ∃Q,Relation.ReflTransGen (Step ((PortPhysical.graph (net (plan c ix) hm d) num).edges.comap num)
      (max (column m l+4+3) 6)) (parts (PortCoarse.label (S:=Signal X l v f n) (X:=X)
        (J:=Gate c) (E:=Wire c n) (m:=m) (l:=l) (d:=d) (q:=q))) Q ∧ Q.card≤1 := by
  classical
  let : LaneOrder X l v f n:=⟨Fintype.equivFin _⟩
  let G := (PortPhysical.graph (net (plan c ix) hm d) num).edges.comap num
  let piece:=fun z=>z/column m l
  have adj (x y : PortProgram.V c n d q) (edge : G.Adj x y) :
      con (wires c ix d long) piece (code (d:=d) c q x) (code c q y) := by
    have e:=(Lax552819Proofs.PortPhysical.numbered (net (plan c ix) hm d) num x y).mp edge
    rcases e.2 with xy|yx
    · exact arc c ix hm long x y xy
    · exact reverse _ _ _ _ (arc c ix hm long y x yx)
  have run:=RoutedPaths.finish (wires c ix d long) piece (pieces c ix edges long)
    (fun _ _ h=>Nat.div_le_div_right h) G (code c q) (fun x y h _=>adj x y h)
  have same : parts (PortCoarse.label (S:=Signal X l v f n) (X:=X) (J:=Gate c) (E:=Wire c n) (m:=m) (l:=l) (d:=d) (q:=q))=
      parts (code c q) := by
    apply Finset.image_congr
    intro x _
    ext y
    simp [bag,code,(distinct (number c) (number_inj c)).eq_iff]
  rw [same]
  exact run

open ProjectionGames PortAssembly PortConstruction
variable {g : Game}
/--
---
conclusion: Lax552819.PortCore.coarse_contraction
---
Group all banks, signal states and coordinates at width at most $32m2^m$. Each remaining core piece has at most $3(L+1)+m+2$ slots. Restore the long wires and contract the core, then transport the concatenated binary contraction along the given vertex numbering.
-/
theorem coarse_contraction (o : Order g m (labelBound m)) (hm : 3≤m) (space : relayLength g m≤2*d+2)
    (num : Vertices o d (2^m)≃Fin N) :
    Nonempty (PartitionSequence (PortAssembly.output o (Nat.lt_of_lt_of_le (by decide : 0<3) hm) d (2^m) num).edges (32*m*2^m)) := by
  let e:=Nat.lt_of_lt_of_le (by decide : 0<3) hm
  have front := PortCoarse.all_inputs o hm num
  obtain ⟨Q,tail,one⟩:=finish (program o) o.atoms e space (PortParents.forest_edges o) num
  let width:=32*m*2^m
  have lim : max (column m (labelBound m+1)+4+3) 6≤width := by
    have qp:=Nat.two_pow_pos m
    have qle:2^(m-2)≤2^m:=Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
    have hp:=Nat.mul_le_mul_left m qle
    have msmall : m≤m*2^m:=Nat.le_mul_of_pos_right _ qp
    dsimp only [width]
    rw [column_eq,labelBound,Nat.mul_assoc 32 m (2^m)]
    simp only [Nat.mul_add,Nat.mul_one,max_le_iff]
    omega
  let G := (PortAssembly.output o e d (2^m) num).edges
  have widen {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {a b : ℕ} {P T : Finset (Finset V)}
      (le : a≤b) (chain : Relation.ReflTransGen (Step H a) P T) : Relation.ReflTransGen (Step H b) P T := by
    refine Relation.ReflTransGen.mono ?_ _ _ chain
    rintro _ _ ⟨merge,red⟩
    exact ⟨merge,fun C hC=>(red C hC).trans le⟩
  have total : Relation.ReflTransGen (Step (G.comap num) width) (singletonPartition _) Q :=
    Relation.ReflTransGen.trans front (widen lim tail)
  obtain ⟨seq⟩ := Lax552819Proofs.Restriction.of_chain total one
  exact ⟨Lax228581Proofs.Main.mapIsoPartitionSequence (SimpleGraph.Iso.comap num G) seq⟩

/--
---
conclusion: Lax552819.PortCore.relay_bound
---
Count the variable and signal pieces and multiply by the number of slots in a piece. The counts of retained trees, nodes and atoms have polynomial bounds in the dimensions of the game for a fixed alphabet and bit count.
-/
theorem relay_bound (g : Game) (m A : ℕ) (hl : g.leftAlphabet≤A) (hr : g.rightAlphabet≤A) :
    let L:=labelBound m
    let X:=g.leftSize*(L+1)^A
    let F:=g.rightSize*g.edgeCount^m*PortSize.treeCap m L A
    let V:=F*(m+1)^(PortSize.tupleCap m A)
    relayLength g m ≤ (X+PortSize.maxSignals (X*(L+1)) V F+1)*(3*(L+1)+m+2) := by
  intro L X F V
  let x:=Fintype.card (Var g L)
  let atom:=natom g L
  let v:=nsite g m L
  let f:=nroot g m L
  have vx : x≤X := by
    simp only [x,Var,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,X]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.zero_lt_succ L) hl)
  have ax : atom≤X*(L+1) := by simpa only [atom,X,Nat.mul_assoc] using (Lax552819Proofs.PortSize.atoms_bound (L:=L) hl)
  have fx : f≤F:=Lax552819Proofs.PortSize.roots_bound hl hr
  have sx : v≤V:=(Lax552819Proofs.PortSize.sites_bound hl hr).trans (Nat.mul_le_mul_right _ fx)
  have sig : Fintype.card (Signal (Var g L) (L+1) v f atom)=PortSize.maxSignals atom v f := by
    rw [←Fintype.card_congr (SignalName.proxyTypeEquiv ..)]
    simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_unit,PortSize.maxSignals]
    change atom+(atom*(v+1)+(v+(f+1+(1+(atom+1+atom)))))=_
    omega
  change numLanes (Var g L) (L+1) v f atom * column m (L+1) ≤ _
  rw [column_eq]
  apply Nat.mul_le_mul_right
  unfold numLanes
  rw [←Fintype.card_congr (Lane.proxyTypeEquiv ..)]
  simp only [Fintype.card_sum,Fintype.card_unit]
  change x+(Fintype.card (Signal (Var g L) (L+1) v f atom)+1)≤_
  rw [sig,Nat.add_assoc]
  unfold PortSize.maxSignals
  gcongr

/--
---
conclusion: Lax552819.PortCore.all_games
---
The explicit port graph has the preceding contraction when the test is possible. In the other branch the dot-product graph already has a contraction of width at most its order.
-/
theorem all_games (g : Game) (m : ℕ) (hm : 3≤m) (s : PortSchedules.Layout g m)
    (long : relayLength g m≤2*s.length+2) :
    Widths.optimum .twin (PortSchedules.output hm s) ≤ 32*m*2^m := by
  classical
  unfold PortSchedules.output
  split
  · exact Nat.sInf_le (s:={k | HasTwinWidthAtMost _ k}) (coarse_contraction s.order hm long s.numbering)
  · obtain ⟨size,_,families⟩:=PortConstruction.negative_spec m hm
    obtain ⟨fam,graph,width⟩:=families .twin
    have capped:=(Widths.optimum_le_width _ .twin (fam.sequence [])).trans (width [])
    rw [graph [],size] at capped
    exact capped.trans (Nat.mul_le_mul_right _ (by omega))


/--
---
conclusion: Lax552819.PortCore.canonical
---
Choose the relay length from the game dimensions and the fixed parameters. It dominates the total number of slots in the ordered core, so the full unconditional width bound holds at this choice on every game.
-/
theorem canonical (g : Game) (m A r : ℕ) (hm : 3≤m) (hl : g.leftAlphabet≤A) (hr : g.rightAlphabet≤A) :
    Widths.optimum .twin (PortSchedules.output hm (layout g m A r)) ≤ 32*m*2^m := by
  apply all_games
  have h:=relay_bound g m A hl hr
  dsimp only [layout,relayCount]
  exact h.trans (by omega)

end Lax552819Proofs.PortCore
