import Lax552819Proofs.GridSpatialCross

set_option synthInstance.maxSize 1024
namespace Lax552819Proofs.GridSpatial
open Lax552819.GridPhysical Lax552819.GridStrips Lax552819.GridCircuit Lax552819.GridLate Lax552819.GridSpatial
open Lax552819.GridGateStates Lax552819Proofs.ContractionInterfaces Lax552819.ContractionStages
open Lax552819Proofs.GridStrips

variable {H n m q k p : ℕ} (hH : 0<H) (hk : 0<k) (C : Tables k p q) (F : Formula n m) (a : Fin n→Bool) (skip : Fin m→Fin 3)

def together {U : Type} (P : Gate H n m→Bool) (whole : Bool) (f : Local H q n→U) :=
  combine (Lax552819.GridSpatial.split H q n m) (gateKey hk C skip P whole) f

theorem allContacts {A B : Type} [DecidableEq A] [DecidableEq B] (r s : Fin 14)
    (old : r.val=s.val ∨ s.val=min 13 (r.val+1)) (f : Local H q n→A) (g : Local H q n→B)
    (rows : sees hH a s.val f) (cols : reads (m:=m) hH a r.val ((4*k)^8) g)
    (fx : ∀v w,f v=f w → residue (4*k) v=residue (4*k) w)
    (gx : ∀v w,g v=g w → residue (4*k) v=residue (4*k) w)
    (P Q : Gate H n m→Bool) (wP wQ : Bool) (out : P .output=true)
    (sel : ∀ x b i e,wQ=true ∨ Q (.test x b i e)=true → b=a x ∨ r.val=13)
    (gates : ∀z,(varies (internal hH hk C F) (gateKey hk C skip Q wQ) (gateKey hk C skip P wP) z).ncard ≤ gateBudget H n m (4*k) p)
    (z : V H q n m) : (mixed (native hH hk C F) (bag (together hk C skip Q wQ f) z)
      (parts (together hk C skip P wP g))).ncard ≤ budget H n m (4*k) p := by
  classical
  let e := Lax552819.GridSpatial.split H q n m
  let G := native hH hk C F
  let X := gateKey hk C skip P wP
  let Z := gateKey hk C skip Q wQ
  rw [ContractionInterfaces.count]
  change (varies G.Adj (combine e Z f) (combine e X g) z).ncard ≤ _
  cases hz : e z with
  | inl u =>
    have eq : z=e.symm (.inl u) := e.injective (hz.trans (e.apply_symm_apply _).symm)
    rw [eq,ContractionInterfaces.left]
    have sum := ContractionInterfaces.split (fun s v => G.Adj (e.symm (.inl s)) v) Z e X g u
    exact sum.trans ((Nat.add_le_add (gates u) (logic_space hH hk C F a skip r g cols gx Q wQ sel u)).trans (by unfold budget;omega))
  | inr u =>
    have eq : z=e.symm (.inr u) := e.injective (hz.trans (e.apply_symm_apply _).symm)
    rw [eq,ContractionInterfaces.right]
    have sum := ContractionInterfaces.split (fun s v => G.Adj (e.symm (.inr s)) v) f e X g u
    have sym : (fun o s => G.Adj (e.symm (.inr o)) (e.symm (.inl s))) = (fun o s => cross hH hk C F s o) := by
      funext o s; exact propext (G.adj_comm _ _)
    rw [sym] at sum
    exact sum.trans ((Nat.add_le_add (space_logic hH hk C F skip f fx P wP out u) (space hH hk C F a r s old _ f g rows cols u)).trans (by unfold budget;omega))

theorem pairStep {A B : Type} [DecidableEq A] [DecidableEq B] (r s : Fin 14)
    (old : r.val=s.val ∨ s.val=min 13 (r.val+1)) (f : Local H q n→A) (g : Local H q n→B)
    (rows : sees hH a s.val f) (cold : reads (m:=m) hH a r.val ((4*k)^8) g)
    (cnew : reads (m:=m) hH a s.val ((4*k)^8) f)
    (fx : ∀v w,f v=f w → residue (4*k) v=residue (4*k) w)
    (gx : ∀v w,g v=g w → residue (4*k) v=residue (4*k) w)
    (P Q : Gate H n m→Bool) (wP wQ : Bool) (out : P .output=true) (out' : Q .output=true)
    (sel : ∀ x b i e,wQ=true ∨ Q (.test x b i e)=true → b=a x ∨ r.val=13)
    (sel' : ∀ x b i e,wQ=true ∨ Q (.test x b i e)=true → b=a x ∨ s.val=13)
    (gates : ∀z,(varies (internal hH hk C F) (gateKey hk C skip Q wQ) (gateKey hk C skip P wP) z).ncard ≤ gateBudget H n m (4*k) p)
    (self : ∀z,(varies (internal hH hk C F) (gateKey hk C skip Q wQ) (gateKey hk C skip Q wQ) z).ncard ≤ gateBudget H n m (4*k) p)
    (gf : ∀u v,g u=g v → f u=f v)
    (pq : ∀u v,gateKey hk C skip P wP u=gateKey hk C skip P wP v → gateKey hk C skip Q wQ u=gateKey hk C skip Q wQ v) :
    Relation.ReflTransGen (Step (native hH hk C F) (2*budget H n m (4*k) p+1))
      (parts (together hk C skip P wP g)) (parts (together hk C skip Q wQ f)) := by
  classical
  apply Lax552819.ContractionStages.interpolate _ _ _ _ (partition_parts _) (partition_parts _)
  · apply GridGateWorld.byColor
    intro u v eq
    unfold together combine at eq ⊢
    cases hu : Lax552819.GridSpatial.split H q n m u <;> cases hv : Lax552819.GridSpatial.split H q n m v <;>
      simp only [hu,hv,Sum.map_inl,Sum.map_inr,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at eq ⊢ <;>
      first | exact gf _ _ eq | exact pq _ _ eq
  · intro A hA;obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hA
    have lo := allContacts hH hk C F a skip r s old f g rows cold fx gx P Q wP wQ out sel gates v
    have hi := allContacts hH hk C F a skip s s (.inl rfl) f f rows cnew fx fx Q Q wQ wQ out' sel' self v
    omega

theorem beforeParts :
    parts (together (H:=H) (q:=q) hk C skip (triggered a) false (before hk C a skip)) =
    parts (Lax552819.GridGateWorld.joint hk C a skip (triggered a)) := by
  apply GridGateWorld.equalParts
  intro u v
  cases u with
  | state l s =>
    cases l <;> cases v with
    | state j t => cases j <;> simp [together,combine,Lax552819.GridSpatial.split,gateKey,gate,before,
      Lax552819.GridGateWorld.joint,Lax552819.GridGateWorld.split,field,key]
    | _ => simp [together,combine,Lax552819.GridSpatial.split,gateKey,gate,before,
      Lax552819.GridGateWorld.joint,Lax552819.GridGateWorld.split,field,key]
  | _ =>
    cases v with
    | state j t => cases j <;> simp [together,combine,Lax552819.GridSpatial.split,gateKey,gate,before,
      Lax552819.GridGateWorld.joint,Lax552819.GridGateWorld.split,field,key]
    | _ => simp [together,combine,Lax552819.GridSpatial.split,before,field]

/--
---
conclusion: Lax552819.GridSpatial.tiles
---
The marker gates have already been reached. Group their states by their displayed prefixes, erase the last row and column digits in decreasing mask size, and group unused segments by the complete tuple. Count neighboring spatial colors by the shared digits. Each grouped test meets at most $HK^8$ segment colors, each segment meets at most $8K$ grouped tests, and the output only meets marker roots.
-/
theorem tiles (ok : ∀ c,F.sign c (skip c)=a (F.variableAt c (skip c))) :
    Relation.ReflTransGen (Step (native hH hk C F) (2*budget H n m (4*k) p+1))
      (parts (Lax552819.GridGateWorld.joint hk C a skip (triggered a)))
      (parts (world hH hk C a skip (triggered a) 13)) := by
  let K := 4*k
  have pos : 0<K := by dsimp [K];omega
  let P := triggered (H:=H) (m:=m) a
  let group (s : ℕ) := together hk C skip P false (code (q:=q) hH a K s)
  let G := native hH hk C F
  let d := 2*budget H n m K p+1
  have arc {x y : Gate H n m} (e : Arc hH x y) : P y=true → P x=true := by cases e <;> simp [P,triggered,agg,markerNode]
  have cl (c : Fin m) : P (.clause c)=true → P (root hH (F.variableAt c (skip c)) (F.sign c (skip c)))=true := by simp [P,triggered,root,ok]
  have gates := live_gates hH hk C F skip P P (fun e => arc e) cl
  have sel (r : ℕ) (x b i e) : false=true ∨ P (.test x b i e)=true → b=a x ∨ r=13 := by simp [P,triggered];tauto
  let pre := before (H:=H) hk C a skip
  have start : Relation.ReflTransGen (Step G d) (parts (together hk C skip P false pre)) (parts (group 0)) := by
    apply pairStep hH hk C F a skip (0:Fin 14) 0 (.inl rfl) (code hH a K 0) pre (code_sees hH a K 0)
      (before_reads hH hk C a skip) (code_reads hH a pos 0) (fun _ _ eq => code_residue hH a (r:=0) eq)
      (fun _ _ eq => code_residue hH a (r:=0) (before_to_code hH hk C a skip eq))
      P P false false rfl rfl (sel 0) (sel 0) gates gates (fun _ _ eq => before_to_code hH hk C a skip eq)
      (fun _ _ eq => eq)
  have run (s : ℕ) (bound : s≤13) : Relation.ReflTransGen (Step G d) (parts (group 0)) (parts (group s)) := by
    induction s with
    | zero => exact .refl
    | succ s ih =>
      let r : Fin 14 := ⟨s,by omega⟩
      let t : Fin 14 := ⟨s+1,by omega⟩
      have next : t.val=min 13 (r.val+1) := by dsimp [t,r];omega
      apply (ih (by omega)).trans
      exact pairStep hH hk C F a skip r t (.inr next) (code hH a K t.val) (code hH a K r.val) (code_sees hH a K t.val)
        (code_reads hH a pos r.val) (code_reads hH a pos t.val) (fun _ _ eq => code_residue hH a (r:=t) eq)
        (fun _ _ eq => code_residue hH a (r:=r) eq) P P false false rfl rfl (sel _) (sel _) gates gates
        (fun _ _ eq => coarsen hH a K (fun b j => next ▸ (maskFacts r b j).2) eq) (fun _ _ eq => eq)
  have full := start.trans (run 13 (by decide))
  rw [←beforeParts hk C a skip]
  exact full

/--
---
conclusion: Lax552819.GridSpatial.return_pass
---
Once both segment directions display the complete tuple, every individual test is homogeneous on each neighboring segment part. Process all remaining tests and aggregates by rank. Then combine the types within each logical gate. Only neighboring gate names, the clause tuples, and the spatial colors counted during tile grouping can contribute red neighbors.
-/
theorem return_pass (ok : ∀ c,F.sign c (skip c)=a (F.variableAt c (skip c))) :
    Relation.ReflTransGen (Step (native hH hk C F) (2*budget H n m (4*k) p+1))
      (parts (world hH hk C a skip (triggered a) 13)) (parts (packed hH a (4*k))) := by
  let K := 4*k
  have pos : 0<K := by dsimp [K];omega
  let f := code (q:=q) hH a K 13
  let P (r : ℕ) := active (H:=H) (m:=m) a true r
  let G := native hH hk C F
  let d := 2*budget H n m K p+1
  let group (r : ℕ) := together hk C skip (P r) false f
  have row := code_sees (q:=q) hH a K 13
  have col := code_reads (q:=q) (m:=m) hH a pos 13
  have sig (u v) (eq : f u=f v) := code_residue hH a (r:=(13:Fin 14)) eq
  have run (r : ℕ) : Relation.ReflTransGen (Step G d) (parts (group 0)) (parts (group r)) := by
    induction r with
    | zero => exact .refl
    | succ r ih =>
      have arc := fun {x y : Gate H n m} (e : Arc hH x y) => GridGateStates.prereq hH a true r e
      have cl := GridGateStates.clause_ready (H:=H) hH F skip a ok true r
      have inc (g : Gate H n m) : P r g=true → P (r+1) g=true := by cases flag : triggered a g <;> simp [P,active,flag] <;> omega
      apply ih.trans
      exact pairStep hH hk C F a skip 13 13 (.inl rfl) f f row col col sig sig (P r) (P (r+1)) false false rfl rfl
        (fun _ _ _ _ _ => .inr rfl) (fun _ _ _ _ _ => .inr rfl) (live_gates hH hk C F skip _ _ arc cl)
        (live_gates hH hk C F skip _ _ (fun e h => inc _ (arc e h)) (fun c h => inc _ (cl c h))) (fun _ _ h => h)
        (fun u v h => GridGateWorld.gate_mono hk C skip inc (gate u.1,u.2) (gate v.1,v.2) h)
  let all : Gate H n m→Bool := fun _ => true
  have joined := pairStep hH hk C F a skip 13 13 (.inl rfl) f f row col col sig sig all all false true rfl rfl
    (fun _ _ _ _ _ => .inr rfl) (fun _ _ _ _ _ => .inr rfl) (all_gates hH hk C F skip false)
    (all_gates hH hk C F skip true) (fun _ _ h => h) (fun u v h => Prod.ext (show gate u.1=gate v.1 from congrArg Prod.fst h) rfl)
  have atZero : P 0=triggered a := by funext g;simp [P,active]
  have atEnd : P 14=all := by
    funext g
    have rk : rank g<14 := by cases g <;> simp [rank] <;> omega
    simp [P,active,all,rk]
  have sweep := run 14
  change Relation.ReflTransGen _ (parts (together hk C skip (P 0) false f)) (parts (together hk C skip (P 14) false f)) at sweep
  rw [atZero,atEnd] at sweep
  have finish : parts (together hk C skip all true f)=parts (packed hH a (4*k)) := by
    apply GridGateWorld.equalParts;intro u v
    unfold together combine packed
    cases hu : Lax552819.GridSpatial.split H q n m u <;> cases hv : Lax552819.GridSpatial.split H q n m v <;>
      simp [gateKey,f,K]
  rw [←finish]
  exact sweep.trans joined

end Lax552819Proofs.GridSpatial
