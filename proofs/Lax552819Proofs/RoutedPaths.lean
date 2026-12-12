import Lax552819.BandwidthPaths
import Lax552819Proofs.LabelSteps
import Lax552819Proofs.GridFinish
import Mathlib.Tactic

namespace Lax552819Proofs.RoutedPaths
open Lax552819 Lax552819.RoutedPaths Lax552819.BandwidthPaths
open ContractionStages Lax228581.TwinWidth GridStrips LabelSteps
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] {L : ℕ}

private theorem exists_unique_set {T : Type} [DecidableEq T] (P : T→Prop) (uniq : ∀ x y,P x → P y → x=y) :
    ∃ U : Finset T,U.card≤1 ∧ ∀x,P x→x∈U := by
  classical
  by_cases h : ∃x,P x
  · obtain ⟨x,hx⟩:=h
    exact ⟨{x},by simp,fun y hy=>Finset.mem_singleton.mpr (uniq y x hy hx)⟩
  · exact ⟨∅,by simp,fun x hx=>(h ⟨x,hx⟩).elim⟩

private theorem boundary (F : Finset E) (now : Option E) (k : ℕ) :
    ∃U : Finset (Ink E L), U.card≤1 ∧ ∀ e (i j : Fin L),done F now k e i → ¬done F now k e j →
      near i.val j.val → Ink.path e j∈U := by
  classical
  let P : Ink E L→Prop := fun u=>∃ (e : E) (j : Fin L),now=some e ∧ j.val=k ∧ u=.path e j
  obtain ⟨U,cap,cover⟩:=exists_unique_set P (by
    rintro x y ⟨e,i,he,hi,rfl⟩ ⟨f,j,hf,hj,rfl⟩
    obtain rfl:=Option.some.inj (he.symm.trans hf)
    exact congrArg (Ink.path e) (Fin.ext (hi.trans hj.symm)))
  refine ⟨U,cap,?_⟩
  intro e i j taken openJ small
  obtain ⟨out,rest⟩:=not_or.mp openJ
  obtain ⟨eq,lt⟩:=taken.resolve_left out
  have low : ¬j.val<k := fun h=>rest ⟨eq,h⟩
  exact cover _ ⟨e,j,eq,by unfold near at small;omega,rfl⟩

private theorem close_set (j : Fin L) : ∃ S : Finset (Fin L),S.card≤3 ∧ ∀ t,near j.val t.val → t∈S := by
  classical
  let S:=Finset.univ.filter (fun t:Fin L=>near j.val t.val)
  refine ⟨S,?_,fun t h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  let tag (t : Fin L) : Fin 3:=⟨t.val%3,Nat.mod_lt _ (by decide)⟩
  have inj : Set.InjOn tag (S : Set (Fin L)) := by
    intro x hx y hy eq
    obtain ⟨h1,h2⟩:=(Finset.mem_filter.mp hx).2
    obtain ⟨h3,h4⟩:=(Finset.mem_filter.mp hy).2
    have md : x.val%3=y.val%3:=congrArg Fin.val eq
    exact Fin.ext (by omega)
  exact (Finset.card_le_card_of_injOn tag (fun x _ => Finset.mem_univ (tag x)) inj :
    S.card≤(Finset.univ : Finset (Fin 3)).card) |>.trans_eq (by simp)

variable (r : Routes E L) (piece : ℕ→ℕ) {M emax : ℕ}
structure Support (r:Routes E L) (rel:ℕ→ℕ→Prop) (M emax:ℕ) where
  members:ℕ→Finset ℕ
  ends:ℕ→Finset (E×Fin L)
  member_cap:∀i,(members i).card≤M
  end_cap:∀i,(ends i).card≤emax
  neighbors:∀i j,rel i j → j∈members i
  endpoints:∀i e j,(i=r.first e ∧ j.val=0) ∨ (i=r.last e ∧ j.val+1=L) → (e,j)∈ends i

def withPieces (bd:CoreBounds r piece M emax):Support r (fun i j=>piece i=piece j) M emax:=
  ⟨bd.members,bd.ends,bd.member_cap,bd.end_cap,bd.neighbors,bd.endpoints⟩

private theorem pieceCon (x y:Named E L):con r piece x y ↔ allowed r (fun i j=>piece i=piece j) x y:=by
  cases x <;> cases y <;> rfl

theorem paintWithin (rel:ℕ→ℕ→Prop) (bd:Support r rel M emax) (F : Finset E) (now : Option E) (k : ℕ)
    (v : Ink E L) :
    ∃ T : Finset (Ink E L),T.card≤max (M+emax) 6 ∧ ∀ x y,paint r F now k x=v → allowed r rel x y →
      paint r F now k y∈T := by
  classical
  let f:=paint r F now k
  let bound:=max (M+emax) 6
  cases v with
  | core i =>
    let locals:=(bd.members i).image (Ink.core (E:=E) (L:=L))
    let ends:=(bd.ends i).image (fun a=> f (.path a.1 a.2))
    refine ⟨locals∪ends,(Finset.card_union_le ..).trans ((Nat.add_le_add (Finset.card_image_le.trans (bd.member_cap _))
        (Finset.card_image_le.trans (bd.end_cap _))).trans (le_max_left ..)),?_⟩
    intro x y source edge
    cases x with
    | core j =>
      obtain rfl : j=i:=Ink.core.inj source
      cases y with
      | core h => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (bd.neighbors _ h edge))
      | path e j => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (bd.endpoints _ e j edge))
    | path e j => dsimp only [paint] at source;split_ifs at source
  | spine i =>
    obtain ⟨U,hu,front⟩:=boundary (L:=L) F now k
    let range:=Finset.Icc (i-1) (i+1)
    have rc : range.card≤3 := by simp [range,Nat.card_Icc];omega
    let next := range.image (Ink.spine (E:=E) (L:=L))
    refine ⟨insert (.core i) (next∪U),(Finset.card_insert_le ..).trans (by
      have h:=Finset.card_union_le next U
      have e:next.card≤3:=Finset.card_image_le.trans rc
      have bm:=le_max_right (M+emax) 6
      omega),?_⟩
    intro x y source edge
    cases x with
    | core => contradiction
    | path e j =>
      by_cases taken : done F now k e j
      · have index : r.position e j=i := by simpa [paint,taken] using source
        cases y with
        | core a =>
          have eq:a=i := by
            rcases edge with ⟨rfl,s⟩|⟨rfl,s⟩
            · exact (r.start e j s).symm.trans index
            · exact (r.finish e j s).symm.trans index
          subst a;exact Finset.mem_insert_self ..
        | path z t =>
          obtain ⟨rfl,walk⟩:=edge
          by_cases later : done F now k e t
          · have close:=r.walk e j t walk
            rw [index] at close
            have ht:r.position e t∈range:=Finset.mem_Icc.mpr ⟨by unfold near at close;omega,close.2⟩
            simp only [paint,if_pos later]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left U (Finset.mem_image_of_mem _ ht))
          · simp only [paint,if_neg later]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right next (front e j t taken later walk))
      · simp [paint,taken] at source
  | path e j =>
    obtain ⟨S,hS,nearby⟩:=close_set j
    let along:=S.image (fun t=>f (.path e t))
    refine ⟨insert (.core (r.first e)) (insert (.core (r.last e)) along),(Finset.card_insert_le ..).trans (by
      have h:=Finset.card_insert_le (Ink.core (r.last e)) along
      have cap:along.card≤3:=Finset.card_image_le.trans hS
      have bm:=le_max_right (M+emax) 6
      omega),?_⟩
    intro x y source edge
    cases x with
    | core => contradiction
    | path z t =>
      by_cases doneX : done F now k z t
      · simp [paint,doneX] at source
      · have eq : z=e ∧ t=j := Ink.path.inj (by simpa [paint,doneX] using source)
        obtain ⟨rfl,rfl⟩:=eq
        cases y with
        | core i =>
          rcases edge with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [paint]
        | path e' i =>
          obtain ⟨rfl,hit⟩:=edge
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (nearby i hit)))



theorem paint_contacts (bd : CoreBounds r piece M emax) (F : Finset E) (now : Option E) (k : ℕ)
    (v : Ink E L) :
    ∃ T : Finset (Ink E L),T.card≤max (M+emax) 6 ∧ ∀ x y,paint r F now k x=v → con r piece x y →
      paint r F now k y∈T := by
  obtain ⟨S,small,cover⟩:=paintWithin r _ (withPieces r piece bd) F now k v
  exact ⟨S,small,fun x y h e=>cover x y h ((pieceCon r piece x y).mp e)⟩

theorem next (F : Finset E) (e : E) (off : e∉F) (j : Fin L) :
    paint r F (some e) (j.val+1) = changeKey (Ink.path e j) (.spine (r.position e j)) ∘ paint r F (some e) j.val := by
  funext x
  cases x with
  | core i => simp [paint,changeKey]
  | path f s =>
    by_cases same : f=e
    · subst f
      by_cases earlier : s.val<j.val
      · have before : done F (some e) j.val e s := .inr ⟨rfl,earlier⟩
        have after : done F (some e) (j.val+1) e s := .inr ⟨rfl,by omega⟩
        simp [paint,changeKey,before,after]
      · by_cases eq : s=j
        · subst s;simp [paint,done,changeKey,off]
        · have diff : s.val≠j.val:=fun h=>eq (Fin.ext h)
          have h : ¬s.val<j.val+1 := by omega
          simp [paint,done,changeKey,off,earlier,h,eq]
    · by_cases on : f∈F <;> simp [paint,done,changeKey,same,Ne.symm same,on]

private theorem start {F : Finset E} (e : E) : paint (L:=L) r F (some e) 0=paint r F none 0 := by
  funext x;cases x <;> simp [paint,done]

private theorem stop (F : Finset E) (e : E) : paint r F (some e) L=paint r (insert e F) none 0 := by
  funext x
  cases x with
  | core i => rfl
  | path f j =>
    by_cases same : f=e
    · subst f;simp [paint,done,j.isLt]
    · simp [paint,done,same,Ne.symm same]

private theorem equal_palette {T U : Type} [DecidableEq T] [DecidableEq U]
    (a : V→T) (b : V→U) (h : ∀x y,a x=a y ↔ b x=b y) : parts a=parts b := by
  apply Finset.image_congr
  intro x _
  ext z
  simp [bag,h]

variable [Fintype E]
theorem restoreChecked (rel:ℕ→ℕ→Prop) (bd:Support r rel M emax) (G : SimpleGraph V) (tag : V→Named E L)
    (test:Blocks V→Prop) (mark:∀F now k,test (parts (paint r F now k ∘ tag)))
    (edge : ∀ x y,G.Adj x y → tag x≠tag y → allowed r rel (tag x) (tag y)) :
    LabelSteps.Checked G (max (M+emax) 6) test (parts tag) (parts (arrived r ∘ tag)) := by
  classical
  let width:=max (M+emax) 6
  let key (F : Finset E) (now : Option E) (k : ℕ) := paint r F now k ∘ tag
  have degree (F : Finset E) (now : Option E) (k : ℕ) (A : Finset V) (ha : A∈parts (key F now k)) :
      redDegree G (parts (key F now k)) A≤width := by
    apply Lax552819.LabelSteps.degree (key F now k) G A ha
    intro v
    obtain ⟨Z,hZ,cover⟩:=paintWithin r rel bd F now k v
    refine ⟨Z,hZ,?_⟩
    intro x y eq adj ne
    have diff:tag x≠tag y:=fun h=>ne ((congrArg (paint r F now k) h.symm).trans eq)
    exact cover _ _ eq (edge x y adj diff)
  have all (F : Finset E) : LabelSteps.Checked G width test (parts (key ∅ none 0)) (parts (key F none 0)) := by
    induction F using Finset.induction_on with
    | empty => exact .refl
    | insert e F off ih =>
      have segment (k : ℕ) (hk : k≤L) : LabelSteps.Checked G width test
          (parts (key F (some e) 0)) (parts (key F (some e) k)) := by
        induction k with
        | zero => exact .refl
        | succ k ih' =>
          let j : Fin L :=⟨k,by omega⟩
          have step : key F (some e) (k+1) =
              changeKey (Ink.path e j) (.spine (r.position e j)) ∘ key F (some e) k :=
            congrArg (fun h=>h ∘ tag) (next r F e off j)
          apply (ih' (by omega)).trans
          rw [step]
          apply LabelSteps.moveChecked
          · rw [←step];exact mark _ _ _
          · rw [←step];exact degree _ _ _
      have span :=segment L le_rfl
      simpa only [key,start,stop] using ih.trans (by simpa only [key,start,stop] using span)
  have before : (parts tag)=parts (key ∅ none 0) := by
    apply equal_palette
    intro x y
    cases ex : tag x <;> cases ey : tag y <;> simp [key,ex,ey,paint,done]
  have after : key Finset.univ none 0=arrived r ∘ tag := by
    funext z;cases e:tag z <;> simp [key,paint,arrived,e,done]
  rw [before,←after]
  exact all Finset.univ



theorem restoreWithin (rel:ℕ→ℕ→Prop) (bd:Support r rel M emax) (G : SimpleGraph V) (tag : V→Named E L)
    (edge : ∀ x y,G.Adj x y → tag x≠tag y → allowed r rel (tag x) (tag y)) :
    Relation.ReflTransGen (Step G (max (M+emax) 6)) (parts tag) (parts (arrived r ∘ tag)) := by
  exact Relation.ReflTransGen.mono (fun _ _ h=>h.1) _ _
    (restoreChecked r rel bd G tag (fun _=>True) (fun _ _ _=>trivial) edge)

/--
---
conclusion: Lax552819.RoutedPaths.restore
---
Absorb the internal vertices of one path in order. Each assigned position can see its adjacent positions, its own core vertex, and the next unabsorbed vertex. A core vertex has only its own piece and path ends as contacts. Each absorption changes one class label.
-/
theorem restore (bd : CoreBounds r piece M emax) (G : SimpleGraph V) (tag : V→Named E L)
    (edge : ∀ x y,G.Adj x y → tag x≠tag y → con r piece (tag x) (tag y)) :
    Relation.ReflTransGen (Step G (max (M+emax) 6)) (parts tag) (parts (arrived r ∘ tag)) := by
  exact restoreWithin r _ (withPieces r piece bd) G tag (fun x y h ne=>(pieceCon r piece _ _).mp (edge x y h ne))

def flat (piece : ℕ→ℕ) : Ink E L→Ink E L→Prop
  | .core i,.core j => piece i=piece j
  | .spine i,.spine j => near i j
  | .core i,.spine j | .spine i,.core j => i=j
  | _,_ => False

def flatWithin (rel:ℕ→ℕ→Prop):Ink E L→Ink E L→Prop
  | .core i,.core j=>rel i j
  | .spine i,.spine j=>near i j
  | .core i,.spine j | .spine i,.core j=>i=j
  | _,_=>False

private theorem pieceFlat (x y:Ink E L):flat piece x y ↔ flatWithin (fun i j=>piece i=piece j) x y:=by
  cases x <;> cases y <;> rfl

theorem connectedWithin (rel:ℕ→ℕ→Prop) (x y : Named E L) (h : allowed r rel x y) :
    flatWithin rel (arrived r x) (arrived r y) := by
  cases x with
  | core i => cases y with
    | core j => exact h
    | path e t =>
      rcases h with ⟨rfl,u⟩|⟨rfl,u⟩
      · exact (r.start e t u).symm
      · exact (r.finish e t u).symm
  | path e i => cases y with
    | core j =>
      rcases h with ⟨rfl,u⟩|⟨rfl,u⟩
      · exact r.start e i u
      · exact r.finish e i u
    | path f j => obtain ⟨rfl,h⟩:=h;exact r.walk e i j h


theorem connection (x y : Named E L) (h : con r piece x y) :
    flat piece (arrived r x) (arrived r y) := by
  exact (pieceFlat piece _ _).mpr (connectedWithin r _ x y ((pieceCon r piece _ _).mp h))

def shrink (k x : ℕ) := if x≤k then 0 else x
def collapse (a b : ℕ) : Ink E L→Ink E L
  | .core x=>.core (shrink a x)
  | .spine x=>.spine (shrink b x)
  | .path e j=>.path e j

private theorem cross (a b x : ℕ) (close : near a b) :
    shrink b x=0 ∨ shrink b x=(if shrink a x=0 then a else shrink a x) := by
  by_cases hb : x≤b
  · exact .inl (by simp [shrink,hb])
  · right
    by_cases ha:x≤a
    · have eq:x=a:=by unfold near at close;omega
      subst x;simp [shrink,hb]
    · have xp:x≠0:=by omega
      simp [shrink,ha,hb,xp]

private theorem member_after (mono : Monotone piece) (a x y : ℕ) (same : piece x=piece y) (outside : ¬y≤a) :
    piece (if shrink a x=0 then a else shrink a x)=piece y := by
  by_cases h:x≤a
  · simp [shrink,h]
    exact le_antisymm (mono (by omega)) (same ▸ mono h)
  · have xp:x≠0:=by omega
    simp [shrink,h,xp,same]

private theorem close_after (a x y : ℕ) (close : near x y) (outside : ¬y≤a) :
    near (if shrink a x=0 then a else shrink a x) y := by
  by_cases h:x≤a
  · simp only [shrink,if_pos h,if_true]
    unfold near at *
    omega
  · have xp:x≠0:=by omega
    simpa [shrink,h,xp] using close

theorem foldWithin (rel:ℕ→ℕ→Prop) (bd:Support r rel M emax)
    (front:∀a x y,rel x y → ¬y≤a → y∈bd.members (if shrink a x=0 then a else shrink a x))
    (a b : ℕ) (together : near a b) (v : Ink E L) :
    ∃T : Finset (Ink E L),T.card≤max (M+3) 6 ∧ ∀x y,collapse a b x=v → flatWithin rel x y → collapse a b y∈T := by
  classical
  cases v with
  | core i =>
    let c:=if i=0 then a else i
    let row:=(bd.members c).image (Ink.core (E:=E) (L:=L))
    let T:=insert (Ink.spine c) (insert (Ink.spine 0) (insert (Ink.core 0) row))
    have small : T.card≤M+3 := by
      have h0:row.card≤M:=Finset.card_image_le.trans (bd.member_cap c)
      have h1:=Finset.card_insert_le (Ink.core 0) row
      have h2:=Finset.card_insert_le (Ink.spine 0) (insert (Ink.core 0) row)
      have h3:=Finset.card_insert_le (Ink.spine c) (insert (Ink.spine 0) (insert (Ink.core 0) row))
      dsimp [T];omega
    refine ⟨T,small.trans (le_max_left ..),?_⟩
    intro x y tag edge
    cases x with
    | core j =>
      obtain rfl:shrink a j=i:=Ink.core.inj tag
      cases y with
      | core h =>
        by_cases inP:h≤a
        · simp [T,collapse,shrink,inP]
        · have mem := front a j h edge inP
          simp only [collapse,shrink,if_neg inP]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ mem)))
      | spine h =>
        obtain rfl:j=h:=edge
        rcases cross a b j together with h|h
        · simp [T,collapse,h]
        · exact (show Ink.spine (shrink b j)∈T from h.symm ▸ Finset.mem_insert_self ..)
      | path => contradiction
    | spine | path => contradiction
  | spine i =>
    let c:=if i=0 then b else i
    let row:=(Finset.Icc (c-1) (c+1)).image (Ink.spine (E:=E) (L:=L))
    let T:=insert (Ink.core c) (insert (Ink.core 0) (insert (Ink.spine 0) row))
    have small : T.card≤6 := by
      have h0:row.card≤3:=Finset.card_image_le.trans (by rw [Nat.card_Icc];omega)
      have h1:=Finset.card_insert_le (Ink.spine 0) row
      have h2:=Finset.card_insert_le (Ink.core 0) (insert (Ink.spine 0) row)
      have h3:=Finset.card_insert_le (Ink.core c) (insert (Ink.core 0) (insert (Ink.spine 0) row))
      dsimp [T];omega
    refine ⟨T,small.trans (le_max_right ..),?_⟩
    intro x y tag edge
    cases x with
    | spine j =>
      obtain rfl:shrink b j=i:=Ink.spine.inj tag
      cases y with
      | spine h =>
        by_cases inP:h≤b
        · simp [T,collapse,shrink,inP]
        · have close:=close_after b j h edge inP
          have mem:h∈Finset.Icc (c-1) (c+1):=Finset.mem_Icc.mpr ⟨by change c≤h+1 ∧ h≤c+1 at close;omega,close.2⟩
          simp only [collapse,shrink,if_neg inP]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ mem)))
      | core h =>
        obtain rfl:j=h:=edge
        rcases cross b a j ⟨together.2,together.1⟩ with h|h
        · simp [T,collapse,h]
        · exact (show Ink.core (shrink a j)∈T from h.symm ▸ Finset.mem_insert_self ..)
      | path => contradiction
    | core | path => contradiction
  | path e j =>
    refine ⟨∅,by simp,?_⟩
    intro x y eq edge
    cases x <;> cases y <;> contradiction



theorem fold_contacts (bd : CoreBounds r piece M emax) (mono : Monotone piece)
    (a b : ℕ) (together : near a b) (v : Ink E L) :
    ∃T : Finset (Ink E L),T.card≤max (M+3) 6 ∧ ∀x y,collapse a b x=v → flat piece x y → collapse a b y∈T := by
  obtain ⟨S,cap,cover⟩:=foldWithin r _ (withPieces r piece bd)
    (fun a x y e out=>bd.neighbors _ _ (member_after piece mono a x y e out)) a b together v
  exact ⟨S,cap,fun x y h e=>cover x y h ((pieceFlat piece _ _).mp e)⟩

theorem coreMove (a b : ℕ) : collapse (E:=E) (L:=L) (a+1) b =
    changeKey (Ink.core (a+1)) (.core 0) ∘ collapse a b := by
  funext x
  cases x with
  | spine | path => simp [collapse,changeKey]
  | core j =>
    by_cases old:j≤a
    · simp [collapse,changeKey,shrink,old,show j≤a+1 by omega]
    · by_cases meet:j=a+1
      · subst j;simp [collapse,changeKey,shrink]
      · simp [collapse,changeKey,shrink,old,meet,show ¬j≤a+1 by omega]

theorem spineMove (a b : ℕ) : collapse (E:=E) (L:=L) a (b+1) =
    changeKey (Ink.spine (b+1)) (.spine 0) ∘ collapse a b := by
  funext x
  cases x with
  | core | path => simp [collapse,changeKey]
  | spine j =>
    by_cases old:j≤b
    · simp [collapse,changeKey,shrink,old,show j≤b+1 by omega]
    · by_cases meet:j=b+1
      · subst j;simp [collapse,changeKey,shrink]
      · simp [collapse,changeKey,shrink,old,meet,show ¬j≤b+1 by omega]

theorem recordLast (G:SimpleGraph V) (d:ℕ) (test:Blocks V→Prop) (mark:∀T,T.card≤1→test T)
    {P Q:Blocks V} (two:P.card≤2) (chain:Relation.ReflTransGen (Step G d) P Q):
    LabelSteps.Checked G d test P Q ∧ Q.card≤2:=by
  induction chain with
  | refl=>exact ⟨.refl,two⟩
  | @tail A B prev step ih=>
    obtain ⟨i,hi,j,hj,ne,eq⟩:=step.1
    have e₁:=Finset.card_erase_add_one hi
    have e₂:=Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm ne,hj⟩:j∈A.erase i)
    have e₃:=Finset.card_insert_le (i∪j) ((A.erase i).erase j)
    have tiny:B.card≤1:=by rw [eq];have last:=ih.2;omega
    exact ⟨ih.1.tail ⟨step,mark B tiny⟩,by omega⟩

theorem finishChecked (rel:ℕ→ℕ→Prop) (bd:Support r rel M emax)
    (front:∀a x y,rel x y → ¬y≤a → y∈bd.members (if shrink a x=0 then a else shrink a x)) (G : SimpleGraph V) (tag : V→Named E L)
    (test:Blocks V→Prop) (painted:∀F now k,test (parts (paint r F now k ∘ tag)))
    (folded:∀a b,near a b → test (parts (collapse a b ∘ arrived r ∘ tag)))
    (tiny:∀T,T.card≤1→test T)
    (edge : ∀x y,G.Adj x y → tag x≠tag y → allowed r rel (tag x) (tag y)) :
    ∃Q,LabelSteps.Checked G (max (M+emax+3) 6) test (parts tag) Q ∧ Q.card≤1 := by
  classical
  let w:=max (M+emax+3) 6
  let code:=arrived r ∘ tag
  let f (a b : ℕ) := collapse a b ∘ code
  have larger : max (M+emax) 6≤w := by dsimp [w];omega
  have first : LabelSteps.Checked G w test (parts tag) (parts code) := by
    apply Relation.ReflTransGen.mono ?_ _ _ (restoreChecked r rel bd G tag test painted edge)
    rintro _ _ ⟨⟨merge,deg⟩,mark⟩
    exact ⟨⟨merge,fun x h=>(deg x h).trans larger⟩,mark⟩
  have bounded (a b : ℕ) (close : near a b) (A) (hA : A∈parts (f a b)) : redDegree G (parts (f a b)) A≤w := by
    apply Lax552819.LabelSteps.degree (f a b) G A hA
    intro v
    obtain ⟨S,hS,cover⟩:=foldWithin r rel bd front a b close v
    refine ⟨S,hS.trans (by dsimp [w];omega),?_⟩
    intro x y core adj diff
    have ne:tag x≠tag y:=fun eq=> diff ((congrArg (collapse a b ∘ arrived r) eq.symm).trans core)
    exact cover _ _ core (connectedWithin r rel _ _ (edge _ _ adj ne))
  have id0:f 0 0=code := by
    funext x;cases eq:code x <;> simp [f,eq,collapse,shrink] <;> omega
  have run (k : ℕ) : LabelSteps.Checked G w test (parts code) (parts (f k k)) := by
    induction k with
    | zero => rw [id0]
    | succ k ih =>
      have stage : f (k+1) k=changeKey (.core (k+1)) (.core 0) ∘ f k k := congrArg (fun h=>h ∘ code) (coreMove k k)
      have stage2 : f (k+1) (k+1)=changeKey (.spine (k+1)) (.spine 0) ∘ f (k+1) k := congrArg (fun h=>h ∘ code) (spineMove (k+1) k)
      have left : LabelSteps.Checked G w test (parts (f k k)) (parts (f (k+1) k)) := by
        rw [stage];apply LabelSteps.moveChecked
        · rw [←stage];exact folded _ _ (by unfold near;omega)
        · rw [←stage];exact bounded _ _ (by unfold near;omega)
      apply (ih.trans left).trans
      rw [stage2];apply LabelSteps.moveChecked
      · rw [←stage2];exact folded _ _ (by unfold near;omega)
      · rw [←stage2];exact bounded _ _ (by unfold near;omega)
  let loc (x : V) := match code x with
    | .core i | .spine i => i
    | .path .. => 0
  let k:=Finset.univ.sup loc
  have loc_le (x : V) : loc x≤k := Finset.le_sup (f:=loc) (Finset.mem_univ x)
  have endKeys (x : V) : f k k x=.core 0 ∨ f k k x=.spine 0 := by
    have room:=loc_le x
    cases eq : tag x with
    | core i =>
      have lim:i≤k:=by simpa [loc,code,eq,arrived] using room
      exact .inl (by simp [f,code,eq,arrived,collapse,shrink,lim])
    | path e j =>
      have lim:r.position e j≤k:=by simpa [loc,code,eq,arrived] using room
      exact .inr (by simp [f,code,eq,arrived,collapse,shrink,lim])
  have few : (parts (f k k)).card≤2 := by
    let A:=LabelSteps.fiber (f k k) (.core 0)
    let B:=LabelSteps.fiber (f k k) (.spine 0)
    have inc:parts (f k k)⊆{A,B}:=by
      intro Z hZ
      obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hZ
      rcases endKeys v with e|e
      · rw [show bag (f k k) v=A from congrArg (LabelSteps.fiber (f k k)) e];simp
      · rw [show bag (f k k) v=B from congrArg (LabelSteps.fiber (f k k)) e];simp
    exact (Finset.card_le_card inc).trans (Finset.card_le_two)
  obtain ⟨Q,rest,hQ⟩:= Lax552819Proofs.GridFinish.drain G w (parts (f k k)) (few.trans (by dsimp [w];omega))
  exact ⟨Q,((first.trans (run k)).trans (recordLast G w test tiny few rest).1),hQ⟩


theorem finishWithin (rel:ℕ→ℕ→Prop) (bd:Support r rel M emax)
    (front:∀a x y,rel x y → ¬y≤a → y∈bd.members (if shrink a x=0 then a else shrink a x)) (G : SimpleGraph V) (tag : V→Named E L)
    (edge : ∀x y,G.Adj x y → tag x≠tag y → allowed r rel (tag x) (tag y)) :
    ∃Q,Relation.ReflTransGen (Step G (max (M+emax+3) 6)) (parts tag) Q ∧ Q.card≤1 := by
  obtain ⟨Q,run,one⟩:=finishChecked r rel bd front G tag (fun _=>True) (fun _ _ _=>trivial)
    (fun _ _ _=>trivial) (fun _ _=>trivial) edge
  exact ⟨Q,Relation.ReflTransGen.mono (fun _ _ h=>h.1) _ _ run,one⟩

/--
---
conclusion: Lax552819.RoutedPaths.finish
---
Fold the prefixes of core vertices and of path positions alternately. The prefixes differ by at most 1. A core neighbor beyond the prefix belongs to its last piece, and consecutive positions are the only neighbors along the path. At the end at most 2 classes remain.
-/
theorem finish (bd : CoreBounds r piece M emax) (mono : Monotone piece) (G : SimpleGraph V) (tag : V→Named E L)
    (edge : ∀x y,G.Adj x y → tag x≠tag y → con r piece (tag x) (tag y)) :
    ∃Q,Relation.ReflTransGen (Step G (max (M+emax+3) 6)) (parts tag) Q ∧ Q.card≤1 := by
  exact finishWithin r _ (withPieces r piece bd)
    (fun a x y e out=>bd.neighbors _ _ (member_after piece mono a x y e out)) G tag
    (fun x y h ne=>(pieceCon r piece _ _).mp (edge x y h ne))

end Lax552819Proofs.RoutedPaths
