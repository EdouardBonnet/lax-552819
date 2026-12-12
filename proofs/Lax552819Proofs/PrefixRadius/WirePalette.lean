import Lax552819Proofs.PrefixRadius.Settled
namespace Lax552819Proofs.WirePalette
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.SweepTrace
open Lax552819Proofs.InterleavedDelivery (owner selected)
open scoped Classical
set_option synthInstance.maxSize 2048
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (kept fresh:Finset (Wire c n)) (pick:X→Fin l)
variable (A:CutOf c n d)
local notation "W" => system (net (plan c ix) hm d) q
local notation "p" => plan c ix
local notation "V₀" => VariableHistory.V c ix hm d q
local notation "F₀" => ReadyShape.Fine c ix hm d q
local notation "color₀" => BankNetwork.color (q:=q) W A
local notation "old" => key (q:=q) c ix hm past kept A
local notation "big" => key (q:=q) c ix hm past (kept∪fresh) A
local notation "held" => frozen (d:=d) (q:=q) c ix hm past (kept∪fresh)
local notation "tag" => SweepCells.tag (q:=q) c ix hm past (kept∪fresh) pick

noncomputable def keys:VariableHistory.H c n d→Finset F₀
  | .inl (e,j)=>Finset.univ.image (fun i:Fin m=>.inr (.port (.signal (.relay e j i)) none))
  | .inr k=>Finset.univ.image (fun a:Fin (groups m)×Bool=>.inr (.bank (.ordinary k a.1) (.inl a.2)))
noncomputable def pool (i:SweepGroups.Group c n d):Finset F₀:=match SweepCells.read c i with
  | some (.wire h)=>if selected kept h=false then keys c ix hm h else ∅
  | _=>∅
theorem cap (i:SweepGroups.Group c n d):(pool (q:=q) c ix hm kept i).card≤2*m:=by
  have few (h:VariableHistory.H c n d):(keys (q:=q) c ix hm h).card≤2*m:=by
    cases h with
    | inl z=>obtain ⟨e,j⟩:=z;apply Finset.card_image_le.trans;simp;omega
    | inr k=>apply Finset.card_image_le.trans;simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool];unfold groups;omega
  unfold pool
  split <;> first | (split <;> first | exact few _ | simp) | simp
theorem empty (e:Wire c n) (j:Fin (2*d+3)) (mem:e∈kept):pool (q:=q) c ix hm kept (.inr (e,j))=∅:=by
  have on:selected kept (VariableSpine.interior c e j)=true:=by unfold VariableSpine.interior;split_ifs <;> simp [selected,enabled,mem]
  simp only [pool,SweepCells.read,on,Bool.true_eq_false,if_false]

theorem change (done:Prepared c past kept) (x:V₀) (diff:old x≠big x):
    ∃h:VariableHistory.H c n d,selected kept h=false ∧ selected fresh h=true ∧ big x=.inl (.wire h):=by
  have oldEq:=VariableDelivery.fixedFactor c ix hm past kept A x
  have bigEq:=VariableDelivery.fixedFactor c ix hm past (kept∪fresh) A x
  simp only [key,heldLabel,oldEq,bigEq] at diff ⊢
  cases whereAt:owner p hm (color₀ x) with
  | none=>simp [VariableDelivery.fixedAt,whereAt] at diff
  | some h=>
    cases prev:selected kept h <;> cases add:selected fresh h <;>
      simp only [VariableDelivery.fixedAt,whereAt,InterleavedDelivery.seenUnion,prev,add,Bool.false_or,Bool.true_or,if_false,if_true,
        Bool.false_eq_true,not_false_eq_true] at diff ⊢
    all_goals first | contradiction | exact ⟨h,prev,add,congrArg Sum.inl (VariableDelivery.newWire c past kept done h prev)⟩

theorem source (x:V₀) (h:VariableHistory.H c n d) (off:selected kept h=false) (on:big x=.inl (.wire h)):
    owner p hm (color₀ x)=some h ∧ old x=.inr (color₀ x) ∧ held x=some (.wire h):=by
  have fixed:held x=some (.wire h):=by
    cases cv:held x with
    | none=>simp [key,heldLabel,cv] at on
    | some s=>have eq:s=.wire h:=Sum.inl.inj (by simpa only [key,heldLabel,cv] using on);exact congrArg some eq
  have bigEq:=VariableDelivery.fixedFactor c ix hm past (kept∪fresh) A x
  have oldEq:=VariableDelivery.fixedFactor c ix hm past kept A x
  have whereAt:owner p hm (color₀ x)=some h:=by
    rw [bigEq] at fixed
    cases orig:owner p hm (color₀ x) with
    | none=>
      have v:VariableDelivery.nearKey c ix hm past (color₀ x)=some (.wire h):=by simpa only [VariableDelivery.fixedAt,orig] using fixed
      have bad:=VariableDelivery.backNear c ix hm past kept _ _ v
      cases h <;> simp [VariableDelivery.back,off] at bad
    | some y=>
      simp only [VariableDelivery.fixedAt,orig] at fixed
      split at fixed
      · have v:route c past y=.wire h:=Option.some.inj fixed
        rcases VariableDelivery.routeKind c past y with keep|⟨u,j,line⟩
        · exact congrArg some (Cell.wire.inj (keep.symm.trans v))
        · rw [line] at v;contradiction
      · contradiction
  exact ⟨whereAt,by simp [key,heldLabel,oldEq,VariableDelivery.fixedAt,whereAt,off],fixed⟩

theorem rowReady (ready:Needs p hm fresh q A) (e:Wire c n) (mem:e∈fresh) (j:Fin (d+1)) (i:Fin m):
    q≤A.take (.signal (.relay e j i)):=by
  induction j using Fin.cases with
  | zero=>exact ready (.enter e) (by simp [enabled,mem]) _ (.inr ⟨i,rfl⟩)
  | succ j=>exact ready (.next e j) (by simp [enabled,mem]) _ (.inr ⟨i,rfl⟩)

theorem inKeys (ready:Needs p hm fresh q A) (banks:∀k:K c n d,enabled fresh k=true→∀g,q≤A.group (.ordinary k g))
    (x:V₀) (h:VariableHistory.H c n d) (orig:owner p hm (color₀ x)=some h) (add:selected fresh h=true):
    (Sum.inr (color₀ x):F₀)∈keys c ix hm h:=by
  cases x with
  | port a z=>cases a with
    | coordinate|spare=>cases orig
    | signal s=>cases s with
      | pin|guard|full=>cases orig
      | relay e j i=>
        obtain rfl:=Option.some.inj orig
        have mem:e∈fresh:=by simpa [selected] using add
        have seen:z.val<A.take (.signal (.relay e j i)):=z.isLt.trans_le (rowReady c ix hm fresh A ready e mem j i)
        simpa only [BankNetwork.color,if_pos seen,keys] using (Finset.mem_image_of_mem (fun a:Fin m=>(Sum.inr (.port (.signal (.relay e j a)) none):F₀)) (Finset.mem_univ i))
  | bank f z w=>cases f with
    | raw=>cases orig
    | ordinary k b=>
      obtain rfl:=Option.some.inj orig
      have seen:z.val<A.group (.ordinary k b):=z.isLt.trans_le (banks k add b)
      simpa only [BankNetwork.color,if_pos seen,keys] using (Finset.mem_image_of_mem (fun a:Fin (groups m)×Bool=>(Sum.inr (.bank (.ordinary k a.1) (.inl a.2)):F₀)) (Finset.mem_univ (b,A.mask (.ordinary k b) w)))

theorem covers (done:Prepared c past kept) (ready:Needs p hm fresh q A) (banks:∀k:K c n d,enabled fresh k=true→∀g,q≤A.group (.ordinary k g))
    (i:SweepGroups.Group c n d) (x y:V₀) (coarse:big y=big x) (diff:old y≠old x) (group:tag (bag big x)=i):
    old x∈pool c ix hm kept i:=by
  have changed:∃h:VariableHistory.H c n d,selected kept h=false ∧ selected fresh h=true ∧ big x=.inl (.wire h):=by
    by_cases neq:old x=big x
    · have ny:old y≠big y:=fun same=>diff (same.trans (coarse.trans neq.symm))
      obtain ⟨h,oldH,newH,eq⟩:=change c ix hm past kept fresh A done y ny
      exact ⟨h,oldH,newH,coarse.symm.trans eq⟩
    · exact change c ix hm past kept fresh A done x neq
  obtain ⟨h,oldH,newH,eq⟩:=changed
  obtain ⟨orig,small,fixed⟩:=source c ix hm past kept fresh A x h oldH eq
  have point:=Settled.atPoint c ix hm past (kept∪fresh) pick A x
  have loc:i=SweepGroups.cellGroup c (.wire h):=group.symm.trans (point.trans (by simp only [SweepCells.place,fixed]))
  have read:=SweepCells.identifies c ix hm past (kept∪fresh) x (.wire h) fixed
  simp only [loc,pool,read,if_pos oldH,small]
  exact inKeys c ix hm fresh A ready banks x h orig newH
end Lax552819Proofs.WirePalette
