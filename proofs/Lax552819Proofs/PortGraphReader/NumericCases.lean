import Lax552819Proofs.PortNumber
import Mathlib.Tactic

set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.PortGraphReader.NumericCases
open Lax434930.PolynomialTime Lax552819 Lax552819.GridInstance Lax552819.Algorithms Lax429075.Encoding
open TableWriter CertificateConversion.Checks PortCatalogTime Directory PortRead
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity Lax253009Proofs.RegisteredBridge
variable {X : Type} {enc : X→Word} {U V Z : X→Type}
abbrev Numbering (U : X→Type) := ∀x,Numbered (U x)
abbrev value {T : Type} (a : Numbered T) (u : T) := (a.equiv u).val

structure Eval (enc : X→Word) (a : Numbering U) (f : ∀x,U x→ℕ) : Prop where
  run : ∀ {Y : Type} {src : Y→Word} (base : Y→X), Writes src (enc ∘ base) →
    ∀ u : ∀y,U (base y), Counts src (fun y=>value (a (base y)) (u y)) → Counts src (fun y=>f (base y) (u y))

variable {a : Numbering U} {b : Numbering V} {c : Numbering Z}
theorem Eval.ofEq {f g : ∀x,U x→ℕ} (h : Eval enc a f) (eq : ∀x u,f x u=g x u) : Eval enc a g := by
  constructor
  intro Y src base wr u idx
  obtain ⟨k,t,e⟩:=h.run base wr u idx
  exact ⟨k,t,fun y=>(e y).trans (eq _ _)⟩

theorem Eval.self (enc : X→Word) (a : Numbering U) : Eval enc a (fun x u=>value (a x) u) := ⟨fun _ _ _ h=>h⟩

theorem Eval.parameter {f : X→ℕ} (h : Counts enc f) : Eval enc a (fun x _=>f x) :=
  ⟨fun _ wr _ _=>Counts.comp wr h⟩

theorem Eval.applyMap {f : ∀x,U x→V x} (inner : Eval enc a (fun x u=>value (b x) (f x u))) {g : ∀x,V x→ℕ}
    (outer : Eval enc b g) : Eval enc a (fun x u=>g x (f x u)) :=
  ⟨fun base wr u idx=>outer.run base wr (fun y=>f _ (u y)) (inner.run base wr u idx)⟩

theorem Eval.plus {f g : ∀x,U x→ℕ} (h : Eval enc a f) (k : Eval enc a g) : Eval enc a (fun x u=>f x u+g x u) :=
  ⟨fun base wr u idx=>(h.run base wr u idx).add (k.run base wr u idx)⟩

theorem Eval.times {f g : ∀x,U x→ℕ} (h : Eval enc a f) (k : Eval enc a g) : Eval enc a (fun x u=>f x u*g x u) :=
  ⟨fun base wr u idx=>(h.run base wr u idx).mul (k.run base wr u idx)⟩

theorem Eval.first (a : Numbering U) (b : Numbering V) (size : Counts enc fun x=>(b x).size) :
    Eval enc (fun x=>pair (a x) (b x)) (fun x u=>value (a x) u.1) := by
  constructor
  intro Y src base wr u idx
  obtain ⟨k,t,e⟩:=count_div idx (Counts.comp wr size)
  refine ⟨k,t,fun y=>(e y).trans ?_⟩
  let v:=((a (base y)).equiv (u y).1,(b (base y)).equiv (u y).2)
  exact congrArg (fun z=>z.1.val) (finProdFinEquiv.symm_apply_apply v)

theorem Eval.second (a : Numbering U) (b : Numbering V) (size : Counts enc fun x=>(b x).size) :
    Eval enc (fun x=>pair (a x) (b x)) (fun x u=>value (b x) u.2) := by
  constructor
  intro Y src base wr u idx
  obtain ⟨k,t,e⟩:=count_mod idx (Counts.comp wr size)
  refine ⟨k,t,fun y=>(e y).trans ?_⟩
  let v:=((a (base y)).equiv (u y).1,(b (base y)).equiv (u y).2)
  exact congrArg (fun z=>z.2.val) (finProdFinEquiv.symm_apply_apply v)

theorem countCases {Y : Type} {src : Y→Word} {P : Y→Prop} (test : Check src P) {f : Y→ℕ}
    (pos : Counts (fun z : {y // P y}=>src z.val) (fun z=>f z.val))
    (neg : Counts (fun z : {y // ¬P y}=>src z.val) (fun z=>f z.val)) : Counts src f := by
  classical
  obtain ⟨k,t,e⟩:=test
  obtain ⟨a,atime,av⟩:=pos.rep true
  obtain ⟨b,btime,bv⟩:=neg.rep true
  refine ⟨_,UnaryFn.length (t.ite_mem_FP atime btime),fun y=>?_⟩
  by_cases h:P y
  · simp only [if_pos ((e y).mpr h),av ⟨y,h⟩,List.length_replicate]
  · simp only [if_neg (fun n=>h ((e y).mp n)),bv ⟨y,h⟩,List.length_replicate]

theorem Eval.cases {f : ∀x,U x→ℕ} {g : ∀x,V x→ℕ} (left : Eval enc a f) (right : Eval enc b g)
    (size : Counts enc (fun x=>(a x).size)) :
    Eval enc (fun x=>add (a x) (b x)) (fun x=>Sum.elim (f x) (g x)) := by
  constructor
  intro Y src base wr u idx
  let P (y : Y):=∃v,u y=Sum.inl v
  have countA:=Counts.comp wr size
  have flag : Check src P:=(Check.lt idx countA).of_iff (by
    intro y
    dsimp only [Function.comp_apply,P]
    cases h:u y with
    | inl v=>exact iff_of_true ((a (base y)).equiv v).isLt ⟨v,rfl⟩
    | inr v=>simp only [Sum.inr_ne_inl,exists_false,iff_false]
             change ¬(a (base y)).size+value (b (base y)) v<(a (base y)).size
             omega)
  apply countCases flag
  · let I:={y // P y}
    let v (z : I):=z.property.choose
    have eq (z : I) : u z.val=.inl (v z):=z.property.choose_spec
    have input : Writes (fun z:I=>src z.val) (enc ∘ (fun z:I=>base z.val)):=by
      obtain ⟨h,t,e⟩:=wr;exact ⟨h,t,fun z=>e z.val⟩
    have index : Counts (fun z:I=>src z.val) (fun z=>value (a (base z.val)) (v z)):=by
      obtain ⟨h,t,e⟩:=idx
      refine ⟨h,t,fun z=>(e z.val).trans ?_⟩
      change value (add _ _) (u z.val)=_
      rw [eq];rfl
    obtain ⟨h,t,e⟩:=left.run _ input v index
    refine ⟨h,t,fun z=>(e z).trans ?_⟩
    change _=Sum.elim _ _ (u z.val);rw [eq];rfl
  · let I:={y // ¬P y}
    have ex (z : I) : ∃w,u z.val=Sum.inr w:=by
      cases h:u z.val with
      | inl v=>exact (z.property ⟨v,h⟩).elim
      | inr v=>exact ⟨v,rfl⟩
    let v (z : I):=(ex z).choose
    have eq (z : I) : u z.val=.inr (v z):=(ex z).choose_spec
    have input : Writes (fun z:I=>src z.val) (enc ∘ (fun z:I=>base z.val)):=by
      obtain ⟨h,t,e⟩:=wr;exact ⟨h,t,fun z=>e z.val⟩
    have index : Counts (fun z:I=>src z.val) (fun z=>value (b (base z.val)) (v z)):=by
      obtain ⟨h,t,e⟩:=idx.sub countA
      refine ⟨h,t,fun z=>(e z.val).trans ?_⟩
      change value (add _ _) (u z.val)-_=_
      rw [eq]
      change (a (base z.val)).size+value (b (base z.val)) (v z)-(a (base z.val)).size=value (b (base z.val)) (v z)
      omega
    obtain ⟨h,t,e⟩:=right.run _ input v index
    refine ⟨h,t,fun z=>(e z).trans ?_⟩
    change _=Sum.elim _ _ (u z.val);rw [eq];rfl

theorem Eval.bySum {f : (x : X)→(U x⊕V x)→ℕ} (size : Counts enc (fun x=>(a x).size))
    (left : Eval enc a (fun x u=>f x (.inl u))) (right : Eval enc b (fun x v=>f x (.inr v))) :
    Eval enc (fun x=>add (a x) (b x)) f :=
  by
    have h : Eval enc (fun x=>add (a x) (b x)) (fun x=>Sum.elim (fun u=>f x (.inl u)) (fun v=>f x (.inr v))) :=
      Eval.cases (a:=a) (b:=b) (f:=fun x u=>f x (.inl u)) (g:=fun x v=>f x (.inr v)) left right size
    exact Eval.ofEq (a:=fun x=>add (a x) (b x)) h (fun x u=>by cases u <;> rfl)

theorem Eval.transport (e : ∀x,U x≃V x) {f : ∀x,U x→ℕ} (h : Eval enc b (fun x v=>f x ((e x).symm v))) :
    Eval enc (fun x=>GridInstance.transport (e x) (b x)) f := by
  constructor
  intro Y src base wr u idx
  obtain ⟨k,t,v⟩:=h.run base wr (fun y=>e _ (u y)) idx
  exact ⟨k,t,fun y=>by simpa only [Equiv.symm_apply_apply] using v y⟩

end Lax552819Proofs.PortGraphReader.NumericCases
