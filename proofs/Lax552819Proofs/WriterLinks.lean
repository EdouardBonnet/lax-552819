import Lax552819Proofs.WriterContext

namespace Lax552819Proofs.GraphWriter
open Lax552819.WireNetwork Lax552819.StateModel
open Lax552819Proofs.TableWriter
open Lax552819.MCP Lax552819.Widths Lax552819.Algorithms Lax429075.Encoding
open Lax552819Proofs.ListTime Lax552819Proofs.Monotone Lax552819Proofs.Monotone.Labels
open Lax552819.WireOrder Lax552819Proofs.WireBoard Lax552819Proofs.Strands
open Lax552819Proofs.StateGraph Lax552819Proofs.CircuitWriter
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity

variable {A B : Bits → Type} {l : (z : Bits) → Labels (A z)} {r : (z : Bits) → Labels (B z)}
variable {x : Bits → Bits} {C : Bits → Circuit} {s m y : Bits → ℕ}
namespace Context
variable (d : Context C s m y)
include d

theorem byLink {f : (z : Bits) → Link (C z) → ℕ}
    (exit : Easy (fun z => indexCode (C z)) fun z i => f z (.exit i))
    (back : Easy (fun z => indexCode (C z)) fun z i => f z (.back i))
    (watch : Easy (fun z => indexCode (C z)) fun z i => f z (.watch i))
    (copy : Easy (fun z => basic (C z).wires) fun z e => f z (.copy e))
    (pick : Easy (fun z => basic (C z).wires) fun z e => f z (.pick e))
    (carry : Easy (fun z => basic (C z).wires) fun z e => f z (.carry e))
    (result : Easy (fun z => basic (C z).gates) fun z g => f z (.result g)) :
    Easy (fun z => linkCode (C z)) f := by
  have k := d.wires.plus d.gates
  have l := d.wires.plus k
  have m := d.wires.plus l
  have n := d.inputs.plus m
  have p := d.inputs.plus n
  apply Easy.along
  apply Easy.plus d.inputs p exit
  apply Easy.plus d.inputs n back
  apply Easy.plus d.inputs m watch
  apply Easy.plus d.wires l copy
  apply Easy.plus d.wires k pick
  exact Easy.plus d.wires d.gates carry result

theorem fromTime : Easy (fun z => linkCode (C z)) fun _ a => ((coreCode _).code (src a)).val := by
  apply d.byLink
  · exact fun _ h => h
  · exact fun _ h => d.guard h
  · exact fun _ h => d.watch h
  · exact fun _ h => d.copy h
  · exact fun _ h => d.fan h
  · exact fun _ h => d.carry h
  · exact fun _ h => d.joinNode (d.final h)

theorem toTime : Easy (fun z => linkCode (C z)) fun _ a => ((coreCode _).code (dst a)).val := by
  apply d.byLink
  · exact fun i h => d.base (a:=fun z => .inl (i z)) h
  · exact fun _ h => h
  · exact fun _ h => d.guard h
  · exact fun _ h => d.fan h
  · exact fun _ h => d.joinNode h
  · exact fun _ h => d.joinNode h
  · exact fun i h => d.base (a:=fun z => .inr (i z)) (d.inputs.sz.add h)

def finalFace {D : Circuit} (a : Link D) (b : Bool) :=
  if (raw (Site.core (s:=0) (dst a))).isSome then true else (mask a).getD b

theorem maskTime {b : Bits → Bool} (hb : Flag b) :
    Easy (fun z => linkCode (C z)) fun z a => (finalFace a (b z)).toNat := by
  apply d.byLink
  · exact fun _ _ => bool_value hb
  · exact fun _ _ => UnaryFn.const 1
  · exact fun _ _ => bool_value hb
  · exact fun _ _ => bool_value hb
  · intro e he
    apply (UnaryFn.ite (d.kind (d.target (e:=e) he)) (UnaryFn.const 0) (bool_value hb)).of_eq
    intro z
    by_cases h : (C z).isOr ((C z).target (e z)) = true <;> simp [finalFace,dst,raw,mask,h]
  · intro e he
    apply (UnaryFn.ite (d.kind (d.target (e:=e) he)) (UnaryFn.const 1) (bool_value hb)).of_eq
    intro z
    by_cases h : (C z).isOr ((C z).target (e z)) = true <;> simp [finalFace,dst,raw,mask,h]
  · exact fun _ _ => bool_value hb

variable {e : (z : Bits) → Seg (C z) (s z)}

theorem linkPart (h : Fast (fun z => segCode (C z) (s z)) e) :
    Fast (fun z => linkCode (C z)) (fun z => (e z).1) :=
  h.fst (goodCoord (n:=fun z => s z+1) (UnaryFn.add d.long.sz (UnaryFn.const 1)) (fun _ => Nat.succ_pos _))

theorem indexPart (h : Fast (fun z => segCode (C z) (s z)) e) :
    Coord (fun z => (e z).2) :=
  h.snd (goodCoord (n:=fun z => s z+1) (UnaryFn.add d.long.sz (UnaryFn.const 1)) (fun _ => Nat.succ_pos _))

theorem tailTime (h : Fast (fun z => segCode (C z) (s z)) e) :
    Fast (fun z => siteCode (C z) (s z)) (fun z => tail (e z)) := by
  have a := d.linkPart h
  have i := d.indexPart h
  unfold Fast
  apply (UnaryFn.ite (FPPred.eq i (UnaryFn.const 0)) (d.fromTime _ a)
    (d.cores.sz.add ((i.sub (UnaryFn.const 1)).add (d.long.sz.mul a)))).of_eq
  intro z
  dsimp only [tail]
  split_ifs <;> rfl

theorem headTime (h : Fast (fun z => segCode (C z) (s z)) e) :
    Fast (fun z => siteCode (C z) (s z)) (fun z => head (e z)) := by
  have a := d.linkPart h
  have i := d.indexPart h
  unfold Fast
  apply (UnaryFn.ite (FPPred.lt i (show UnaryFn s from d.long.sz))
    (d.cores.sz.add (i.add (d.long.sz.mul a))) (d.toTime _ a)).of_eq
  intro z
  dsimp only [head]
  split_ifs <;> rfl

def selectField {D : Circuit} {t : ℕ} (a : Seg D t) (b : Bool) :=
  if (raw (head a)).isSome then true else (face a).getD b

omit d in
theorem select_formula {D : Circuit} {t : ℕ} (a : Seg D t) (b : Bool) :
    selectField a b = if a.2.val < t then b else finalFace a.1 b := by
  unfold selectField head face finalFace
  by_cases h : a.2.val < t
  · simp [h,raw]
  simp only [h,↓reduceDIte,↓reduceIte]
  cases dst a.1 <;> rfl

theorem select_time (h : Fast (fun z => segCode (C z) (s z)) e)
    {b : Bits → Bool} (hb : Flag b) :
    Flag (fun z => selectField (e z) (b z)) := by
  apply bool_flag
  apply (UnaryFn.ite (FPPred.lt (d.indexPart h) (show UnaryFn s from d.long.sz))
    (bool_value hb) (d.maskTime hb _ (d.linkPart h))).of_eq
  intro z
  rw [select_formula]
  split <;> rfl

omit d in
theorem bit_time {a : (z : Bits) → Label (m z) (y z)} {j : (z : Bits) → Fin (m z)}
    (ha : Fast (fun z => labelCode (m z) (y z)) a) (hj : Coord j) :
    Flag (fun z => bit (a z) (j z)) :=
  GridCodeWriter.flag (UnaryFn.add ha (UnaryFn.const 1)) hj

variable {a b : (z : Bits) → State (m z) (y z)}

theorem first_label (h : Fast (fun z => stateCode (m z) (y z)) a) :
    Fast (fun z => labelCode (m z) (y z)) (fun z => (a z).1) := h.fst d.codes

theorem last_label (h : Fast (fun z => stateCode (m z) (y z)) a) :
    Fast (fun z => labelCode (m z) (y z)) (fun z => (a z).2) := h.snd d.codes

theorem field_time (h : Fast (fun z => stateCode (m z) (y z)) a)
    {p : Bits → Bool} (hp : Flag p) :
    Fast (fun z => labelCode (m z) (y z)) (fun z => field (a z) (p z)) := by
  unfold Fast
  apply (UnaryFn.ite hp (d.first_label h) (d.last_label h)).of_eq
  intro z
  by_cases h : p z = true <;> simp [field,h]

theorem reads_time (h : Fast (fun z => segCode (C z) (s z)) e)
    (ha : Fast (fun z => stateCode (m z) (y z)) a)
    (hb : Fast (fun z => stateCode (m z) (y z)) b) :
    Flag (fun z => reads (e z) (slot (a z)) (b z)) := by
  have st : Fast (fun z => prod flag (basic (m z))) (fun z => slot (a z)) :=
    (d.first_label ha).fst d.rows
  exact bit_time (d.field_time hb (d.select_time h (fastBool.mp (st.fst d.slots))))
    (st.snd d.slots)



end Context
end Lax552819Proofs.GraphWriter
