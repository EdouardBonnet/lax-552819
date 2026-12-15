import Lax552819Proofs.WriterSearch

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

structure Context (C : Bits → Circuit) (s m y : Bits → ℕ) : Prop where
  circuit : Print C
  long : Good fun z => basic (s z)
  slots : Good fun z => basic (m z)
  rows : Good fun z => basic (y z)

namespace Context
variable (d : Context C s m y)

include d in
theorem comp (hx : x ∈ FP) : Context (C ∘ x) (s ∘ x) (m ∘ x) (y ∘ x) := by
  have f := d.circuit
  exact ⟨⟨f.lists.comp hx,f.arity.comp hx,f.gates.comp hx,f.wires.comp hx,f.out.comp hx,
    fun hu hg => f.isOr (mem_FP_comp hu hx) hg,
    fun hu he => f.src (mem_FP_comp hu hx) he,fun hu he => f.dst (mem_FP_comp hu hx) he⟩,
    ⟨d.long.sz.comp hx,fun _ => d.long.pos _⟩,⟨d.slots.sz.comp hx,fun _ => d.slots.pos _⟩,
    ⟨d.rows.sz.comp hx,fun _ => d.rows.pos _⟩⟩

include d
theorem lists : Good (fun z => basic (C z).lists) :=
  goodCoord d.circuit.lists fun z => (C z).nonempty

theorem widths : Good (fun z => basic (C z).arity) :=
  goodCoord d.circuit.arity fun z => (C z).positive

theorem gates : Good (fun z => basic (C z).gates) :=
  goodCoord d.circuit.gates fun z => gate_pos (C z)

theorem wires : Good (fun z => basic (C z).wires) :=
  goodCoord d.circuit.wires fun z => wire_pos (C z)

theorem inputs : Good (fun z => indexCode (C z)) := d.lists.prod d.widths
theorem vars : Good (fun z => varCode (C z)) := d.inputs.plus d.gates

theorem cores : Good (fun z => coreCode (C z)) :=
  Good.along (fun z => (Core.proxyTypeEquiv (C z)).symm)
    (d.inputs.plus (d.vars.plus (d.wires.plus (d.wires.plus d.inputs))))

theorem links : Good (fun z => linkCode (C z)) :=
  Good.along (fun z => (Link.proxyTypeEquiv (C z)).symm)
    (d.inputs.plus (d.inputs.plus (d.inputs.plus
      (d.wires.plus (d.wires.plus (d.wires.plus d.gates))))))

theorem sites : Good (fun z => siteCode (C z) (s z)) :=
  Good.along (fun z => (Site.proxyTypeEquiv (C z) (s z)).symm)
    (d.cores.plus (d.links.pair d.long))

theorem segments : Good (fun z => segCode (C z) (s z)) :=
  d.links.prod (goodCoord (n:=fun z => s z+1) (UnaryFn.add d.long.sz (UnaryFn.const 1))
    fun _ => Nat.succ_pos _)

theorem codes : Good (fun z => labelCode (m z) (y z)) :=
  (goodBool.prod d.slots).prod d.rows

theorem states : Good (fun z => stateCode (m z) (y z)) := d.codes.prod d.codes

theorem vertices : Good (fun z => vertexCode (C z) (s z) (m z) (y z)) :=
  Good.along (fun z => (Vertex.proxyTypeEquiv (C z) (s z) (m z) (y z)).symm)
    ((d.sites.pair d.states).plus (d.lists.pair d.slots))

theorem source {e : (z : Bits) → (C z).E} (he : Coord e) :
    Fast (fun z => varCode (C z)) (fun z => (C z).source (e z)) :=
  (d.circuit.src id_mem_FP he).of_eq fun _ => (var_num _).symm

theorem target {e : (z : Bits) → (C z).E} (he : Coord e) :
    Coord (fun z => (C z).target (e z)) :=
  d.circuit.dst id_mem_FP he

theorem kind {g : (z : Bits) → (C z).G} (hg : Coord g) :
    Flag (fun z => (C z).isOr (g z)) :=
  d.circuit.isOr id_mem_FP hg

theorem final {g : (z : Bits) → (C z).G} (hg : Coord g) :
    Coord (fun z => finalWire (C z) (g z)) := by
  have best : UnaryFn (fun z => (finalWire (C z) (g z)).val + 1) := by
    refine maxCode d.wires (P:=fun z e => (C z).target e = g z) ?_ ?_ ?_
    · intro x e hx he
      exact (FPPred.eq (d.circuit.dst hx he) (hg.comp hx)).of_iff fun z => Fin.val_injective.eq_iff
    · intro z e h
      exact Nat.succ_le_succ ((last_wire _ _).2 e h)
    · intro z _
      exact ⟨_,(last_wire _ _).1,rfl⟩
  exact (best.sub (UnaryFn.const 1)).of_eq fun z => Nat.add_sub_cancel _ _

theorem copy_prev {e : (z : Bits) → (C z).E} (he : Coord e) :
    UnaryFn fun z => number (basic (C z).wires) ((distribute (C z)).prev (e z)) := by
  apply previous d.wires (fun z => distribute (C z)) (fun _ _ => rfl) he
  intro u b hu hb
  exact eqCode ((d.comp hu).source hb)
    ((d.comp hu).source (e:=fun z => e (u z)) (he.comp hu))

theorem carry_prev {e : (z : Bits) → (C z).E} (he : Coord e) :
    UnaryFn fun z => number (basic (C z).wires) ((combine (C z)).prev (e z)) := by
  apply previous d.wires (fun z => combine (C z)) (fun _ _ => rfl) he
  intro u b hu hb
  exact (FPPred.eq (d.circuit.dst hu hb) ((d.target he).comp hu)).of_iff
    fun _ => Fin.val_injective.eq_iff

theorem watch_prev {i : (z : Bits) → (C z).I} (hi : Fast (fun z => indexCode (C z)) i) :
    UnaryFn fun z => number (indexCode (C z)) ((protect (C z)).prev (i z)) := by
  apply previous d.inputs (fun z => protect (C z)) (fun _ _ => rfl) hi
  intro u b hu hb
  exact (FPPred.eq (UnaryFn.const 0) (UnaryFn.const 0)).of_iff fun _ => iff_of_true rfl rfl

theorem base {a : (z : Bits) → (C z).Variable} (h : Fast (fun z => varCode (C z)) a) :
    Fast (fun z => coreCode (C z)) (fun z => .base (a z)) :=
  UnaryFn.add d.inputs.sz h

theorem fan {a : (z : Bits) → (C z).E} (h : Coord a) :
    Fast (fun z => coreCode (C z)) (fun z => .fan (a z)) :=
  d.inputs.sz.add (d.vars.sz.add h)

theorem joinNode {a : (z : Bits) → (C z).E} (h : Coord a) :
    Fast (fun z => coreCode (C z)) (fun z => .join (a z)) :=
  d.inputs.sz.add (d.vars.sz.add (d.wires.sz.add h))

theorem guard {i : (z : Bits) → (C z).I} (h : Fast (fun z => indexCode (C z)) i) :
    Fast (fun z => coreCode (C z)) (fun z => .guard (i z)) :=
  d.inputs.sz.add (d.vars.sz.add (d.wires.sz.add (d.wires.sz.add h)))

theorem copy {e : (z : Bits) → (C z).E} (he : Coord e) :
    Fast (fun z => coreCode (C z)) (fun z => copySrc (e z)) :=
  useOption (g:=fun _ => Core.fan) d.wires (d.copy_prev he) (d.base (d.source he)) (fun _ => d.fan)

theorem carry {e : (z : Bits) → (C z).E} (he : Coord e) :
    Fast (fun z => coreCode (C z)) (fun z => carrySrc (e z)) :=
  useOption (g:=fun _ => Core.join) d.wires (d.carry_prev he) (d.fan he) (fun _ => d.joinNode)

theorem watch {i : (z : Bits) → (C z).I} (hi : Fast (fun z => indexCode (C z)) i) :
    Fast (fun z => coreCode (C z)) (fun z => watchSrc (i z)) := by
  have out : Fast (fun z => varCode (C z)) (fun z => .inr (C z).output) :=
    d.inputs.sz.add d.circuit.out
  exact useOption (g:=fun _ => Core.guard) d.inputs (d.watch_prev hi)
    (d.base out) (fun _ => d.guard)



end Context
end Lax552819Proofs.GraphWriter
