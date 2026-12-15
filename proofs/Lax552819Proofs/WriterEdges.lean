import Lax552819Proofs.WriterLinks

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
open Vertex

theorem node_edge {u v : (z : Bits) → Site (C z) (s z)}
    {a b : (z : Bits) → State (m z) (y z)}
    (hu : Fast (fun z => siteCode (C z) (s z)) u)
    (hv : Fast (fun z => siteCode (C z) (s z)) v)
    (ha : Fast (fun z => stateCode (m z) (y z)) a)
    (hb : Fast (fun z => stateCode (m z) (y z)) b) :
    FPPred (fun z => relation (node (u z) (a z)) (node (v z) (b z))) := by
  refine existsCode d.segments (P:=fun z e => tail e=u z ∧ head e=v z ∧
    reads e (slot (a z)) (b z)=true) ?_
  intro x e hx he
  have c := d.comp hx
  have left := eqCode (b:=fun z => u (x z)) (c.tailTime he) (UnaryFn.comp hu hx)
  have right := eqCode (b:=fun z => v (x z)) (c.headTime he) (UnaryFn.comp hv hx)
  exact left.and (right.and (c.reads_time he (a:=fun z => a (x z)) (b:=fun z => b (x z))
    (UnaryFn.comp ha hx) (UnaryFn.comp hb hx)))

theorem pin_edge {l : (z : Bits) → Fin (C z).lists} {j : (z : Bits) → Fin (m z)}
    {v : (z : Bits) → Site (C z) (s z)} {b : (z : Bits) → State (m z) (y z)}
    (hl : Coord l) (hj : Coord j) (hv : Fast (fun z => siteCode (C z) (s z)) v)
    (hb : Fast (fun z => stateCode (m z) (y z)) b) :
    FPPred (fun z => relation (pin (l z) (j z)) (node (v z) (b z))) := by
  refine existsCode d.inputs (P:=fun z i => raw (v z)=some i ∧ i.1=l z ∧ bit (b z).2 (j z)=true) ?_
  intro x i hx hi
  have c := d.comp hx
  have site : Fast (fun z => siteCode (C (x z)) (s (x z))) (fun z => inputSite _ (i z)) := hi
  have loc := eqCode (a:=fun z => v (x z)) (UnaryFn.comp hv hx) site
  have same := eqCode (b:=fun z => l (x z)) (hi.fst c.widths) (hl.comp hx)
  have test := bit_time (m:=m ∘ x) (y:=y ∘ x) (a:=fun z => (b (x z)).2)
    (j:=fun z => j (x z)) (UnaryFn.comp (d.last_label hb) hx) (hj.comp hx)
  exact (loc.of_iff fun _ => raw_eq.symm).and (same.and test)

omit d in
theorem predNum {P : Bits → Prop} [DecidablePred P] :
    FPPred P ↔ UnaryFn (fun z => if P z then 1 else 0) := by
  refine ⟨fun h => UnaryFn.ite h (UnaryFn.const 1) (UnaryFn.const 0),fun h => ?_⟩
  exact (FPPred.eq h (UnaryFn.const 1)).of_iff fun z => by by_cases h : P z <;> simp [h]

theorem cases_vertex {P : (z : Bits) → Vertex (C z) (s z) (m z) (y z) → Prop}
    (n : ∀ u a, Fast (fun z => siteCode (C z) (s z)) u →
      Fast (fun z => stateCode (m z) (y z)) a → FPPred fun z => P z (.node (u z) (a z)))
    (p : ∀ l j, Coord l → Coord j → FPPred fun z => P z (.pin (l z) (j z)))
    (v) (hv : Fast (fun z => vertexCode (C z) (s z) (m z) (y z)) v) :
    FPPred (fun z => P z (v z)) := by
  classical
  apply predNum.mpr
  suffices Easy (fun z => vertexCode (C z) (s z) (m z) (y z))
      (fun z u => if P z u then 1 else 0) from this v hv
  apply Easy.along
  apply Easy.plus (d.sites.pair d.states) (d.lists.pair d.slots)
  · exact Easy.pair d.states (fun u a hu ha => predNum.mp (n u a hu ha))
  · exact Easy.pair d.slots (fun l j hl hj => predNum.mp (p l j hl hj))

omit d in
theorem impossible : FPPred fun _ => False :=
  (FPPred.eq (UnaryFn.const 0) (UnaryFn.const 1)).of_iff fun _ => by decide

variable {v w : (z : Bits) → Vertex (C z) (s z) (m z) (y z)}

theorem relation_time (hv : Fast (fun z => vertexCode (C z) (s z) (m z) (y z)) v)
    (hw : Fast (fun z => vertexCode (C z) (s z) (m z) (y z)) w) :
    FPPred (fun z => relation (v z) (w z)) := by
  refine d.cases_vertex (P:=fun z a => relation a (w z)) ?_ ?_ v hv
  · intro u a hu ha
    refine d.cases_vertex (P:=fun z b => relation (.node (u z) (a z)) b) ?_ ?_ w hw
    · exact fun _ _ hz hb => d.node_edge hu hz ha hb
    · exact fun _ _ _ _ => impossible
  · intro l j hl hj
    refine d.cases_vertex (P:=fun z b => relation (.pin (l z) (j z)) b) ?_ ?_ w hw
    · exact fun _ _ hz hb => d.pin_edge hl hj hz hb
    · exact fun _ _ _ _ => impossible

theorem adjacency (hv : Fast (fun z => vertexCode (C z) (s z) (m z) (y z)) v)
    (hw : Fast (fun z => vertexCode (C z) (s z) (m z) (y z)) w) :
    FPPred (fun z => (graph (C z) (s z) (m z) (y z)).Adj (v z) (w z)) :=
  (eqCode hv hw).not.and ((d.relation_time hv hw).or (d.relation_time hw hv))

end Context
end Lax552819Proofs.GraphWriter
