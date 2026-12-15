import Lax552819Proofs.StateGraph

namespace Lax552819Proofs.StateGraph
open Lax552819.WireNetwork Lax552819.StateModel
open Lax552819.MCP Lax552819.Widths Lax552819Proofs.WireBoard Lax552819Proofs.Strands
open Lax552819Proofs.Monotone
variable {C : Circuit} {s m y : ℕ}

open Labels

def indexCode (C : Circuit) : Labels C.I := prod (basic C.lists) (basic C.arity)
def varCode (C : Circuit) : Labels C.Variable := plus (indexCode C) (basic C.gates)
def coreCode (C : Circuit) : Labels (Core C) :=
  along (Core.proxyTypeEquiv C).symm
    (plus (indexCode C) (plus (varCode C)
      (plus (basic C.wires) (plus (basic C.wires) (indexCode C)))))
def linkCode (C : Circuit) : Labels (Link C) :=
  along (Link.proxyTypeEquiv C).symm
    (plus (indexCode C) (plus (indexCode C) (plus (indexCode C)
      (plus (basic C.wires) (plus (basic C.wires) (plus (basic C.wires) (basic C.gates)))))))
def siteCode (C : Circuit) (s : ℕ) : Labels (Site C s) :=
  along (Site.proxyTypeEquiv C s).symm (plus (coreCode C) (pair (linkCode C) (basic s)))
def segCode (C : Circuit) (s : ℕ) : Labels (Seg C s) := prod (linkCode C) (basic (s+1))
def stateCode (m y : ℕ) := prod (labelCode m y) (labelCode m y)
def vertexCode (C : Circuit) (s m y : ℕ) : Labels (Vertex C s m y) :=
  along (Vertex.proxyTypeEquiv C s m y).symm
    (plus (pair (siteCode C s) (stateCode m y)) (pair (basic C.lists) (basic m)))

theorem var_num (a : C.Variable) : ((varCode C).code a).val = C.number a := by
  cases a <;> rfl

theorem core_bound (C : Circuit) : (coreCode C).size ≤ 3*C.size := by
  change C.inputs+((C.inputs+C.gates)+(C.wires+(C.wires+C.inputs))) ≤ 3*C.size
  unfold Circuit.size
  omega

theorem link_bound (C : Circuit) : (linkCode C).size ≤ 3*C.size := by
  change C.inputs+(C.inputs+(C.inputs+(C.wires+(C.wires+(C.wires+C.gates))))) ≤ 3*C.size
  unfold Circuit.size
  omega

theorem lists_le (C : Circuit) : C.lists ≤ C.size := by
  have := Nat.le_mul_of_pos_right C.lists C.positive
  unfold Circuit.size Circuit.inputs
  omega

theorem vertex_eq (C : Circuit) (s m y : ℕ) : (vertexCode C s m y).size =
    ((coreCode C).size + (linkCode C).size*s)*(side m y*side m y) + C.lists*m := rfl

end Lax552819Proofs.StateGraph
