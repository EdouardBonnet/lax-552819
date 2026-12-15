import Lax552819Proofs.WriterEdges
import Lax552819Proofs.StateView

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

open scoped Classical

noncomputable def output (D : Circuit) (t j k : ℕ) (hj : 0 < j) : Printout D t j k where
  G := ⟨(vertexCode D t j k).size,by
          rw [vertex_eq]
          exact Nat.add_pos_right _ (Nat.mul_pos D.nonempty hj),
        (graph D t j k).comap (vertexCode D t j k).code.symm⟩
  name := (vertexCode D t j k).code
  edge := by
    intro a b
    change (graph D t j k).Adj ((vertexCode D t j k).code.symm ((vertexCode D t j k).code a))
      ((vertexCode D t j k).code.symm ((vertexCode D t j k).code b)) ↔ _
    simp

theorem emitBools {n : Bits → ℕ} (hn : UnaryFn n) (hp : ∀ z, 0 < n z)
    {P : (z : Bits) → Fin (n z) → Prop}
    (h : ∀ {x : Bits → Bits} {i : (z : Bits) → Fin (n (x z))}, x ∈ FP → Coord i →
      FPPred (fun z => P (x z) (i z))) :
    (fun z => List.ofFn fun i => decide (P z i)) ∈ FP := by
  have p := emitRows hn hp (row:=fun z i => [decide (P z i)]) (fun hx hi => (h hx hi).flag_mem_FP)
  have singles {α : Type} (f : α → Bool) (l : List α) : (l.map (fun a => [f a])).flatten = l.map f := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  exact mem_FP_of_eq p fun z => by simp [List.ofFn_eq_map,singles]

theorem emitGraph {G : Bits → Graph} (hn : UnaryFn (fun z => (G z).n))
    (e : ∀ {x : Bits → Bits} {i j : (z : Bits) → Fin (G (x z)).n}, x ∈ FP → Coord i → Coord j →
      FPPred fun z => (G (x z)).edges.Adj (i z) (j z)) :
    (fun z => (G z).bits) ∈ FP := by
  refine concatenate (emitNat hn) (emitRows hn (fun z => (G z).nonempty)
    (row:=fun z i => List.ofFn fun j => decide ((G z).edges.Adj i j)) ?_)
  intro x i hx hi
  refine emitBools (hn.comp hx) (fun z => (G (x z)).nonempty)
    (P:=fun z j => (G (x z)).edges.Adj (i z) j) ?_
  intro v j hv hj
  exact e (x:=x ∘ v) (i:=fun z => i (v z)) (j:=j) (mem_FP_comp hv hx) (hi.comp hv) hj

theorem decode {i : (z : Bits) → Fin (l z).size} (hi : Coord i) :
    Fast l (fun z => (l z).code.symm (i z)) :=
  hi.of_eq fun z => congrArg Fin.val ((l z).code.apply_symm_apply (i z)).symm

namespace Context
variable (d : Context C s m y)

noncomputable def printout (z : Bits) := output (C z) (s z) (m z) (y z) (d.slots.pos z)

theorem printed : (fun z => (d.printout z).G.bits) ∈ FP := by
  refine emitGraph (G:=fun z => (d.printout z).G) d.vertices.sz ?_
  intro x i j hx hi hj
  let l := fun z => vertexCode (C (x z)) (s (x z)) (m (x z)) (y (x z))
  exact (d.comp hx).adjacency (decode (l:=l) (i:=i) hi) (decode (l:=l) (i:=j) hj)

theorem write {k : Bits → ℕ} (hk : UnaryFn k) :
    Poly id Request.bits fun z => ⟨(d.printout z).G, some (k z)⟩ :=
  Writes.poly ((Writes.const [true]).append (Writes.append
    (show Writes id (fun z => encodeNat (k z)) from ⟨_,emitNat hk,fun _ => rfl⟩)
    ⟨_,d.printed,fun _ => rfl⟩))

end Context
end Lax552819Proofs.GraphWriter
