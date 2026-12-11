import Lax552819.ForestOrder
import Lax552819.GridInstance

/-!
---
title: An explicit numbering of every vertex of the port graph
type: lemma
---
Use dense indices for the leaves and gates, then number each signal, wire, relay, bank, port state and raw label by disjoint sums and products. The exact vertex count in either output branch is computable in polynomial time.
-/

set_option synthInstance.maxSize 2048
namespace Lax552819.PortNumber
open PortProgram PortAssembly PortPaths PortPhysical ProjectionGames GridInstance ForestOrder

variable {X : Type} {m l v f n : ℕ} (c : Program X m l v f)

noncomputable def setOfKind (k : ℕ) : Finset (Fin v) :=
  Finset.univ.filter (fun j=>kind (c.op j)=k)

private theorem leaf_iff (j : Fin v) : j∈setOfKind c 0 ↔ ∃a,c.op j=.atom a := by
  simp only [setOfKind,Finset.mem_filter,Finset.mem_univ,true_and]
  cases c.op j <;> simp [kind]

private theorem gate_iff (j : Fin v) : j∈setOfKind c 1 ↔ ∃ch,c.op j=.node ch := by
  simp only [setOfKind,Finset.mem_filter,Finset.mem_univ,true_and]
  cases c.op j <;> simp [kind]

noncomputable def leaves : Leaf c ≃ ↥(setOfKind c 0) where
  toFun | ⟨(j,a),h⟩=>⟨j,(leaf_iff c j).mpr ⟨a,h⟩⟩
  invFun | ⟨j,h⟩=>⟨(j,((leaf_iff c j).mp h).choose),((leaf_iff c j).mp h).choose_spec⟩
  left_inv z:=by
    rcases z with ⟨⟨j,a⟩,h⟩
    apply Subtype.ext
    exact congrArg (fun z=>(j,z)) (PortTrees.Op.atom.inj (((leaf_iff c j).mp ((leaf_iff c j).mpr ⟨a,h⟩)).choose_spec.symm.trans h))
  right_inv _:=rfl

noncomputable def gates : Gate c ≃ ↥(setOfKind c 1) where
  toFun | ⟨(j,ch),h⟩=>⟨j,(gate_iff c j).mpr ⟨ch,h⟩⟩
  invFun | ⟨j,h⟩=>⟨(j,((gate_iff c j).mp h).choose),((gate_iff c j).mp h).choose_spec⟩
  left_inv z:=by
    rcases z with ⟨⟨j,ch⟩,h⟩
    apply Subtype.ext
    exact congrArg (fun z=>(j,z)) (PortTrees.Op.node.inj (((gate_iff c j).mp ((gate_iff c j).mpr ⟨ch,h⟩)).choose_spec.symm.trans h))
  right_inv _:=rfl

noncomputable def kept {v : ℕ} {K : Type} (s : Finset (Fin v)) (e : K≃s) : Numbered K :=
  ⟨s.card,e.trans (Directory.atRank s).toEquiv.symm⟩

noncomputable def variableOrder (g : Game) (L : ℕ) : Numbered (Var g L) :=
  ⟨g.leftSize*(L+1)^g.leftAlphabet,(Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv).trans finProdFinEquiv⟩

def signals (a : Numbered (Atom X l)) (v f n : ℕ) : Numbered (SignalName X l v f n) :=
  transport (SignalName.proxyTypeEquiv _ _ _ _ _).symm <|
    add a (add (pair a (digit (v+1))) (add (digit v) (add (digit (f+1)) (add sole (add (digit (n+1)) a)))))

noncomputable def wires (a : Numbered (Atom X l)) (n : ℕ) : Numbered (Wire c n) :=
  let lit:=kept _ (leaves c)
  let gate:=kept _ (gates c)
  transport (PortProgram.Routes.proxyTypeEquiv _ _ _ _ _ _ _).symm <|
    add a (add (pair a (digit v)) (add lit (add (pair gate (digit m))
      (add (digit f) (add (digit f) (add sole (add sole (add (digit n) (add a a)))))))))

def names {S J W : Type} (s : Numbered S) (x : Numbered X) (j : Numbered J) (w : Numbered W) (m l d : ℕ) :
    Numbered (Name S X J W m l d) :=
  transport (Name.proxyTypeEquiv _ _ _ _ _ _ _).symm <|
    add (pair s (digit m)) (add (pair j (digit m)) (add (pair x (digit l)) (pair w (pair (digit (d+1)) (digit m)))))

def links {J W : Type} (j : Numbered J) (w : Numbered W) (d : ℕ) : Numbered (Link W J d) :=
  transport (Link.proxyTypeEquiv _ _ _).symm (add w (add (pair w (digit d)) (add w j)))

noncomputable def physical {P W : Type} (p : Numbered P) (x : Numbered X) (w : Numbered W) (m q l : ℕ) :
    Numbered (Vertex P X W m q l) :=
  let word : Numbered (PortEvents.Bits m):=⟨_,Fintype.equivFin _⟩
  transport (Vertex.proxyTypeEquiv _ _ _ _ _ _).symm <|
    add (pair p (digit q)) (add (pair w (pair (digit (groups m)) (pair (digit q) word)))
      (add (pair x (digit m)) (add (pair x (pair (digit l) (pair (digit (groups m*q)) word))) sole)))

noncomputable def outputNumber {g : Game} {m L : ℕ} (o : Order g m L) (d q : ℕ) : Numbered (Vertices o d q) :=
  let c:=program o
  let a:Numbered (Global g L):=⟨natom g L,o.atoms⟩
  let var:=variableOrder g L
  let w:=wires c a (natom g L)
  let j:=kept _ (gates c)
  let s:=signals a (nsite g m L) (nroot g m L) (natom g L)
  physical (names s var j w m (L+1) d) var (links j w d) m q (L+1)

noncomputable def layout {g : Game} {m A : ℕ} [Catalogues m A] (hm : 3≤m) (hl : g.leftAlphabet≤A) (hr : g.rightAlphabet≤A) (r : ℕ) :
    PortSchedules.Layout g m :=
  let o:=assemblyOrder (by omega : 0<m) hl hr (PortConstruction.labelBound m)
  let d:=PortCore.relayCount m A r g.leftSize g.rightSize g.edgeCount
  let num:=outputNumber o d (2^m)
  ⟨o,d,num.size,num.equiv⟩

open Lax434930.PolynomialTime Lax429075.Encoding Algorithms

axiom coarse {g : Game} {m A : ℕ} [Catalogues m A] (hm : 3≤m) (hl : g.leftAlphabet≤A) (hr : g.rightAlphabet≤A) (r : ℕ) :
    Widths.optimum .twin (PortSchedules.output hm (layout hm hl hr r)) ≤32*m*2^m

axiom order_time {games : Word→Game} {m A : ℕ} [Catalogues m A] (hm : 3≤m) (hl : ∀x,(games x).leftAlphabet≤A)
    (hr : ∀x,(games x).rightAlphabet≤A) (r : ℕ) (hg : Poly id Game.bits games) :
    Poly id encodeNat (fun x=>(PortSchedules.output hm (layout hm (hl x) (hr x) r)).n)

end Lax552819.PortNumber
