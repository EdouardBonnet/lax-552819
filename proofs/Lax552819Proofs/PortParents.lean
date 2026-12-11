import Lax552819.PortParents
import Mathlib.Tactic

set_option synthInstance.maxSize 1024
namespace Lax552819Proofs.PortParents
open Lax552819 Lax552819.PortParents
open PortTrees PortCatalog PortProgram PortAssembly ProjectionGames

variable {m : ℕ} {A : Type}
def parent : (h : ℕ) → (f : Trees m A h) → Nodes h f → Option (Nodes h f×Fin m)
  | 0,_,_ => none
  | _+1,.inl _,_ => none
  | _+1,.inr _,none => none
  | h+1,.inr f,some ⟨i,t⟩ =>
    match parent h (f i) t with
    | none => some (none,i)
    | some (s,k) => some (some ⟨i,s⟩,k)

theorem root_parent (h : ℕ) (f : Trees m A h) : parent h f (PortTrees.root h f)=none := by
  cases h with
  | zero => rfl
  | succ h => cases f <;> rfl

theorem child_parent (h : ℕ) (f : Trees m A h) (z : Nodes h f) (ch : Fin m→Nodes h f)
    (e : op h f z=.node ch) (i : Fin m) : parent h f (ch i)=some (z,i) := by
  induction h with
  | zero => simp [op] at e
  | succ h ih =>
    cases f with
    | inl => simp [op] at e
    | inr f =>
      cases z with
      | none =>
        have eq:=Op.node.inj e
        subst ch
        simp [parent,root_parent]
      | some z =>
        obtain ⟨j,t⟩:=z
        cases desc : op h (f j) t with
        | atom a => simp [op,desc,Op.rename] at e
        | node children =>
          dsimp only [op] at e
          rw [desc] at e
          have expr := Op.node.inj e
          subst ch
          change (match parent h (f j) (children i) with
            | none => some (none,j)
            | some (s,k) => some (some (@Sigma.mk (Fin m) (fun v=>Nodes h (f v)) j s),k)) = some (some (@Sigma.mk (Fin m) (fun v=>Nodes h (f v)) j t),i)
          rw [ih _ _ children desc]


variable {g : Game} {L : ℕ} (o : Order g m L)
noncomputable def predecessor (j : Fin (nsite g m L)) : Option (Fin (nsite g m L)×Fin m) :=
  let t:=o.sites.symm j
  (parent (height t.1.1) t.1.2.val t.2).map fun p=>(o.sites ⟨t.1,p.1⟩,p.2)

theorem root_inj : Function.Injective (program o).root := by
  intro i j h
  have eq:=congrArg Sigma.fst (o.sites.injective h)
  exact o.roots.symm.injective eq

theorem predecessor_root (j : Fin (nroot g m L)) : predecessor o ((program o).root j)=none := by
  dsimp only [predecessor,program]
  rw [Equiv.symm_apply_apply,root_parent]
  rfl

theorem predecessor_child (v : Fin (nsite g m L)) (ch : Fin m→Fin (nsite g m L))
    (eq : (program o).op v=.node ch) (i : Fin m) : predecessor o (ch i)=some (v,i) := by
  obtain ⟨⟨r,z⟩,rfl⟩:=o.sites.surjective v
  dsimp only [program] at eq
  rw [Equiv.symm_apply_apply] at eq
  cases desc : op (height r.1) r.2.val z with
  | atom a => simp [desc,Op.rename] at eq
  | node children =>
    rw [desc] at eq
    have expr := Op.node.inj eq
    subst ch
    dsimp only [predecessor,Function.comp_apply]
    rw [Equiv.symm_apply_apply,child_parent _ _ z children desc i]
    rfl

variable {X : Type} {l v f n : ℕ} (c : Program X m l v f) (ix : Atom X l ≃ Fin n)
/--
---
conclusion: Lax552819.PortParents.forest_edges
---
The address of a child occurrence records both its parent and its input index. Roots have no such predecessor. Transport these facts through the two numbering equivalences.
-/
theorem forest_edges (o : Order g m L) : TreeEdges (program o) := by
  refine ⟨root_inj o,?_,?_⟩
  · intro j a i eq
    have h:=predecessor_root o j
    rw [eq,predecessor_child o a.val.1 a.val.2 a.property i] at h
    contradiction
  intro a b i j h
  have pa := predecessor_child o a.val.1 a.val.2 a.property i
  have pb := predecessor_child o b.val.1 b.val.2 b.property j
  rw [h,pb] at pa
  have eq := Prod.mk.inj (Option.some.inj pa)
  refine ⟨?_,eq.2.symm⟩
  apply Subtype.ext
  apply Prod.ext eq.1.symm
  have ea:=a.property
  rw [←eq.1] at ea
  exact Op.node.inj (ea.symm.trans b.property)


def sourceMark : Wire c n → Bool
  | .leaf _ | .term _ | .last | .entry _ => true
  | _ => false

def sinkMark : Wire c n → Bool
  | .term _ | .raw _ | .distribute => true
  | _ => false

theorem source_unique (edges : TreeEdges c) (u v : Wire c n) (eq : start c ix u=start c ix v)
    (mark : sourceMark c u=sourceMark c v) : u=v := by
  cases u <;> cases v <;> simp_all [start,sourceMark,Subtype.ext_iff,Prod.ext_iff]
  all_goals first
    | exact edges.rootInj eq
    | simpa only [Subtype.ext_iff,Prod.ext_iff] using (edges.childInj _ _ _ _ eq)

theorem sink_unique (u v : Wire c n) (eq : (plan c ix).stop u=(plan c ix).stop v)
    (mark : sinkMark c u=sinkMark c v) : u=v := by
  cases u <;> cases v <;> simp_all [plan,sinkMark,Subtype.ext_iff,Prod.ext_iff]
  all_goals
    rename_i a b
    have e:=a.property
    rw [eq] at e
    exact Prod.ext_iff.mp (Op.atom.inj (e.symm.trans b.property))

private theorem card_fiber {D T : Type} [Fintype D] [DecidableEq T] (f : D→T) (mark : D→Bool)
    (inj : ∀a b,f a=f b → mark a=mark b → a=b) (t : T) :
    (Finset.univ.filter (fun x=>f x=t)).card≤2 := by
  classical
  apply Finset.card_le_card_of_injOn mark (t:=Finset.univ)
  · intro a _; exact Finset.mem_univ (mark a)
  · intro a ha b hb h
    exact inj a b ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h

variable [Fintype X] [DecidableEq X]
/--
---
conclusion: Lax552819.PortParents.starts_bound
---
Given a source, 1 bit distinguishes the copy continuation from its leaf occurrence and the distributor continuation from its guard entry. In the formula forest a child occurrence determines its parent and pin index. These facts distinguish every pair of wires with the same source.
-/
theorem starts_bound (edges : TreeEdges c) (s : SignalName X l v f n) :
    (Finset.univ.filter (fun e=> start c ix e=s)).card≤2 :=
  card_fiber _ (sourceMark c) (source_unique c ix edges) s

/--
---
conclusion: Lax552819.PortParents.stops_bound
---
At a collector the incoming root and the preceding collector have different tags. Other incoming wires are determined by the terminal name and the tag. Each terminal therefore has at most 2 incoming wires.
-/
theorem stops_bound (s : PortPaths.Sink (SignalName X l v f n) X (Gate c) m l) :
    (Finset.univ.filter (fun e=> (plan c ix).stop e=s)).card≤2 :=
  card_fiber _ (sinkMark c) (sink_unique c ix) s

end Lax552819Proofs.PortParents
