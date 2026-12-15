import Lax552819Proofs.StatePaint
import Lax552819Proofs.StatePositive

namespace Lax552819Proofs.StateGraph
open Lax552819.WireNetwork Lax552819.StateModel
open Lax552819.MCP Lax552819.Widths Lax552819Proofs.WireBoard Lax552819Proofs.Strands
open Lax552819Proofs.Monotone
variable {C : Circuit} {s m y : ℕ}

open Lax552819 Lax552819.GroupBalls Lax552819.GridStrips Lax552819.LabelSteps
open Lax552819.RedSupport Lax552819.ContractionStages Lax228581.TwinWidth
open Finset Vertex
variable {X : C.Choice} {r : ℕ}

open Lax552819Proofs.TreeRouting
variable {M H : ℕ}

def partialWires (s m : ℕ) (F : Finset (Link C)) (e : Option (Link C)) (k : ℕ) : Region C s m
  | .inl (.strand a j) => a ∈ F ∨ e = some a ∧ j.val < k
  | _ => False

theorem border_point (F : Finset (Link C)) (e : Option (Link C)) (k : ℕ) {a : Token C s m}
    (ha : partialWires s m F e k a) {t : Link C} {j : Fin s}
    (edge : Touches a (.inl (.strand t j)))
    (out : ¬ partialWires s m F e k (.inl (.strand t j))) : e = some t ∧ j.val = k := by
  change ¬(t ∈ F ∨ e = some t ∧ j.val < k) at out
  have pull {b : Token C s m} (h : Touch a b) (eq : b=.inl (.strand t j)) :
      e = some t ∧ j.val = k := by
    cases h with
    | mark i l => exact ha.elim
    | arc d =>
      obtain rfl := (head_strand ..).mp (Sum.inl.inj eq)
      simp only [tail,Fin.val_castSucc] at ha
      split at ha
      · exact ha.elim
      simp only [partialWires] at ha
      rcases ha with z|⟨g,r⟩
      · exact absurd (.inl z) out
      exact ⟨g,by have h : ¬ j.val < k := fun lt => out (.inr ⟨g,lt⟩); omega⟩
  rcases edge with h|h
  · exact pull h rfl
  generalize eq : (Sum.inl (.strand t j) : Token C s m) = b at h
  cases h with
  | mark => contradiction
  | arc d =>
    obtain rfl := (tail_strand ..).mp (Sum.inl.inj eq.symm)
    simp only [head,Fin.val_succ] at ha
    split at ha
    · simp only [partialWires] at ha
      rcases ha with z|⟨g,r⟩
      · exact absurd (.inl z) out
      exact absurd (.inr ⟨g,by omega⟩) out
    · exact ha.elim

theorem wires_ok (s m : ℕ) (F : Finset (Link C)) (e : Option (Link C)) (k : ℕ) :
    Frontier (partialWires s m F e k) := by
  let tag : Token C s m → Prop
    | .inl (.strand t j) => e=some t ∧ j.val=k
    | _ => False
  classical
  refine ⟨univ.filter tag,card_le_one.mpr ?_,?_⟩
  · intro a ha b hb
    have eq {a : Token C s m} (h : a ∈ univ.filter tag) :
        ∃ t j, a = .inl (.strand t j) ∧ e=some t ∧ j.val=k := by
      have g := (mem_filter.mp h).2
      cases a with
      | inr => exact g.elim
      | inl u =>
        cases u with
        | core => exact g.elim
        | strand t j => exact ⟨t,j,rfl,g⟩
    obtain ⟨u,i,rfl,z,p⟩ := eq ha
    obtain ⟨v,j,rfl,w,l⟩ := eq hb
    rw [Option.some.inj (z.symm.trans w),show i=j from Fin.ext (p.trans l.symm)]
  · exact fun _ ha _ _ h out => mem_filter.mpr ⟨mem_univ _,border_point F e k ha h out⟩

theorem route_wire (q : Room C s M H) (m y : ℕ) (F : Finset (Link C)) (e : Link C) :
    Sequence C s m y M (parts (layer y M H (partialWires s m F none 0)))
      (parts (layer y M H (partialWires s m (insert e F) none 0))) := by
  have run (k : ℕ) (hk : k ≤ s) :
      Sequence C s m y M (parts (layer y M H (partialWires s m F none 0)))
        (parts (layer y M H (partialWires s m F (some e) k))) := by
    induction k with
    | zero =>
      have z : partialWires s m F (some e) 0 = partialWires s m F none 0 := by
        funext a
        cases a with
        | inr => rfl
        | inl u => cases u <;> simp [partialWires]
      rw [z]
    | succ k ih =>
      refine (ih (by omega)).trans (recolor q y (.inl (.strand e ⟨k,hk⟩)) ?_ (wires_ok ..))
      intro a
      cases a with
      | inr => simp [partialWires]
      | inl u =>
        cases u with
        | core => simp [partialWires]
        | strand t j =>
          simp [partialWires,Fin.ext_iff]
          have : j.val ≤ k ↔ j.val=k ∨ j.val < k := by omega
          rw [this]
          grind
  have same : partialWires s m F (some e) s = partialWires s m (insert e F) none 0 := by
    funext a
    cases a with
    | inr => rfl
    | inl u =>
      cases u <;> simp [partialWires,or_comm,eq_comm]
  rw [← same]
  exact run s le_rfl

theorem route_all (q : Room C s M H) (m y : ℕ) :
    Sequence C s m y M (parts (layer y M H (partialWires s m (C:=C) ∅ none 0)))
      (parts (layer y M H (fun _ => True))) := by
  have run (F : Finset (Link C)) :
      Sequence C s m y M (parts (layer y M H (partialWires s m (C:=C) ∅ none 0)))
        (parts (layer y M H (partialWires s m F none 0))) := by
    induction F using Finset.induction_on with
    | empty => exact .refl
    | @insert e G _ ih => exact ih.trans (route_wire q m y G e)
  let R := partialWires s m (C:=C) univ none 0
  let more (S : Finset (Token C s m)) := fun a => a ∈ S ∨ R a
  have wrap (S : Finset (Token C s m)) :
      Sequence C s m y M (parts (layer y M H R)) (parts (layer y M H (more S))) := by
    induction S using Finset.induction_on with
    | empty =>
      have z : more ∅ = R := by funext a; simp [more]
      rw [z]
    | @insert a S _ ih =>
      refine ih.trans (recolor q y a (fun u => by simp [more,or_assoc]) ?_)
      refine ⟨∅,by simp,?_⟩
      intro x _ e j _ out
      exact False.elim (out (Or.inr (Or.inl (mem_univ e))))
  have full : more univ = (fun _ => True) := by funext a; simp [more]
  rw [← full]
  exact (run univ).trans (wrap univ)

theorem same_parts {V K L : Type} [Fintype V] [DecidableEq V] [DecidableEq K] [DecidableEq L]
    (f : V → K) (g : V → L) (eq : ∀ x z, f x = f z ↔ g x = g z) :
    parts f = parts g := by
  apply Finset.image_congr
  intro v _
  ext z
  simp [bag,eq]

theorem go_tree (q : Room C s M H) (m y : ℕ) :
    Sequence C s m y M (parts (label finalKey)) (parts (route M H ∘ token)) := by
  have before : parts (label (C:=C) (s:=s) (m:=m) (y:=y) finalKey) =
      parts (layer y M H (partialWires s m (C:=C) ∅ none 0)) := by
    have no (a) : ¬ partialWires s m (C:=C) ∅ none 0 a := by
      cases a with
      | inr => simp [partialWires]
      | inl u => cases u <;> simp [partialWires]
    apply same_parts
    intro v w
    simp only [layer,Function.comp_apply,paint,if_neg (no _),Sum.inl.injEq]
    cases v <;> cases w <;> simp [token,label,finalKey]
  have after : parts (layer (C:=C) (s:=s) (m:=m) y M H (fun _ => True)) =
      parts (route M H ∘ token) := by
    apply same_parts
    intro v w
    simp [layer,paint]
  rw [before,← after]
  exact route_all q m y

theorem suffix_path (q : Room C s M H) (m y : ℕ) :
    ∃ P, Sequence C s m y M (parts (label finalKey)) P ∧ P.card ≤ 1 := by
  let g := route M H ∘ (token (C:=C) (s:=s) (m:=m) (y:=y))
  obtain ⟨P,path,last⟩ := TreeRouting.contract (G:=graph C s m y) q.base
    (by unfold budget; omega : M+2 ≤ budget C m M) (univ.sup g) g
    (fun u => le_sup (f:=g) (mem_univ u)) (fun _ _ h => route_near q (contact h))
  exact ⟨P,(go_tree q m y).trans path,last⟩


theorem Printout.twin_upper (P : Printout C s m y) (q : Room C s M H)
    (hr : 0 < r) (gap : 2*r ≤ s) (thin : Thin X) (sat : C.Accepts X)
    {k : ℕ} (kr : radiusLimit C r m y ≤ k) (kt : budget C m M ≤ k) :
    optimum .twin P.G ≤ k := by
  obtain ⟨T,tail,last⟩ := suffix_path q m y
  have first : Relation.ReflTransGen (Step (graph C s m y) k)
      (singletonPartition _) (terminal C s m y) := by
    apply Relation.ReflTransGen.mono _ _ _ (safe_prefix hr gap thin sat)
    exact fun _ _ h => ⟨h.1.1,fun _ ha => (h.1.2 _ ha).trans kr⟩
  have rest : Relation.ReflTransGen (Step (graph C s m y) k) (terminal C s m y) T := by
    apply Relation.ReflTransGen.mono _ _ _ tail
    exact fun _ _ h => ⟨h.1,fun _ ha => (h.2 _ ha).trans kt⟩
  obtain ⟨seq⟩ := Restriction.of_chain (first.trans rest) last
  exact Nat.sInf_le (s:={d | HasTwinWidthAtMost P.G.edges d})
    ⟨Lax228581Proofs.Main.mapIsoPartitionSequence P.iso seq⟩


end Lax552819Proofs.StateGraph
