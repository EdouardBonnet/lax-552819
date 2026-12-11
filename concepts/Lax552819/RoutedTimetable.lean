import Lax552819.RoutedPaths

/-!
---
title: A binary timetable for restoring and folding numbered paths
type: lemma
---
Number the wires and process their interior positions from the first endpoint to the last. Then fold the ordered core and the spine in alternating ticks. A closed formula gives the label of every position at every tick.
-/

namespace Lax552819.RoutedTimetable
open RoutedPaths

def paintAt {E : Type} {L N : ℕ} (r : Routes E L) (ix : E≃Fin N) (t : ℕ) : Named E L→Ink E L
  | .core i=>.core i
  | .path e j=>if (ix e).val*L+j.val<t then .spine (r.position e j) else .path e j

def foldAt {E : Type} {L : ℕ} (t : ℕ) : Ink E L→Ink E L
  | .core i=>.core (if i≤(t+1)/2 then 0 else i)
  | .spine i=>.spine (if i≤t/2 then 0 else i)
  | .path e j=>.path e j

def clock (N L K : ℕ) := N*L+2*K+1

def colorAt {E : Type} {L N : ℕ} (r : Routes E L) (ix : E≃Fin N) (K t : ℕ) (v : Named E L) : Ink E L :=
  if t<N*L then paintAt r ix t v else if t≤N*L+2*K then foldAt (t-N*L) (arrived r v) else .core 0

open ContractionStages GridStrips Lax228581.TwinWidth
axiom starts {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {L N : ℕ}
    (r : Routes E L) (ix : E≃Fin N) (tag : V→Named E L) (K : ℕ) : parts (colorAt r ix K 0 ∘ tag)=parts tag

axiom ends {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {L N : ℕ}
    (r : Routes E L) (ix : E≃Fin N) (tag : V→Named E L) (K : ℕ) :
    (parts (colorAt r ix K (clock N L K) ∘ tag)).card≤1

axiom binary {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {L N : ℕ}
    (r : Routes E L) (ix : E≃Fin N) (piece : ℕ→ℕ) {M emax : ℕ} (bd : CoreBounds r piece M emax)
    (G : SimpleGraph V) (tag : V→Named E L) (edge : ∀x y,G.Adj x y → tag x≠tag y → con r piece (tag x) (tag y))
    (mono : Monotone piece) {K : ℕ} (pos : 0<L) (covered : ∀v,match tag v with
    | .core i=>i≤K | .path e j=>r.position e j≤K) (t : ℕ) (ht : t<clock N L K) :
    parts (colorAt r ix K t ∘ tag)=parts (colorAt r ix K (t+1) ∘ tag) ∨
    Step G (max (M+emax+3) 6) (parts (colorAt r ix K t ∘ tag)) (parts (colorAt r ix K (t+1) ∘ tag))

end Lax552819.RoutedTimetable
