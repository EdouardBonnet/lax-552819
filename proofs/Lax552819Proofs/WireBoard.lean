import Lax552819.WireNetwork
import Lax552819Proofs.Scheme

namespace Lax552819Proofs.WireBoard
open Lax552819.WireNetwork
open Lax552819.MCP Lax552819.WireOrder

variable {C : Circuit}
open Core

def covers (tag : Option Bool) (h : Bool) : Prop := tag = none ∨ tag = some h

def Ready (S : Core C → Prop) (a : Core C) :=
  ∃ h : Bool, ∀ e : Link C, dst e = a → covers (mask e) h → S (src e)

def Enabled (X : C.Choice) (i : C.I) := i.2 ∈ X i.1

structure Closed (X : C.Choice) (S : Core C → Prop) : Prop where
  inputs : ∀ i, Enabled X i → S (.raw i)
  gates : ∀ a, Ready S a → S a

theorem links (P : Link C → Prop) : (∀ e, P e) ↔
    (∀ i, P (.exit i)) ∧ (∀ i, P (.back i)) ∧ (∀ i, P (.watch i)) ∧
    (∀ e, P (.copy e)) ∧ (∀ e, P (.pick e)) ∧ (∀ e, P (.carry e)) ∧ (∀ g, P (.result g)) := by
  constructor
  · exact fun h => ⟨fun _ => h _,fun _ => h _,fun _ => h _,fun _ => h _,fun _ => h _,
      fun _ => h _,fun _ => h _⟩
  · rintro ⟨e,b,w,c,p,a,r⟩ x
    cases x <;> first | apply e | apply b | apply w | apply c | apply p | apply a | apply r

variable {S : Core C → Prop}

@[simp] theorem ready_raw (i : C.I) : Ready S (.raw i) ↔ S (.guard i) := by
  simp [Ready,links,dst,mask,src,covers]
@[simp] theorem ready_guard (i : C.I) : Ready S (.guard i) ↔ S (watchSrc i) := by
  simp [Ready,links,dst,mask,src,covers]
@[simp] theorem ready_start (i : C.I) : Ready S (.base (.inl i)) ↔ S (.raw i) := by
  simp [Ready,links,dst,mask,src,covers]
@[simp] theorem ready_gate (g : C.G) : Ready S (.base (.inr g)) ↔ S (.join (finalWire C g)) := by
  simp [Ready,links,dst,mask,src,covers]
@[simp] theorem ready_fan (e : C.E) : Ready S (.fan e) ↔ S (copySrc e) := by
  simp [Ready,links,dst,mask,src,covers]
@[simp] theorem ready_join (e : C.E) : Ready S (.join e) ↔
    if C.isOr (C.target e) then S (.fan e) ∨ S (carrySrc e)
    else S (.fan e) ∧ S (carrySrc e) := by
  cases h : C.isOr (C.target e) <;> simp [Ready,links,dst,mask,src,covers,h]

theorem raw_src (a : Link C) (i : C.I) : src a = .raw i ↔ a = .exit i := by
  cases a <;> simp [src,copySrc,carrySrc,watchSrc,root]
  · rename_i j
    cases (protect C).prev j <;> simp
  · rename_i j
    cases (distribute C).prev j <;> simp
  · rename_i j
    cases (combine C).prev j <;> simp

theorem raw_dst (a : Link C) (i : C.I) : dst a = .raw i ↔ a = .back i := by
  cases a <;> simp [dst]

theorem root_nonraw (i : C.I) : root C ≠ .raw i := by simp [root]

end Lax552819Proofs.WireBoard
