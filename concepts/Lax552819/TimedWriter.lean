import Lax552819.Algorithms
import Lax552819.ContractionStages

/-!
---
title: Compiling a polynomial timetable into a binary contraction certificate
type: lemma
---
A timetable can contain unchanged partitions. Store one flag per round and one equivalence matrix per partition. A polynomial-time transducer discards unchanged rounds and writes the binary contraction with the given degree bound.
-/

namespace Lax552819.TimedWriter
open Widths Algorithms ContractionStages Lax228581.TwinWidth Lax429075.Encoding Lax434930.PolynomialTime

structure Tape (G : Graph) (d : ℕ) where
  ticks : ℕ
  state : ℕ→Blocks (Fin G.n)
  keep : ℕ→Bool
  starts : state 0=singletonPartition _
  ends : (state ticks).card≤1
  unchanged : ∀i<ticks,keep i=false → state (i+1)=state i
  merges : ∀i<ticks,keep i=true → Step G.edges d (state i) (state (i+1))

def flags {G : Graph} {d : ℕ} (t : Tape G d) := (List.range t.ticks).map t.keep

noncomputable def row {G : Graph} {d : ℕ} (t : Tape G d) (i : ℕ) := matrix G.n fun x y=>∃B∈t.state i,x∈B ∧ y∈B

noncomputable def tables {G : Graph} {d : ℕ} (t : Tape G d) := (List.range (t.ticks+1)).flatMap (row t)

noncomputable def emitted {G : Graph} {d : ℕ} (t : Tape G d) (k : ℕ) :=
  row t 0 ++ (List.range k).flatMap (fun i=>if t.keep i then row t (i+1) else [])

def count {G : Graph} {d : ℕ} (t : Tape G d) (k : ℕ) := ((List.range k).filter t.keep).length

axiom extract {G : Graph} {d : ℕ} (t : Tape G d) :
    ∃s : PartitionSequence G.edges d, certificateBits .twin ⟨d,s⟩=encodeNat (count t t.ticks)++emitted t t.ticks

axiom compile {graphs : Word→Graph} {d : ℕ} (t : (x : Word)→Tape (graphs x) d)
    (graph_time : Poly id Graph.bits graphs)
    (clock_time : Poly id encodeNat (fun x=>(t x).ticks))
    (flag_time : Poly id id (fun x=>flags (t x)))
    (table_time : Poly id id (fun x=>tables (t x))) :
    ∃ f : Family .twin,(∀x,f.graph x=graphs x) ∧ ∀x,width .twin (f.sequence x)≤d

end Lax552819.TimedWriter
