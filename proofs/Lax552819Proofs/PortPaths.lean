import Lax552819.PortPaths
import Mathlib.Tactic

set_option synthInstance.maxSize 1024

namespace Lax552819Proofs.PortPaths
open Lax552819 Lax552819.PortPaths
open Widths PortCircuit PortPhysical
variable {S X J E : Type} {m l q N : ℕ} (p : Plan S X J E m l) (hm : 0<m) (d : ℕ)
variable (num : V (S:=S) (X:=X) (J:=J) (E:=E) (m:=m) (l:=l) (q:=q) d ≃ Fin N)

theorem actual (e : Link E J d) (b : Fin m → Fin ((net p hm d).arity e)) :
    Feeds (line p hm d num ((net p hm d).input e)) (line p hm d num (fun i => (net p hm d).target e (b i))) :=
  fun i => PortPhysical.connection _ num e (b i)

/--
---
conclusion: Lax552819.PortPaths.path
---
Apply the ordinary bank incidence proof at the start, between successive relays, and at the target. For a single-port target each output coordinate uses the same target port.
-/
theorem path (e : E) : Relation.TransGen Feeds (line p hm d num (.full (p.start e)))
    (line p hm d num (atSink d (p.stop e))) := by
  let W := line p hm d num
  have beginPath : Feeds (W (.full (p.start e))) (W (.relay e 0)) := actual p hm d num (.enter e) id
  have step (t : Fin d) : Feeds (W (.relay e t.castSucc)) (W (.relay e t.succ)) := actual p hm d num (.next e t) id
  have reach (t : Fin (d+1)) : Relation.TransGen Feeds (W (.full (p.start e))) (W (.relay e t)) := by
    induction t using Fin.induction with
    | zero => exact .single beginPath
    | succ t ih => exact ih.tail (step t)
  apply (reach (Fin.last d)).tail
  let pick (s : Sink S X J m l) : Fin m→Fin (slots s) := match s with
    | .full _ => id
    | .pin .. | .guard .. => fun _ => (0 : Fin 1)
  have finish := actual p hm d num (.leave e) (pick (p.stop e))
  have same : (fun i => terminal (S:=S) (X:=X) (J:=J) (E:=E) d (p.stop e) (pick (p.stop e) i)) = atSink d (p.stop e) := by
    cases p.stop e <;> rfl
  simpa only [net,same,W] using finish

/--
---
conclusion: Lax552819.PortPaths.internal
---
The dedicated inputs of a formula form one connection to its output signal, with the input and target injections fixed by their names.
-/
theorem internal (j : J) : Feeds (line p hm d num (.pin j)) (line p hm d num (.full (p.formulaOut j))) :=
  actual p hm d num (.formula j) id

end Lax552819Proofs.PortPaths
