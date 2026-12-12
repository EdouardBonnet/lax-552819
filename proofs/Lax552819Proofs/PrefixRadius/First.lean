import Lax552819Proofs.PackRadius
import Lax552819Proofs.SweepTrace.Clocks
import Lax552819Proofs.SerialDelivery
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.RadiusFirst
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.SweepTrace Lax552819.RadiusFinish
open Lax552819.PortForward Lax552819.SerialDelivery Lax552819.InterleavedDelivery
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (pick:X→Fin l) (z:Delivery (plan c ix) hm d q pick)
local notation "p" => plan c ix
local notation "W" => system (net (plan c ix) hm d) q
local notation "H" => BankNetwork.graph W q
local notation "wires" => delivered p hm d q pick z
local notation "V₀" => VariableHistory.V c ix hm d q
local notation "cost" => Lax552819.PackRadius.budget

theorem grow {V:Type} {source target:DecidableEq V} (graph:SimpleGraph V) (r m:ℕ) {a b s t:ℕ}
    (degrees:s≤t) (balls:a≤b) {P Q:Blocks V}
    (path:Relation.ReflTransGen (fun S U=>@Step V source graph s S U ∧ Good graph r (a*m) U) P Q):
    Relation.ReflTransGen (fun S U=>@Step V target graph t S U ∧ Good graph r (b*m) U) P Q:=by
  obtain rfl:source=target:=Subsingleton.elim _ _
  apply Relation.ReflTransGen.mono _ _ _ path
  rintro S U ⟨step,good⟩
  exact ⟨⟨step.1,fun D h=>(step.2 D h).trans degrees⟩,fun D h=>(good D h).trans (Nat.mul_le_mul_right m balls)⟩
theorem bigger (r:ℕ):Lax552819.SweepRadius.budget r≤cost r:=by
  unfold Lax552819.SweepRadius.budget Lax552819.PackRadius.budget
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide:126≤161)) 1

theorem startParts (startup:SerialDelivery.Startup p pick hm z) (k:ℕ) (small:k≤1):
    parts (key (q:=q) c ix hm ∅ (wires k) (atTime z.schedule q k))=singletonPartition _:=by
  have empty:wires k=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e mem
    have before: z.finish ((p).stop e)<k:=(Finset.mem_filter.mp mem).2.2
    have positive:=z.beforeFinish e 0;omega
  rw [empty]
  have off (u:V₀):frozen c ix hm ∅ ∅ u=none:=by
    cases u with
    | bank f j w=>cases f with | raw=>simp [frozen,bankCell] | ordinary l b=>cases l <;> simp [frozen,bankCell,enabled]
    | port a j=>cases a with
      | coordinate|spare=>rfl
      | signal s=>cases s with
        | relay|guard|pin=>simp [frozen,portCell,endpoint]
        | full s i=>cases s <;> simp [frozen,portCell,endpoint]
  have colorInj:Function.Injective (color (q:=q) W (atTime z.schedule q k)):=by
    intro u v eq
    cases u with
    | bank f j w=>cases v with
      | port=>contradiction
      | bank h i v=>
        obtain rfl:f=h:=(Key.bank.inj eq).1
        have late:¬z.schedule.bank f<k:=by have lateTime:=startup.2.2 f;omega
        simpa [BankNetwork.color,atTime,late] using eq
    | port a j=>cases v with
      | bank=>contradiction
      | port b i=>
        obtain rfl:a=b:=(Key.port.inj eq).1
        cases a with
        | signal s=>
          have late:¬z.schedule.port (.signal s)<k:=by have lateTime:=startup.2.1 s;omega
          simpa [BankNetwork.color,atTime,late] using eq
        | coordinate|spare=>exact congrArg _ (show j=i from (Subsingleton.elim (α:=Fin 1) j i))
  have inj:Function.Injective (key (q:=q) c ix hm ∅ ∅ (atTime z.schedule q k)):=by
    intro x y eq;apply colorInj;exact Sum.inr.inj (by simpa only [key,heldLabel,off] using eq)
  apply Finset.image_congr
  intro x _;ext y;simp [bag,inj.eq_iff]

theorem follow (tree:PortParents.TreeEdges c) (r:ℕ) (space:2*r+1<2*d+3) (room:2*l≤2*d+2) (hq:0<q)
    (startup:SerialDelivery.Startup p pick hm z) (n:ℕ) (le:n≤z.cutoff):
    Relation.ReflTransGen (fun S U=>Step H (m+79) S U ∧ Good H r (cost r*m) U)
      (singletonPartition _) (parts (key (q:=q) c ix hm ∅ (wires n) (atTime z.schedule q n))):=by
  induction n with
  | zero=>rw [startParts c ix hm pick z startup 0 (by decide)]
  | succ k ih=>
    by_cases zero:k=0
    · subst k;rw [startParts c ix hm pick z startup 1 le_rfl]
    have before:k<z.cutoff:=by omega
    have order:Ordered W z.schedule q (k+1):=⟨z.ordered.size,z.ordered.target,fun f s i bit early=>z.ordered.source f s i bit (by omega)⟩
    have act:Active (∅:Finset (Atom X l)) pick (atTime z.schedule q (k+1)):=fun x b g on=>
      .inr (z.selected x b g (on.trans_le (SweepTrace.previousF z.schedule (k+1) z.cutoff le _)))
    have done:Prepared c ∅ (wires k):=by simp [Prepared]
    have coords (j:ℕ) (pos:0<j) (x:X) (i:Fin m):1≤(atTime z.schedule q j).take (.coordinate x i):=by simp only [atTime,startup.1,if_pos pos];omega
    have first:=Lax552819.SweepRadius.interval c ix hm ∅ (wires k) pick tree r space z.schedule k (k+1) (by omega)
      order act done room (InterleavedDelivery.portsReady p hm pick z k) (coords k (by omega)) (by
        intro t a b g
        rw [show t=k by omega]
        exact SweepClocks.firstPins c ix hm pick z k before g)
    let front:=fun (g:Gate c)=>SweepClocks.duePins c z.finish g k
    have sz (g:Gate c):(front g).card≤1:=SweepClocks.unique c ix z.finish (fun e=>z.relay e 0) z.destinations (fun e=>z.beforeFinish e 0) g k
    have add (g:Gate c) (i:Fin m) (mem:Routes.child g i∈wires (k+1)):Routes.child g i∈wires k ∨ i∈front g:=by
      have li:=(Finset.mem_filter.mp mem).2.1
      have fin:z.finish (.pin g i)<k+1:=(Finset.mem_filter.mp mem).2.2
      by_cases early:z.finish (.pin g i)<k
      · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,li,early⟩)
      · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
    have later:Needs p hm (wires k) q (atTime z.schedule q (k+1)):=fun l h name z'=>
      (InterleavedDelivery.portsReady (plan c ix) hm pick z k l h name z').trans (SweepTrace.previous z.schedule k (k+1) (by omega) _)
    have pack:=Lax552819.PackRadius.compress c ix hm ∅ (wires k) (wires (k+1)) pick tree r space room hq
      z.schedule (k+1) order act done later (InterleavedDelivery.portsReady p hm pick z (k+1)) (by
        intro link enabled g
        simp only [atTime,if_pos (InterleavedDelivery.bankTime p hm pick z (k+1) link enabled g),le_refl])
      (coords (k+1) (by omega)) front sz add (by
        intro g i openPin
        exact (Lax552819.PinWindows.first c ix hm pick z k before g i (by omega)).imp_right (fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    rw [Finset.union_eq_right.mpr (InterleavedDelivery.increasing p hm pick z (Nat.le_succ k))] at pack
    exact ((ih (by omega)).trans (grow H r m (by omega) (bigger r) first)).trans pack
end Lax552819Proofs.RadiusFirst
