import Lax552819Proofs.VariableDelivery
import Lax552819Proofs.RoutedPaths
import Lax552819.VariableSpine
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.VariableSpine
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.RoutedPaths Lax552819.LabelSteps
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (labels:Finset (Atom X l)) (wires:Finset (Wire c n))
local notation "sys" => system (net (plan c ix) hm d) q

def interior (e:Wire c n) (j:Fin (2*d+3)):H c n d:=
  if zero:j.val=0 then .inr (.enter e) else
  if last:j.val=2*d+2 then .inr (.leave e) else
  if odd:j.val%2=1 then .inl (e,⟨j.val/2,by omega⟩) else .inr (.next e ⟨(j.val-2)/2,by omega⟩)

theorem location (e:Wire c n) (j:Fin (2*d+3)): info c (interior c e j)=some (e,j.val):=by
  unfold interior
  split_ifs <;> simp only [info,Option.some.injEq,Prod.mk.injEq,true_and] <;> omega

theorem atInterior (h:H c n d) (e:Wire c n) (j:ℕ) (loc:info c h=some (e,j)):
    ∃i:Fin (2*d+3),i.val=j ∧ interior c e i=h:=by
  cases h with
  | inl z=>
    obtain ⟨w,t⟩:=z
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj loc)
    refine ⟨⟨2*t.val+1,by omega⟩,rfl,?_⟩
    have a:2*t.val+1≠0:=by omega
    have b:2*t.val+1≠2*d+2:=by omega
    have z:(2*t.val+1)%2=1:=by omega
    unfold interior
    simp only [dif_neg a,dif_neg b,dif_pos z,Sum.inl.injEq,Prod.mk.injEq,true_and,Fin.ext_iff]
    omega
  | inr k=>cases k with
    | formula=>contradiction
    | enter w=>
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj loc)
      exact ⟨0,rfl,by simp [interior]⟩
    | leave w=>
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj loc)
      exact ⟨⟨2*d+2,by omega⟩,rfl,by simp [interior,show 2*d+2≠0 by omega]⟩
    | next w t=>
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj loc)
      refine ⟨⟨2*t.val+2,by omega⟩,rfl,?_⟩
      simp [interior,show 2*t.val+2≠0 by omega,show 2*t.val+2≠2*d+2 by omega,show (2*t.val+2)%2≠1 by omega]
      all_goals first | omega | (apply Fin.ext;dsimp;omega)

def assigned (seen:Finset (Wire c n)) (now:Option (Wire c n)) (k:ℕ) (h:H c n d):C c n d:=
  match info c h with
  | none=>.wire h
  | some (e,j)=>if e∈seen ∨ now=some e ∧ j<k then route c labels h else .wire h

theorem assignStep (seen:Finset (Wire c n)) (e:Wire c n) (off:e∉seen) (j:Fin (2*d+3)) (h:H c n d):
    assigned c labels seen (some e) (j.val+1) h=
      changeKey (.wire (interior c e j)) (route c labels (interior c e j)) (assigned c labels seen (some e) j.val h):=by
  have inj {k:H c n d} {e':Wire c n} {s:ℕ} (orig:info c k=some (e',s)) (diff:(e',s)≠(e,j.val)):k≠interior c e j:=by
    intro eq;subst k
    exact diff (Option.some.inj (orig.symm.trans (location c e j)))
  have stable (t:H c n d) (different:t≠interior c e j):
      changeKey (.wire (interior c e j)) (route c labels (interior c e j)) (route c labels t)=route c labels t:=by
    rcases VariableDelivery.routeKind c labels t with eq|⟨x,n,eq⟩ <;> simp [changeKey,eq,different]
  cases own:info c h with
  | none=>
    have diff:h≠interior c e j:=by rintro rfl;rw [location] at own;contradiction
    simp [assigned,own,changeKey,diff]
  | some z=>
    obtain ⟨w,i⟩:=z
    by_cases same:(w,i)=(e,j.val)
    · obtain ⟨rfl,iEq⟩:=Prod.mk.inj same
      obtain ⟨t,ht,back⟩:=atInterior c h w i own
      have rt:t=j:=Fin.ext (ht.trans iEq)
      subst t;subst i;subst h
      simp [assigned,location,off,changeKey]
    · have diff:=inj own same
      have quiet:(w∈seen ∨ some e=some w ∧ i<j.val+1) ↔ (w∈seen ∨ some e=some w ∧ i<j.val):=by
        constructor
        · rintro (yes|⟨eq,lt⟩)
          · exact .inl yes
          · obtain rfl:=Option.some.inj eq
            exact .inr ⟨rfl,by have ne:i≠j.val:=fun h=>same (congrArg _ h);omega⟩
        · rintro (yes|⟨eq,lt⟩)
          · exact .inl yes
          · exact .inr ⟨eq,by omega⟩
      simp only [assigned,own,quiet]
      split
      · exact (stable h diff).symm
      · simp [changeKey,diff]

def holdAt (stage:H c n d→C c n d) (x:V c ix hm d q):Option (C c n d):=
  match zone (plan c ix) hm wires x with
  | some h=>some (stage h)
  | none=>frozen c ix hm labels wires x

theorem finalHold (x:V c ix hm d q):holdAt c ix hm labels wires (route c labels) x=frozen c ix hm labels wires x:=by
  cases own:zone (plan c ix) hm wires x with
  | none=>simp [holdAt,own]
  | some h=>simp [holdAt,own,VariableHistory.fromWire c ix hm labels wires x h own]

theorem holdChange (stage:H c n d→C c n d) (h:H c n d) (dest:C c n d) (x:V c ix hm d q):
    holdAt c ix hm labels wires (changeKey (.wire h) dest ∘ stage) x=
      (holdAt c ix hm labels wires stage x).map (changeKey (.wire h) dest):=by
  cases own:zone (plan c ix) hm wires x with
  | some h=>simp [holdAt,own]
  | none=>
    have notWire:frozen c ix hm labels wires x≠some (.wire h):=by
      cases x with
      | bank f j w=>cases f with
        | raw x b g=>by_cases mem:(x,b)∈labels <;> simp [frozen,bankCell,mem]
        | ordinary k g=>by_cases enabled:WireBanks.enabled wires k=true <;> simp_all [zone,frozen,bankCell]
      | port p u=>cases p with
        | coordinate|spare=>simp [frozen,portCell,endpoint]
        | signal s=>cases s with
          | relay e j i=>by_cases mem:e∈wires <;> simp_all [zone,frozen,portCell]
          | pin=>simp [frozen,portCell,endpoint]
          | guard x b=>by_cases mem:(x,b)∈labels <;> simp [frozen,portCell,endpoint,mem]
          | full s u=>cases s <;> simp [frozen,portCell,endpoint] <;> split <;> simp
    cases fixed:frozen c ix hm labels wires x with
    | none=>simp [holdAt,own,fixed]
    | some v=>have ne:v≠.wire h:=fun eq=>notWire (fixed.trans (congrArg some eq));simp [holdAt,own,fixed,changeKey,ne]

noncomputable def paint (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)
    (seen:Finset (Wire c n)) (now:Option (Wire c n)) (k:ℕ):=
  heldLabel (holdAt (q:=q) c ix hm labels wires (assigned c labels seen now k)) (color sys A)

theorem absorptionStep (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)
    (seen:Finset (Wire c n)) (e:Wire c n) (off:e∉seen) (j:Fin (2*d+3)):
    paint (q:=q) c ix hm labels wires A seen (some e) (j.val+1)=
      changeKey (.inl (.wire (interior c e j))) (.inl (route c labels (interior c e j))) ∘ paint c ix hm labels wires A seen (some e) j.val:=by
  funext x
  let s:=assigned (d:=d) c labels seen (some e) j.val
  let h:=interior c e j
  let v:=route c labels h
  have stage:assigned c labels seen (some e) (j.val+1)=changeKey (.wire h) v ∘ s:=funext (assignStep c labels seen e off j)
  simp only [paint,stage,Function.comp_apply,heldLabel,holdChange]
  cases o:holdAt c ix hm labels wires s x with
  | none=>simp [o,changeKey]
  | some i=>by_cases eq:i=.wire h <;> simp [o,changeKey,eq,s,h,v] at *
end Lax552819Proofs.VariableSpine
