import Lax552819Proofs.VariableDelivery
import Lax552819.VariableJoin
set_option synthInstance.maxSize 2048
namespace Lax552819Proofs.VariableJoin
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence BankModel BankNetwork ContractionStages GridStrips Lax228581.TwinWidth
open Lax552819.PortWindows Lax552819.WireBanks Lax552819.VariableHistory Lax552819.VariableSpine
open scoped Classical
variable {X:Type} {m l v f n d q:ℕ} [Fintype X] [DecidableEq X]
variable (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m)
variable (past:Finset (Atom X l)) (wires:Finset (Wire c n)) (pick:X→Fin l)
variable (A:NetworkCut (SignalName X l v f n) X (Gate c) (Wire c n) m l d)
local notation "sys" => system (net (plan c ix) hm d) q
abbrev Old₀ (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (d q:ℕ):=Lax552819.VariableEnds.Palette c ix hm d q
abbrev K₀ (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (d q:ℕ):=C c n d ⊕ Lax552819.VariableEnds.BaseKey c ix hm d q
abbrev K₁ (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (d q:ℕ):=(Atom X l×Bool) ⊕ K₀ c ix hm d q
abbrev K₂ (c:Program X m l v f) (ix:Atom X l≃Fin n) (hm:0<m) (d q:ℕ):=Atom X l ⊕ K₁ c ix hm d q
def Fresh:=∀x:X,(x,pick x)∉past

def map₀ : Old₀ c ix hm d q→K₀ c ix hm d q
  | .inl h=>.inl (route c past h)
  | .inr z=>heldLabel (VariableDelivery.nearKey c ix hm past) id z
def decode₀ : K₀ c ix hm d q→Option (Old₀ c ix hm d q)
  | .inl (.wire h)=>some (.inl h)
  | .inr z=>some (.inr z)
  | _=>none

theorem reading (u:V c ix hm d q):key c ix hm past wires A u=map₀ c ix hm past (locked (plan c ix) hm wires q A u):=by
  cases u with
  | bank f j w=>cases f with
    | raw x b g=>by_cases mem:(x,b)∈past <;> simp [key,frozen,bankCell,locked,heldLabel,zone,map₀,VariableDelivery.nearKey,BankNetwork.color,mem]
    | ordinary k g=>by_cases on:enabled wires k=true <;> simp [key,frozen,bankCell,locked,heldLabel,zone,map₀,VariableDelivery.nearKey,BankNetwork.color,on]
  | port p i=>cases p with
    | coordinate|spare=>rfl
    | signal s=>cases s with
      | full|guard|pin=>rfl
      | relay e j i=>by_cases mem:e∈wires <;> simp [key,frozen,portCell,endpoint,locked,heldLabel,zone,map₀,VariableDelivery.nearKey,BankNetwork.color,mem]

def ends : K₀ c ix hm d q→Option (Atom X l×Bool)
  | .inr k=>Lax552819.VariableEnds.localColor c ix hm pick (.inr k)
  | _=>none

def bank : K₁ c ix hm d q→Option (Atom X l)
  | .inr (.inr (.bank (.raw x b _) _))=>if b=pick x then some (x,b) else none
  | _=>none

noncomputable def endsKey := SiteCompression.pack (ends (q:=q) (d:=d) c ix hm pick) ∘ key c ix hm past wires A
noncomputable def bankKey := SiteCompression.pack (bank (q:=q) (d:=d) c ix hm pick) ∘ endsKey c ix hm past wires pick A

theorem endsMap (fresh:Fresh past pick) (z:Old₀ c ix hm d q):
    ends c ix hm pick (map₀ c ix hm past z)=Lax552819.VariableEnds.localColor c ix hm pick z:=by
  cases z with
  | inl h=>rfl
  | inr k=>cases k with
    | bank f j=>cases f with
      | ordinary=>rfl
      | raw x b g=>by_cases mem:(x,b)∈past <;> simp [map₀,VariableDelivery.nearKey,heldLabel,ends,Lax552819.VariableEnds.localColor,mem]
    | port p u=>cases p with
      | spare|coordinate=>rfl
      | signal s=>cases s with
        | relay|pin=>rfl
        | guard x b=>by_cases mem:(x,b)∈past <;> simp [map₀,VariableDelivery.nearKey,heldLabel,ends,endpoint,Lax552819.VariableEnds.localColor,Lax552819.VariableEnds.portOwner,mem]
        | full s j=>cases s with
          | raw a|entry a=>
            by_cases mem:a∈past
            · have ne:a.2≠pick a.1:=by intro eq;exact fresh a.1 (by simpa only [←eq,Prod.mk.eta] using mem)
              simp [map₀,VariableDelivery.nearKey,heldLabel,ends,endpoint,Lax552819.VariableEnds.localColor,Lax552819.VariableEnds.portOwner,mem,ne]
            · simp [map₀,VariableDelivery.nearKey,heldLabel,ends,endpoint,mem]
          | _=>rfl

def extend {I U V:Type} (f:U→V):I⊕U→I⊕V:=Sum.map id f
def recover {I U V:Type} (f:U→Option V):I⊕U→Option (I⊕V)
  | .inl i=>some (.inl i)
  | .inr z=>(f z).map Sum.inr

theorem extended {I U V:Type} (f:U→V) (s:U→Option I) (t:V→Option I) (same:∀z,t (f z)=s z) (z:U):
    SiteCompression.pack t (f z)=extend f (SiteCompression.pack s z):=by
  unfold SiteCompression.pack
  cases e:s z <;> simp [same,e,extend]

theorem rawMap (fresh:Fresh past pick) (z:Lax552819.VariableEnds.Key₂ c ix hm d q):
    bank c ix hm pick (extend (map₀ c ix hm past) z)=Lax552819.VariableEnds.rawOf c ix hm pick z:=by
  cases z with
  | inl a=>rfl
  | inr z=>cases z with
    | inl h=>rfl
    | inr k=>cases k with
      | bank f j=>cases f with
        | ordinary=>rfl
        | raw x b g=>
          by_cases mem:(x,b)∈past
          · have ne:b≠pick x:=by rintro rfl;exact fresh x mem
            simp [extend,map₀,heldLabel,VariableDelivery.nearKey,bank,Lax552819.VariableEnds.rawOf,mem,ne]
          · simp [extend,map₀,heldLabel,VariableDelivery.nearKey,bank,Lax552819.VariableEnds.rawOf,mem]
      | port p u=>
        cases own:VariableDelivery.nearKey c ix hm past (.port p u) <;>
          simp [extend,map₀,heldLabel,own,bank,Lax552819.VariableEnds.rawOf]

theorem readingEnds (fresh:Fresh past pick) (u:V c ix hm d q):
    endsKey c ix hm past wires pick A u=extend (map₀ c ix hm past) (SiteCompression.pack (Lax552819.VariableEnds.localColor c ix hm pick) (locked (plan c ix) hm wires q A u)):=by
  simp only [endsKey,Function.comp_apply,reading]
  exact extended _ _ _ (endsMap c ix hm past pick fresh) _

theorem readBank (fresh:Fresh past pick) (u:V c ix hm d q):
    bankKey c ix hm past wires pick A u=extend (extend (map₀ c ix hm past)) (Lax552819.VariableEnds.complete c ix hm A wires pick u):=by
  simp only [bankKey,Function.comp_apply,readingEnds c ix hm past wires pick A fresh]
  exact extended _ _ _ (rawMap c ix hm past pick fresh) _

theorem isPick (k:Old₀ c ix hm d q) (a:Atom X l×Bool) (h:Lax552819.VariableEnds.localColor c ix hm pick k=some a):
    a.1.2=pick a.1.1:=by
  cases k with
  | inl=>contradiction
  | inr z=>cases z with
    | bank=>contradiction
    | port p u=>cases p with
      | spare|coordinate=>contradiction
      | signal s=>simp only [Lax552819.VariableEnds.localColor] at h
                  cases eq:Lax552819.VariableEnds.portOwner c s with
                  | none=>simp [eq] at h
                  | some b=>simp only [eq,Option.bind_some] at h;split at h <;> first | (cases h;assumption) | contradiction

theorem pickedRaw (k:Lax552819.VariableEnds.Key₂ c ix hm d q) (a:Atom X l) (h:Lax552819.VariableEnds.rawOf c ix hm pick k=some a):a.2=pick a.1:=by
  cases k with
  | inl=>contradiction
  | inr z=>cases z with
    | inl=>contradiction
    | inr s=>cases s with
      | port=>contradiction
      | bank f j=>cases f with
        | ordinary=>contradiction
        | raw x b g=>simp only [Lax552819.VariableEnds.rawOf] at h;split at h <;> first | (cases h;assumption) | contradiction

theorem recoverEnds (a:Atom X l×Bool) (outside:a.1∉past) (k:Old₀ c ix hm d q) (mem:k∈VariableEnds.neighbors c ix hm a):
    decode₀ c ix hm (map₀ c ix hm past k)=some k:=by
  obtain ⟨⟨x,b⟩,bit⟩:=a
  cases bit <;> simp only [VariableEnds.neighbors,Bool.false_eq_true,if_false,if_true,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton] at mem
  · rcases mem with rfl|⟨⟨g,z⟩,rfl⟩ <;> simp [map₀,decode₀,route,info,outside,VariableDelivery.nearKey,heldLabel]
  · rcases mem with rfl|rfl <;> simp [map₀,decode₀,route,info,outside]

theorem recoverRaw (a:Atom X l) (outside:a∉past) (k:Lax552819.VariableEnds.Key₂ c ix hm d q) (mem:k∈VariableEnds.rawSupport c ix hm a):
    recover (decode₀ c ix hm) (extend (map₀ c ix hm past) k)=some k:=by
  obtain ⟨x,b⟩:=a
  simp only [VariableEnds.rawSupport,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at mem
  rcases mem with rfl|rfl|⟨i,rfl⟩ <;> simp [recover,extend,map₀,decode₀,VariableDelivery.nearKey,endpoint,heldLabel,outside]

end Lax552819Proofs.VariableJoin
