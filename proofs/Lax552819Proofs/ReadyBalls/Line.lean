import Lax552819Proofs.ReadyBalls.Sites
import Lax552819Proofs.SharpCore.Edges

namespace Lax552819Proofs.CoreLine
open Lax552819 PortProgram PortPhysical PortPaths PortEvents PortIncidence RestorationBalls
open Lax552819.VariableHistory
open SweepGroups (Site Core Group capPos)
open scoped Classical
variable {X:Type} {l v f n d m:ℕ} [DecidableEq X] [Fintype X]

def spot : Core X l v f n d→Option (X×ℕ×Fin 4)
  | .hub x=>some (x,0,0)
  | .spine x j=>some (x,j.val,1)
  | .signal (.entry a)=>some (a.1,far a true,2)
  | .signal (.copy a t)=>if t.val=0 then some (a.1,far a false,3) else none
  | _=>none

def read (x:X) (j:ℕ) (k:Fin 4):Option (Core X l v f n d):=
  if k=0 then some (.hub x) else
  if k=1 then if h:j<2*l+1 then some (.spine x ⟨j,h⟩) else none else
  if k=2 then if h:(j-2)/2<l then some (.signal (.entry (x,⟨(j-2)/2,h⟩))) else none else
  if h:(j-1)/2<l then some (.signal (.copy (x,⟨(j-1)/2,h⟩) 0)) else none

theorem recover {s:Core X l v f n d} {x j k} (e:spot s=some (x,j,k)):read x j k=some s:=by
  cases s with
  | hub x=>cases e;rfl
  | spine x i=>cases e;have h:=i.isLt;simp [read] <;> omega
  | guard|localPath|spare=>contradiction
  | signal s=>cases s with
    | entry a=>
      obtain ⟨y,b⟩:=a
      cases e
      have inv:(far (y,b) true - 2)/2=b.val:=by simp [far]
      simp [read,inv,b.isLt]
    | copy a t=>
      obtain ⟨y,b⟩:=a
      by_cases z:t.val=0
      · obtain rfl:t=0:=Fin.ext z
        change some (y,far (y,b) false,(3:Fin 4))=some (x,j,k) at e
        cases e
        simp [read,far,b.isLt]
      · simp [spot,z] at e
    | _=>contradiction

def line (a b:Core X l v f n d):Prop:=∃x i k j h,spot a=some (x,i,k) ∧ spot b=some (x,j,h) ∧ i ≤ j + 1 ∧ j ≤ i + 1

def graph:SimpleGraph (Core X l v f n d) where
  Adj a b:=a≠b ∧ line a b
  symm:=⟨by rintro a b ⟨diff,x,i,k,j,h,ls,rs,lo,hi⟩;exact ⟨diff.symm,x,j,h,i,k,rs,ls,hi,lo⟩⟩
  loopless:=⟨fun a e=>e.1 rfl⟩

theorem allowed {a b:Core X l v f n d} (e:line a b):a=b ∨ graph.Adj a b:=by
  by_cases h:a=b;exact Or.inl h;exact Or.inr ⟨h,e⟩

noncomputable def neighbors (a:Core X l v f n d):Finset (Core X l v f n d):=Finset.univ.filter (graph.Adj a)
theorem contains {a b:Core X l v f n d} (h:graph.Adj a b):b∈neighbors a:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
theorem small (a:Core X l v f n d):(neighbors a).card≤12:=by
  cases id:spot a with
  | none=>
    have emp:neighbors a=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b h
      obtain ⟨x,i,k,j,h,eq,_⟩:=(Finset.mem_filter.mp h).2.2
      simp [id] at eq
    simp [emp]
  | some z=>
    obtain ⟨x,i,k⟩:=z
    let slots:Finset (ℕ×Fin 4):=Finset.Icc (i-1) (i+1) ×ˢ Finset.univ
    let key (b:Core X l v f n d):ℕ×Fin 4:=((spot b).map Prod.snd).getD (0,0)
    have valid (b) (h:b∈neighbors a):∃j u,spot b=some (x,j,u) ∧ j∈Finset.Icc (i-1) (i+1):=by
      obtain ⟨y,i',k',j,u,eq,bb,left,right⟩:=(Finset.mem_filter.mp h).2.2
      obtain ⟨rfl,rfl,rfl⟩:=Prod.mk.inj (Option.some.inj (eq.symm.trans id))
      exact ⟨j,u,bb,Finset.mem_Icc.mpr ⟨by omega,right⟩⟩
    have size:(neighbors a).card≤slots.card:=by
      apply Finset.card_le_card_of_injOn key
      · intro b h
        obtain ⟨j,u,eq,belongs⟩:=valid b h
        simpa [key,slots,eq] using belongs
      · intro b h t ht eq
        obtain ⟨j,u,bb,_⟩:=valid b h
        obtain ⟨i,z,tt,_⟩:=valid t ht
        have same:(j,u)=(i,z):=by simpa [key,bb,tt] using eq
        cases same
        exact Option.some.inj ((recover bb).symm.trans (recover tt))
    have count:(Finset.Icc (i-1) (i+1)).card≤3:=by rw [Nat.card_Icc];omega
    simpa [slots] using size.trans (Finset.card_product .. ▸ Nat.mul_le_mul_right 4 count)

theorem isolated {c:Program X m l v f} {h:Core X l v f n d} (atNode:SweepGroups.major c h) (b):¬graph.Adj h b:=by
  intro e
  obtain ⟨x,i,k,j,u,eq,_⟩:=e.2
  cases h with
  | signal s=>cases s <;> first | contradiction | exact False.elim atNode
  | _=>exact False.elim atNode

theorem spines (x:X) (i j:ℕ) (close:Lax552819.RoutedPaths.near i j):
    line (.spine x (capPos (m:=m) (l:=l) i):Core X l v f n d) (.spine x (capPos (m:=m) (l:=l) j)):=by
  refine ⟨x,_,1,_,1,rfl,rfl,?_,?_⟩ <;> dsimp [capPos,RoutedPaths.near] at * <;> omega
theorem root (x:X):line (.hub x:Core X l v f n d) (.spine x (capPos (m:=m) 0)):=⟨x,0,0,0,1,rfl,by simp [spot,capPos],by decide,by decide⟩
theorem entry (a:Atom X l):line (.signal (.entry a):Core X l v f n d) (.spine a.1 (capPos (m:=m) (far a true))):=by
  have bd:far a true≤2*l:=by have h:=a.2.isLt;simp [far] <;> omega
  exact ⟨a.1,far a true,2,far a true,1,rfl,by simp [spot,capPos,Nat.min_eq_left bd],by omega,by omega⟩
theorem copy (a:Atom X l):line (.spine a.1 (capPos (m:=m) (far a false)):Core X l v f n d) (.signal (.copy a 0)):=by
  have bd:far a false≤2*l:=by have h:=a.2.isLt;simp [far] <;> omega
  exact ⟨a.1,far a false,1,far a false,3,by simp [spot,capPos,Nat.min_eq_left bd],rfl,by omega,by omega⟩

end Lax552819Proofs.CoreLine
