import Lax552819Proofs.ListCircuit

namespace Lax552819Proofs.ListCode
open Finset Lax552819Proofs.Monotone Lax552819.GridCircuit Lax552819.MCP

def gateCount (n m q Q : ℕ) : ℕ :=
   (1+
   (1+
   (((n+1)*(Q*(Q*(2*(q*q)))))+
   ((n*(Q*(Q*(2*(q*q)))))+
   ((n*(Q*(Q*(q*q))))+
   ((n*(Q*(Q*q)))+
   ((n*(Q*Q))+
   ((Q*(Q*m))+
   ((Q*Q)+
   (Q+
   1))))))))))

def wireCount (n m q Q : ℕ) : ℕ :=
   ((n*(q*q))+
   ((n*(q*q))+
   (((n+1)*(Q*(Q*(2*(q*(q*2))))))+
   ((n*(Q*(Q*(2*(q*(q*2))))))+
   ((n*(Q*(Q*(q*(q*2)))))+
   ((n*(Q*(Q*(q*q))))+
   ((n*(Q*(Q*q)))+
   ((Q*(Q*(m*3)))+
   ((Q*(Q*m))+
   ((Q*Q)+
   Q))))))))))

theorem total (n m q Q : ℕ) :
    n*q*q + gateCount n m q Q + wireCount n m q Q =
    3*n*q^2 + 3 + 6*Q^2*q^2 + 16*n*Q^2*q^2 + 2*n*Q^2*q + n*Q^2 +
      5*m*Q^2 + 2*Q^2 + 2*Q := by
  unfold gateCount wireCount
  ring

theorem size_aux (n m q Q : ℕ) (hq : 0 < q) (hQ : 0 < Q) :
    n*q*q + gateCount n m q Q + wireCount n m q Q ≤ 40*(n+m+1)*Q^2*q^2 := by
  rw [total]
  rcases q with _ | q
  · omega
  rcases Q with _ | Q
  · omega
  ring_nf
  omega

variable {n m q Q : ℕ} [Fact q.Prime] [Fact Q.Prime] (F : Formula n m)
  (hn : 0 < n) (hm : 0 < m)

theorem size_bound :
    (circuit F hn hm q Q).size ≤ 40*(n+m+1)*Q^2*q^2 :=
  size_aux n m q Q (Nat.pos_of_ne_zero (NeZero.ne _)) (Nat.pos_of_ne_zero (NeZero.ne _))

end Lax552819Proofs.ListCode
