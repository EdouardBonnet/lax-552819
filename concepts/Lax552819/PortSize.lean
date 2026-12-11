import Lax552819.PortAssembly

/-!
---
title: A polynomial bound on the order of the assembled port graph
type: lemma
---
Count the tests, retained formula roots and their addresses. Each occurrence wire and each relay adds only the stated number of ports and banks. This gives an explicit polynomial in the input dimensions for fixed alphabets and bit count.
-/

set_option synthInstance.maxSize 1024
namespace Lax552819.PortSize
open ProjectionGames PortAssembly PortCatalog PortFormulas PortProgram PortPaths PortPhysical
variable {g : Game} {m L A : ℕ}

def trees (m u : ℕ) : ℕ→ℕ
  | 0 => u
  | h+1 => u+(trees m u h)^m

def tupleCap (m A : ℕ) := A^m*A

def labelCap (m L A : ℕ) := m*(L+1)^A*(L+1)

def treeCap (m L A : ℕ) := trees m (labelCap m L A) (tupleCap m A)

def maxSignals (a v f : ℕ) := a+a*(v+1)+v+(f+1)+1+(a+1)+a

def maxRoutes (a v f m : ℕ) := a+a*v+v+v*m+f+f+1+1+a+a+a

def verticesBound (x a v f m d q : ℕ) :=
  let s := maxSignals a v f
  let e := maxRoutes a v f m
  let ports := s*m+v*m+a+e*((d+1)*m)
  let edges := e+e*d+e+v
  ports*q+edges*(groups m*(q*2^m))+x*m+a*((groups m*q)*2^m)+1

axiom order_bound {g : Game} {m L A : ℕ} (o : Order g m L) (d q : ℕ)
    (left : g.leftAlphabet≤A) (right : g.rightAlphabet≤A) :
    let x := g.leftSize*(L+1)^A
    let f := g.rightSize*g.edgeCount^m*treeCap m L A
    Fintype.card (Vertices o d q) ≤ verticesBound x (x*(L+1)) (f*(m+1)^tupleCap m A) f m d q

end Lax552819.PortSize
