import Transmission.Variance.Skel.Trunc
import Transmission.Variance.Skel.Pendant
open Transmission WT

-- path of 5 edges 0-1-2-3-4 hanging from the root, and a star with 5 edges
def path5 : WT (Fin 5) := node [(0, node [(1, node [(2, node [(3, node [(4, node [])])])])])]
def star5 : WT (Fin 5) := node [(0, node []), (1, node []), (2, node []), (3, node []), (4, node [])]
def bx : List ℕ := [1,1,1,1,1]
def lab : Fin 5 → Bx bx := Bx.var bx
def allOnes : Fin bx.length → ℕ := fun _ => 1

def Dcoef (T : WT (Fin 5)) (o : Option (Fin 5)) : ℤ :=
  Bx.read bx allOnes (V900 lab T - V900 (labO lab (-1)) (pendO o T))

#eval (none :: (List.finRange 5).map some).map fun o => Dcoef star5 o
#eval (none :: (List.finRange 5).map some).map fun o => Dcoef path5 o
#eval Bx.read bx allOnes (V900 lab path5)
