import Transmission.Variance.Skel.Trunc
import Transmission.Variance.Skel.Pendant
open Transmission WT

/-- plane forests with `n` edges labelled `s, s+1, …` in preorder -/
def forests (n s : ℕ) : List (List (ℕ × WT ℕ)) :=
  match n with
  | 0 => [[]]
  | n + 1 => (List.range (n + 1)).attach.flatMap fun ⟨a, ha⟩ =>
      have : a < n + 1 := List.mem_range.mp ha
      (forests a (s + 1)).flatMap fun f1 =>
        (forests (n - a) (s + 1 + a)).map fun f2 => (s, node f1) :: f2
termination_by n
decreasing_by all_goals omega

def bx : List ℕ := [1,1,1,1,1]
def lab : ℕ → Bx bx := fun e => if h : e < 5 then Bx.var bx ⟨e, h⟩ else 0
def allOnes : Fin bx.length → ℕ := fun _ => 1

def Dsum (T : WT ℕ) : ℤ :=
  ((none :: (List.range 5).map some).map fun o =>
    Bx.read bx allOnes (V900 lab T - V900 (labO lab (-1)) (pendO o T))).sum

-- the sum over nodes: a cheap invariant to check, just to force the computation
def test : Bool := ((forests 5 0).map fun f => Dsum (node f)).length == 42 &&
  ((forests 5 0).map fun f => Dsum (node f)).all fun v => v % 1 == 0

set_option profiler true in
theorem t : test = true := by native_decide
#eval ((forests 5 0).map fun f => Dsum (node f)).take 10
