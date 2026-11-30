/-
  Generators for the finite checks (no Mathlib, so that they can be precompiled).
  * `forestsF f s n`: the plane forests with `n` edges labelled `s, …, s + n − 1` in preorder
    (fuel `f ≥ n`); `trees k`: the rooted plane trees with edges `0, …, k − 1` in preorder.
  * `pcomps k d`: the lists of `k` positive integers with sum `d`.
  Completeness is proved in `Transmission/Variance/Skel/DegCheck.lean`.
-/
import CheckerCore.WT

namespace Transmission
namespace WT

/-- Plane forests with `n` edges labelled `s, …, s + n − 1` in preorder (fuel `f`). -/
def forestsF : Nat → Nat → Nat → List (List (Nat × WT Nat))
  | _, _, 0 => [[]]
  | 0, _, _ + 1 => []
  | f + 1, s, n + 1 => (List.range (n + 1)).flatMap fun i =>
      (forestsF f (s + 1) i).flatMap fun d =>
        (forestsF f (s + 1 + i) (n - i)).map fun cs => (s, node d) :: cs

/-- Rooted plane trees with edges `0, …, k − 1` in preorder. -/
def trees (k : Nat) : List (WT Nat) := (forestsF k 0 k).map node

end WT

/-- Lists of `k` positive integers with sum `d`. -/
def pcomps : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | k + 1, d => (List.range d).flatMap fun a => (pcomps k (d - (a + 1))).map ((a + 1) :: ·)

end Transmission
