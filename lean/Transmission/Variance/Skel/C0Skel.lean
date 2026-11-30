/-
  The criterion (C0) on skeletons with integer edge lengths (variance proof v2, §2–§7).

  A skeleton: every non-root node has `0` or `≥ 2` children (`IsSkelL`); edge lengths `x e ≥ 1`.
  Deleting a leaf `z` of the subdivided tree = decreasing the length of its leaf edge by one.

  The statements `C0_skel`, `C0_skel_bi` are in `Skel/C0Proof.lean`.
-/
import Transmission.Variance.Skel.Reduce

namespace Transmission

open WT


variable {E : Type*} [DecidableEq E]

/-- `900 Δ_n = 5 (P180(n) − P180(n − 1))`. -/
def D900 {A : Type*} [CommRing A] (n : A) : A :=
  5 * (n ^ 2 * (n - 2) * (n - 1) * (n + 1) * (n + 2) -
    (n - 1) ^ 2 * (n - 3) * (n - 2) * n * (n + 1))

/-- Lengths as rationals. -/
def lenQ (x : E → ℕ) : E → ℚ := fun e => (x e : ℚ)

/-- Lengths with the edge `z` shortened by one. -/
def lenDec (x : E → ℕ) (z : E) : E → ℚ := fun e => if e = z then (x e : ℚ) - 1 else (x e : ℚ)

end Transmission
