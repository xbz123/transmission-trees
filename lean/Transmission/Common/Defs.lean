/-
  Shared definitions for transmission problems on trees.

  * `sigma T v = ∑_x d(v,x)` (transmission), for any finite vertex type;
  * `IsPathLike T`: two vertices at distance `n − 1` (for a connected graph this means `T ≅ P_n`).
-/
import Mathlib

open Finset BigOperators SimpleGraph

namespace Transmission

variable {α : Type*} [Fintype α]

/-- Transmission `σ(v) = ∑_x d(v,x)`. -/
noncomputable def sigma (T : SimpleGraph α) (v : α) : ℤ :=
  ∑ x, (T.dist v x : ℤ)

/-- Two vertices at distance `n − 1`. -/
def IsPathLike (T : SimpleGraph α) : Prop :=
  ∃ u v, T.dist u v + 1 = Fintype.card α

end Transmission
