/-
  Distances in `pathGraph n` (copied from `TTI/Path.lean` of the TTI repository).
-/
import Mathlib

open Finset BigOperators

namespace Transmission

variable {n : ℕ}

/-- Distance in the path: `d(i, j) = |i - j|`. -/
theorem pathGraph_dist (i j : Fin n) :
    ((SimpleGraph.pathGraph n).dist i j : ℤ) = |(i : ℤ) - j| := by
  -- every walk moves the index by one per step
  have hlow : ∀ (u v : Fin n) (w : (SimpleGraph.pathGraph n).Walk u v),
      |(u : ℤ) - v| ≤ w.length := by
    intro u v w
    induction w with
    | nil => simp
    | cons h p ih =>
      rw [SimpleGraph.pathGraph_adj] at h
      rw [SimpleGraph.Walk.length_cons]
      push_cast
      rw [abs_le] at ih ⊢
      constructor <;> omega
  -- the monotone walk realises the bound
  have hup : ∀ (m : ℕ) (u v : Fin n), v.val = u.val + m →
      ∃ w : (SimpleGraph.pathGraph n).Walk u v, w.length = m := by
    intro m
    induction m with
    | zero =>
      intro u v huv
      have : u = v := Fin.ext (by omega)
      subst this
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ m ih =>
      intro u v huv
      obtain ⟨w, hw⟩ := ih u ⟨u.val + m, by omega⟩ rfl
      have hadj : (SimpleGraph.pathGraph n).Adj ⟨u.val + m, by omega⟩ v := by
        rw [SimpleGraph.pathGraph_adj]; left; simp; omega
      exact ⟨w.concat hadj, by rw [SimpleGraph.Walk.length_concat, hw]⟩
  have hconn : (SimpleGraph.pathGraph n).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by have := i.pos; omega)
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist i j
  have h1 := hlow i j p
  rw [hp] at h1
  rcases le_total i.val j.val with h | h
  · obtain ⟨q, hq⟩ := hup (j.val - i.val) i j (by omega)
    have h2 := SimpleGraph.dist_le q
    rw [hq] at h2
    have h2' : ((SimpleGraph.pathGraph n).dist i j : ℤ) ≤ ((j.val - i.val : ℕ) : ℤ) := by
      exact_mod_cast h2
    rcases abs_cases ((i : ℤ) - j) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] at h1 ⊢ <;> omega
  · obtain ⟨q, hq⟩ := hup (i.val - j.val) j i (by omega)
    have h2 := SimpleGraph.dist_le q
    rw [hq, SimpleGraph.dist_comm] at h2
    have h2' : ((SimpleGraph.pathGraph n).dist i j : ℤ) ≤ ((i.val - j.val : ℕ) : ℤ) := by
      exact_mod_cast h2
    rcases abs_cases ((i : ℤ) - j) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] at h1 ⊢ <;> omega

end Transmission
