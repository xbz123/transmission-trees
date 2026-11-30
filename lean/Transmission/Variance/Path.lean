/-
  The value on the path (variance proof v2, §0): if `T` is a line `e : Fin N ≃ α` with
  `d(e i, e j) = |i − j|`, then `180 · V(T) = N²(N−2)(N−1)(N+1)(N+2)`.
-/
import Transmission.Common.Line
import Transmission.Variance.Defs
import Transmission.Variance.Sums

open Finset BigOperators SimpleGraph

namespace Transmission

variable {α : Type*} [Fintype α] {T : SimpleGraph α}

/-- `∑_{x<m} |j − x| = sg m j` for `j < m`, over `ℚ`. -/
lemma sum_abs_eq_sg {j m : ℕ} (h : j < m) :
    ∑ x ∈ range m, (|(j : ℤ) - x| : ℚ) = sg m j := by
  have h2 := two_sum_abs_lt h
  have : (2 * ∑ x ∈ range m, |(j : ℤ) - x| : ℚ) = (A m j : ℚ) := by exact_mod_cast h2
  simp only [A, sg] at this ⊢
  push_cast at this ⊢
  linarith

/-- `∑_{k<N} |i − k| = sg N i`, summed over `Fin N`. -/
lemma sum_fin_abs {N : ℕ} (i : Fin N) :
    ∑ k : Fin N, |((i : ℕ) : ℚ) - ((k : ℕ) : ℚ)| = sg N (i : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => |((i : ℕ) : ℚ) - (k : ℚ)|) N]
  have h := sum_abs_eq_sg (m := N) i.2
  push_cast at h
  exact h

/-- `σ` along a line. -/
lemma sigma_line {N : ℕ} (e : Fin N ≃ α)
    (hd : ∀ i j : Fin N, (T.dist (e i) (e j) : ℤ) = |(i : ℤ) - j|) (i : Fin N) :
    (sigma T (e i) : ℚ) = sg N (i : ℕ) := by
  unfold sigma
  rw [← e.sum_comp]
  push_cast
  have : ∀ j : Fin N, ((T.dist (e i) (e j) : ℤ) : ℚ) = ((|((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| : ℤ) : ℚ) :=
    fun j => by rw [hd i j]
  push_cast at this
  simp_rw [this]
  rw [Fin.sum_univ_eq_sum_range (fun j => |((i : ℕ) : ℚ) - (j : ℚ)|) N]
  have h := sum_abs_eq_sg (m := N) i.2
  push_cast at h
  exact h

/-- `180 · V(line on N vertices) = N²(N−2)(N−1)(N+1)(N+2)`. -/
theorem V_line {N : ℕ} (hN : Fintype.card α = N) (e : Fin N ≃ α)
    (hd : ∀ i j : Fin N, (T.dist (e i) (e j) : ℤ) = |(i : ℤ) - j|) :
    180 * V T = P180 N := by
  have hV : (V T : ℚ) = N * ∑ j ∈ range N, sg N j ^ 2 - (∑ j ∈ range N, sg N j) ^ 2 := by
    unfold V
    push_cast
    rw [hN, ← e.sum_comp (fun x => (sigma T x : ℚ) ^ 2), ← e.sum_comp (fun x => (sigma T x : ℚ))]
    simp_rw [sigma_line e hd]
    rw [Fin.sum_univ_eq_sum_range (fun j => sg N j ^ 2) N,
      Fin.sum_univ_eq_sum_range (fun j => sg N j) N]
  rw [sum_sg, sum_sg2] at hV
  have : ((180 * V T : ℤ) : ℚ) = (P180 N : ℚ) := by
    push_cast
    rw [hV]
    unfold P180
    push_cast
    ring
  exact_mod_cast this

end Transmission
