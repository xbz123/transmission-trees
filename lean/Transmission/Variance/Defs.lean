/-
  Definitions for the variance theorem (variance proof v2, §0).

  * `V T = n ∑ σ² − (∑ σ)²`, which equals `∑_{u<v} (σ_u − σ_v)²` (`V_eq_sum_pairs`);
  * `P180 n = 180 · V(P_n) = n²(n−2)(n−1)(n+1)(n+2)`.
-/
import Transmission.Common.Defs

open Finset BigOperators SimpleGraph

namespace Transmission

variable {α : Type*} [Fintype α]

/-- `V(T) = n ∑ σ² − (∑ σ)²`; equal to `∑_{u<v} (σ_u − σ_v)²`, see `V_eq_sum_pairs`. -/
noncomputable def V (T : SimpleGraph α) : ℤ :=
  (Fintype.card α : ℤ) * ∑ v, sigma T v ^ 2 - (∑ v, sigma T v) ^ 2

/-- `180 · V(P_n) = n²(n−2)(n−1)(n+1)(n+2)`. -/
def P180 (n : ℕ) : ℤ := (n : ℤ) ^ 2 * (n - 2) * (n - 1) * (n + 1) * (n + 2)

/-- `∑_u ∑_v (f u − f v)² = 2 (n ∑ f² − (∑ f)²)`. -/
lemma sum_sq_diff (f : α → ℤ) :
    ∑ u, ∑ v, (f u - f v) ^ 2 =
      2 * ((Fintype.card α : ℤ) * ∑ v, f v ^ 2 - (∑ v, f v) ^ 2) := by
  have h : ∀ u v, (f u - f v) ^ 2 = f u ^ 2 + f v ^ 2 - 2 * (f u * f v) := fun u v => by ring
  simp_rw [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ,
    nsmul_eq_mul]
  rw [← Finset.mul_sum]
  ring

/-- On `Fin n`, `V` is the sum over unordered pairs. -/
theorem V_eq_sum_pairs {n : ℕ} (T : SimpleGraph (Fin n)) :
    V T = ∑ u, ∑ v ∈ Ioi u, (sigma T u - sigma T v) ^ 2 := by
  set f := sigma T
  have hsplit : ∀ u, ∑ v, (f u - f v) ^ 2 =
      ∑ v ∈ Iio u, (f u - f v) ^ 2 + ∑ v ∈ Ioi u, (f u - f v) ^ 2 := by
    intro u
    rw [← sum_filter_add_sum_filter_not univ (fun v => v < u)]
    congr 1
    · congr 1; ext v; simp
    · rw [← sum_filter_add_sum_filter_not _ (fun v => u < v)]
      have h1 : (filter (fun v => u < v) (filter (fun v => ¬v < u) univ)) = Ioi u := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_Ioi]; constructor
        · exact fun h => h.2
        · exact fun h => ⟨not_lt.mpr h.le, h⟩
      have h2 : ∑ v ∈ filter (fun v => ¬u < v) (filter (fun v => ¬v < u) univ),
          (f u - f v) ^ 2 = 0 := by
        apply sum_eq_zero
        intro v hv
        simp only [mem_filter, mem_univ, true_and, not_lt] at hv
        have : v = u := le_antisymm hv.2 hv.1
        simp [this]
      rw [h1, h2, add_zero]
  have hswap : ∑ u, ∑ v ∈ Iio u, (f u - f v) ^ 2 = ∑ u, ∑ v ∈ Ioi u, (f u - f v) ^ 2 := by
    rw [sum_sigma', sum_sigma']
    refine sum_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [mem_sigma, mem_univ, mem_Iio, mem_Ioi, true_and, implies_true]
    · exact fun p hp => hp
    · exact fun p hp => hp
    · intro p _; ring
  have := sum_sq_diff f
  simp_rw [hsplit, sum_add_distrib, hswap] at this
  unfold V
  simp only [Fintype.card_fin] at this ⊢
  linarith

end Transmission
