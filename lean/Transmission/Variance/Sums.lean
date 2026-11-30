/-
  Closed forms of the range sums used for the path (§0) and the spider (a, b, 1) (§8).
  `sg M x = σ_{P_M}(x) = (x(x+1) + (M−1−x)(M−x))/2`. The right-hand sides were generated with
  sympy (`tools/closed_forms_q.py`); each identity is proved here by induction on `t`.
-/
import Mathlib

open Finset BigOperators

namespace Transmission

/-- `σ` of the vertex at position `x` of the path `P_M`. -/
def sg (M x : ℚ) : ℚ := (x * (x + 1) + (M - 1 - x) * (M - x)) / 2

lemma sum_sg (M : ℚ) (t : ℕ) :
    ∑ j ∈ range t, sg M j = M^2*t/2 - M*t^2/2 + t^3/3 - t/3 := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, ih]; simp only [sg]; push_cast; ring

lemma sum_sg2 (M : ℚ) (t : ℕ) :
    ∑ j ∈ range t, sg M j ^ 2 = M^4*t/4 - M^3*t^2/2 + 2*M^2*t^3/3 - 5*M^2*t/12 - M*t^4/2
      + M*t^2/2 + t^5/5 - t^3/3 + 2*t/15 := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, ih]; simp only [sg]; push_cast; ring

/-- Spider, positions left of the attachment point `i`: `σ = sg m j + 1 + (i − j)`. -/
lemma sum_L1 (m i : ℚ) (t : ℕ) :
    ∑ j ∈ range t, (sg m j + 1 + (i - j)) =
      i*t + m^2*t/2 - m*t^2/2 + t^3/3 - t^2/2 + 7*t/6 := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, ih]; simp only [sg]; push_cast; ring

lemma sum_L2 (m i : ℚ) (t : ℕ) :
    ∑ j ∈ range t, (sg m j + 1 + (i - j)) ^ 2 =
      i^2*t + i*m^2*t - i*m*t^2 + 2*i*t^3/3 - i*t^2 + 7*i*t/3 + m^4*t/4 - m^3*t^2/2
      + 2*m^2*t^3/3 - m^2*t^2/2 + 13*m^2*t/12 - m*t^4/2 + 2*m*t^3/3 - m*t^2 - m*t/6
      + t^5/5 - t^4/2 + t^3 - t^2 + 13*t/10 := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, ih]; simp only [sg]; push_cast; ring

/-- Spider, positions `i + j` right of the attachment point: `σ = sg m (i+j) + 1 + j`. -/
lemma sum_R1 (m i : ℚ) (t : ℕ) :
    ∑ j ∈ range t, (sg m (i + j) + 1 + j) =
      i^2*t - i*m*t + i*t^2 + m^2*t/2 - m*t^2/2 + t^3/3 + t^2/2 + t/6 := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, ih]; simp only [sg]; push_cast; ring

lemma sum_R2 (m i : ℚ) (t : ℕ) :
    ∑ j ∈ range t, (sg m (i + j) + 1 + j) ^ 2 =
      i^4*t - 2*i^3*m*t + 2*i^3*t^2 + 2*i^2*m^2*t - 3*i^2*m*t^2 + 2*i^2*t^3 + i^2*t^2
      - i*m^3*t + 2*i*m^2*t^2 - 2*i*m*t^3 - i*m*t^2 + i*t^4 + 4*i*t^3/3 - i*t/3 + m^4*t/4
      - m^3*t^2/2 + 2*m^2*t^3/3 + m^2*t^2/2 + m^2*t/12 - m*t^4/2 - 2*m*t^3/3 + m*t/6
      + t^5/5 + t^4/2 + t^3/3 - t/30 := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, ih]; simp only [sg]; push_cast; ring

end Transmission
