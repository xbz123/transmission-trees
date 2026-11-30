/-
  Path-like graphs (proof_variance_v2.md §0): if two vertices are at distance `n − 1`, the
  vertices of a shortest walk between them list the whole vertex set, and `d(e i, e j) = |i − j|`.
  Adapted from `TTI/PathChar.lean` (there on `Fin n`), here for any finite vertex type.
-/
import Transmission.Common.Defs

open Finset BigOperators SimpleGraph

namespace Transmission

variable {α : Type*} [Fintype α] {T : SimpleGraph α}

omit [Fintype α] in
lemma getVert_dist_le (hc : T.Connected) {u v : α} (p : T.Walk u v) {i : ℕ} :
    ∀ j, i ≤ j → j ≤ p.length → T.dist (p.getVert i) (p.getVert j) ≤ j - i := by
  intro j hij hj
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h1 := ih (by omega)
    have hadj := p.adj_getVert_succ (show j < p.length by omega)
    have h2 := hc.dist_triangle (u := p.getVert i) (v := p.getVert j) (w := p.getVert (j + 1))
    rw [dist_eq_one_iff_adj.mpr hadj] at h2
    omega

omit [Fintype α] in
/-- Along a shortest walk, the distance between two of its vertices is the index difference. -/
lemma geo_dist (hc : T.Connected) {u v : α} (p : T.Walk u v) (hp : p.length = T.dist u v)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    T.dist (p.getVert i) (p.getVert j) = j - i := by
  have h1 := getVert_dist_le hc p (i := 0) i (Nat.zero_le i) (by omega)
  have h2 := getVert_dist_le hc p (i := j) p.length hj le_rfl
  rw [p.getVert_zero] at h1
  rw [p.getVert_length] at h2
  have t1 := hc.dist_triangle (u := u) (v := p.getVert i) (w := v)
  have t2 := hc.dist_triangle (u := p.getVert i) (v := p.getVert j) (w := v)
  have := getVert_dist_le hc p (i := i) j hij hj
  omega

/-- A connected graph with two vertices at distance `N − 1 = |α| − 1` is a line:
an enumeration `e : Fin N ≃ α` with `d(e i, e j) = |i − j|`, starting at `u`. -/
theorem line_of_dist (hc : T.Connected) {u v : α} {N : ℕ} (hN : Fintype.card α = N)
    (hd : T.dist u v + 1 = N) :
    ∃ e : Fin N ≃ α, e ⟨0, by omega⟩ = u ∧ ∀ i j : Fin N, (T.dist (e i) (e j) : ℤ) = |(i : ℤ) - j| := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
  have hL : p.length + 1 = N := by omega
  let e : Fin N → α := fun i => p.getVert i.val
  have hdist : ∀ i j : Fin N, i.val ≤ j.val → T.dist (e i) (e j) = j.val - i.val := by
    intro i j hij
    exact geo_dist hc p hp hij (by omega)
  have hinj : Function.Injective e := by
    intro i j hij
    rcases le_total i.val j.val with h | h
    · have := hdist i j h
      rw [hij, SimpleGraph.dist_self] at this
      ext; omega
    · have := hdist j i h
      rw [hij, SimpleGraph.dist_self] at this
      ext; omega
  have hbij : Function.Bijective e := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp [hN]⟩
  refine ⟨Equiv.ofBijective e hbij, by simp [e, p.getVert_zero], ?_⟩
  intro i j
  simp only [Equiv.ofBijective_apply]
  rcases le_total i.val j.val with h | h
  · rw [hdist i j h, abs_of_nonpos (by omega)]; push_cast [h]; ring
  · rw [dist_comm, hdist j i h, abs_of_nonneg (by omega)]; push_cast [h]; ring

/-- `2 ∑_{x<m} |i − x|` in closed form (from `TTI/Path.lean`). -/
lemma two_sum_abs_range (i m : ℕ) :
    2 * ∑ x ∈ range m, |(i : ℤ) - x| =
      if m ≤ i then (m : ℤ) * (2 * i - m + 1)
      else (i : ℤ) * (i + 1) + ((m : ℤ) - 1 - i) * (m - i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    by_cases h1 : m + 1 ≤ i
    · rw [ite_eq_left (by omega : m ≤ i), ite_eq_left h1, abs_of_nonneg (by omega)]
      push_cast; ring
    · rw [ite_eq_right h1]
      by_cases h2 : m ≤ i
      · have : m = i := by omega
        subst this
        rw [ite_eq_left le_rfl, sub_self, abs_zero]
        push_cast
        ring
      · rw [ite_eq_right h2, abs_of_nonpos (by omega)]
        push_cast; ring

/-- `A m j = 2 ∑_{k<m} |j − k|` for `j < m`. -/
def A (m j : ℕ) : ℤ := (j : ℤ) * (j + 1) + ((m : ℤ) - 1 - j) * (m - j)

lemma two_sum_abs_lt {j m : ℕ} (h : j < m) : 2 * ∑ x ∈ range m, |(j : ℤ) - x| = A m j := by
  rw [two_sum_abs_range, ite_eq_right (by omega)]; rfl

end Transmission
