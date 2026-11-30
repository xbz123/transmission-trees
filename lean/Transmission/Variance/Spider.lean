/-
  Strictness base case (variance proof v2, §8): if deleting the leaf `z` leaves a path but `T`
  itself is not a path, then `T` is the spider with legs `(a, b, 1)`, `a, b ≥ 1`, and
    180 (V(P_n) − V(T)) = 60 a b [(a+b)(a−b)² + a² + b² + 6ab + 4] > 0.
-/
import Transmission.Common.Leaf
import Transmission.Variance.Path

open Finset BigOperators SimpleGraph

namespace Transmission

variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α} [DecidableRel T.Adj]

theorem spider_lt (hT : T.IsTree) {z : α} (hz : T.degree z = 1)
    (hp : IsPathLike (del T z)) (hnp : ¬ IsPathLike T) :
    180 * V T < P180 (Fintype.card α) := by
  obtain ⟨w, hzw, hu⟩ := leaf_nbr hz
  set m := Fintype.card ↥({z}ᶜ : Set α) with hm
  have hN : Fintype.card α = m + 1 := by
    have h1 := card_del z
    have h2 : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨z⟩
    omega
  obtain ⟨u, v, huv⟩ := hp
  obtain ⟨e, -, he⟩ := line_of_dist (del_connected hT hz) rfl huv
  have hdT : ∀ i j : Fin m, (T.dist (e i) (e j) : ℤ) = |(i : ℤ) - j| := by
    intro i j; rw [← he i j, del_dist hT hz]
  have hwz : w ∈ ({z}ᶜ : Set α) := fun h => hzw.ne (Set.mem_singleton_iff.mp h).symm
  set i0 := e.symm ⟨w, hwz⟩ with hi0
  have hw : ((e i0 : ↥({z}ᶜ : Set α)) : α) = w := by simp [i0]
  have hzd : ∀ j : Fin m, (T.dist z (e j) : ℤ) = 1 + |(i0 : ℤ) - j| := by
    intro j
    rw [leaf_dist hT hzw hu (e j).2, ← hw]
    push_cast
    rw [hdT]
    ring
  have hzR : ∀ j : Fin m, (i0 : ℕ) ≤ j → T.dist z (e j) = 1 + ((j : ℕ) - i0) := by
    intro j hj
    have := hzd j
    rw [abs_of_nonpos (by omega)] at this
    omega
  have hzL : ∀ j : Fin m, (j : ℕ) ≤ i0 → T.dist z (e j) = 1 + ((i0 : ℕ) - j) := by
    intro j hj
    have := hzd j
    rw [abs_of_nonneg (by omega)] at this
    omega
  -- `T` is not a path, so the attachment point is not an end of the path
  have hlo : 1 ≤ (i0 : ℕ) := by
    by_contra h
    apply hnp
    refine ⟨z, e ⟨m - 1, by omega⟩, ?_⟩
    have hv : ((⟨m - 1, by omega⟩ : Fin m) : ℕ) = m - 1 := rfl
    have := hzR ⟨m - 1, by omega⟩ (by rw [hv]; omega)
    rw [hN, this, hv]
    omega
  have hhi : (i0 : ℕ) + 2 ≤ m := by
    by_contra h
    apply hnp
    refine ⟨z, e ⟨0, by omega⟩, ?_⟩
    have hv : ((⟨0, by omega⟩ : Fin m) : ℕ) = 0 := rfl
    have := hzL ⟨0, by omega⟩ (by rw [hv]; omega)
    rw [hN, this, hv]
    have := i0.2
    omega
  -- transmissions
  have hzq : ∀ k : Fin m, ((T.dist z (e k) : ℕ) : ℚ) = 1 + |((i0 : ℕ) : ℚ) - ((k : ℕ) : ℚ)| := by
    intro k
    have := congrArg (Int.cast (R := ℚ)) (hzd k)
    push_cast at this
    exact this
  have hdq : ∀ j k : Fin m, ((T.dist (e j) (e k) : ℕ) : ℚ) = |((j : ℕ) : ℚ) - ((k : ℕ) : ℚ)| := by
    intro j k
    have := congrArg (Int.cast (R := ℚ)) (hdT j k)
    push_cast at this
    exact this
  have hsig : ∀ j : Fin m,
      (sigma T (e j) : ℚ) = 1 + |((i0 : ℕ) : ℚ) - ((j : ℕ) : ℚ)| + sg m (j : ℕ) := by
    intro j
    unfold sigma
    rw [sum_split_del z, ← e.sum_comp]
    push_cast
    rw [SimpleGraph.dist_comm, hzq j]
    simp_rw [hdq j]
    rw [sum_fin_abs j]
  have hsigz : (sigma T z : ℚ) = m + sg m (i0 : ℕ) := by
    unfold sigma
    rw [sum_split_del z, ← e.sum_comp]
    push_cast
    simp_rw [SimpleGraph.dist_self, hzq]
    rw [sum_add_distrib, sum_fin_abs i0, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_zero, zero_add]
  have hV : (V T : ℚ) = (m + 1) * ((sigma T z : ℚ) ^ 2 + ∑ k : Fin m, (sigma T (e k) : ℚ) ^ 2)
      - ((sigma T z : ℚ) + ∑ k : Fin m, (sigma T (e k) : ℚ)) ^ 2 := by
    unfold V
    push_cast
    rw [hN, sum_split_del z (fun x => (sigma T x : ℚ) ^ 2), sum_split_del z (fun x => (sigma T x : ℚ)),
      ← e.sum_comp (fun y => (sigma T y : ℚ) ^ 2), ← e.sum_comp (fun y => (sigma T y : ℚ))]
    push_cast
    ring
  simp_rw [hsig] at hV
  rw [hsigz] at hV
  rw [Fin.sum_univ_eq_sum_range
      (fun k => (1 + |((i0 : ℕ) : ℚ) - (k : ℚ)| + sg m (k : ℚ)) ^ 2) m,
    Fin.sum_univ_eq_sum_range (fun k => 1 + |((i0 : ℕ) : ℚ) - (k : ℚ)| + sg m (k : ℚ)) m] at hV
  -- split the positions at the attachment point `a = i0`; right part has `b + 1` positions
  set M : ℚ := (m : ℚ) with hM
  set a : ℕ := (i0 : ℕ) with ha
  obtain ⟨b, hb, hb1⟩ : ∃ b, m = a + (b + 1) ∧ 1 ≤ b := ⟨m - 1 - a, by omega, by omega⟩
  have hpt : ∀ k ∈ range a, 1 + |(a : ℚ) - (k : ℚ)| + sg M (k : ℚ) = sg M k + 1 + ((a : ℚ) - k) := by
    intro k hk
    rw [mem_range] at hk
    have : (k : ℚ) ≤ a := by exact_mod_cast hk.le
    rw [abs_of_nonneg (by linarith)]
    ring
  have hqt : ∀ k : ℕ, 1 + |(a : ℚ) - ((a + k : ℕ) : ℚ)| + sg M ((a + k : ℕ) : ℚ) =
      sg M (a + k) + 1 + k := by
    intro k
    push_cast
    rw [show (a : ℚ) - (a + k) = -k by ring, abs_neg, abs_of_nonneg (by positivity)]
    ring
  have hL1 : ∑ k ∈ range a, (1 + |(a : ℚ) - (k : ℚ)| + sg M (k : ℚ)) =
      ∑ k ∈ range a, (sg M k + 1 + ((a : ℚ) - k)) := sum_congr rfl hpt
  have hL2 : ∑ k ∈ range a, (1 + |(a : ℚ) - (k : ℚ)| + sg M (k : ℚ)) ^ 2 =
      ∑ k ∈ range a, (sg M k + 1 + ((a : ℚ) - k)) ^ 2 :=
    sum_congr rfl (fun k hk => by rw [hpt k hk])
  have hR1 : ∑ k ∈ range (b + 1), (1 + |(a : ℚ) - ((a + k : ℕ) : ℚ)| + sg M ((a + k : ℕ) : ℚ)) =
      ∑ k ∈ range (b + 1), (sg M (a + k) + 1 + k) := sum_congr rfl (fun k _ => hqt k)
  have hR2 : ∑ k ∈ range (b + 1),
      (1 + |(a : ℚ) - ((a + k : ℕ) : ℚ)| + sg M ((a + k : ℕ) : ℚ)) ^ 2 =
      ∑ k ∈ range (b + 1), (sg M (a + k) + 1 + k) ^ 2 :=
    sum_congr rfl (fun k _ => by rw [hqt k])
  rw [hb, sum_range_add (fun k => (1 + |(a : ℚ) - (k : ℚ)| + sg M (k : ℚ)) ^ 2),
    sum_range_add (fun k => 1 + |(a : ℚ) - (k : ℚ)| + sg M (k : ℚ))] at hV
  rw [hL1, hL2, hR1, hR2, sum_L1, sum_L2, sum_R1, sum_R2] at hV
  have hM' : M = a + b + 1 := by rw [hM, hb]; push_cast; ring
  rw [hM'] at hV
  simp only [sg] at hV
  have key : ((180 * V T : ℤ) : ℚ) = (P180 (m + 1) : ℚ) - 60 * a * b *
      ((a + b) * (a - b) ^ 2 + a ^ 2 + b ^ 2 + 6 * a * b + 4 : ℚ) := by
    push_cast
    rw [hV]
    unfold P180
    rw [hb]
    push_cast
    ring
  have hpos : (0 : ℚ) < 60 * a * b * ((a + b) * (a - b) ^ 2 + a ^ 2 + b ^ 2 + 6 * a * b + 4) := by
    have h1 : (1 : ℚ) ≤ a := by exact_mod_cast hlo
    have h2 : (1 : ℚ) ≤ b := by exact_mod_cast hb1
    have : (0 : ℚ) ≤ (a + b) * (a - b) ^ 2 := by positivity
    have : (0 : ℚ) < a ^ 2 + b ^ 2 + 6 * a * b + 4 := by positivity
    positivity
  rw [hN]
  have : ((180 * V T : ℤ) : ℚ) < (P180 (m + 1) : ℚ) := by rw [key]; linarith
  exact_mod_cast this

end Transmission
