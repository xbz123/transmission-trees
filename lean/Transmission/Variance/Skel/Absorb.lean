/-
  Local absorption of the quartic part (variance proof v2, Lemma 6.1), for an arbitrary
  polynomial `G` in the pair variables with only quartic and quintic monomials.

  If `y ≥ 0` and, for every quartic monomial `y^b` with a negative coefficient, a weighted sum
  `Σ_q w(b, q) y_q` is at least `1`, then `G(y) ≥ G'(y)` where `G'` replaces `G_b y^b` by
  `min(G_b, 0) y^b Σ_q w(b, q) y_q`.  `G'` is quintic with the coefficients
    `H_c = G_c + Σ_{q ∈ supp c} min(G_{c − q}, 0) · w(c − q, q)`,
  so `H_c ≥ 0` for all quintic `c` gives `G(y) ≥ 0`.
-/
import Mathlib

namespace Transmission

open MvPolynomial Finsupp

variable {Q : Type*} [DecidableEq Q]

lemma add_single_eq_iff (b c : Q →₀ ℕ) (q : Q) :
    b + single q 1 = c ↔ 1 ≤ c q ∧ b = c - single q 1 := by
  constructor
  · rintro rfl
    exact ⟨by simp, by rw [add_tsub_cancel_right]⟩
  · rintro ⟨h, rfl⟩
    exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)

lemma degree_sub_single {c : Q →₀ ℕ} {q : Q} (h : 1 ≤ c q) :
    degree (c - single q 1) + 1 = degree c := by
  conv_rhs => rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)]
  rw [map_add, degree_single]

lemma eval_monomial_one (y : Q → ℚ) (c : Q →₀ ℕ) (a : ℚ) :
    eval y (monomial c a) = a * eval y (monomial c 1) := by
  rw [eval_monomial, eval_monomial, one_mul]

lemma eval_monomial_nonneg (y : Q → ℚ) (hy : ∀ q, 0 ≤ y q) (c : Q →₀ ℕ) :
    0 ≤ eval y (monomial c (1 : ℚ)) := by
  rw [eval_monomial, one_mul, Finsupp.prod]
  exact Finset.prod_nonneg fun i _ => pow_nonneg (hy i) _

lemma eval_eq_sum (y : Q → ℚ) (P : MvPolynomial Q ℚ) :
    eval y P = ∑ c ∈ P.support, P.coeff c * eval y (monomial c 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun c _ => eval_monomial_one y c _

lemma eval_nonneg_of_coeff (y : Q → ℚ) (hy : ∀ q, 0 ≤ y q) (P : MvPolynomial Q ℚ)
    (h : ∀ c, 0 ≤ P.coeff c) : 0 ≤ eval y P := by
  rw [eval_eq_sum]
  exact Finset.sum_nonneg fun c _ => mul_nonneg (h c) (eval_monomial_nonneg y hy c)

/-- **Absorption.** -/
theorem absorb (G : MvPolynomial Q ℚ) (y : Q → ℚ) (hy : ∀ q, 0 ≤ y q) (V : Finset Q)
    (w : (Q →₀ ℕ) → Q → ℚ)
    (hdeg : ∀ c ∈ G.support, degree c = 4 ∨ degree c = 5)
    (hV : ∀ c ∈ G.support, c.support ⊆ V)
    (hA : ∀ b ∈ G.support, degree b = 4 → G.coeff b < 0 → 1 ≤ ∑ q ∈ V, w b q * y q)
    (hH : ∀ c : Q →₀ ℕ, degree c = 5 → c.support ⊆ V →
      0 ≤ G.coeff c + ∑ q ∈ c.support, min (G.coeff (c - single q 1)) 0 * w (c - single q 1) q) :
    0 ≤ eval y G := by
  classical
  set S4 := G.support.filter fun c => degree c = 4 with hS4
  set S5 := G.support.filter fun c => degree c = 5 with hS5
  set G' : MvPolynomial Q ℚ := ∑ c ∈ S5, monomial c (G.coeff c) +
    ∑ b ∈ S4, ∑ q ∈ V, monomial (b + single q 1) (min (G.coeff b) 0 * w b q) with hG'
  -- step 1: `G'(y) ≤ G(y)`
  have hsplit : eval y G = ∑ c ∈ S5, G.coeff c * eval y (monomial c 1) +
      ∑ b ∈ S4, G.coeff b * eval y (monomial b 1) := by
    rw [eval_eq_sum, ← Finset.sum_filter_add_sum_filter_not G.support (fun c => degree c = 5)]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext c
    simp only [Finset.mem_filter, hS4]
    constructor
    · rintro ⟨hc, h⟩; exact ⟨hc, (hdeg c hc).resolve_right h⟩
    · rintro ⟨hc, h⟩; exact ⟨hc, by omega⟩
  have hG'eval : eval y G' = ∑ c ∈ S5, G.coeff c * eval y (monomial c 1) +
      ∑ b ∈ S4, min (G.coeff b) 0 * eval y (monomial b 1) * ∑ q ∈ V, w b q * y q := by
    rw [hG', map_add, map_sum, map_sum]
    congr 1
    · exact Finset.sum_congr rfl fun c _ => eval_monomial_one y c _
    · apply Finset.sum_congr rfl
      intro b _
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [monomial_add_single, pow_one, map_mul, eval_X, eval_monomial_one y b]
      ring
  have h1 : eval y G' ≤ eval y G := by
    rw [hsplit, hG'eval]
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro b hb
    have hm := eval_monomial_nonneg y hy b
    rcases lt_or_ge (G.coeff b) 0 with hneg | hpos
    · have hbA := hA b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2 hneg
      rw [min_eq_left hneg.le]
      have : G.coeff b * eval y (monomial b 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le hm
      nlinarith
    · rw [min_eq_right hpos, zero_mul, zero_mul]
      exact mul_nonneg hpos hm
  -- step 2: the coefficients of `G'`
  have hcoeff : ∀ c, G'.coeff c = (if c ∈ S5 then G.coeff c else 0) +
      ∑ q ∈ V, if 1 ≤ c q ∧ c - single q 1 ∈ S4 then
        min (G.coeff (c - single q 1)) 0 * w (c - single q 1) q else 0 := by
    intro c
    rw [hG', MvPolynomial.coeff_add, coeff_sum, coeff_sum]
    congr 1
    · simp only [coeff_monomial]
      rw [Finset.sum_ite_eq']
    · simp only [coeff_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      simp only [coeff_monomial, add_single_eq_iff]
      by_cases h1 : 1 ≤ c q
      · simp only [h1, true_and]
        rw [Finset.sum_ite_eq']
      · simp [h1]
  have h2 : 0 ≤ eval y G' := by
    apply eval_nonneg_of_coeff y hy
    intro c
    rw [hcoeff]
    by_cases h5 : degree c = 5
    · by_cases hsub : c.support ⊆ V
      · have e1 : (if c ∈ S5 then G.coeff c else 0) = G.coeff c := by
          split_ifs with h
          · rfl
          · have : c ∉ G.support := fun hc => h (Finset.mem_filter.mpr ⟨hc, h5⟩)
            rw [MvPolynomial.notMem_support_iff.mp this]
        have e2 : (∑ q ∈ V, if 1 ≤ c q ∧ c - single q 1 ∈ S4 then
            min (G.coeff (c - single q 1)) 0 * w (c - single q 1) q else 0) =
            ∑ q ∈ c.support, min (G.coeff (c - single q 1)) 0 * w (c - single q 1) q := by
          rw [← Finset.sum_subset hsub]
          · apply Finset.sum_congr rfl
            intro q hq
            have hq1 : 1 ≤ c q := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq)
            by_cases h4 : c - single q 1 ∈ S4
            · rw [if_pos ⟨hq1, h4⟩]
            · rw [if_neg (fun h => h4 h.2)]
              have hd := degree_sub_single hq1
              have hnot : c - single q 1 ∉ G.support :=
                fun hm => h4 (Finset.mem_filter.mpr ⟨hm, by omega⟩)
              rw [MvPolynomial.notMem_support_iff.mp hnot, min_self, zero_mul]
          · intro q _ hq
            rw [if_neg]
            rintro ⟨h, _⟩
            exact hq (Finsupp.mem_support_iff.mpr (by omega))
        rw [e1, e2]
        exact hH c h5 hsub
      · obtain ⟨r, hr, hrV⟩ := Finset.not_subset.mp hsub
        have e1 : c ∉ S5 := fun h => hsub (hV c (Finset.mem_filter.mp h).1)
        rw [if_neg e1, zero_add]
        apply le_of_eq
        symm
        apply Finset.sum_eq_zero
        intro q hq
        rw [if_neg]
        rintro ⟨_, h4⟩
        have hrq : r ≠ q := fun h => hrV (h ▸ hq)
        have : r ∈ (c - single q 1).support := by
          rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply,
            if_neg (Ne.symm hrq), tsub_zero]
          exact Finsupp.mem_support_iff.mp hr
        exact hrV (hV _ (Finset.mem_filter.mp h4).1 this)
    · have e1 : c ∉ S5 := fun h => h5 (Finset.mem_filter.mp h).2
      rw [if_neg e1, zero_add]
      apply le_of_eq
      symm
      apply Finset.sum_eq_zero
      intro q _
      rw [if_neg]
      rintro ⟨hq1, h4⟩
      have hd := degree_sub_single hq1
      have := (Finset.mem_filter.mp h4).2
      omega
  linarith

end Transmission
