/-
  Substituting pair coordinates (variance proof v2, §3 "y 展开").

  With pair variables `y_q`, `q = (q.1, q.2) ∈ V`, the edge lengths are
  `x_e = sig V e = Σ_q ([q.1 = e] + [q.2 = e]) y_q`, and `G = bind₁ (sig V) F`.
  * `coeff_bind`: `G_c = Σ_m F_m · N(c, m)` with `N(c, m) = coeff_c (Π_e x_e^{m_e})`.
  * `split_image`: `N(c, m) ≠ 0` only if `m` is a split image of `c`: every unit of a pair `q`
    goes to one of its ends, `m = img c a = Σ_q a_q 1_{q.1} + (c_q − a_q) 1_{q.2}`.
  * `coeff_sig_mul`: the recursion `N(c, m + 1_e) = Σ_{q ∋ e} N(c − 1_q, m)`.
-/
import Transmission.Variance.Skel.Absorb

namespace Transmission

open MvPolynomial Finsupp

variable {E : Type*} [DecidableEq E]

/-- Multiplicity of the edge `e` in the pair `q`. -/
def pw (e : E) (q : E × E) : ℚ := (if q.1 = e then 1 else 0) + (if q.2 = e then 1 else 0)

/-- The edge length in pair coordinates. -/
noncomputable def sig (V : Finset (E × E)) (e : E) : MvPolynomial (E × E) ℚ :=
  ∑ q ∈ V, C (pw e q) * X q

/-- `Π_e x_e^{m_e}` in pair coordinates. -/
noncomputable def sigPow (V : Finset (E × E)) (m : E →₀ ℕ) : MvPolynomial (E × E) ℚ :=
  m.prod fun e k => sig V e ^ k

variable (V : Finset (E × E))

lemma sigPow_zero : sigPow V 0 = 1 := by simp [sigPow]

lemma sigPow_add_single (m : E →₀ ℕ) (e : E) :
    sigPow V (m + single e 1) = sig V e * sigPow V m := by
  unfold sigPow
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), mul_comm]
  congr 1
  simp

/-- **The split recursion.** -/
lemma coeff_sig_mul (e : E) (c : E × E →₀ ℕ) (P : MvPolynomial (E × E) ℚ) :
    (sig V e * P).coeff c =
      ∑ q ∈ V, pw e q * (if q ∈ c.support then P.coeff (c - single q 1) else 0) := by
  unfold sig
  rw [Finset.sum_mul, coeff_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [mul_assoc, coeff_C_mul, coeff_X_mul']

/-- **The coefficient formula.** -/
theorem coeff_bind (F : MvPolynomial E ℚ) (c : E × E →₀ ℕ) :
    (aeval (sig V) F).coeff c = ∑ m ∈ F.support, F.coeff m * (sigPow V m).coeff c := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [aeval_monomial, MvPolynomial.algebraMap_eq, coeff_C_mul]
  rfl

lemma eval_aeval {σ τ : Type*} (s : σ → MvPolynomial τ ℚ) (F : MvPolynomial σ ℚ) (y : τ → ℚ) :
    eval y (aeval s F) = eval (fun e => eval y (s e)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-! ## Split images -/

/-- The split image: the units `a_q` of `q` go to `q.1`, the other `c_q − a_q` to `q.2`. -/
noncomputable def img (c a : E × E →₀ ℕ) : E →₀ ℕ :=
  mapDomain Prod.fst a + mapDomain Prod.snd (c - a)

lemma degree_mapDomain {α β : Type*} (f : α → β) (x : α →₀ ℕ) :
    degree (mapDomain f x) = degree x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mapDomain_add, map_add, map_add, hx, hy]
  | single a b => rw [mapDomain_single, degree_single, degree_single]

lemma degree_img {c a : E × E →₀ ℕ} (h : a ≤ c) : degree (img c a) = degree c := by
  unfold img
  rw [map_add, degree_mapDomain, degree_mapDomain, ← map_add, add_tsub_cancel_of_le h]

lemma img_add_fst {c a : E × E →₀ ℕ} (q : E × E) (h : a ≤ c) :
    img (c + single q 1) (a + single q 1) = img c a + single q.1 1 := by
  unfold img
  rw [mapDomain_add, mapDomain_single, add_tsub_add_eq_tsub_right]
  abel

lemma img_add_snd {c a : E × E →₀ ℕ} (q : E × E) (h : a ≤ c) :
    img (c + single q 1) a = img c a + single q.2 1 := by
  unfold img
  rw [← tsub_add_eq_add_tsub h, mapDomain_add, mapDomain_single]
  abel

/-- **Only split images occur.** -/
theorem split_image : ∀ (n : ℕ) (m : E →₀ ℕ), degree m = n → ∀ c : E × E →₀ ℕ,
    (sigPow V m).coeff c ≠ 0 → ∃ a ≤ c, img c a = m
  | 0, m, hm, c, hc => by
      rw [degree_eq_zero_iff] at hm
      subst hm
      rw [sigPow_zero, coeff_one] at hc
      have : c = 0 := by
        by_contra h
        exact hc (if_neg (Ne.symm h))
      subst this
      exact ⟨0, le_rfl, by simp [img]⟩
  | n + 1, m, hm, c, hc => by
      have hm0 : m ≠ 0 := by rintro rfl; simp at hm
      obtain ⟨e0, he0⟩ := Finsupp.support_nonempty_iff.mpr hm0
      have h1 : 1 ≤ m e0 := Nat.one_le_iff_ne_zero.mpr (mem_support_iff.mp he0)
      have hdec : m = (m - single e0 1) + single e0 1 :=
        (tsub_add_cancel_of_le (single_le_iff.mpr h1)).symm
      have hdeg : degree (m - single e0 1) = n := by
        have := degree_sub_single h1; omega
      rw [hdec, sigPow_add_single, coeff_sig_mul] at hc
      obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      have hpw : pw e0 q ≠ 0 := left_ne_zero_of_mul hq
      have hq2 := right_ne_zero_of_mul hq
      by_cases hqc : q ∈ c.support
      · rw [if_pos hqc] at hq2
        obtain ⟨a', ha', himg⟩ := split_image n _ hdeg _ hq2
        have hcq : 1 ≤ c q := Nat.one_le_iff_ne_zero.mpr (mem_support_iff.mp hqc)
        have hc' : c = (c - single q 1) + single q 1 :=
          (tsub_add_cancel_of_le (single_le_iff.mpr hcq)).symm
        by_cases h1q : q.1 = e0
        · refine ⟨a' + single q 1, ?_, ?_⟩
          · rw [hc']; exact add_le_add ha' le_rfl
          · rw [hc', img_add_fst q ha', himg, h1q, ← hdec]
        · have h2q : q.2 = e0 := by
            unfold pw at hpw
            by_contra h2
            simp [h1q, h2] at hpw
          refine ⟨a', le_trans ha' tsub_le_self, ?_⟩
          rw [hc', img_add_snd q ha', himg, h2q, ← hdec]
      · rw [if_neg hqc] at hq2
        exact absurd rfl hq2

/-- Homogeneity of the substitution. -/
lemma degree_eq_of_coeff_ne_zero {m : E →₀ ℕ} {c : E × E →₀ ℕ} (h : (sigPow V m).coeff c ≠ 0) :
    degree m = degree c := by
  obtain ⟨a, ha, rfl⟩ := split_image V _ m rfl c h
  exact degree_img ha

/-- The coefficient formula restricted to any finite set containing the split images. -/
theorem coeff_bind_img (F : MvPolynomial E ℚ) (c : E × E →₀ ℕ) (I : Finset (E →₀ ℕ))
    (hI : ∀ a ≤ c, img c a ∈ I) :
    (aeval (sig V) F).coeff c = ∑ m ∈ I, F.coeff m * (sigPow V m).coeff c := by
  classical
  rw [coeff_bind]
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := I)), Finset.sum_subset
    (Finset.subset_union_right (s₁ := F.support) (s₂ := I))]
  · intro m _ hm
    by_contra hne
    obtain ⟨a, ha, rfl⟩ := split_image V _ m rfl c (right_ne_zero_of_mul hne)
    exact hm (hI a ha)
  · intro m _ hm
    rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]

end Transmission
