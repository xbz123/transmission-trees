/-
  The executable checker (`CheckerCore/Check.lean`) computes the semantic quantities.
-/
import Transmission.Variance.Skel.Flow
import Transmission.Variance.Skel.Subst
import CheckerCore.Check

namespace Transmission

open WT

lemma minC_eq (a b : ℚ) : @min Rat Rat.instMin a b = min a b := by
  rw [min_def]

lemma pairMinC_eq (c : ℚ) : ∀ l : List ℚ, Chk.pairMinC c l = pairMin c l
  | [] => rfl
  | d :: ds => by
      simp only [Chk.pairMinC, pairMin, pairMinC_eq c ds]

lemma betaC_eq : ∀ l : List ℚ, Chk.betaC l = beta l
  | [] => rfl
  | c :: cs => by
      simp only [Chk.betaC, beta, betaC_eq cs, pairMinC_eq]

mutual
lemma dpvC_eq {E : Type} (a : Option E → ℚ) : ∀ (o : Option E) (d : WT E),
    Chk.dpvC a o d = dpv a o d
  | o, node cs => by simp only [Chk.dpvC, dpv_node]; rw [dpLC_eq a o cs, betaC_eq]
lemma dpLC_eq {E : Type} (a : Option E → ℚ) : ∀ (o : Option E) (cs : List (E × WT E)),
    Chk.dpLC a o cs = dpL a o cs
  | o, [] => by simp [Chk.dpLC]
  | o, (e, d) :: cs => by simp only [Chk.dpLC, dpL_cons]; rw [dpvC_eq a _ d, dpLC_eq a o cs]
end

/-! ## Lists as finitely supported functions -/

section Repr

open MvPolynomial Finsupp

/-- A list of pairs (with repetitions) as a pair monomial. -/
noncomputable def toFc (l : List (ℕ × ℕ)) : ℕ × ℕ →₀ ℕ :=
  Multiset.toFinsupp (l : Multiset (ℕ × ℕ))

lemma toFc_apply (l : List (ℕ × ℕ)) (q : ℕ × ℕ) : toFc l q = l.count q := by
  simp [toFc, Multiset.toFinsupp_apply]

lemma toFc_support (l : List (ℕ × ℕ)) : (toFc l).support = l.toFinset := by
  ext q; simp [Finsupp.mem_support_iff, toFc_apply, List.count_eq_zero]

lemma toFc_erase (l : List (ℕ × ℕ)) (q : ℕ × ℕ) (hq : q ∈ l) :
    toFc (l.erase q) = toFc l - single q 1 := by
  ext p
  have := List.count_pos_iff.mpr hq
  simp only [toFc_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply, List.count_erase]
  split_ifs with h1 h2 h2 <;> simp_all

lemma toFc_eq_zero (l : List (ℕ × ℕ)) : toFc l = 0 ↔ l = [] := by
  constructor
  · intro h
    cases l with
    | nil => rfl
    | cons a l =>
      have := congrArg (fun f => f a) h
      simp [toFc_apply] at this
  · rintro rfl; ext q; simp [toFc_apply]

/-- An exponent vector as a finitely supported function. -/
noncomputable def vecF (v : List ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.range v.length) (fun e => v.getD e 0) (by
    intro e he
    rw [Finset.mem_range]
    by_contra h
    exact he (List.getD_eq_default _ _ (by omega)))

lemma vecF_apply (v : List ℕ) (e : ℕ) : vecF v e = v.getD e 0 := rfl

end Repr

/-! ## Facts about the list helpers -/

section Helpers

lemma nodup_eraseDups {α : Type*} [BEq α] [LawfulBEq α] : ∀ l : List α, l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: as => by
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨?_, nodup_eraseDups _⟩
      rw [List.mem_eraseDups, List.mem_filter]
      simp
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

lemma sum_eraseDups {α β : Type*} [DecidableEq α] [AddCommMonoid β] (l : List α) (f : α → β) :
    (l.eraseDups.map f).sum = ∑ q ∈ l.toFinset, f q := by
  rw [← List.sum_toFinset f (nodup_eraseDups l)]
  congr 1
  ext q
  simp [List.mem_eraseDups]

lemma firstPos_none : ∀ (v : List ℕ) (i : ℕ), Chk.firstPos v i = none → ∀ e, v.getD e 0 = 0
  | [], _, _, e => by simp
  | x :: xs, i, h, e => by
      unfold Chk.firstPos at h
      split_ifs at h with hx
      · cases e with
        | zero => simpa using hx
        | succ e => simpa using firstPos_none xs (i + 1) h e

lemma firstPos_some : ∀ (v : List ℕ) (i e : ℕ), Chk.firstPos v i = some e →
    i ≤ e ∧ v.getD (e - i) 0 ≠ 0
  | [], _, _, h => by simp [Chk.firstPos] at h
  | x :: xs, i, e, h => by
      unfold Chk.firstPos at h
      split_ifs at h with hx
      · obtain ⟨h1, h2⟩ := firstPos_some xs (i + 1) e h
        refine ⟨by omega, ?_⟩
        rw [show e - i = (e - (i + 1)) + 1 by omega]
        simpa using h2
      · cases h
        simpa using hx

lemma decAt_getD : ∀ (v : List ℕ) (e x : ℕ),
    (Chk.decAt v e).getD x 0 = if x = e then v.getD x 0 - 1 else v.getD x 0
  | [], e, x => by simp [Chk.decAt]
  | y :: ys, 0, 0 => by simp [Chk.decAt]
  | y :: ys, 0, x + 1 => by simp [Chk.decAt]
  | y :: ys, e + 1, 0 => by simp [Chk.decAt]
  | y :: ys, e + 1, x + 1 => by
      rw [show Chk.decAt (y :: ys) (e + 1) = y :: Chk.decAt ys e from rfl, List.getD_cons_succ,
        List.getD_cons_succ, decAt_getD ys e x]
      simp

lemma decAt_sum : ∀ (v : List ℕ) (e : ℕ), v.getD e 0 ≠ 0 → (Chk.decAt v e).sum + 1 = v.sum
  | [], e, h => by simp at h
  | y :: ys, 0, h => by simp [Chk.decAt] at h ⊢; omega
  | y :: ys, e + 1, h => by
      simp only [Chk.decAt, List.sum_cons]
      have := decAt_sum ys e (by simpa using h)
      omega

lemma vecF_decAt (v : List ℕ) (e : ℕ) (h : v.getD e 0 ≠ 0) :
    vecF v = vecF (Chk.decAt v e) + Finsupp.single e 1 := by
  ext x
  simp only [Finsupp.coe_add, Pi.add_apply, vecF_apply, decAt_getD, Finsupp.single_apply]
  by_cases hx : x = e
  · subst hx; rw [if_pos rfl, if_pos rfl]; omega
  · rw [if_neg hx, if_neg (Ne.symm hx)]; rfl

end Helpers

/-! ## The split recursion -/

section Nrec

open MvPolynomial Finsupp

lemma pwI_cast (e : ℕ) (q : ℕ × ℕ) : ((Chk.pwI e q : ℤ) : ℚ) = pw e q := by
  unfold Chk.pwI pw
  push_cast
  split_ifs <;> simp

/-- **`Nrec` computes the coefficients of `Π_e σ_e^{m_e}`.** -/
theorem Nrec_eq (U : Finset (ℕ × ℕ)) : ∀ (fuel : ℕ) (l : List (ℕ × ℕ)) (v : List ℕ),
    v.sum ≤ fuel → (∀ q ∈ l, q ∈ U) →
    ((Chk.Nrec fuel l v : ℤ) : ℚ) = (sigPow U (vecF v)).coeff (toFc l) := by
  intro fuel
  induction fuel with
  | zero =>
    intro l v hs _
    have hv : ∀ e, v.getD e 0 = 0 := by
      intro e
      by_contra h
      have := decAt_sum v e h
      omega
    have hf : Chk.firstPos v 0 = none := by
      cases hp : Chk.firstPos v 0 with
      | none => rfl
      | some e =>
        have := (firstPos_some v 0 e hp).2
        simp only [Nat.sub_zero] at this
        exact absurd (hv e) this
    have hz : vecF v = 0 := by
        ext e; rw [vecF_apply, hv e, Finsupp.coe_zero, Pi.zero_apply]
    unfold Chk.Nrec
    rw [hf, hz, sigPow_zero, coeff_one]
    by_cases hl : l = []
    · subst hl; simp [(toFc_eq_zero []).mpr rfl]
    · rw [if_neg (by simpa using hl), if_neg (fun h => hl ((toFc_eq_zero l).mp h.symm))]
      simp
  | succ f ih =>
    intro l v hs hU
    cases hp : Chk.firstPos v 0 with
    | none =>
      have hv := firstPos_none v 0 hp
      have hz : vecF v = 0 := by
        ext e; rw [vecF_apply, hv e, Finsupp.coe_zero, Pi.zero_apply]
      unfold Chk.Nrec
      rw [hp, hz, sigPow_zero, coeff_one]
      by_cases hl : l = []
      · subst hl; simp [(toFc_eq_zero []).mpr rfl]
      · rw [if_neg (by simpa using hl), if_neg (fun h => hl ((toFc_eq_zero l).mp h.symm))]
        simp
    | some e =>
      have he := (firstPos_some v 0 e hp).2
      simp only [Nat.sub_zero] at he
      have hsum := decAt_sum v e he
      unfold Chk.Nrec
      rw [hp]
      simp only
      rw [vecF_decAt v e he, sigPow_add_single, coeff_sig_mul]
      push_cast
      rw [List.map_map, sum_eraseDups]
      rw [← Finset.sum_subset (s₁ := l.toFinset) (fun q hq => hU q (List.mem_toFinset.mp hq))]
      · apply Finset.sum_congr rfl
        intro q hq
        have hql := List.mem_toFinset.mp hq
        rw [if_pos (by rw [toFc_support]; exact hq), ← toFc_erase l q hql,
          ← ih (l.erase q) (Chk.decAt v e) (by omega)
            (fun p hp => hU p (List.mem_of_mem_erase hp))]
        simp only [Function.comp_apply]
        split_ifs with h0
        · rw [← pwI_cast, h0]; simp
        · push_cast; rw [pwI_cast]
      · intro q _ hq
        rw [if_neg (by rw [toFc_support]; exact hq), mul_zero]

end Nrec

end Transmission
