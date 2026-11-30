/-
  The slack of (C0) as a polynomial in the edge lengths, and its locality
  (variance proof v2, §2 and Lemma 4.1).

  * `Fpoly l W ∈ MvPolynomial E ℚ`: `900 Δ_n − Σ_{(z, π) ∈ l} π (V900(X) − V900(X − 1_z))` with the
    lengths as variables; evaluating at the lengths gives the slack (`eval_Fpoly`).
  * `kill R`: the ring endomorphism sending the variables outside `R` to `0`.  It does not change
    the coefficients of monomials supported in `R` (`coeff_kill`), and on `Fpoly` it contracts the
    edges outside `R` (`kill_Fpoly`).  Hence the coefficient of a monomial supported in `R` only
    depends on the contracted tree (`coeff_Fpoly_local`); the leaf terms become pendant edges
    of length `−1` at the nodes where the leaves hang (`coeff_Fpoly_pend`).
-/
import Transmission.Variance.Skel.C0Skel
import Transmission.Variance.Skel.Contract
import Transmission.Variance.Skel.Pendant

namespace Transmission

open WT MvPolynomial

set_option linter.unusedSectionVars false

variable {E : Type*} [DecidableEq E]

lemma D900_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (n : A) :
    φ (D900 n) = D900 (φ n) := by
  simp [D900, map_ofNat]

/-- Lengths as variables, with the edge `z` shortened by one. -/
noncomputable def Xdec (z : E) : E → MvPolynomial E ℚ :=
  fun e => if e = z then X e - 1 else X e

/-- The slack of (C0) for the leaf masses `l`, as a polynomial in the lengths. -/
noncomputable def Fpoly (l : List (E × ℚ)) (W : WT E) : MvPolynomial E ℚ :=
  D900 (npts X W) - (l.map fun p => C p.2 * (V900 X W - V900 (Xdec p.1) W)).sum

lemma eval_V900_X (x : E → ℚ) (W : WT E) : eval x (V900 X W) = V900 x W := by
  rw [← V900_map]; simp

lemma eval_npts_X (x : E → ℚ) (W : WT E) : eval x (npts X W) = npts x W := by
  rw [← npts_map]; simp

lemma eval_V900_Xdec (x : E → ℕ) (z : E) (W : WT E) :
    eval (lenQ x) (V900 (Xdec z) W) = V900 (lenDec x z) W := by
  rw [← V900_map]
  congr 1
  funext e
  by_cases h : e = z <;> simp [Xdec, lenDec, lenQ, h]

/-- Evaluating `Fpoly` at the lengths gives the slack of (C0). -/
theorem eval_Fpoly (l : List (E × ℚ)) (W : WT E) (x : E → ℕ) :
    eval (lenQ x) (Fpoly l W) =
      D900 (npts (lenQ x) W) -
        (l.map fun p => p.2 * (V900 (lenQ x) W - V900 (lenDec x p.1) W)).sum := by
  simp only [Fpoly, map_sub, D900_map, eval_npts_X, map_list_sum, List.map_map]
  congr 2
  apply List.map_congr_left
  intro p _
  simp [eval_V900_X, eval_V900_Xdec]

/-! ## Killing variables -/

section Kill

variable (R : E → Prop) [DecidablePred R]

/-- Send the variables outside `R` to `0`. -/
noncomputable def kill : MvPolynomial E ℚ →+* MvPolynomial E ℚ :=
  (aeval fun e => if R e then (X e : MvPolynomial E ℚ) else 0).toRingHom

variable {R}

@[simp] lemma kill_X (e : E) : kill R (X e) = if R e then X e else 0 := by
  simp [kill]

@[simp] lemma kill_C (a : ℚ) : kill R (C a) = C a := by
  simp [kill]

lemma kill_monomial (u : E →₀ ℕ) (a : ℚ) :
    kill R (monomial u a) = if ∀ e ∈ u.support, R e then monomial u a else 0 := by
  have h : kill R (monomial u a) =
      C a * u.prod (fun e k => (if R e then (X e : MvPolynomial E ℚ) else 0) ^ k) := by
    simp [kill, aeval_monomial]
  rw [h]
  split_ifs with hu
  · rw [monomial_eq]
    congr 1
    apply Finset.prod_congr rfl
    intro e he
    simp [hu e he]
  · push Not at hu
    obtain ⟨e, he, hRe⟩ := hu
    have : u.prod (fun e k => (if R e then (X e : MvPolynomial E ℚ) else 0) ^ k) = 0 := by
      apply Finset.prod_eq_zero he
      simp [hRe, zero_pow (Finsupp.mem_support_iff.mp he)]
    rw [this, mul_zero]

/-- Killing the variables outside `R` keeps the coefficients of monomials supported in `R`. -/
theorem coeff_kill (m : E →₀ ℕ) (hm : ∀ e ∈ m.support, R e) (P : MvPolynomial E ℚ) :
    (kill R P).coeff m = P.coeff m := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [kill_monomial]
    split_ifs with hu
    · rfl
    · rw [coeff_monomial]
      split_ifs with h
      · subst h; exact absurd hm hu
      · rfl
  | add p q hp hq => simp [hp, hq]

lemma kill_V900_X (W : WT E) : kill R (V900 X W) = V900 X (contract R W) := by
  rw [← V900_map, ← V900_contract]
  simp

lemma kill_npts_X (W : WT E) : kill R (npts X W) = npts X (contract R W) := by
  rw [← npts_map, ← npts_contract]
  simp

/-- The labels of the leaf term after killing: the edge `z` is kept, with length `X z − 1` if
`z ∈ R` and `−1` otherwise. -/
noncomputable def labK (R : E → Prop) [DecidablePred R] (z : E) : E → MvPolynomial E ℚ :=
  fun e => if e = z then (if R z then X z - 1 else -1) else X e

lemma kill_V900_Xdec (z : E) (W : WT E) :
    kill R (V900 (Xdec z) W) = V900 (labK R z) (contract (fun e => R e ∨ e = z) W) := by
  rw [← V900_map, ← V900_contract]
  congr 1
  funext e
  by_cases h : e = z
  · subst h; by_cases hz : R e <;> simp [Xdec, labK, hz]
  · by_cases he : R e <;> simp [Xdec, labK, h, he]

/-- **Locality** of the coefficients of the slack polynomial. -/
theorem coeff_Fpoly_local (l : List (E × ℚ)) (W : WT E) (m : E →₀ ℕ)
    (hm : ∀ e ∈ m.support, R e) :
    (Fpoly l W).coeff m =
      (D900 (npts X (contract R W)) -
        (l.map fun p : E × ℚ => C p.2 * (V900 X (contract R W) -
          V900 (labK R p.1) (contract (fun e => R e ∨ e = p.1) W))).sum).coeff m := by
  rw [← coeff_kill m hm]
  congr 1
  simp only [Fpoly, map_sub, D900_map, kill_npts_X, map_list_sum, List.map_map]
  congr 1
  congr 1
  refine congrArg (fun L : List (MvPolynomial E ℚ) => L.sum) (List.map_congr_left fun p _ => ?_)
  simp [kill_V900_X, kill_V900_Xdec]

lemma labK_eq (z : E) :
    labK R z = fun e => if e = z then (if R z then X z + -1 else -1) else X e := by
  funext e; simp [labK, sub_eq_add_neg]

/-- **Locality with pendant edges.** The coefficient of a monomial supported in `R` is that of
the polynomial of the contracted tree `contract R W`, where the leaf `z` contributes the tree
with a pendant edge of length `−1` at the node `clusW R z W` where `z` hangs. -/
theorem coeff_Fpoly_pend (l : List (E × ℚ)) (W : WT E) (hnd : (edges W).Nodup)
    (hl : ∀ p ∈ l, p.1 ∈ leaves W) (m : E →₀ ℕ) (hm : ∀ e ∈ m.support, R e) :
    (Fpoly l W).coeff m =
      (D900 (npts X (contract R W)) -
        (l.map fun p : E × ℚ => C p.2 * (V900 X (contract R W) -
          V900 (labO X (-1)) (pendO (clusW R p.1 W) (contract R W)))).sum).coeff m := by
  rw [coeff_Fpoly_local l W m hm]
  congr 3
  refine congrArg (fun L : List (MvPolynomial E ℚ) => L.sum) (List.map_congr_left fun p hp => ?_)
  rw [labK_eq, V900_leaf_local R p.1 X (-1) W hnd (hl p hp)]

end Kill

end Transmission
