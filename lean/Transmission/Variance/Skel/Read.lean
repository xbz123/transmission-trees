/-
  Reading coefficients of polynomials in arbitrary edge variables from the truncated rings.

  For a list `es` of distinct variables and bounds `l` (one per entry), `evB` sends `X e` to the
  box variable at the position of `e` (and the other variables to `0`).  `read_evB`: reading the
  exponent vector of `m` (supported in `es`, within the bounds) from `evB P` gives the
  coefficient of `x^m` in `P`.  Since `V900` is natural (`V900_map`), `evB (V900 X T)` is `V900`
  computed in the box with these lengths.
-/
import Transmission.Variance.Skel.Trunc

namespace Transmission

open MvPolynomial Finsupp

variable {E : Type*} [DecidableEq E] (es : List E) (l : List ℕ) (hl : l.length = es.length)

/-- The position of `e ∈ es`, as an index of `l`. -/
def posF (e : E) (h : e ∈ es) : Fin l.length :=
  ⟨es.idxOf e, hl ▸ List.idxOf_lt_length_of_mem h⟩

/-- The entry of `es` at an index of `l`. -/
def entF (i : Fin l.length) : E := es[i.1]'(hl ▸ i.2)

lemma entF_posF (e : E) (h : e ∈ es) : entF es l hl (posF es l hl e h) = e :=
  List.getElem_idxOf _

lemma entF_mem (i : Fin l.length) : entF es l hl i ∈ es := List.getElem_mem _

lemma posF_entF (hnd : es.Nodup) (i : Fin l.length) :
    posF es l hl (entF es l hl i) (entF_mem es l hl i) = i :=
  Fin.ext (hnd.idxOf_getElem _ _)

/-- The lengths in the box. -/
def boxV (e : E) : Bx l := if h : e ∈ es then Bx.var l (posF es l hl e h) else 0

/-- Renaming the variables of `es` to positions (the others to `0`). -/
noncomputable def psiE : MvPolynomial E ℤ →+* MvPolynomial (Fin l.length) ℤ :=
  eval₂Hom C fun e => if h : e ∈ es then X (posF es l hl e h) else 0

/-- Evaluation in the box. -/
noncomputable def evB : MvPolynomial E ℤ →+* Bx l :=
  eval₂Hom (Int.castRingHom (Bx l)) (boxV es l hl)

lemma evB_X (e : E) : evB es l hl (X e) = boxV es l hl e := by
  simp [evB]

lemma evB_eq : evB es l hl = (Bx.φ l).comp (psiE es l hl) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, eq_intCast C r, map_intCast, map_intCast, map_intCast]
  · intro e
    rw [RingHom.comp_apply, evB_X]
    simp only [psiE, eval₂Hom_X', boxV]
    split_ifs
    · exact (Bx.φ_X l _).symm
    · exact (map_zero _).symm

variable {es l hl}

lemma psiE_monomial (hnd : es.Nodup) (u : E →₀ ℕ) (a : ℤ) (hu : ∀ e ∈ u.support, e ∈ es) :
    psiE es l hl (monomial u a) =
      monomial (equivFunOnFinite.symm fun i => u (entF es l hl i)) a := by
  rw [psiE, coe_eval₂Hom, eval₂_monomial, monomial_eq]
  congr 1
  unfold Finsupp.prod
  apply Finset.prod_bij (fun e he => posF es l hl e (hu e he))
  · intro e he
    rw [Finsupp.mem_support_iff, coe_equivFunOnFinite_symm, entF_posF]
    exact Finsupp.mem_support_iff.mp he
  · intro e1 h1 e2 h2 h
    have := congrArg (entF es l hl) h
    rwa [entF_posF, entF_posF] at this
  · intro i hi
    refine ⟨entF es l hl i, ?_, posF_entF es l hl hnd i⟩
    rw [Finsupp.mem_support_iff] at hi ⊢
    simpa using hi
  · intro e he
    dsimp only
    rw [dif_pos (hu e he), coe_equivFunOnFinite_symm, entF_posF]

lemma psiE_monomial_out (u : E →₀ ℕ) (a : ℤ) (hu : ¬ ∀ e ∈ u.support, e ∈ es) :
    psiE es l hl (monomial u a) = 0 := by
  push_neg at hu
  obtain ⟨e, he, hes⟩ := hu
  rw [psiE, coe_eval₂Hom, eval₂_monomial]
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero he
  dsimp only
  rw [dif_neg hes]
  exact zero_pow (Finsupp.mem_support_iff.mp he)

theorem coeff_psiE (hnd : es.Nodup) (m : E →₀ ℕ) (hm : ∀ e ∈ m.support, e ∈ es)
    (P : MvPolynomial E ℤ) :
    (psiE es l hl P).coeff (equivFunOnFinite.symm fun i => m (entF es l hl i)) = P.coeff m := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    by_cases hu : ∀ e ∈ u.support, e ∈ es
    · rw [psiE_monomial hnd u a hu, coeff_monomial, coeff_monomial]
      by_cases h : u = m
      · subst h; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg h, if_neg]
        intro h'
        apply h
        ext e
        by_cases he : e ∈ es
        · have := congrArg (fun g : Fin l.length →₀ ℕ => g (posF es l hl e he)) h'
          simpa [entF_posF] using this
        · have h1 : u e = 0 := by
            by_contra h0; exact he (hu e (Finsupp.mem_support_iff.mpr h0))
          have h2 : m e = 0 := by
            by_contra h0; exact he (hm e (Finsupp.mem_support_iff.mpr h0))
          rw [h1, h2]
    · rw [psiE_monomial_out u a hu, coeff_monomial, if_neg (by rintro rfl; exact hu hm)]
      rfl
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]

/-- **Reading coefficients.** -/
theorem read_evB (hnd : es.Nodup) (P : MvPolynomial E ℤ) (m : E →₀ ℕ)
    (hm : ∀ e ∈ m.support, e ∈ es) (hb : ∀ i, m (entF es l hl i) ≤ l.get i) :
    Bx.read l (fun i => m (entF es l hl i)) (evB es l hl P) = P.coeff m := by
  rw [evB_eq, RingHom.comp_apply, Bx.read_φ l _ hb, coeff_psiE hnd m hm]

end Transmission
