/-
  Computable truncated polynomial rings, for the finite checks.

  * `Tr R b = R[t]/(t^(b+1))`, stored as the vector of the coefficients of `1, t, …, t^b`.  The ring
    structure is pulled back from `Polynomial R` along the (surjective) truncation `ofPoly`, so
    `ofPoly` is a ring homomorphism and the operations are the obvious computable ones.
  * `Bx l` (`l = [b₀, …, b_{r-1}]`): the nested version `ℤ[x₀, …, x_{r-1}]/(x_i^(b_i+1))`, with the
    ring homomorphism `φ l : MvPolynomial (Fin r) ℤ →+* Bx l` sending `X i` to `var l i`.
    `read_φ`: reading the coefficient of `x^m` (`m ≤ l`) of `φ l P` gives `P.coeff m`.
  So evaluating the moment recursion with the labels `var l i` in `Bx l` computes coefficients of
  the polynomial `V900 X T` (by naturality, `V900_map`).
-/
import Mathlib
import CheckerCore.Tr

namespace Transmission

namespace Tr

variable {R : Type*} {b : ℕ}

section Get

variable [Zero R]

@[simp] lemma get_mk' (f : Fin (b + 1) → R) (i : ℕ) :
    (mk' f).get i = if h : i < b + 1 then f ⟨i, h⟩ else 0 := by
  simp [get, mk']

lemma get_of_le (p : Tr R b) {i : ℕ} (h : b < i) : p.get i = 0 := by
  simp [get, show ¬i < b + 1 by omega]

@[ext] lemma ext {p q : Tr R b} (h : ∀ i, i < b + 1 → p.get i = q.get i) : p = q := by
  obtain ⟨⟨pa, hp⟩⟩ := p
  obtain ⟨⟨qa, hq⟩⟩ := q
  congr 1
  apply Vector.ext
  intro i hi
  have := h i hi
  simpa [get, hi] using this

end Get

section Ops

variable [CommRing R]

lemma list_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

/-- Truncate a polynomial. -/
noncomputable def ofPoly (P : Polynomial R) : Tr R b := mk' fun i => P.coeff i

lemma get_ofPoly (P : Polynomial R) (i : ℕ) :
    (ofPoly (b := b) P).get i = if i < b + 1 then P.coeff i else 0 := by
  simp [ofPoly]

lemma get_ofPoly' (P : Polynomial R) {i : ℕ} (hi : i < b + 1) :
    (ofPoly (b := b) P).get i = P.coeff i := by
  rw [get_ofPoly, if_pos hi]

/-- Coefficientwise identities: it suffices to compare coefficients below the truncation. -/
lemma ext_ofPoly {p : Tr R b} {P : Polynomial R} (h : ∀ i, i < b + 1 → p.get i = P.coeff i) :
    ofPoly P = p := by
  ext i hi; rw [get_ofPoly' P hi, h i hi]

lemma ofPoly_surjective : Function.Surjective (ofPoly (R := R) (b := b)) := by
  intro p
  refine ⟨∑ i ∈ Finset.range (b + 1), Polynomial.monomial i (p.get i), ?_⟩
  ext i hi
  rw [get_ofPoly' _ hi, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_range.mpr hi) h

lemma ofPoly_mul (P Q : Polynomial R) : ofPoly (b := b) (P * Q) = ofPoly P * ofPoly Q := by
  ext k hk
  show _ = (mk' fun k => ((List.range (k + 1)).map fun i =>
    (ofPoly (b := b) P).get i * (ofPoly (b := b) Q).get (k - i)).sum).get k
  rw [get_mk', dif_pos hk, list_sum_range, get_ofPoly' _ hk, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [get_ofPoly' _ (show i < b + 1 by omega), get_ofPoly' _ (show k - i < b + 1 by omega)]

lemma ofPoly_zero : ofPoly (b := b) (0 : Polynomial R) = 0 := by
  ext i hi
  show _ = (mk' fun _ => (0 : R)).get i
  rw [get_mk', dif_pos hi, get_ofPoly' _ hi, Polynomial.coeff_zero]

lemma ofPoly_one : ofPoly (b := b) (1 : Polynomial R) = 1 :=
  ext_ofPoly fun i hi => by
    show (mk' fun i : Fin (b + 1) => if (i : ℕ) = 0 then (1 : R) else 0).get i = _
    rw [get_mk', dif_pos hi, Polynomial.coeff_one]
    try simp [eq_comm]

lemma ofPoly_add (P Q : Polynomial R) : ofPoly (b := b) (P + Q) = ofPoly P + ofPoly Q := by
  ext i hi
  show _ = (mk' fun i => (ofPoly (b := b) P).get i + (ofPoly (b := b) Q).get i).get i
  rw [get_mk', dif_pos hi, get_ofPoly' _ hi, get_ofPoly' _ hi, get_ofPoly' _ hi,
    Polynomial.coeff_add]

lemma ofPoly_neg (P : Polynomial R) : ofPoly (b := b) (-P) = -ofPoly P := by
  ext i hi
  show _ = (mk' fun i => -(ofPoly (b := b) P).get i).get i
  rw [get_mk', dif_pos hi, get_ofPoly' _ hi, get_ofPoly' _ hi, Polynomial.coeff_neg]

lemma ofPoly_sub (P Q : Polynomial R) : ofPoly (b := b) (P - Q) = ofPoly P - ofPoly Q := by
  ext i hi
  show _ = (mk' fun i => (ofPoly (b := b) P).get i - (ofPoly (b := b) Q).get i).get i
  rw [get_mk', dif_pos hi, get_ofPoly' _ hi, get_ofPoly' _ hi, get_ofPoly' _ hi,
    Polynomial.coeff_sub]

lemma ofPoly_natCast (n : ℕ) : ofPoly (b := b) (n : Polynomial R) = n :=
  ext_ofPoly fun i hi => by
    show (mk' fun i : Fin (b + 1) => if (i : ℕ) = 0 then (n : R) else 0).get i = _
    rw [get_mk', dif_pos hi, Polynomial.coeff_natCast_ite]
    try simp [eq_comm]

lemma ofPoly_intCast (n : ℤ) : ofPoly (b := b) (n : Polynomial R) = n :=
  ext_ofPoly fun i hi => by
    show (mk' fun i : Fin (b + 1) => if (i : ℕ) = 0 then (n : R) else 0).get i = _
    rw [get_mk', dif_pos hi, ← Polynomial.C_eq_intCast, Polynomial.coeff_C]
    try simp [eq_comm]

lemma lift (p : Tr R b) : ∃ P : Polynomial R, ofPoly P = p := ofPoly_surjective p

/-- Push the operations inside `ofPoly`. -/
macro "tr_push" : tactic => `(tactic| simp only [← ofPoly_add, ← ofPoly_mul, ← ofPoly_neg,
  ← ofPoly_sub, ← ofPoly_natCast, ← ofPoly_intCast, ← ofPoly_zero, ← ofPoly_one])

/-- The ring structure, with the computable operations; the axioms are pulled back along the
truncation. -/
instance instCommRing : CommRing (Tr R b) where
  add_assoc x y z := by
    obtain ⟨P, rfl⟩ := lift x; obtain ⟨Q, rfl⟩ := lift y; obtain ⟨S, rfl⟩ := lift z
    tr_push; rw [add_assoc]
  zero_add x := by obtain ⟨P, rfl⟩ := lift x; tr_push; rw [zero_add]
  add_zero x := by obtain ⟨P, rfl⟩ := lift x; tr_push; rw [add_zero]
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_comm x y := by
    obtain ⟨P, rfl⟩ := lift x; obtain ⟨Q, rfl⟩ := lift y; tr_push; rw [add_comm]
  left_distrib x y z := by
    obtain ⟨P, rfl⟩ := lift x; obtain ⟨Q, rfl⟩ := lift y; obtain ⟨S, rfl⟩ := lift z
    tr_push; rw [left_distrib]
  right_distrib x y z := by
    obtain ⟨P, rfl⟩ := lift x; obtain ⟨Q, rfl⟩ := lift y; obtain ⟨S, rfl⟩ := lift z
    tr_push; rw [right_distrib]
  zero_mul x := by obtain ⟨P, rfl⟩ := lift x; tr_push; rw [zero_mul]
  mul_zero x := by obtain ⟨P, rfl⟩ := lift x; tr_push; rw [mul_zero]
  mul_assoc x y z := by
    obtain ⟨P, rfl⟩ := lift x; obtain ⟨Q, rfl⟩ := lift y; obtain ⟨S, rfl⟩ := lift z
    tr_push; rw [mul_assoc]
  one_mul x := by obtain ⟨P, rfl⟩ := lift x; tr_push; rw [one_mul]
  mul_one x := by obtain ⟨P, rfl⟩ := lift x; tr_push; rw [mul_one]
  natCast_zero := by tr_push; rw [Nat.cast_zero]
  natCast_succ n := by tr_push; rw [Nat.cast_succ]
  sub_eq_add_neg x y := by
    obtain ⟨P, rfl⟩ := lift x; obtain ⟨Q, rfl⟩ := lift y; tr_push; rw [sub_eq_add_neg]
  neg_add_cancel x := by obtain ⟨P, rfl⟩ := lift x; tr_push; rw [neg_add_cancel]
  intCast_ofNat n := by tr_push; rw [Int.cast_natCast]
  intCast_negSucc n := by tr_push; rw [Int.cast_negSucc]
  mul_comm x y := by
    obtain ⟨P, rfl⟩ := lift x; obtain ⟨Q, rfl⟩ := lift y; tr_push; rw [mul_comm]

/-- Truncation as a ring homomorphism. -/
noncomputable def ofPolyHom : Polynomial R →+* Tr R b where
  toFun := ofPoly
  map_one' := ofPoly_one
  map_mul' := ofPoly_mul
  map_zero' := ofPoly_zero
  map_add' := ofPoly_add

@[simp] lemma ofPolyHom_apply (P : Polynomial R) : ofPolyHom (b := b) P = ofPoly P := rfl

end Ops

/-! ## Constants, the variable, coefficientwise maps -/

section Hom

variable {R S : Type*} [CommRing R] [CommRing S] {b : ℕ}


lemma ofPoly_C (r : R) : ofPoly (b := b) (Polynomial.C r) = Cc r :=
  ext_ofPoly fun i hi => by
    simp only [Cc, get_mk', dif_pos hi, Polynomial.coeff_C]

lemma ofPoly_X : ofPoly (b := b) (Polynomial.X : Polynomial R) = Xc :=
  ext_ofPoly fun i hi => by
    simp only [Xc, get_mk', dif_pos hi, Polynomial.coeff_X]
    by_cases h : i = 1 <;> simp [h, eq_comm]

lemma get_mapc (g : R →+* S) (p : Tr R b) {i : ℕ} (hi : i < b + 1) :
    (mapc g p).get i = g (p.get i) := by
  simp [mapc, hi]

lemma mapc_ofPoly (g : R →+* S) (P : Polynomial R) :
    mapc (b := b) g (ofPoly P) = ofPoly (P.map g) :=
  (ext_ofPoly fun i hi => by rw [get_mapc g _ hi, get_ofPoly' _ hi, Polynomial.coeff_map]).symm

/-- Coefficientwise map, as a ring homomorphism. -/
def mapHom (g : R →+* S) : Tr R b →+* Tr S b where
  toFun := mapc g
  map_one' := by rw [← ofPoly_one, mapc_ofPoly, Polynomial.map_one, ofPoly_one]
  map_mul' x y := by
    obtain ⟨P, rfl⟩ := lift x; obtain ⟨Q, rfl⟩ := lift y
    rw [← ofPoly_mul, mapc_ofPoly, mapc_ofPoly, mapc_ofPoly, Polynomial.map_mul, ofPoly_mul]
  map_zero' := by rw [← ofPoly_zero, mapc_ofPoly, Polynomial.map_zero, ofPoly_zero]
  map_add' x y := by
    obtain ⟨P, rfl⟩ := lift x; obtain ⟨Q, rfl⟩ := lift y
    rw [← ofPoly_add, mapc_ofPoly, mapc_ofPoly, mapc_ofPoly, Polynomial.map_add, ofPoly_add]

@[simp] lemma mapHom_apply (g : R →+* S) (p : Tr R b) : mapHom g p = mapc g p := rfl

lemma mapc_Xc (g : R →+* S) : mapc (b := b) g Xc = Xc := by
  rw [← ofPoly_X, mapc_ofPoly, Polynomial.map_X, ofPoly_X]

lemma mapc_Cc (g : R →+* S) (r : R) : mapc (b := b) g (Cc r) = Cc (g r) := by
  rw [← ofPoly_C, mapc_ofPoly, Polynomial.map_C, ofPoly_C]

end Hom

end Tr

/-! ## Several variables -/

/-- `ℤ[x₀, …, x_{r-1}]/(x_i^(b_i+1))` for `l = [b₀, …, b_{r-1}]`. -/
def Bx : List ℕ → Type
  | [] => ℤ
  | b :: bs => Tr (Bx bs) b

instance instBx : ∀ l, CommRing (Bx l)
  | [] => (inferInstance : CommRing ℤ)
  | b :: bs => @Tr.instCommRing (Bx bs) b (instBx bs)

namespace Bx

/-- The variable `x_i`. -/
def var : (l : List ℕ) → Fin l.length → Bx l
  | [], i => i.elim0
  | _ :: _, ⟨0, _⟩ => Tr.Xc
  | _ :: bs, ⟨i + 1, h⟩ => Tr.Cc (var bs ⟨i, by simpa using h⟩)

/-- The truncation `MvPolynomial (Fin r) ℤ → Bx l`. -/
noncomputable def φ : (l : List ℕ) → MvPolynomial (Fin l.length) ℤ →+* Bx l
  | [] => MvPolynomial.constantCoeff
  | b :: bs => (Tr.mapHom (b := b) (φ bs)).comp
      (Tr.ofPolyHom.comp (MvPolynomial.finSuccEquiv ℤ bs.length).toRingEquiv.toRingHom)

/-- The coefficient of `x^m`. -/
def read : (l : List ℕ) → (Fin l.length → ℕ) → Bx l → ℤ
  | [], _, x => x
  | b :: bs, m, x => read bs (Fin.tail m) (Tr.get (b := b) (R := Bx bs) x (m 0))

lemma φ_X : ∀ (l : List ℕ) (i : Fin l.length), φ l (MvPolynomial.X i) = var l i
  | [], i => i.elim0
  | b :: bs, ⟨0, h⟩ => by
      show Tr.mapc (φ bs) (Tr.ofPoly (MvPolynomial.finSuccEquiv ℤ bs.length
        (MvPolynomial.X 0))) = Tr.Xc
      rw [MvPolynomial.finSuccEquiv_X_zero, Tr.ofPoly_X, Tr.mapc_Xc]
  | b :: bs, ⟨i + 1, h⟩ => by
      show Tr.mapc (φ bs) (Tr.ofPoly (MvPolynomial.finSuccEquiv ℤ bs.length
        (MvPolynomial.X (Fin.succ ⟨i, by simpa using h⟩)))) = Tr.Cc (var bs ⟨i, by simpa using h⟩)
      rw [MvPolynomial.finSuccEquiv_X_succ, Tr.ofPoly_C, Tr.mapc_Cc, φ_X bs]

lemma cons_tail {n : ℕ} (m : Fin (n + 1) → ℕ) :
    Finsupp.cons (m 0) (Finsupp.equivFunOnFinite.symm (Fin.tail m)) =
      Finsupp.equivFunOnFinite.symm m := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp [Fin.tail]

/-- **Reading coefficients.** -/
theorem read_φ : ∀ (l : List ℕ) (m : Fin l.length → ℕ), (∀ i, m i ≤ l.get i) →
    ∀ P : MvPolynomial (Fin l.length) ℤ,
      read l m (φ l P) = P.coeff (Finsupp.equivFunOnFinite.symm m)
  | [], m, _, P => by
      show MvPolynomial.constantCoeff P = _
      rw [MvPolynomial.constantCoeff_eq]
      congr 1
      ext i; exact i.elim0
  | b :: bs, m, hm, P => by
      have h0 : m 0 < b + 1 := Nat.lt_succ_of_le (hm 0)
      show read bs (Fin.tail m) ((Tr.mapc (φ bs) (Tr.ofPoly
        (MvPolynomial.finSuccEquiv ℤ bs.length P))).get (m 0)) = _
      rw [Tr.get_mapc _ _ h0, Tr.get_ofPoly' _ h0,
        read_φ bs (Fin.tail m) (fun i => hm i.succ), MvPolynomial.finSuccEquiv_coeff_coeff,
        cons_tail]

end Bx

end Transmission
