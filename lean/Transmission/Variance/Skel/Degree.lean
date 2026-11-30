/-
  The structural degree bound: `V900` with lengths of degree `≤ 1` has total degree `≤ 6`, so the
  slack polynomial `F` has no monomials of degree `≥ 7` (variance proof v2, Corollary 4.2).
-/
import Transmission.Variance.Skel.Poly

namespace Transmission

open WT MvPolynomial

set_option linter.unusedSectionVars false

variable {E : Type*} {R : Type*} [CommRing R]

/-- `totalDegree P ≤ d`. -/
def Dle (d : ℕ) (P : MvPolynomial E R) : Prop := P.totalDegree ≤ d

namespace Dle

variable {d i j : ℕ} {P Q : MvPolynomial E R}

lemma mono (h : Dle i P) (hd : i ≤ d) : Dle d P := le_trans h hd
lemma add (hP : Dle d P) (hQ : Dle d Q) : Dle d (P + Q) :=
  (totalDegree_add P Q).trans (max_le hP hQ)
lemma sub (hP : Dle d P) (hQ : Dle d Q) : Dle d (P - Q) :=
  (totalDegree_sub P Q).trans (max_le hP hQ)
lemma neg (hP : Dle d P) : Dle d (-P) := by unfold Dle; rw [totalDegree_neg]; exact hP
lemma mul (hP : Dle i P) (hQ : Dle j Q) (h : i + j ≤ d) : Dle d (P * Q) :=
  (totalDegree_mul P Q).trans (by unfold Dle at hP hQ; omega)
lemma pow (n : ℕ) (hP : Dle i P) (h : n * i ≤ d) : Dle d (P ^ n) :=
  (totalDegree_pow P n).trans (le_trans (Nat.mul_le_mul_left n hP) h)
lemma C (d : ℕ) (r : R) : Dle d (MvPolynomial.C r : MvPolynomial E R) := by
  unfold Dle; rw [totalDegree_C]; exact Nat.zero_le _
lemma one (d : ℕ) : Dle d (1 : MvPolynomial E R) := by
  unfold Dle; rw [totalDegree_one]; exact Nat.zero_le _
lemma zero (d : ℕ) : Dle d (0 : MvPolynomial E R) := by
  unfold Dle; rw [totalDegree_zero]; exact Nat.zero_le _
lemma ofNat (d : ℕ) (n : ℕ) [n.AtLeastTwo] : Dle d (OfNat.ofNat n : MvPolynomial E R) := by
  rw [show (OfNat.ofNat n : MvPolynomial E R) = MvPolynomial.C (OfNat.ofNat n) from
    (map_ofNat MvPolynomial.C n).symm]
  exact C d _
lemma X [Nontrivial R] (e : E) : Dle 1 (MvPolynomial.X e : MvPolynomial E R) := by
  unfold Dle; rw [totalDegree_X]
lemma list_sum {α : Type*} (l : List α) (g : α → MvPolynomial E R) (h : ∀ a ∈ l, Dle d (g a)) :
    Dle d (l.map g).sum := by
  induction l with
  | nil => exact zero d
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

end Dle

variable {n l B t1 t2 : MvPolynomial E R}

lemma deg_A (hn : Dle 1 n) (hl : Dle 1 l) (hB : Dle 1 B) : Dle 1 (n - 2 * l - 2 * B - 1) :=
  ((hn.sub ((Dle.ofNat 0 2).mul hl le_rfl)).sub ((Dle.ofNat 0 2).mul hB le_rfl)).sub (Dle.one 1)

lemma deg_cB (hl : Dle 1 l) (hB : Dle 1 B) : Dle 1 (cB l B) := hl.add hB

lemma deg_c1 (hn : Dle 1 n) (hl : Dle 1 l) (hB : Dle 1 B) (ht : Dle 3 t1) :
    Dle 3 (c1 n l B t1) := by
  have hA := deg_A hn hl hB
  have hll : Dle 2 (l * (l + 1)) := hl.mul (hl.add (Dle.one 1)) le_rfl
  have h2l : Dle 1 (2 * l + 1) := ((Dle.ofNat 0 2).mul hl le_rfl).add (Dle.one 1)
  have hAl : Dle 2 ((n - 2 * l - 2 * B - 1) * l + l ^ 2) := (hA.mul hl le_rfl).add (hl.pow 2 le_rfl)
  unfold c1
  refine (((Dle.mul ((Dle.ofNat 0 3).mul hA le_rfl) hll (by norm_num)).add
    (hll.mul h2l (by norm_num))).add
    (((Dle.ofNat 0 6).mul hB le_rfl).mul hAl (by norm_num))).add ht

lemma deg_c2 (hn : Dle 1 n) (hl : Dle 1 l) (hB : Dle 1 B) (ht1 : Dle 3 t1) (ht2 : Dle 5 t2) :
    Dle 5 (c2 n l B t1 t2) := by
  have hA := deg_A hn hl hB
  have hll : Dle 2 (l * (l + 1)) := hl.mul (hl.add (Dle.one 1)) le_rfl
  have h2l : Dle 1 (2 * l + 1) := ((Dle.ofNat 0 2).mul hl le_rfl).add (Dle.one 1)
  have hl3 : Dle 3 (l * (l + 1) * (2 * l + 1)) := hll.mul h2l le_rfl
  have hq : Dle 2 (3 * l ^ 2 + 3 * l - 1) :=
    (((Dle.ofNat 0 3).mul (hl.pow 2 le_rfl) le_rfl).add
      ((Dle.ofNat 1 3).mul hl (by norm_num))).sub (Dle.one 2)
  have hAl : Dle 2 ((n - 2 * l - 2 * B - 1) * l + l ^ 2) := (hA.mul hl le_rfl).add (hl.pow 2 le_rfl)
  unfold c2
  refine (((((Dle.mul ((Dle.ofNat 0 5).mul (hA.pow 2 le_rfl) le_rfl) hl3 (by norm_num)).add
    (Dle.mul ((Dle.ofNat 0 15).mul hA le_rfl) (hll.pow 2 le_rfl) (by norm_num))).add
    (hl3.mul hq (by norm_num))).add
    (Dle.mul ((Dle.ofNat 0 30).mul hB le_rfl) (hAl.pow 2 le_rfl) (by norm_num))).add
    (Dle.mul ((Dle.ofNat 0 10).mul hAl le_rfl) ht1 (by norm_num))).add ht2

section Moments

variable (f : E → MvPolynomial E R) (hf : ∀ e, Dle 1 (f e)) (m : MvPolynomial E R) (hm : Dle 1 m)
include hf hm

mutual
lemma deg_mom : ∀ d : WT E, Dle 1 (bsum f d) ∧ Dle 3 (m1 f m d) ∧ Dle 5 (m2 f m d)
  | node cs => by
      simp only [bsum_node, m1_node, m2_node]; exact deg_momL cs
lemma deg_momL : ∀ cs : List (E × WT E),
    Dle 1 (bsumL f cs) ∧ Dle 3 (m1L f m cs) ∧ Dle 5 (m2L f m cs)
  | [] => by simp only [bsumL_nil, m1L_nil, m2L_nil]; exact ⟨Dle.zero 1, Dle.zero 3, Dle.zero 5⟩
  | (e, d) :: cs => by
      obtain ⟨h1, h2, h3⟩ := deg_mom d
      obtain ⟨g1, g2, g3⟩ := deg_momL cs
      simp only [bsumL_cons, m1L_cons, m2L_cons]
      exact ⟨(deg_cB (hf e) h1).add g1, (deg_c1 hm (hf e) h1 h2).add g2,
        (deg_c2 hm (hf e) h1 h2 h3).add g3⟩
end

end Moments

lemma deg_npts (f : E → MvPolynomial E R) (hf : ∀ e, Dle 1 (f e)) (W : WT E) :
    Dle 1 (npts f W) :=
  (Dle.one 1).add (deg_mom f hf 0 (Dle.zero 1) W).1

lemma deg_V900 (f : E → MvPolynomial E R) (hf : ∀ e, Dle 1 (f e)) (W : WT E) :
    Dle 6 (V900 f W) := by
  have hn := deg_npts f hf W
  obtain ⟨_, h2, h3⟩ := deg_mom f hf _ hn W
  unfold V900
  exact (((Dle.ofNat 0 30).mul hn le_rfl).mul h3 (by norm_num)).sub
    ((Dle.ofNat 0 25).mul (h2.pow 2 le_rfl) (by norm_num))

lemma deg_D900 (hn : Dle 1 n) : Dle 6 (D900 n) := by
  unfold D900
  have h : ∀ c : MvPolynomial E R, Dle 0 c → Dle 1 (n - c) := fun c hc => hn.sub (hc.mono (by norm_num))
  have h' : ∀ c : MvPolynomial E R, Dle 0 c → Dle 1 (n + c) := fun c hc => hn.add (hc.mono (by norm_num))
  refine Dle.mul (i := 0) (j := 6) (Dle.ofNat 0 5) (Dle.sub ?_ ?_) (by norm_num)
  · exact (((((hn.pow 2 le_rfl).mul (h _ (Dle.ofNat 0 2)) le_rfl).mul (h _ (Dle.one 0)) le_rfl).mul
      (h' _ (Dle.one 0)) le_rfl).mul (h' _ (Dle.ofNat 0 2)) le_rfl)
  · exact ((((((h _ (Dle.one 0)).pow 2 le_rfl).mul (h _ (Dle.ofNat 0 3)) le_rfl).mul
      (h _ (Dle.ofNat 0 2)) le_rfl).mul hn le_rfl).mul (h' _ (Dle.one 0)) le_rfl)

variable [DecidableEq E]

/-- **`F` has total degree at most `6`.** -/
theorem deg_Fpoly (l : List (E × ℚ)) (W : WT E) : Dle 6 (Fpoly l W) := by
  have hX : ∀ e : E, Dle 1 (X e : MvPolynomial E ℚ) := Dle.X
  have hXd : ∀ z e : E, Dle 1 (Xdec z e) := by
    intro z e; unfold Xdec; split_ifs
    · exact (Dle.X e).sub (Dle.one 1)
    · exact Dle.X e
  unfold Fpoly
  refine (deg_D900 (deg_npts _ hX W)).sub (Dle.list_sum _ _ fun p _ => ?_)
  exact (Dle.C 0 _).mul ((deg_V900 _ hX W).sub (deg_V900 _ (hXd p.1) W)) (by norm_num)

lemma coeff_Fpoly_high (l : List (E × ℚ)) (W : WT E) (m : E →₀ ℕ)
    (hm : 7 ≤ Finsupp.degree m) : (Fpoly l W).coeff m = 0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  have := deg_Fpoly l W
  unfold Dle at this
  rw [Finsupp.degree_apply] at hm
  omega

end Transmission
