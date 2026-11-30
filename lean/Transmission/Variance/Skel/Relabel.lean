/-
  Relabelling: renaming the edges by their positions (used to transfer the finite checks to
  arbitrary edge types: `checker_unique` in `CheckA.lean`, `checkerBi_unique` in `BiMain.lean`).

  The edges of `T` are renamed `e ↦ (edges T).idxOf e` (positions `0, …, k − 1`; all other
  elements go to `k`).  The leaf terms are renamed (`phi_rename`), the substitution into pair
  coordinates commutes with the renaming (`aeval_rename_sig`), and the coefficients of the pair
  monomials are kept since the renaming is injective on the pairs used (`coeff_rename_injOn`).
-/
import Transmission.Variance.Skel.C0Proof

namespace Transmission

open WT MvPolynomial Finsupp

set_option linter.unusedSectionVars false

/-! ## Generic lemmas -/

section Generic

variable {E E' : Type*}

lemma mapL_eq_map (g : E → E') :
    ∀ ks : List (E × WT E), mapL g ks = ks.map fun p => (g p.1, map g p.2)
  | [] => by simp
  | (e, d) :: ks => by simp [mapL_eq_map g ks]

mutual
lemma dpv_map (a : Option E' → ℚ) (g : E → E') : ∀ (o : Option E) (d : WT E),
    dpv a (o.map g) (map g d) = dpv (fun x => a (x.map g)) o d
  | o, node cs => by simp only [map_node, dpv_node]; rw [dpL_map a g o cs]
lemma dpL_map (a : Option E' → ℚ) (g : E → E') : ∀ (o : Option E) (cs : List (E × WT E)),
    dpL a (o.map g) (mapL g cs) = dpL (fun x => a (x.map g)) o cs
  | o, [] => by simp
  | o, (e, d) :: cs => by
      simp only [mapL_cons, dpL_cons]
      rw [show (Option.some (g e) : Option E') = (Option.some e).map g from rfl, dpv_map a g _ d,
        dpL_map a g o cs]
end

/-- Coefficients survive a renaming that is injective on the variables used. -/
lemma coeff_rename_injOn {σ τ : Type*} (f : σ → τ) (S : Set σ) (hf : Set.InjOn f S)
    (Q : MvPolynomial σ ℚ) (c : σ →₀ ℕ) (hc : ↑c.support ⊆ S)
    (hQ : ∀ d ∈ Q.support, ↑d.support ⊆ S) :
    (rename f Q).coeff (mapDomain f c) = Q.coeff c := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, coeff_sum]
  simp only [rename_monomial, coeff_monomial]
  by_cases hcQ : c ∈ Q.support
  · rw [Finset.sum_eq_single c]
    · simp
    · intro d hd hdc
      rw [if_neg]
      intro h
      exact hdc (Finsupp.mapDomain_injOn S hf (hQ d hd) hc h)
    · intro h; exact absurd hcQ h
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hcQ]
    intro d hd
    rw [if_neg]
    intro h
    exact hcQ ((Finsupp.mapDomain_injOn S hf (hQ d hd) hc h) ▸ hd)

lemma mapDomain_tsub_single {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β)
    (c : α →₀ ℕ) (q : α) (hq : q ∈ c.support) :
    mapDomain f c - single (f q) 1 = mapDomain f (c - single q 1) := by
  have h : c = (c - single q 1) + single q 1 := by
    ext x
    have := Finsupp.mem_support_iff.mp hq
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    split_ifs with hx
    · subst hx; omega
    · omega
  conv_lhs => rw [h]
  rw [mapDomain_add, mapDomain_single, add_tsub_cancel_right]

end Generic

/-! ## Renaming the edges by their positions -/

section Relabel

variable {E : Type*} [DecidableEq E] (es : List E)

/-- The position of an edge (`es.length` for the other elements). -/
def ixE (e : E) : ℕ := es.idxOf e

/-- On pairs. -/
def ixP (q : E × E) : ℕ × ℕ := (ixE es q.1, ixE es q.2)

variable {es}

lemma ixE_inj {x y : E} (hx : x ∈ es) (h : ixE es x = ixE es y) : x = y :=
  (List.idxOf_inj hx).mp h

lemma ixE_iff {x y : E} (hx : x ∈ es) : ixE es x = ixE es y ↔ x = y :=
  ⟨ixE_inj hx, fun h => by rw [h]⟩

/-- The leaf terms are natural. -/
lemma phi_rename (T : WT E) (hT : edges T = es) (o : Option E) :
    PhiP (map (ixE es) T) (o.map (ixE es)) = rename (ixE es) (PhiP T o) := by
  have hinj : ∀ a, o = Option.some a → ∀ x ∈ edges T, ixE es x = ixE es a → x = a :=
    fun a _ x hx h => ixE_inj (hT ▸ hx) h
  have h1 := phiR_map ((rename (ixE es) : MvPolynomial E ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ) :
    MvPolynomial E ℚ →+* MvPolynomial ℕ ℚ) X T o
  simp only [RingHom.coe_coe, rename_X] at h1
  show phiR X (map (ixE es) T) (o.map (ixE es)) = rename (ixE es) (phiR X T o)
  rw [h1]
  unfold phiR npts
  rw [pendO_map (ixE es) o T hinj, labO_comp X (ixE es) (-1)]
  simp only [bsum_mapE, V900_mapE]

variable (U : Finset (E × E)) (hU : ∀ q ∈ U, q.1 ∈ es ∧ q.2 ∈ es)
include hU

lemma ixP_injOn : Set.InjOn (ixP es) ↑U := by
  intro q1 h1 q2 h2 h
  have ha := congrArg Prod.fst h
  have hb := congrArg Prod.snd h
  exact Prod.ext (ixE_inj (hU q1 h1).1 ha) (ixE_inj (hU q1 h1).2 hb)

lemma pw_rename (e : E) (q : E × E) (hq : q ∈ U) : pw (ixE es e) (ixP es q) = pw e q := by
  unfold pw ixP
  simp only [ixE_iff (hU q hq).1, ixE_iff (hU q hq).2]

lemma sig_rename (e : E) :
    sig (U.image (ixP es)) (ixE es e) = rename (ixP es) (sig U e) := by
  unfold sig
  rw [Finset.sum_image (ixP_injOn U hU), map_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [map_mul, rename_C, rename_X, pw_rename U hU e q hq]

lemma aeval_rename_sig (P : MvPolynomial E ℚ) :
    aeval (sig (U.image (ixP es))) (rename (ixE es) P) = rename (ixP es) (aeval (sig U) P) := by
  rw [aeval_rename]
  have : (sig (U.image (ixP es)) ∘ ixE es) = fun e => rename (ixP es) (sig U e) :=
    funext (sig_rename U hU)
  rw [this, ← AlgHom.comp_apply, comp_aeval]

/-- **The node functionals are natural.** -/
lemma aF_rename (T : WT E) (hT : edges T = es) (c' : E × E →₀ ℕ) (hc' : c'.support ⊆ U)
    (o : Option E) :
    aF (map (ixE es) T) (U.image (ixP es)) (mapDomain (ixP es) c') (o.map (ixE es)) =
      aF T U c' o := by
  unfold aF
  rw [phi_rename T hT, aeval_rename_sig U hU,
    coeff_rename_injOn (ixP es) (↑U) (ixP_injOn U hU) _ _ (by exact_mod_cast hc')
      (fun d hd => by exact_mod_cast support_aeval_sig U _ d hd)]

lemma dpv_rename (T : WT E) (hT : edges T = es) (c' : E × E →₀ ℕ) (hc' : c'.support ⊆ U) :
    dpv (aF (map (ixE es) T) (U.image (ixP es)) (mapDomain (ixP es) c')) none
      (map (ixE es) T) = dpv (aF T U c') none T := by
  rw [show (none : Option ℕ) = (none : Option E).map (ixE es) from rfl, dpv_map]
  congr 1
  funext x
  exact aF_rename U hU T hT c' hc' x

lemma Eset_sub (b : E × E →₀ ℕ) (hb : b.support ⊆ U) : ∀ e ∈ Eset b, e ∈ es := by
  intro e he
  unfold Eset at he
  obtain ⟨q, hq, he⟩ := Finset.mem_biUnion.mp he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact (hU q (hb hq)).1
  · exact (hU q (hb hq)).2

lemma Eset_rename (b : E × E →₀ ℕ) (hb : b.support ⊆ U) :
    Eset (mapDomain (ixP es) b) = (Eset b).image (ixE es) := by
  unfold Eset
  rw [Finsupp.mapDomain_support_of_injOn b ((ixP_injOn U hU).mono (by exact_mod_cast hb))]
  ext e'
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨q', ⟨q, hq, rfl⟩, h⟩
    rcases h with rfl | rfl
    · exact ⟨q.1, ⟨q, hq, Or.inl rfl⟩, rfl⟩
    · exact ⟨q.2, ⟨q, hq, Or.inr rfl⟩, rfl⟩
  · rintro ⟨e, ⟨q, hq, h⟩, rfl⟩
    refine ⟨ixP es q, ⟨q, hq, rfl⟩, ?_⟩
    rcases h with rfl | rfl
    · left; rfl
    · right; rfl

lemma wgt_rename (b : E × E →₀ ℕ) (hb : b.support ⊆ U) (q : E × E) (hq : q ∈ U) :
    wgt (mapDomain (ixP es) b) (ixP es q) = wgt b q := by
  have hinj : Set.InjOn (ixE es) ↑(Eset b) :=
    fun x hx y _ h => ixE_inj (Eset_sub U hU b hb x hx) h
  unfold wgt
  rw [Eset_rename U hU b hb, Finset.sum_image hinj, Finset.card_image_of_injOn hinj]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  exact pw_rename U hU e q hq

end Relabel

end Transmission
