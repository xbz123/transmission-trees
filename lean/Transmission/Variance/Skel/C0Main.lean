/-
  (C0) on skeletons: the assembly (variance proof v2, §3–§7); see `C0Proof.lean` for the steps.

  The bicentroid case `C0_skel_bi` is in `BiMain.lean`.
-/
import Transmission.Variance.Skel.CheckA

namespace Transmission

open WT MvPolynomial Finsupp

set_option linter.unusedSectionVars false

variable {E : Type*} [DecidableEq E]

/-! ## The assembly -/

/-- Evaluation of `F` at arbitrary lengths. -/
lemma eval_Fpoly' (l : List (E × ℚ)) (W : WT E) (f : E → ℚ) :
    eval f (Fpoly l W) = D900 (npts f W) -
      (l.map fun p => p.2 * (V900 f W - V900 (fun e => if e = p.1 then f e - 1 else f e) W)).sum := by
  simp only [Fpoly, map_sub, D900_map, eval_npts_X, map_list_sum, List.map_map]
  congr 1
  apply congrArg
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply, map_mul, eval_C, map_sub, eval_V900_X]
  congr 2
  rw [← V900_map]
  congr 1
  funext e
  by_cases h : e = p.1 <;> simp [Xdec, h]

/-- **(C0) on a skeleton, unique centroid.** -/
theorem C0_skel (W : WT E) (x : E → ℕ) (hnd : (edges W).Nodup) (hx : ∀ e ∈ edges W, 1 ≤ x e)
    (hsk : IsSkelL W.kids) (hroot : 2 ≤ W.kids.length)
    (hcent : ∀ p ∈ W.kids, 2 * (lenQ x p.1 + bsum (lenQ x) p.2) ≤ bsum (lenQ x) W) :
    ((leafMass 1 W).map fun p => p.2 * (V900 (lenQ x) W - V900 (lenDec x p.1) W)).sum ≤
      D900 (npts (lenQ x) W) := by
  obtain ⟨ks⟩ := W
  simp only [kids_node] at hsk hroot hcent
  have hk : (node ks).kids ≠ [] := by
    simp only [kids_node]; intro h; simp [h] at hroot
  set l := leafMass 1 (node ks) with hl
  set F := Fpoly l (node ks) with hF
  obtain ⟨ps, hps, hcnt⟩ := cone_pairs ks x (by simpa using hnd) hcent
  set P : List (E × E) := ps.map fun q => (q.1.2, q.2.2) with hP
  set V := P.toFinset with hV
  set y : E × E → ℚ := fun q => (P.count q : ℚ) / 2 with hy
  have hy0 : ∀ q, 0 ≤ y q := fun q => by positivity
  -- the pairs consist of edges
  have hbr : ∀ (i : ℕ) (hi : i < ks.length), ∀ e ∈ brE ks[i], e ∈ edges (node ks) := by
    intro i hi e he
    rw [edges_node, edgesL_eq_flatten, List.mem_flatten]
    exact ⟨brE ks[i], List.mem_map_of_mem (List.getElem_mem hi), he⟩
  have hPedge : ∀ q ∈ V, q.1 ∈ edges (node ks) ∧ q.2 ∈ edges (node ks) := by
    intro q hq
    rw [hV, List.mem_toFinset, hP, List.mem_map] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    obtain ⟨_, ⟨hi, h1⟩, ⟨hj, h2⟩⟩ := hps r hr
    exact ⟨hbr _ hi _ h1, hbr _ hj _ h2⟩
  -- the lengths in pair coordinates
  have hxe : ∀ e ∈ edges (node ks), lenQ x e = eval y (sig V e) := by
    intro e he
    have h2 := hcnt e (by simpa using he)
    have : eval y (sig V e) = (P.map (pw e)).sum / 2 := by
      rw [Finset.sum_list_map_count, Finset.sum_div]
      unfold sig
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro q _
      simp only [map_mul, eval_C, eval_X, hy, nsmul_eq_mul]
      ring
    rw [this, hP, List.map_map]
    have h3 : (ps.map (pw e ∘ fun q => (q.1.2, q.2.2))) =
        ps.map fun q => (if q.1.2 = e then (1 : ℚ) else 0) + (if q.2.2 = e then 1 else 0) := by
      apply List.map_congr_left; intro q _; rfl
    rw [h3, h2, lenQ]
    ring
  have hFG : eval (lenQ x) F = eval y (aeval (sig V) F) := by
    rw [eval_aeval, hF, eval_Fpoly', eval_Fpoly']
    have hn : npts (lenQ x) (node ks) = npts (fun e => eval y (sig V e)) (node ks) := by
      unfold npts; rw [bsum_congr _ hxe]
    rw [hn, V900_congr _ hxe]
    congr 2
    apply List.map_congr_left
    intro p _
    congr 2
    exact V900_congr _ fun e he => by rw [hxe e he]
  -- absorption
  have hwgt : ∀ (b : E × E →₀ ℕ) (q : E × E), 0 ≤ wgt b q := by
    intro b q
    unfold wgt
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro e _
    unfold pw
    split_ifs <;> norm_num
  have hG : 0 ≤ eval y (aeval (sig V) F) := by
    apply absorb (aeval (sig V) F) y hy0 V wgt
    · intro c hc
      have hne : (aeval (sig V) F).coeff c ≠ 0 := MvPolynomial.mem_support_iff.mp hc
      rw [coeff_bind] at hne
      obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hd := degree_eq_of_coeff_ne_zero V (right_ne_zero_of_mul hm)
      by_contra hcon
      apply left_ne_zero_of_mul hm
      exact coeff_Fpoly_deg (node ks) hnd (by simpa using hroot) m
        (by omega)
    · exact fun c hc => support_aeval_sig V F c hc
    · intro b hb hb4 _
      have hbV := support_aeval_sig V F b hb
      have hEb : ∀ e ∈ Eset b, e ∈ edges (node ks) := by
        intro e he
        unfold Eset at he
        obtain ⟨q, hq, he⟩ := Finset.mem_biUnion.mp he
        have := hPedge q (hbV hq)
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact this.1
        · exact this.2
      have hne : (Eset b).Nonempty := by
        have hb0 : b ≠ 0 := by rintro rfl; simp at hb4
        obtain ⟨q, hq⟩ := Finsupp.support_nonempty_iff.mpr hb0
        exact ⟨q.1, Finset.mem_biUnion.mpr ⟨q, hq, by simp⟩⟩
      have hsum : ∑ q ∈ V, wgt b q * y q = (∑ e ∈ Eset b, lenQ x e) / (Eset b).card := by
        unfold wgt
        simp only [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
        rw [Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro e he
        rw [hxe e (hEb e he)]
        unfold sig
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro q _
        simp
      rw [hsum, le_div_iff₀ (by exact_mod_cast hne.card_pos), one_mul]
      have := Finset.card_nsmul_le_sum (Eset b) (lenQ x) 1 (fun e he => by
        have := hx e (hEb e he); unfold lenQ; exact_mod_cast this)
      simpa using this
    · intro c hc5 hcV
      have hEc : ∀ e ∈ Eset c, e ∈ edges (node ks) := by
        intro e he
        unfold Eset at he
        obtain ⟨q, hq, he⟩ := Finset.mem_biUnion.mp he
        have := hPedge q (hcV hq)
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact this.1
        · exact this.2
      have hloc : ∀ c' : E × E →₀ ℕ, c'.support ⊆ c.support → (aeval (sig V) F).coeff c' =
          (l.map fun p => p.2 * aF (contract (· ∈ Eset c) (node ks)) c.support c'
            (clusW (· ∈ Eset c) p.1 (node ks))).sum :=
        fun c' hc' => coeff_G_local (node ks) hnd hk V c.support hcV c' hc' (· ∈ Eset c)
          (fun e he => Eset_mono hc' he)
      have hfl : ∀ a : Option E → ℚ, dpv a none (contract (· ∈ Eset c) (node ks)) ≤
          (l.map fun p => p.2 * a (clusW (· ∈ Eset c) p.1 (node ks))).sum :=
        fun a => flow_root a (· ∈ Eset c) (node ks) hnd (by simpa using hsk) (by simpa using hroot)
      have hnd' : (edges (contract (· ∈ Eset c) (node ks))).Nodup := by
        rw [edges_contract]; exact hnd.filter _
      have hcr : ∀ q ∈ c.support, crossT (contract (· ∈ Eset c) (node ks)) q := by
        intro q hq
        have hqV := hcV hq
        rw [hV, List.mem_toFinset, hP, List.mem_map] at hqV
        obtain ⟨r, hr, hrq⟩ := hqV
        obtain ⟨hlt, ⟨hi, h1⟩, ⟨hj, h2⟩⟩ := hps r hr
        subst hrq
        exact cross_contract ks (by simpa using hnd) (· ∈ Eset c) _ r.1.1 r.2.1 hi hj hlt h1 h2
          (Finset.mem_biUnion.mpr ⟨_, hq, by simp⟩) (Finset.mem_biUnion.mpr ⟨_, hq, by simp⟩)
      have hE : ∀ e, e ∈ edges (contract (· ∈ Eset c) (node ks)) ↔ e ∈ Eset c := by
        intro e
        rw [edges_contract, List.mem_filter, decide_eq_true_iff]
        exact ⟨fun h => h.2, fun h => ⟨hEc e h, h⟩⟩
      have hchk := checker_unique _ hnd' c hc5 hcr hE
      refine le_trans hchk (add_le_add ?_ ?_)
      · rw [hloc c subset_rfl]; exact hfl _
      · apply Finset.sum_le_sum
        intro q _
        apply mul_le_mul_of_nonneg_right _ (hwgt _ _)
        apply min_le_min_right
        rw [hloc (c - single q 1) Finsupp.support_tsub]
        exact hfl _
  have := eval_Fpoly l (node ks) x
  rw [← hF, hFG] at this
  linarith

end Transmission
