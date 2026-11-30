/-
  Bicentroid: soundness of the executable check (`CheckerCore/Bi.lean`).

  `aAtB_eq`: the computed node functional is `aFB` (split recursion + table lookups);
  `checkCB_sound`: one monomial check gives `0 ≤ dpB`; `genCB_mem`: every pair monomial is
  enumerated; `checkerBi_of_all`: the check over all plane trees with `k` edges gives the bound.
-/
import Transmission.Variance.Skel.BiTable
import Transmission.Variance.Skel.BiFlow
import Transmission.Variance.Skel.CheckA
import Transmission.Variance.Skel.Run.Bi

namespace Transmission

open WT MvPolynomial Finsupp

set_option linter.unusedSectionVars false

/-! ## The DP -/

lemma betaRC_eq : ∀ l : List ℚ, Chk.betaRC l = betaR l
  | [] => rfl
  | [c] => by simp only [Chk.betaRC, betaR]
  | c :: d :: l => by simp only [Chk.betaRC, betaR]; exact betaC_eq _

lemma dp1C_eq (a : Option ℕ → ℚ) (o : Option ℕ) (cs : List (ℕ × WT ℕ)) :
    Chk.dp1C a o cs = dp1 a o cs := by
  unfold Chk.dp1C dp1; rw [dpLC_eq, betaRC_eq]

lemma dpBC_eq (a : Option ℕ → ℚ) : ∀ T : WT ℕ, Chk.dpBC a T = dpB a T
  | node [] => rfl
  | node ((eh, dh) :: cs) => by simp only [Chk.dpBC, dpB, dp1C_eq]

lemma dpB_congr (a b : Option ℕ → ℚ) (eh : ℕ) (dh : WT ℕ) (cs : List (ℕ × WT ℕ))
    (h0 : a none = b none)
    (h : ∀ e ∈ edges (node ((eh, dh) :: cs)), a (Option.some e) = b (Option.some e)) :
    dpB a (node ((eh, dh) :: cs)) = dpB b (node ((eh, dh) :: cs)) := by
  simp only [edges_node, edgesL_cons, List.mem_cons, List.mem_append] at h
  simp only [dpB, dp1]
  rw [h0, dpL_congr a b none cs h0 (fun e he => h e (Or.inr he)),
    h eh (Or.inl (Or.inl rfl)), dpL_congr a b (Option.some eh) dh.kids (h eh (Or.inl (Or.inl rfl)))
      (fun e he => h e (Or.inl (Or.inr (by cases dh; simpa using he))))]

/-! ## The node functional -/

lemma splitVal_zero (g : List ((ℕ × ℕ) × ℕ)) (s : ℕ × ℕ → ℕ) (e : ℕ)
    (hg : ∀ p ∈ g, p.1.1 ≠ e ∧ p.1.2 ≠ e) : splitVal g s e = 0 := by
  unfold splitVal
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  simp [if_neg (hg p hp).1, if_neg (hg p hp).2]

/-- **The computed bicentroid node functional is `aFB`.** -/
theorem aAtB_eq (T : WT ℕ) (k : ℕ) (hT : edges T = List.range k) (hk : 1 ≤ k)
    (l : List (ℕ × ℕ)) (hl : ∀ q ∈ l, q.1 < k ∧ q.2 < k) (hl0 : ∀ q ∈ l, q.1 ≠ 0 ∧ q.2 ≠ 0)
    (hlen : l.length ≤ 5) (U : Finset (ℕ × ℕ)) (hU : ∀ q ∈ l, q ∈ U) (o : Option ℕ)
    (ho : ∀ a, o = Option.some a → a ∈ edges T) :
    ((Chk.aAt (Chk.aTermsB (Chk.supTabB T k) k l) (oIdx o) : ℤ) : ℚ) = aFB T U 0 (toFc l) o := by
  set g := Chk.grp l with hgdef
  have hg := grp_bound k l hl
  have hgnd : (g.map Prod.fst).Nodup := by rw [hgdef, grp_keys]; exact nodup_eraseDups l
  have hg0 : ∀ p ∈ g, p.1.1 ≠ 0 ∧ p.1.2 ≠ 0 := by
    intro p hp
    simp only [hgdef, Chk.grp, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hl0 q (List.mem_eraseDups.mp hq)
  set ms := (Chk.splitsL k g).eraseDups with hms
  have hmsnd : ms.Nodup := nodup_eraseDups _
  have hmem : ∀ v ∈ ms, v ∈ Chk.splitsL k g := fun v hv => List.mem_eraseDups.mp hv
  have hlenv : ∀ v ∈ ms, v.length = k := fun v hv => ((splitsL_spec k g hg hgnd v).mp (hmem v hv)).1
  have hsumv : ∀ v ∈ ms, v.sum = l.length := fun v hv => by
    rw [splitsL_sum k g hg v (hmem v hv), hgdef, grp_sum]
  have hv0 : ∀ v ∈ ms, v.getD 0 0 = 0 := by
    intro v hv
    obtain ⟨_, s, _, hs⟩ := (splitsL_spec k g hg hgnd v).mp (hmem v hv)
    rw [hs, splitVal_zero g s 0 hg0]
  set I := (ms.map vecF).toFinset with hIdef
  have hI : ∀ a ≤ toFc l, img (toFc l) a ∈ I := by
    intro a ha
    rw [hIdef, List.mem_toFinset, List.mem_map]
    refine ⟨splitVec g a k, List.mem_eraseDups.mpr ((splitsL_spec k g hg hgnd _).mpr
      ⟨by simp [splitVec], a, ?_, splitVec_getD g a k hg⟩), ?_⟩
    · intro p hp
      simp only [hgdef, Chk.grp, List.mem_map] at hp
      obtain ⟨q, _, rfl⟩ := hp
      have := ha q
      rw [toFc_apply] at this
      exact this
    · ext e
      rw [vecF_apply, splitVec_getD g a k hg, img_eq_splitVal l a ha]
  have hinj : (ms.map vecF).Nodup := by
    apply hmsnd.map_on
    intro v hv w hw h
    apply list_ext_getD _ _ (by rw [hlenv v hv, hlenv w hw])
    intro e
    rw [← vecF_apply, ← vecF_apply, h]
  unfold aFB
  rw [coeff_bind_img U _ (toFc l) I hI, hIdef, List.sum_toFinset _ hinj, List.map_map]
  unfold Chk.aAt Chk.aTermsB
  rw [filterMap_sum ms (fun v => Chk.Nrec 6 l v)
    (fun v => Chk.findM (((Chk.supTabB T k).getD (Chk.maskOf v) default).get.es.map
      fun e => v.getD e 0) (((Chk.supTabB T k).getD (Chk.maskOf v) default).get.arr.getD
        (((Chk.supTabB T k).getD (Chk.maskOf v) default).get.clu.getD (oIdx o) 0) []))
    _ (fun _ => rfl) _ (fun _ => rfl)]
  push_cast
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro v hv
  simp only [Function.comp_apply]
  push_cast
  rw [lookupB_eq T k hT hk v (hlenv v hv) (hv0 v hv)
      (by rw [degree_vecF, hsumv v hv]; exact hlen) o ho,
    Nrec_eq U 6 l v (by rw [hsumv v hv]; omega) hU, mul_comm]

/-! ## One monomial -/

/-- **One bicentroid monomial check is sound.** -/
theorem checkCB_sound (eh : ℕ) (dh : WT ℕ) (cs : List (ℕ × WT ℕ)) (k : ℕ)
    (hT : edges (node ((eh, dh) :: cs)) = List.range k) (hk : 1 ≤ k) (l : List (ℕ × ℕ))
    (hl : ∀ q ∈ l, q.1 < k ∧ q.2 < k) (hl0 : ∀ q ∈ l, q.1 ≠ 0 ∧ q.2 ≠ 0) (hlen : l.length ≤ 5)
    (h : Chk.checkCB (node ((eh, dh) :: cs)) (Chk.supTabB (node ((eh, dh) :: cs)) k) k l = true) :
    0 ≤ dpB (aFB (node ((eh, dh) :: cs)) (toFc l).support 0 (toFc l)) (node ((eh, dh) :: cs)) := by
  have hU : ∀ q ∈ l, q ∈ (toFc l).support := fun q hq => by
    rw [toFc_support]; exact List.mem_toFinset.mpr hq
  unfold Chk.checkCB at h
  have h' := of_decide_eq_true h
  rw [dpBC_eq] at h'
  rwa [dpB_congr _ _ eh dh cs
    (aAtB_eq _ k hT hk l hl hl0 hlen _ hU none (by simp))
    (fun e he => aAtB_eq _ k hT hk l hl hl0 hlen _ hU (Option.some e)
      (fun a ha => by injection ha with ha; rw [← ha]; exact he))] at h'

/-! ## Enumeration -/

lemma crossPairsB_mem (eh : ℕ) (dh : WT ℕ) (cs : List (ℕ × WT ℕ)) (q : ℕ × ℕ)
    (h1 : q.1 ∈ edges dh) (h2 : q.2 ∈ edgesL cs) :
    q ∈ Chk.crossPairsB (node ((eh, dh) :: cs)) := by
  simp only [Chk.crossPairsB, List.mem_flatMap, List.mem_map]
  exact ⟨q.1, h1, q.2, h2, rfl⟩

/-- **Every bicentroid pair monomial is enumerated.** -/
theorem genCB_mem (eh : ℕ) (dh : WT ℕ) (cs : List (ℕ × WT ℕ)) (k : ℕ)
    (hT : edges (node ((eh, dh) :: cs)) = List.range k) (c : ℕ × ℕ →₀ ℕ) (hc : degree c ≤ 5)
    (hcr : ∀ q ∈ c.support, q.1 ∈ edges dh ∧ q.2 ∈ edgesL cs)
    (hE : ∀ e, e ∈ edges (node ((eh, dh) :: cs)) ↔ e = eh ∨ e ∈ Eset c) :
    ∃ l ∈ Chk.genC (degree c) (Chk.crossPairsB (node ((eh, dh) :: cs)))
        (Chk.addAt (List.replicate k 0) 0 1),
      toFc l = c ∧ l.length = degree c ∧ (∀ q ∈ l, q.1 < k ∧ q.2 < k) ∧
        ∀ q ∈ l, q.1 ≠ 0 ∧ q.2 ≠ 0 := by
  have hnd : (edges (node ((eh, dh) :: cs))).Nodup := by rw [hT]; exact List.nodup_range
  have heh : eh = 0 := by
    have : eh ∈ List.range k := by rw [← hT]; simp
    have h0 := hT
    simp only [edges_node, edgesL_cons] at h0
    have hk : 0 < k := by rw [List.mem_range] at this; omega
    obtain ⟨r, hr⟩ := range_head k hk
    rw [hr] at h0
    exact (List.cons.inj h0).1
  subst heh
  rw [edges_node, nodup_cons_iff] at hnd
  obtain ⟨hed, hecs, _, _, _⟩ := hnd
  have hsub : c.support ⊆ (Chk.crossPairsB (node ((0, dh) :: cs))).toFinset := fun q hq =>
    List.mem_toFinset.mpr (crossPairsB_mem 0 dh cs q (hcr q hq).1 (hcr q hq).2)
  set l := lOf (Chk.crossPairsB (node ((0, dh) :: cs))) c with hldef
  have hl : toFc l = c := toFc_lOf _ c hsub
  have hlen : l.length = degree c := by rw [← degree_toFc, hl]
  have hmem : ∀ q ∈ l, q ∈ c.support := fun q hq => by
    rw [← hl, toFc_support]; exact List.mem_toFinset.mpr hq
  have hEk : ∀ e, e ∈ edges (node ((0, dh) :: cs)) ↔ e < k := fun e => by
    rw [hT, List.mem_range]
  have hb : ∀ q ∈ l, q.1 < k ∧ q.2 < k := by
    intro q hq
    have hq' := hmem q hq
    constructor
    · rw [← hEk, hE]; exact Or.inr (Finset.mem_biUnion.mpr ⟨q, hq', by simp⟩)
    · rw [← hEk, hE]; exact Or.inr (Finset.mem_biUnion.mpr ⟨q, hq', by simp⟩)
  have hb0 : ∀ q ∈ l, q.1 ≠ 0 ∧ q.2 ≠ 0 := by
    intro q hq
    obtain ⟨h1, h2⟩ := hcr q (hmem q hq)
    exact ⟨fun h => hed (h ▸ h1), fun h => hecs (h ▸ h2)⟩
  have hk : 0 < k := by rw [← hEk]; simp
  refine ⟨l, ?_, hl, hlen, hb, hb0⟩
  have hcovlen : (Chk.addAt (List.replicate k 0) 0 1).length = k := by
    rw [addAt_length, List.length_replicate]
  apply genC_complete (degree c) _ l _ hlen (mono_lOf _ c)
  · intro q hq; rw [hcovlen]; exact hb q hq
  · intro e he h0
    rw [hcovlen] at he
    rw [addAt_getD _ _ _ _ (by rw [List.length_replicate]; exact hk)] at h0
    have he0 : e ≠ 0 := by intro h; subst h; simp at h0
    have hEc : e ∈ Eset c := by
      rcases (hE e).mp ((hEk e).mpr he) with h | h
      · exact absurd h he0
      · exact h
    obtain ⟨q, hq, hqe⟩ := Finset.mem_biUnion.mp hEc
    refine ⟨q, ?_, ?_⟩
    · rw [← List.mem_toFinset, ← toFc_support, hl]; exact hq
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hqe
      rcases hqe with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm

/-! ## Assembly -/

/-- **The bicentroid check implies the bound** (for one edge count `k`). -/
theorem checkerBi_of_all (k : ℕ) (hk : Chk.checkBiK k = true) (eh : ℕ) (dh : WT ℕ)
    (cs : List (ℕ × WT ℕ)) (hT : edges (node ((eh, dh) :: cs)) = List.range k)
    (c : ℕ × ℕ →₀ ℕ) (hc : degree c ≤ 5)
    (hcr : ∀ q ∈ c.support, q.1 ∈ edges dh ∧ q.2 ∈ edgesL cs)
    (hE : ∀ e, e ∈ edges (node ((eh, dh) :: cs)) ↔ e = eh ∨ e ∈ Eset c) :
    0 ≤ dpB (aFB (node ((eh, dh) :: cs)) c.support eh c) (node ((eh, dh) :: cs)) := by
  obtain ⟨l, hl, hlc, hlen, hb, hb0⟩ := genCB_mem eh dh cs k hT c hc hcr hE
  have hk1 : 1 ≤ k := by
    have : eh ∈ List.range k := by rw [← hT]; simp
    rw [List.mem_range] at this; omega
  have heh : eh = 0 := by
    have h0 := hT
    simp only [edges_node, edgesL_cons] at h0
    obtain ⟨r, hr⟩ := range_head k hk1
    rw [hr] at h0
    exact (List.cons.inj h0).1
  have hT' := List.all_eq_true.mp hk _ (mem_trees k _ hT)
  unfold Chk.checkTreeB at hT'
  have hr := List.all_eq_true.mp hT' (degree c) (List.mem_range.mpr (by omega))
  have hC := List.all_eq_true.mp hr l hl
  have := checkCB_sound eh dh cs k hT hk1 l hb hb0 (by omega) hC
  rw [hlc, heh] at this
  rw [heh]
  exact this

lemma k_le_eleven (k : ℕ) (eh : ℕ) (dh : WT ℕ) (cs : List (ℕ × WT ℕ))
    (hT : edges (node ((eh, dh) :: cs)) = List.range k) (c : ℕ × ℕ →₀ ℕ) (hc : degree c ≤ 5)
    (hE : ∀ e, e ∈ edges (node ((eh, dh) :: cs)) ↔ e = eh ∨ e ∈ Eset c) : k ≤ 11 := by
  have : Finset.range k = insert eh (Eset c) := by
    ext e; rw [Finset.mem_insert, ← hE, hT, Finset.mem_range, List.mem_range]
  have h1 := Finset.card_insert_le eh (Eset c)
  have h2 := card_Eset_le c
  rw [← this, Finset.card_range] at h1
  omega

/-! ## The bicentroid check (`native_decide`, `Run/Bi.lean`) -/

/-- **The bicentroid check, canonical labels.** -/
theorem checkerBi_canon (k : ℕ) (eh : ℕ) (dh : WT ℕ) (cs : List (ℕ × WT ℕ))
    (hT : edges (node ((eh, dh) :: cs)) = List.range k) (c : ℕ × ℕ →₀ ℕ) (hc : degree c ≤ 5)
    (hcr : ∀ q ∈ c.support, q.1 ∈ edges dh ∧ q.2 ∈ edgesL cs)
    (hE : ∀ e, e ∈ edges (node ((eh, dh) :: cs)) ↔ e = eh ∨ e ∈ Eset c) :
    0 ≤ dpB (aFB (node ((eh, dh) :: cs)) c.support eh c) (node ((eh, dh) :: cs)) :=
  checkerBi_of_all k (List.all_eq_true.mp checkBi_all k
    (List.mem_range.mpr (by have := k_le_eleven k eh dh cs hT c hc hE; omega)))
    eh dh cs hT c hc hcr hE

end Transmission
