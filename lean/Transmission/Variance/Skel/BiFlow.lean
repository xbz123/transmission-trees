/-
  Bicentroid: the DP lower bound for the midpoint walk (variance proof v2, §7).

  The root `g` has the central edge `eh` (to `h`) first.  The walk puts mass `1/2` on `g` (sent
  to the other root branches) and `1/2` on `h` (sent to the children of `h`).  At `g` and `h` a
  single child edge may receive the whole mass (`betaR`); below, the usual relaxed class.
  `flow_bi`: `dpB` is a lower bound for the walk average of any node functional.
-/
import Transmission.Variance.Skel.Flow

namespace Transmission

open WT

/-! ## The DP -/

section DP

variable {E : Type*} (a : Option E → ℚ)

/-- At a root: a single child edge may take any fraction of the mass. -/
def betaR : List ℚ → ℚ
  | [c] => min 0 c
  | l => beta l

/-- DP value at a root `o` with forest `cs`. -/
def dp1 (o : Option E) (cs : List (E × WT E)) : ℚ := a o + betaR (dpL a o cs)

/-- The midpoint walk: `g` (the root, without the central edge) and `h` each get `1/2`. -/
def dpB : WT E → ℚ
  | node [] => 0
  | node ((eh, dh) :: cs) => (dp1 a none cs + dp1 a (Option.some eh) dh.kids) / 2

lemma betaR_le_beta : ∀ l : List ℚ, betaR l ≤ beta l
  | [] => le_rfl
  | [c] => by
      simp only [betaR, beta, pairMin]
      rcases le_total 0 c with h | h
      · rw [min_eq_left h]
        simp only [le_min_iff]
        exact ⟨le_rfl, by linarith, le_rfl⟩
      · rw [min_eq_right h]
        simp only [le_min_iff]
        refine ⟨h, by linarith, h⟩
  | _ :: _ :: _ => le_rfl

lemma dp1_le_dpv (o : Option E) (cs : List (E × WT E)) : dp1 a o cs ≤ dpv a o (node cs) := by
  rw [dp1, dpv_node]
  linarith [betaR_le_beta (dpL a o cs)]

lemma dp1_single (o : Option E) (e : E) (d : WT E) :
    dp1 a o [(e, d)] ≤ dpv a (Option.some e) d := by
  simp only [dp1, dpL_cons, dpL_nil, betaR]
  have := min_le_right 0 (dpv a (Option.some e) d - a o)
  linarith

end DP

/-! ## The walk is bounded by the DP -/

section Flow

variable {E : Type*} [DecidableEq E] (a : Option E → ℚ) (R : E → Prop) [DecidablePred R]

/-- A forest with at least two trees, each receiving `1/(2|cs|)`. -/
lemma side_many' (o : Option E) (cs : List (E × WT E)) (hcs : 2 ≤ cs.length)
    (hnd : (edgesL cs).Nodup) (hsk : IsSkelL cs) :
    dpv a o (node (contractL R cs)) / 2 ≤ leafSum a R o (1 / 2 / cs.length) cs := by
  have hkpos : (0 : ℚ) < cs.length := by exact_mod_cast (by omega : 0 < cs.length)
  obtain ⟨ms, hl, hb, hs, hf⟩ := flowL a R o (1 / 2 / cs.length) cs
    (div_nonneg (by norm_num) hkpos.le) hnd hsk
  have hone : 1 / 2 / (cs.length : ℚ) * cs.length = 1 / 2 := by field_simp
  rw [hone] at hs hf
  have hq : 2 * (1 / 2 / (cs.length : ℚ)) ≤ 1 / 2 := by
    rw [div_div, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℚ) ≤ cs.length := by exact_mod_cast hcs
    nlinarith
  have hstep := dp_step a o (1 / 2) ms (contractL R cs) hl (fun x hx => (hb x hx).1)
    (fun x hx => le_trans (by linarith [(hb x hx).2]) hq) hs
  linarith

lemma side_many (o : Option E) (cs : List (E × WT E)) (hcs : 2 ≤ cs.length)
    (hnd : (edgesL cs).Nodup) (hsk : IsSkelL cs) :
    dp1 a o (contractL R cs) / 2 ≤ leafSum a R o (1 / 2 / cs.length) cs := by
  have := side_many' a R o cs hcs hnd hsk
  have := dp1_le_dpv a o (contractL R cs)
  linarith

/-- One side of the midpoint walk (a nonempty skeleton forest with mass `1/2`). -/
lemma side_bound (o : Option E) (cs : List (E × WT E)) (hcs : cs ≠ [])
    (hnd : (edgesL cs).Nodup) (hsk : IsSkelL cs) :
    dp1 a o (contractL R cs) / 2 ≤ leafSum a R o (1 / 2 / cs.length) cs := by
  rcases cs with _ | ⟨⟨e1, d1⟩, _ | ⟨p, cs'⟩⟩
  · exact absurd rfl hcs
  · -- a single tree
    simp only [List.length_singleton, Nat.cast_one, div_one]
    rw [nodup_cons_iff] at hnd
    obtain ⟨hed, _, hndd, _, _⟩ := hnd
    rw [isSkelL_cons] at hsk
    obtain ⟨hskd, _⟩ := hsk
    obtain ⟨ks⟩ := d1
    rw [isSkelN_node] at hskd
    obtain ⟨hk1, hskk⟩ := hskd
    have hlsum : leafSum a R o (1 / 2) [(e1, node ks)] =
        ((if ks.isEmpty then [(e1, (1 : ℚ) / 2)] else leafMass (1 / 2) (node ks)).map
          fun p => p.2 * a (clusAt R o p.1 [(e1, node ks)])).sum := by
      simp [leafSum]
    rw [hlsum]
    by_cases hks : ks = []
    · subst hks
      simp only [List.isEmpty_nil, if_true, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, clusAt_self]
      by_cases hR : R e1
      · rw [if_pos hR, contractL_cons, if_pos hR, contractL_nil]
        have := dp1_single a o e1 (contract R (node []))
        simp only [contract_node, contractL_nil, dpv_node, dpL_nil, beta] at this ⊢
        simp only [add_zero] at this
        linarith
      · rw [if_neg hR, contractL_cons, if_neg hR, contractL_nil, kids_contract, kids_node,
          contractL_nil, List.nil_append]
        simp [dp1, betaR, beta]
        linarith
    · have hks2 : 2 ≤ ks.length := by
        have := List.length_pos_iff.mpr hks; omega
      have hne : ks.isEmpty = false := by simpa using hks
      rw [if_neg (by simp [hne]), leafMass_node]
      simp only [edges_node] at hndd
      have hside := side_many a R (if R e1 then Option.some e1 else o) ks hks2 hndd hskk
      have hside' := side_many' a R (if R e1 then Option.some e1 else o) ks hks2 hndd hskk
      have hcl : ∀ p ∈ leafMassL (1 / 2 / ks.length) ks,
          clusAt R o p.1 [(e1, node ks)] = clusAt R (if R e1 then Option.some e1 else o) p.1 ks := by
        intro p hp
        have hz := leavesL_sub_edgesL _ _ (mem_leaves_of_leafMassL _ _ p hp)
        rw [clusAt_sub R o (fun h => hed (by rw [h]; simpa using hz)) (by simpa using hz)]
        rfl
      have hls : ((leafMassL (1 / 2 / ks.length) ks).map
          fun p => p.2 * a (clusAt R o p.1 [(e1, node ks)])).sum =
          leafSum a R (if R e1 then Option.some e1 else o) (1 / 2 / ks.length) ks := by
        unfold leafSum
        congr 1
        apply List.map_congr_left
        intro p hp
        rw [hcl p hp]
      rw [hls]
      by_cases hR : R e1
      · rw [if_pos hR] at hside' ⊢
        rw [contractL_cons, if_pos hR, contractL_nil]
        have h1 := dp1_single a o e1 (contract R (node ks))
        rw [contract_node] at h1 ⊢
        linarith
      · rw [if_neg hR] at hside ⊢
        rw [contractL_cons, if_neg hR, contractL_nil, List.append_nil, kids_contract, kids_node]
        exact hside
  · exact side_many a R o _ (by simp) hnd hsk

/-- **The DP lower bound for the midpoint walk.** -/
theorem flow_bi (eh : E) (dh : WT E) (cs : List (E × WT E))
    (hnd : (edges (node ((eh, dh) :: cs))).Nodup) (hR : R eh)
    (hskh : IsSkelL dh.kids) (hsk : IsSkelL cs) (hcs : cs ≠ []) (hdh : dh.kids ≠ []) :
    dpB a (contract R (node ((eh, dh) :: cs))) ≤
      ((leafMassBi (node ((eh, dh) :: cs))).map fun p =>
        p.2 * a (clusW R p.1 (node ((eh, dh) :: cs)))).sum := by
  rw [edges_node, nodup_cons_iff] at hnd
  obtain ⟨hed, hecs, hndd, hndcs, hdisj⟩ := hnd
  rw [contract_node, contractL_cons, if_pos hR]
  simp only [dpB, kids_contract]
  have hg := side_bound a R none cs hcs hndcs hsk
  obtain ⟨ks⟩ := dh
  simp only [kids_node] at hskh hdh ⊢
  simp only [edges_node] at hndd hed hdisj
  have hh := side_bound a R (Option.some eh) ks hdh hndd hskh
  have hclus : ∀ z, clusAt R none z ((eh, node ks) :: cs) = clusW R z (node ((eh, node ks) :: cs)) := by
    intro z
    unfold clusAt clusW
    split_ifs
    · rfl
    · simp only [clus_node]; cases clusL R z ((eh, node ks) :: cs) <;> rfl
  have hgs : leafSum a R none (1 / 2 / cs.length) cs =
      ((leafMassL (1 / 2 / cs.length) cs).map fun p =>
        p.2 * a (clusW R p.1 (node ((eh, node ks) :: cs)))).sum := by
    unfold leafSum
    congr 1
    apply List.map_congr_left
    intro p hp
    have hz := leavesL_sub_edgesL _ _ (mem_leaves_of_leafMassL _ _ p hp)
    rw [← hclus, clusAt_rest R none (fun h => hecs (by rw [h]; exact hz))
      (fun h => hdisj _ h hz)]
  have hhs : leafSum a R (Option.some eh) (1 / 2 / ks.length) ks =
      ((leafMass (1 / 2) (node ks)).map fun p =>
        p.2 * a (clusW R p.1 (node ((eh, node ks) :: cs)))).sum := by
    rw [leafMass_node]
    unfold leafSum
    congr 1
    apply List.map_congr_left
    intro p hp
    have hz := leavesL_sub_edgesL _ _ (mem_leaves_of_leafMassL _ _ p hp)
    rw [← hclus, clusAt_sub R none (fun h => hed (by rw [h]; exact hz)) (by simpa using hz),
      if_pos hR]
    rfl
  simp only [leafMassBi, List.map_append, List.sum_append]
  rw [← hgs, ← hhs]
  linarith

end Flow

end Transmission
