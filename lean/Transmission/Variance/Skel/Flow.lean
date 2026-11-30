/-
  The relaxed flow class and the DP lower bound (variance proof v2, Lemma 4.3, Lemma 4.4 and the
  DP of the checker).

  For node values `a : Option E → ℚ` on a rooted tree `T` (`none` = the root, `some e` = the
  lower end of `e`) the DP value is
    `dpv a o (node cs) = a o + β (dpv a (some eᵢ) dᵢ − a o)ᵢ`,  `β(c) = min(0, cᵢ/2, (cᵢ+cⱼ)/2)`.
  * `greedy`: if the masses `mᵢ` satisfy `0 ≤ mᵢ ≤ M/2` and `Σ mᵢ ≤ M`, then `Σ mᵢ cᵢ ≥ M β(c)`.
  * `flow_root`: on a skeleton `W` with at least two children at the root, the walk distribution
    pushed forward to the nodes of `contract R W` (leaf `z` ↦ `clusW R z W`) gives
    `Σ_z π_z a(clusW R z W) ≥ dpv a none (contract R W)`.
-/
import Transmission.Variance.Skel.Pendant

namespace Transmission
namespace WT

set_option linter.unusedSectionVars false

/-! ## The greedy bound at one node -/

/-- `min(0, (c + d)/2 for d ∈ ds)`. -/
def pairMin (c : ℚ) : List ℚ → ℚ
  | [] => 0
  | d :: ds => min ((c + d) / 2) (pairMin c ds)

/-- `β(c) = min(0, cᵢ/2, (cᵢ + cⱼ)/2 for i < j)`. -/
def beta : List ℚ → ℚ
  | [] => 0
  | c :: cs => min (beta cs) (min (c / 2) (pairMin c cs))

lemma pairMin_le (c : ℚ) : ∀ ds : List ℚ, ∀ d ∈ ds, pairMin c ds ≤ (c + d) / 2
  | [], d, h => absurd h List.not_mem_nil
  | d' :: ds, d, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (pairMin_le c ds d h)

lemma beta_le_zero : ∀ l : List ℚ, beta l ≤ 0
  | [] => le_rfl
  | c :: cs => (min_le_left _ _).trans (beta_le_zero cs)

lemma beta_le_half : ∀ l : List ℚ, ∀ c ∈ l, 2 * beta l ≤ c
  | [], c, h => absurd h List.not_mem_nil
  | c' :: cs, c, h => by
      rcases List.mem_cons.mp h with rfl | h
      · have : beta (c :: cs) ≤ c / 2 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      · have h1 : beta (c' :: cs) ≤ beta cs := min_le_left _ _
        have h2 := beta_le_half cs c h
        linarith

lemma beta_le_pair : ∀ l : List ℚ, ∀ c d : ℚ, [c, d].Sublist l → 2 * beta l ≤ c + d
  | [], c, d, h => by simp at h
  | x :: xs, c, d, h => by
      rcases List.sublist_cons_iff.mp h with h | ⟨r, hr, h⟩
      · have h1 := beta_le_pair xs c d h
        have h2 : beta (x :: xs) ≤ beta xs := min_le_left _ _
        linarith
      · simp only [List.cons.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have hd : d ∈ xs := List.singleton_sublist.mp h
        have h1 : beta (c :: xs) ≤ pairMin c xs := (min_le_right _ _).trans (min_le_right _ _)
        have h2 := pairMin_le c xs d hd
        linarith

/-- **The greedy bound.** Masses `mᵢ ∈ [0, M/2]` with `Σ mᵢ ≤ M` (the vertices of this polytope
are the vectors with at most two entries `M/2`). -/
theorem greedy (ps : List (ℚ × ℚ)) (M : ℚ) (h0 : ∀ p ∈ ps, 0 ≤ p.1)
    (h2 : ∀ p ∈ ps, 2 * p.1 ≤ M) (hs : (ps.map Prod.fst).sum ≤ M) :
    M * beta (ps.map Prod.snd) ≤ (ps.map fun p => p.1 * p.2).sum := by
  have hβ0 : beta (ps.map Prod.snd) ≤ 0 := beta_le_zero _
  by_cases hall : ∀ p ∈ ps, beta (ps.map Prod.snd) ≤ p.2
  · have hS0 : 0 ≤ (ps.map Prod.fst).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact h0 p hp
    calc M * beta (ps.map Prod.snd)
        ≤ (ps.map Prod.fst).sum * beta (ps.map Prod.snd) := by nlinarith
      _ = (ps.map fun p => p.1 * beta (ps.map Prod.snd)).sum := by
          rw [List.sum_map_mul_right]
      _ ≤ (ps.map fun p => p.1 * p.2).sum :=
          List.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hall p hp) (h0 p hp)
  · push_neg at hall
    obtain ⟨p, hp, hlt⟩ := hall
    have hpc : 2 * beta (ps.map Prod.snd) ≤ p.2 :=
      beta_le_half _ _ (List.mem_map_of_mem hp)
    have hp0 := h0 p hp
    have hp2 := h2 p hp
    obtain ⟨l1, l2, hps⟩ := List.append_of_mem hp
    have hc : ∀ q ∈ l1 ++ l2, 2 * beta (ps.map Prod.snd) - p.2 ≤ q.2 := by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · have : [q.2, p.2].Sublist (ps.map Prod.snd) := by
          rw [hps, List.map_append, List.map_cons]
          exact (List.singleton_sublist.mpr (List.mem_map_of_mem hq)).append
            (List.singleton_sublist.mpr List.mem_cons_self)
        have := beta_le_pair _ _ _ this
        linarith
      · have : [p.2, q.2].Sublist (ps.map Prod.snd) := by
          rw [hps, List.map_append, List.map_cons]
          exact (List.nil_sublist _).append
            (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr (List.mem_map_of_mem hq)))
        have := beta_le_pair _ _ _ this
        linarith
    have hR0 : 0 ≤ ((l1 ++ l2).map Prod.fst).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact h0 q (by rw [hps]; rcases List.mem_append.mp hq with h | h <;> simp [h])
    have hlow : ((l1 ++ l2).map Prod.fst).sum * (2 * beta (ps.map Prod.snd) - p.2) ≤
        ((l1 ++ l2).map fun q => q.1 * q.2).sum := by
      rw [← List.sum_map_mul_right]
      exact List.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hc q hq)
        (h0 q (by rw [hps]; rcases List.mem_append.mp hq with h | h <;> simp [h]))
    have hsum : (ps.map fun q => q.1 * q.2).sum = p.1 * p.2 + ((l1 ++ l2).map fun q => q.1 * q.2).sum := by
      rw [hps]; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; ring
    have hsM : p.1 + ((l1 ++ l2).map Prod.fst).sum ≤ M := by
      have : (ps.map Prod.fst).sum = p.1 + ((l1 ++ l2).map Prod.fst).sum := by
        rw [hps]; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; ring
      linarith
    rw [hsum]
    rcases le_total ((l1 ++ l2).map Prod.fst).sum p.1 with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hpc),
        mul_nonneg (by linarith : (0 : ℚ) ≤ M - 2 * p.1) (by linarith : (0 : ℚ) ≤ -beta (ps.map Prod.snd))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hlt.le),
        mul_nonneg (by linarith : (0 : ℚ) ≤ M - p.1 - ((l1 ++ l2).map Prod.fst).sum)
          (by linarith : (0 : ℚ) ≤ -beta (ps.map Prod.snd))]

/-! ## The DP on a tree -/

section DP

variable {E : Type*} (a : Option E → ℚ)

mutual
/-- DP value at the node `o` with subtree `d`. -/
def dpv (o : Option E) : WT E → ℚ
  | node cs => a o + beta (dpL o cs)
/-- The children's values relative to `a o`. -/
def dpL (o : Option E) : List (E × WT E) → List ℚ
  | [] => []
  | (e, d) :: cs => (dpv (some e) d - a o) :: dpL o cs
end

@[simp] lemma dpv_node (o : Option E) (cs : List (E × WT E)) :
    dpv a o (node cs) = a o + beta (dpL a o cs) := by simp [dpv]
@[simp] lemma dpL_nil (o : Option E) : dpL a o ([] : List (E × WT E)) = [] := by simp [dpL]
@[simp] lemma dpL_cons (o : Option E) (e : E) (d : WT E) (cs : List (E × WT E)) :
    dpL a o ((e, d) :: cs) = (dpv a (some e) d - a o) :: dpL a o cs := by simp [dpL]

lemma length_dpL (o : Option E) : ∀ cs : List (E × WT E), (dpL a o cs).length = cs.length
  | [] => by simp
  | (e, d) :: cs => by simp [length_dpL o cs]

/-- `Σ mᵢ · dpv(childᵢ)`. -/
def dpSum (ms : List ℚ) (K : List (E × WT E)) : ℚ :=
  (List.zipWith (fun x q => x * dpv a (some q.1) q.2) ms K).sum

lemma zip_dpL (o : Option E) : ∀ (ms : List ℚ) (K : List (E × WT E)), ms.length = K.length →
    ((ms.zip (dpL a o K)).map fun p => p.1 * p.2).sum = dpSum a ms K - ms.sum * a o
  | [], [], _ => by simp [dpSum]
  | x :: ms, (e, d) :: K, h => by
      have := zip_dpL o ms K (by simpa using h)
      simp only [dpSum] at this ⊢
      simp only [dpL_cons, List.zip_cons_cons, List.map_cons, List.sum_cons,
        List.zipWith_cons_cons, this]
      ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- The greedy bound applied at a node: `M · dpv a o (node K) ≤ (M − Σ m) a o + Σ m · dpv`. -/
lemma dp_step (o : Option E) (M : ℚ) (ms : List ℚ) (K : List (E × WT E))
    (hl : ms.length = K.length) (h0 : ∀ x ∈ ms, 0 ≤ x) (h2 : ∀ x ∈ ms, 2 * x ≤ M)
    (hs : ms.sum ≤ M) :
    M * dpv a o (node K) ≤ (M - ms.sum) * a o + dpSum a ms K := by
  have hl' : ms.length = (dpL a o K).length := by rw [length_dpL]; exact hl
  have g := greedy (ms.zip (dpL a o K)) M
    (fun p hp => h0 _ (List.of_mem_zip hp).1) (fun p hp => h2 _ (List.of_mem_zip hp).1)
    (by rw [List.map_fst_zip hl'.le]; exact hs)
  rw [List.map_snd_zip hl'.ge, zip_dpL a o ms K hl] at g
  rw [dpv_node]
  nlinarith

end DP

/-! ## The walk distribution is a relaxed flow -/

section Flow

variable {E : Type*} [DecidableEq E] (a : Option E → ℚ) (R : E → Prop) [DecidablePred R]

/-- The node of the contracted tree where the leaf `z` of the forest `cs` hangs, when the root
of `cs` lies in the cluster `o`. -/
def clusAt (o : Option E) (z : E) (cs : List (E × WT E)) : Option E :=
  if R z then some z else (clusL R z cs).elim o some

lemma clusAt_self (o : Option E) (e : E) (d : WT E) (cs : List (E × WT E)) :
    clusAt R o e ((e, d) :: cs) = if R e then some e else o := by
  simp [clusAt, clusL_cons]

lemma clusAt_rest (o : Option E) {z e : E} {d : WT E} {cs : List (E × WT E)} (h1 : e ≠ z)
    (h2 : z ∉ edges d) : clusAt R o z ((e, d) :: cs) = clusAt R o z cs := by
  unfold clusAt; rw [clusL_cons, if_neg h1, if_neg h2]

lemma clusAt_sub (o : Option E) {z e : E} {d : WT E} {cs : List (E × WT E)} (h1 : e ≠ z)
    (h2 : z ∈ edges d) :
    clusAt R o z ((e, d) :: cs) = clusAt R (if R e then some e else o) z d.kids := by
  unfold clusAt; rw [clusL_cons, if_neg h1, if_pos h2]
  by_cases hz : R z
  · rw [if_pos hz, if_pos hz]
  · rw [if_neg hz, if_neg hz]
    have : clus R z d = clusL R z d.kids := by cases d; simp
    rw [this]
    cases clusL R z d.kids with
    | none => by_cases he : R e <;> simp [he]
    | some x => simp

/-- Contribution of the leaves of the forest `cs`, every edge of which receives mass `m`. -/
def leafSum (o : Option E) (m : ℚ) (cs : List (E × WT E)) : ℚ :=
  ((leafMassL m cs).map fun p => p.2 * a (clusAt R o p.1 cs)).sum

/-- The masses `ms` sent through the kept edges at the top of `contractL R cs`: each at most `m`,
in total at most the mass of the forest, and the leaves contribute at least what the DP charges. -/
def FlowS (o : Option E) (m : ℚ) (cs : List (E × WT E)) : Prop :=
  ∃ ms : List ℚ, ms.length = (contractL R cs).length ∧ (∀ x ∈ ms, 0 ≤ x ∧ x ≤ m) ∧
    ms.sum ≤ m * cs.length ∧
    (m * cs.length - ms.sum) * a o + dpSum a ms (contractL R cs) ≤ leafSum a R o m cs

lemma kids_length_two {d : WT E} (h : IsSkelN d) (hk : d.kids ≠ []) : 2 ≤ d.kids.length := by
  cases d with
  | node ks =>
    simp only [isSkelN_node] at h
    simp only [kids_node] at hk ⊢
    have := List.length_pos_iff.mpr hk
    omega

mutual
theorem flowT (o : Option E) (m : ℚ) : ∀ d : WT E, 0 ≤ m → (edges d).Nodup →
    IsSkelL d.kids → FlowS a R o m d.kids
  | node ks, hm, hnd, hsk => flowL o m ks hm (by simpa using hnd) (by simpa using hsk)
theorem flowL (o : Option E) (m : ℚ) : ∀ cs : List (E × WT E), 0 ≤ m → (edgesL cs).Nodup →
    IsSkelL cs → FlowS a R o m cs
  | [], _, _, _ => ⟨[], by simp, by simp, by simp, by simp [dpSum, leafSum]⟩
  | (e, d) :: cs, hm, hnd, hsk => by
      rw [nodup_cons_iff] at hnd
      obtain ⟨hed, hecs, hndd, hndcs, hdisj⟩ := hnd
      rw [isSkelL_cons] at hsk
      obtain ⟨hskd, hskcs⟩ := hsk
      obtain ⟨ms2, hl2, hb2, hs2, hf2⟩ := flowL o m cs hm hndcs hskcs
      have hkd : IsSkelL d.kids := by cases d; exact ((isSkelN_node _).mp hskd).2
      obtain ⟨ms1, hl1, hb1, hs1, hf1⟩ := flowT (if R e then some e else o)
        (m / d.kids.length) d (div_nonneg hm (Nat.cast_nonneg _)) hndd hkd
      have hrest : ((leafMassL m cs).map fun p => p.2 * a (clusAt R o p.1 ((e, d) :: cs))) =
          (leafMassL m cs).map fun p => p.2 * a (clusAt R o p.1 cs) := by
        apply List.map_congr_left
        intro p hp
        have hz := leavesL_sub_edgesL _ _ (mem_leaves_of_leafMassL _ _ p hp)
        rw [clusAt_rest R o (fun h => hecs (by rw [h]; exact hz)) (fun h => hdisj _ h hz)]
      have hsplit : leafSum a R o m ((e, d) :: cs) =
          ((if d.kids.isEmpty then [(e, m)] else leafMass m d).map
            fun p => p.2 * a (clusAt R o p.1 ((e, d) :: cs))).sum + leafSum a R o m cs := by
        unfold leafSum
        rw [leafMassL_cons, List.map_append, List.sum_append, hrest]
      have hlen : ((((e, d) :: cs).length : ℕ) : ℚ) = 1 + cs.length := by
        simp; ring
      by_cases hk : d.kids = []
      · -- a leaf edge
        have hE : (if d.kids.isEmpty then [(e, m)] else leafMass m d) = [(e, m)] := by simp [hk]
        rw [hE, List.map_singleton, List.sum_singleton, clusAt_self] at hsplit
        have hcd : contract R d = node [] := by
          cases d with | node ks => simp only [kids_node] at hk; subst hk; simp
        by_cases hRe : R e
        · refine ⟨m :: ms2, ?_, ?_, ?_, ?_⟩
          · rw [contractL_cons, if_pos hRe]; simp [hl2]
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨hm, le_rfl⟩
            · exact hb2 x hx
          · rw [hlen, List.sum_cons]; linarith
          · rw [hsplit, if_pos hRe, contractL_cons, if_pos hRe, hlen, List.sum_cons]
            simp only [dpSum, List.zipWith_cons_cons, List.sum_cons, hcd, dpv_node, dpL_nil] at hf2 ⊢
            simp only [beta]
            linarith
        · refine ⟨ms2, ?_, hb2, ?_, ?_⟩
          · rw [contractL_cons, if_neg hRe, hcd]; simp [hl2]
          · rw [hlen]; nlinarith
          · rw [hsplit, if_neg hRe, contractL_cons, if_neg hRe, hcd, hlen]
            simp only [kids_node, List.nil_append]
            linarith
      · -- an inner edge: the subtree's leaves
        have hE : (if d.kids.isEmpty then [(e, m)] else leafMass m d) = leafMass m d := by
          simp [hk]
        have hm' : leafMass m d = leafMassL (m / d.kids.length) d.kids := by
          cases d; simp
        have hsub : ((leafMass m d).map fun p => p.2 * a (clusAt R o p.1 ((e, d) :: cs))).sum =
            leafSum a R (if R e then some e else o) (m / d.kids.length) d.kids := by
          unfold leafSum
          rw [hm']
          congr 1
          apply List.map_congr_left
          intro p hp
          have hz : p.1 ∈ edges d := by
            have := leavesL_sub_edgesL _ _ (mem_leaves_of_leafMassL _ _ p hp)
            cases d; simpa using this
          rw [clusAt_sub R o (fun h => hed (by rw [h]; exact hz)) hz]
        rw [hE, hsub] at hsplit
        have h2k := kids_length_two hskd hk
        have hkpos : (0 : ℚ) < d.kids.length := by exact_mod_cast (by omega : 0 < d.kids.length)
        have hmm : m / d.kids.length * d.kids.length = m := by field_simp
        have hmhalf : 2 * (m / d.kids.length) ≤ m := by
          rw [mul_div_assoc', div_le_iff₀ hkpos]
          have : (2 : ℚ) ≤ d.kids.length := by exact_mod_cast h2k
          nlinarith
        rw [hmm] at hs1 hf1
        have hcd : contract R d = node (contractL R d.kids) := by cases d; simp
        by_cases hRe : R e
        · rw [if_pos hRe] at hf1 hsplit
          have hstep := dp_step a (some e) m ms1 (contractL R d.kids) hl1
            (fun x hx => (hb1 x hx).1) (fun x hx => le_trans (by linarith [(hb1 x hx).2]) hmhalf)
            hs1
          refine ⟨m :: ms2, ?_, ?_, ?_, ?_⟩
          · rw [contractL_cons, if_pos hRe]; simp [hl2]
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨hm, le_rfl⟩
            · exact hb2 x hx
          · rw [hlen, List.sum_cons]; linarith
          · rw [hsplit, contractL_cons, if_pos hRe, hlen, List.sum_cons]
            simp only [dpSum, List.zipWith_cons_cons, List.sum_cons] at hf2 ⊢
            rw [hcd]
            linarith
        · rw [if_neg hRe] at hf1 hsplit
          refine ⟨ms1 ++ ms2, ?_, ?_, ?_, ?_⟩
          · rw [contractL_cons, if_neg hRe, kids_contract]; simp [hl1, hl2]
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact ⟨(hb1 x hx).1, le_trans (hb1 x hx).2 (by linarith)⟩
            · exact hb2 x hx
          · rw [hlen, List.sum_append]; linarith
          · rw [hsplit, contractL_cons, if_neg hRe, kids_contract, hlen, List.sum_append]
            have : dpSum a (ms1 ++ ms2) (contractL R d.kids ++ contractL R cs) =
                dpSum a ms1 (contractL R d.kids) + dpSum a ms2 (contractL R cs) := by
              simp only [dpSum]; rw [List.zipWith_append hl1, List.sum_append]
            rw [this]
            linarith
end

/-- **The DP lower bound for the walk distribution** (unique centroid at the root of `W`). -/
theorem flow_root (W : WT E) (hnd : (edges W).Nodup) (hsk : IsSkelL W.kids)
    (hroot : 2 ≤ W.kids.length) :
    dpv a none (contract R W) ≤ ((leafMass 1 W).map fun p => p.2 * a (clusW R p.1 W)).sum := by
  obtain ⟨ks⟩ := W
  simp only [kids_node] at hsk hroot
  have hkpos : (0 : ℚ) < ks.length := by exact_mod_cast (by omega : 0 < ks.length)
  obtain ⟨ms, hl, hb, hs, hf⟩ := flowL a R none (1 / ks.length) ks
    (div_nonneg zero_le_one hkpos.le) (by simpa using hnd) hsk
  have hone : 1 / (ks.length : ℚ) * ks.length = 1 := by field_simp
  rw [hone] at hs hf
  have hhalf : 2 * (1 / (ks.length : ℚ)) ≤ 1 := by
    rw [mul_one_div, div_le_one hkpos]; exact_mod_cast hroot
  have hstep := dp_step a none 1 ms (contractL R ks) hl (fun x hx => (hb x hx).1)
    (fun x hx => le_trans (by linarith [(hb x hx).2]) hhalf) hs
  have hclus : ∀ z, clusAt R none z ks = clusW R z (node ks) := by
    intro z
    unfold clusAt clusW
    split_ifs
    · rfl
    · simp only [clus_node]; cases clusL R z ks <;> rfl
  have hls : leafSum a R none (1 / ks.length) ks =
      ((leafMass 1 (node ks)).map fun p => p.2 * a (clusW R p.1 (node ks))).sum := by
    unfold leafSum; simp only [leafMass_node, hclus]
  rw [contract_node]
  linarith

end Flow

end WT
end Transmission
