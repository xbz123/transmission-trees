/-
  (C0) on a skeleton, bicentroid (variance proof v2, §3 and §7).

  The tree is rooted at `g`, the central edge `eh` (to `h`, length `1`) first; both sides have the
  same size `B`.  The lengths are written in pair coordinates `y_{fe} = x_f x_e / B` (`f` on the
  `h` side, `e` on the `g` side), the central edge is set to `1`.  The slack polynomial then has
  only nonnegative coefficients: degree `≥ 6` vanish (`F` has degree `≤ 5`), and the others are
  bounded below by the DP of the midpoint walk (`coeff_GB_local`, `flow_bi`), which the finite
  check bounds by `0` (`checkerBi_unique`).
-/
import Transmission.Variance.Skel.BiA
import Transmission.Variance.Skel.Relabel
import Transmission.Variance.Skel.C0Main

namespace Transmission

open WT MvPolynomial Finsupp

set_option linter.unusedSectionVars false

/-! ## Relabelling (the bicentroid check for arbitrary edge types) -/

section Relabel

variable {E : Type*} [DecidableEq E]

lemma dpB_map {E' : Type*} (a : Option E' → ℚ) (g : E → E') (eh : E) (dh : WT E)
    (cs : List (E × WT E)) :
    dpB a (map g (node ((eh, dh) :: cs))) = dpB (fun x => a (x.map g)) (node ((eh, dh) :: cs)) := by
  simp only [map_node, mapL_cons, dpB, dp1, kids_map]
  rw [show (Option.some (g eh) : Option E') = (Option.some eh).map g from rfl,
    dpL_map a g (Option.some eh) dh.kids]
  rw [show (none : Option E') = (none : Option E).map g from rfl, dpL_map a g none cs]

variable {es : List E}

lemma subB_rename (eh : E) (heh : eh ∈ es) (e : E) :
    (rename (ixE es) (subB eh e) : MvPolynomial ℕ ℚ) = subB (ixE es eh) (ixE es e) := by
  unfold subB
  by_cases he : e = eh
  · subst he; simp
  · rw [if_neg he, if_neg (fun h => he (ixE_inj heh h.symm).symm), rename_X]

lemma PhiB_rename (T : WT E) (hT : edges T = es) (eh : E) (heh : eh ∈ es) (o : Option E) :
    PhiB (map (ixE es) T) (ixE es eh) (o.map (ixE es)) = rename (ixE es) (PhiB T eh o) := by
  unfold PhiB
  rw [phi_rename T hT o, aeval_rename, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext e
  exact (subB_rename eh heh e).symm

lemma aFB_rename (U : Finset (E × E)) (hU : ∀ q ∈ U, q.1 ∈ es ∧ q.2 ∈ es) (T : WT E)
    (hT : edges T = es) (eh : E) (heh : eh ∈ es) (c' : E × E →₀ ℕ) (hc' : c'.support ⊆ U)
    (o : Option E) :
    aFB (map (ixE es) T) (U.image (ixP es)) (ixE es eh) (mapDomain (ixP es) c') (o.map (ixE es)) =
      aFB T U eh c' o := by
  unfold aFB
  rw [PhiB_rename T hT eh heh o, aeval_rename_sig U hU,
    coeff_rename_injOn (ixP es) (↑U) (ixP_injOn U hU) _ _ (by exact_mod_cast hc')
      (fun d hd => by exact_mod_cast support_aeval_sig U _ d hd)]

end Relabel

/-- **The bicentroid finite check** (v2, §7): for every tree `T` with the central edge `eh`
first, and every pair monomial `c` of degree `≤ 5` of pairs (`h` side, `g` side) using all other
edges, the DP bound of the midpoint walk is nonnegative. -/
theorem checkerBi_unique {E : Type*} [DecidableEq E] (eh : E) (dh : WT E) (cs : List (E × WT E))
    (hnd : (edges (node ((eh, dh) :: cs))).Nodup) (c : E × E →₀ ℕ) (hc : degree c ≤ 5)
    (hcr : ∀ q ∈ c.support, q.1 ∈ edges dh ∧ q.2 ∈ edgesL cs)
    (hE : ∀ e, e ∈ edges (node ((eh, dh) :: cs)) ↔ e = eh ∨ e ∈ Eset c) :
    0 ≤ dpB (aFB (node ((eh, dh) :: cs)) c.support eh c) (node ((eh, dh) :: cs)) := by
  set es := edges (node ((eh, dh) :: cs)) with hes
  have hU : ∀ q ∈ c.support, q.1 ∈ es ∧ q.2 ∈ es := fun q hq =>
    ⟨(hE _).mpr (Or.inr (Finset.mem_biUnion.mpr ⟨q, hq, by simp⟩)),
      (hE _).mpr (Or.inr (Finset.mem_biUnion.mpr ⟨q, hq, by simp⟩))⟩
  have hehm : eh ∈ es := (hE eh).mpr (Or.inl rfl)
  have hinjU := ixP_injOn c.support hU
  have hsupp : (mapDomain (ixP es) c).support = c.support.image (ixP es) :=
    Finsupp.mapDomain_support_of_injOn c hinjU
  have hmapT : map (ixE es) (node ((eh, dh) :: cs)) =
      node ((ixE es eh, map (ixE es) dh) :: mapL (ixE es) cs) := by
    simp only [map_node, mapL_cons]
  have key := checkerBi_canon es.length (ixE es eh) (map (ixE es) dh) (mapL (ixE es) cs)
    (by rw [← hmapT, edges_map]; exact map_idxOf es hnd) (mapDomain (ixP es) c)
    (by rw [degree_mapDomain]; exact hc) ?_ ?_
  · rw [← hmapT, hsupp, dpB_map] at key
    convert key using 2
    funext x
    exact (aFB_rename c.support hU _ rfl eh hehm c subset_rfl x).symm
  · intro q' hq'
    rw [hsupp, Finset.mem_image] at hq'
    obtain ⟨q, hq, rfl⟩ := hq'
    obtain ⟨h1, h2⟩ := hcr q hq
    exact ⟨by rw [edges_map]; exact List.mem_map_of_mem h1,
      by rw [edgesL_mapL]; exact List.mem_map_of_mem h2⟩
  · intro e'
    rw [← hmapT, edges_map, Eset_rename c.support hU c subset_rfl, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      rcases (hE e).mp he with h | h
      · left; rw [h]
      · right; exact ⟨e, h, rfl⟩
    · rintro (h | ⟨e, he, rfl⟩)
      · exact ⟨eh, hehm, h.symm⟩
      · exact ⟨e, (hE e).mpr (Or.inr he), rfl⟩

variable {E : Type*} [DecidableEq E]

/-! ## Locality of the slack polynomial as a polynomial identity -/

section Kill

variable (R : E → Prop) [DecidablePred R]

theorem kill_Fpoly_pend (l : List (E × ℚ)) (W : WT E) (hnd : (edges W).Nodup)
    (hl : ∀ p ∈ l, p.1 ∈ leaves W) :
    kill R (Fpoly l W) =
      D900 (npts X (contract R W)) -
        (l.map fun p : E × ℚ => C p.2 * (V900 X (contract R W) -
          V900 (labO X (-1)) (pendO (clusW R p.1 W) (contract R W)))).sum := by
  simp only [Fpoly, map_sub, D900_map, kill_npts_X, map_list_sum, List.map_map]
  congr 1
  refine congrArg (fun L : List (MvPolynomial E ℚ) => L.sum) (List.map_congr_left fun p hp => ?_)
  simp only [Function.comp_apply, map_mul, kill_C, map_sub, kill_V900_X, kill_V900_Xdec]
  rw [labK_eq, V900_leaf_local R p.1 X (-1) W hnd (hl p hp)]

/-- With total mass `1`: the contraction of `F` is the walk average of the leaf terms. -/
theorem kill_Fpoly_phi (l : List (E × ℚ)) (W : WT E) (hnd : (edges W).Nodup)
    (hl : ∀ p ∈ l, p.1 ∈ leaves W) (htot : tot l = 1) :
    kill R (Fpoly l W) = (l.map fun p => C p.2 * PhiP (contract R W) (clusW R p.1 W)).sum := by
  rw [kill_Fpoly_pend R l W hnd hl, list_sum_C_mul_sub, htot, C_1, one_mul]
  simp only [PhiP]
  rw [list_sum_C_mul_add, htot, C_1, one_mul]
  ring

end Kill

/-! ## Coefficients in pair coordinates with the central edge set to `1` -/

/-- **Locality** (bicentroid). -/
theorem coeff_GB_local (W : WT E) (hnd : (edges W).Nodup) (l : List (E × ℚ))
    (hl : ∀ p ∈ l, p.1 ∈ leaves W) (htot : tot l = 1) (eh : E)
    (V U : Finset (E × E)) (hUV : U ⊆ V) (c' : E × E →₀ ℕ) (hc' : c'.support ⊆ U)
    (S : E → Prop) [DecidablePred S] (hS : ∀ e ∈ Eset c', S e) (hSeh : S eh) :
    (aeval (sig V) (aeval (subB eh) (Fpoly l W))).coeff c' =
      (l.map fun p => p.2 * aFB (contract S W) U eh c' (clusW S p.1 W)).sum := by
  set I := (Finset.Iic c').image (img c') with hIdef
  have hI : ∀ a ≤ c', img c' a ∈ I :=
    fun a ha => Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr ha)
  set T := contract S W with hT
  set Q : MvPolynomial E ℚ := (l.map fun p => C p.2 * PhiP T (clusW S p.1 W)).sum with hQdef
  have hQ : ∀ m ∈ I, (aeval (subB eh) (Fpoly l W)).coeff m = (aeval (subB eh) Q).coeff m := by
    intro m hm
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
    have hsm : ∀ e ∈ (img c' a).support, S e :=
      fun e he => hS e (support_img_sub (Finset.mem_Iic.mp ha) he)
    rw [← coeff_kill (R := S) _ hsm, kill_aeval_subB S eh hSeh,
      kill_Fpoly_phi S l W hnd hl htot]
  rw [coeff_bind_img V _ c' I hI,
    Finset.sum_congr rfl (fun m hm => by rw [hQ m hm, sigPow_restrict U V hUV _ _ hc']),
    ← coeff_bind_img U _ c' I hI]
  have : aeval (sig U) (aeval (subB eh) Q) = (l.map fun p =>
      C p.2 * aeval (sig U) (PhiB T eh (clusW S p.1 W))).sum := by
    rw [hQdef, map_list_sum, map_list_sum, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    simp [map_mul, PhiB]
  rw [this, coeff_list_sum_C_mul]
  rfl

/-! ## High degrees vanish -/

lemma aeval_subB_monomial (eh : E) (n : E →₀ ℕ) (a : ℚ) :
    aeval (subB eh) (monomial n a) = monomial (n.erase eh) a := by
  rw [aeval_monomial, monomial_eq, algebraMap_eq]
  congr 1
  unfold Finsupp.prod
  rw [Finsupp.support_erase]
  have h1 : ∀ i ∈ n.support, subB eh i ^ n i = if i = eh then 1 else X i ^ n i := by
    intro i _
    unfold subB
    split_ifs <;> simp
  rw [Finset.prod_congr rfl h1, Finset.prod_ite, Finset.prod_const_one, one_mul]
  have h2 : n.support.filter (fun i => ¬ i = eh) = n.support.erase eh := by
    ext i; simp [and_comm]
  rw [h2]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Finsupp.erase_ne (Finset.ne_of_mem_erase hi)]

lemma coeff_aeval_subB_high (eh : E) (P : MvPolynomial E ℚ) (k : ℕ)
    (hP : ∀ n, k ≤ degree n → P.coeff n = 0) (m : E →₀ ℕ) (hm : k ≤ degree m) :
    (aeval (subB eh) P).coeff m = 0 := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  apply Finset.sum_eq_zero
  intro n hn
  rw [aeval_subB_monomial, coeff_monomial]
  split_ifs with h
  · exfalso
    apply MvPolynomial.mem_support_iff.mp hn
    apply hP
    have hle : degree (n.erase eh) ≤ degree n := by
      apply degree_mono
      intro i
      rw [Finsupp.erase_apply]
      split_ifs <;> simp
    rw [h] at hle
    omega
  · rfl

/-- **Degrees** for a general walk distribution: the slack polynomial has no terms of degree
`≥ 6` (`≤ 3` likewise). -/
theorem coeff_Fpoly_deg' (W : WT E) (hnd : (edges W).Nodup) (l : List (E × ℚ))
    (hl : ∀ p ∈ l, p.1 ∈ leaves W) (htot : tot l = 1) (m : E →₀ ℕ)
    (hm : degree m ≤ 3 ∨ 6 ≤ degree m) :
    (Fpoly l W).coeff m = 0 := by
  by_cases h7 : 7 ≤ degree m
  · exact coeff_Fpoly_high _ W m h7
  have hd : degree m ≤ 3 ∨ degree m = 6 := by omega
  by_cases hsub : ∀ e ∈ m.support, e ∈ edges W
  swap
  · rw [← kill_Fpoly, coeff_kill_out _ m hsub]
  rw [coeff_Fpoly_pend (R := (· ∈ m.support)) _ W hnd hl m (fun e he => he)]
  rw [list_sum_C_mul_sub, htot, C_1, one_mul]
  set T := contract (· ∈ m.support) W with hT
  have hET : ∀ e, e ∈ edges T ↔ e ∈ edges W ∧ e ∈ m.support := by
    intro e; rw [hT, edges_contract, List.mem_filter, decide_eq_true_iff]
  have hndT : (edges T).Nodup := by rw [hT, edges_contract]; exact hnd.filter _
  have hmT : ∀ e, e ∈ m.support ↔ e ∈ edges T := fun e =>
    ⟨fun he => (hET e).mpr ⟨hsub e he, he⟩, fun he => ((hET e).mp he).2⟩
  have hzero : ∀ o, (∀ a, o = Option.some a → a ∈ edges T) →
      (V900 (labO X (-1)) (pendO o T) : MvPolynomial E ℚ).coeff m =
        -(D900 (npts X T) - V900 X T : MvPolynomial E ℚ).coeff m := by
    intro o ho
    have := coeff_phiR_small T hndT o ho m hmT hd
    unfold phiR at this
    rw [MvPolynomial.coeff_add] at this
    linarith
  rw [show (D900 (npts X T) - (V900 X T - (l.map fun p => C p.2 *
      V900 (labO X (-1)) (pendO (clusW (· ∈ m.support) p.1 W) T)).sum) : MvPolynomial E ℚ) =
      (D900 (npts X T) - V900 X T : MvPolynomial E ℚ) + (l.map fun p => C p.2 *
      V900 (labO X (-1)) (pendO (clusW (· ∈ m.support) p.1 W) T)).sum by ring]
  rw [MvPolynomial.coeff_add, coeff_list_sum_C_mul]
  rw [List.map_congr_left (fun p hp => by
    rw [hzero _ (fun a ha => clusW_mem _ p.1 W (leaves_sub_edges _ _ (hl p hp)) a ha)])]
  have key : ∀ (l : List (E × ℚ)) (K : ℚ), (l.map fun p => p.2 * -K).sum = -K * tot l := by
    intro l K
    induction l with
    | nil => simp [tot]
    | cons p l ih => simp only [List.map_cons, List.sum_cons, ih, tot]; ring
  rw [key, htot]
  ring

/-- **Degree `≥ 6` coefficients vanish** in pair coordinates. -/
theorem coeff_GB_high (W : WT E) (hnd : (edges W).Nodup) (l : List (E × ℚ))
    (hl : ∀ p ∈ l, p.1 ∈ leaves W) (htot : tot l = 1) (eh : E) (V : Finset (E × E))
    (c : E × E →₀ ℕ) (hc : 6 ≤ degree c) :
    (aeval (sig V) (aeval (subB eh) (Fpoly l W))).coeff c = 0 := by
  set I := (Finset.Iic c).image (img c) with hIdef
  have hI : ∀ a ≤ c, img c a ∈ I :=
    fun a ha => Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr ha)
  rw [coeff_bind_img V _ c I hI]
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
  rw [coeff_aeval_subB_high eh _ 6 (fun n hn => coeff_Fpoly_deg' W hnd l hl htot n (Or.inr hn))
    _ (by rw [degree_img (Finset.mem_Iic.mp ha)]; exact hc), zero_mul]

/-! ## The midpoint walk -/

lemma tot_leafMassBi (eh : E) (Dh : WT E) (cs : List (E × WT E)) (hcs : cs ≠ [])
    (hDh : Dh.kids ≠ []) : tot (leafMassBi (node ((eh, Dh) :: cs))) = 1 := by
  simp only [leafMassBi, tot_append, tot_leafMassL, tot_leafMass _ Dh hDh]
  have : (0 : ℚ) < cs.length := by exact_mod_cast List.length_pos_iff.mpr hcs
  field_simp
  ring

lemma leaves_leafMassBi (eh : E) (Dh : WT E) (cs : List (E × WT E)) (hDh : Dh.kids ≠ []) :
    ∀ p ∈ leafMassBi (node ((eh, Dh) :: cs)), p.1 ∈ leaves (node ((eh, Dh) :: cs)) := by
  intro p hp
  simp only [leafMassBi, List.mem_append] at hp
  simp only [leaves_node, leavesL_cons, List.mem_append]
  have hne : Dh.kids.isEmpty = false := by simpa using hDh
  rw [if_neg (by simp [hne])]
  rcases hp with hp | hp
  · exact Or.inr (mem_leaves_of_leafMassL _ _ p hp)
  · exact Or.inl (mem_leaves_of_leafMass _ _ p hp)

/-! ## The assembly -/

/-- **(C0) on a skeleton, bicentroid** `c–h` (the edge to `h` first, of length `1`). -/
theorem C0_skel_bi (eh : E) (Dh : WT E) (cs : List (E × WT E)) (x : E → ℕ)
    (hnd : (edges (node ((eh, Dh) :: cs))).Nodup)
    (hx : ∀ e ∈ edges (node ((eh, Dh) :: cs)), 1 ≤ x e) (hxh : x eh = 1)
    (hskh : IsSkelL Dh.kids) (hsk : IsSkelL cs) (hcs : cs ≠ []) (hDh : Dh.kids ≠ [])
    (hcent : bsum (lenQ x) Dh = bsum (lenQ x) (node cs)) :
    ((leafMassBi (node ((eh, Dh) :: cs))).map fun p =>
        p.2 * (V900 (lenQ x) (node ((eh, Dh) :: cs)) -
          V900 (lenDec x p.1) (node ((eh, Dh) :: cs)))).sum ≤
      D900 (npts (lenQ x) (node ((eh, Dh) :: cs))) := by
  set W := node ((eh, Dh) :: cs) with hW
  set l := leafMassBi W with hl
  have hnd' := hnd
  rw [hW, edges_node, nodup_cons_iff] at hnd'
  obtain ⟨hed, hecs, hndd, hndcs, hdisj⟩ := hnd'
  have htot : tot l = 1 := tot_leafMassBi eh Dh cs hcs hDh
  have hlv : ∀ p ∈ l, p.1 ∈ leaves W := leaves_leafMassBi eh Dh cs hDh
  have hEW : ∀ e, e ∈ edges W ↔ e = eh ∨ e ∈ edges Dh ∨ e ∈ edgesL cs := by
    intro e; simp [hW]
  -- the two sides and the pair coordinates
  set A := (edges Dh).toFinset with hA
  set Bs := (edgesL cs).toFinset with hBs
  set V : Finset (E × E) := A ×ˢ Bs with hV
  set B : ℚ := bsum (lenQ x) Dh with hB
  have hsumA : ∑ f ∈ A, (x f : ℚ) = B := by
    rw [hA, List.sum_toFinset _ hndd, hB, bsum_lenQ, Nat.cast_list_sum, List.map_map]; rfl
  have hsumB : ∑ g ∈ Bs, (x g : ℚ) = B := by
    rw [hBs, List.sum_toFinset _ hndcs, hcent, bsum_lenQ, Nat.cast_list_sum, List.map_map]; rfl
  have hex : ∃ e0, e0 ∈ edges Dh := by
    rcases Dh with ⟨_ | ⟨⟨e0, d0⟩, ks⟩⟩
    · simp at hDh
    · exact ⟨e0, by simp⟩
  have hBpos : 0 < B := by
    obtain ⟨e0, he0'⟩ := hex
    have he0 : e0 ∈ A := by rw [hA, List.mem_toFinset]; exact he0'
    have h1 : (1 : ℚ) ≤ x e0 := by exact_mod_cast hx e0 ((hEW e0).mpr (Or.inr (Or.inl he0')))
    rw [← hsumA]
    have := Finset.single_le_sum (f := fun f => (x f : ℚ)) (fun i _ => Nat.cast_nonneg _) he0
    linarith
  set y : E × E → ℚ := fun q => (x q.1 : ℚ) * x q.2 / B with hy
  have hy0 : ∀ q, 0 ≤ y q := fun q => div_nonneg (by positivity) hBpos.le
  have hsig : ∀ e, eval y (sig V e) = ∑ f ∈ A, ∑ g ∈ Bs, pw e (f, g) * y (f, g) := by
    intro e
    unfold sig
    rw [map_sum, hV, Finset.sum_product]
    simp
  set g0 : E → ℚ := fun e => if e = eh then 1 else eval y (sig V e) with hg0
  have hxe : ∀ e ∈ edges W, lenQ x e = g0 e := by
    intro e he
    simp only [hg0, lenQ]
    rcases (hEW e).mp he with h | h | h
    · subst h; rw [if_pos rfl, hxh]; simp
    · have hne : e ≠ eh := fun h' => hed (h' ▸ h)
      rw [if_neg hne, hsig]
      have hpw : ∀ f ∈ A, ∀ g ∈ Bs, pw e (f, g) * y (f, g) = if f = e then y (e, g) else 0 := by
        intro f _ g hg
        have hge : g ≠ e := fun h' => hdisj e h (h' ▸ List.mem_toFinset.mp hg)
        unfold pw
        by_cases hfe : f = e
        · subst hfe; simp [hge]
        · simp [hfe, hge]
      rw [Finset.sum_congr rfl (fun f hf => Finset.sum_congr rfl (fun g hg => hpw f hf g hg))]
      have : ∀ f ∈ A, (∑ g ∈ Bs, if f = e then y (e, g) else 0) =
          if f = e then ∑ g ∈ Bs, y (e, g) else 0 := by
        intro f _; split_ifs <;> simp
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' A e,
        if_pos (List.mem_toFinset.mpr h)]
      simp only [hy]
      rw [← Finset.sum_div, ← Finset.mul_sum, hsumB, mul_div_assoc, div_self hBpos.ne', mul_one]
    · have hne : e ≠ eh := fun h' => hecs (h' ▸ h)
      rw [if_neg hne, hsig]
      have hpw : ∀ f ∈ A, ∀ g ∈ Bs, pw e (f, g) * y (f, g) = if g = e then y (f, e) else 0 := by
        intro f hf g _
        have hfe : f ≠ e := fun h' => hdisj f (List.mem_toFinset.mp hf) (h' ▸ h)
        unfold pw
        by_cases hge : g = e
        · subst hge; simp [hfe]
        · simp [hfe, hge]
      rw [Finset.sum_congr rfl (fun f hf => Finset.sum_congr rfl (fun g hg => hpw f hf g hg))]
      rw [Finset.sum_congr rfl (fun f _ => by
        rw [Finset.sum_ite_eq' Bs e, if_pos (List.mem_toFinset.mpr h)])]
      simp only [hy]
      rw [← Finset.sum_div, ← Finset.sum_mul, hsumA, mul_div_right_comm, div_self hBpos.ne',
        one_mul]
  -- the polynomial in pair coordinates
  have hFG : eval (lenQ x) (Fpoly l W) =
      eval y (aeval (sig V) (aeval (subB eh) (Fpoly l W))) := by
    rw [eval_aeval, eval_aeval]
    have hg : (fun e => eval (fun e' => eval y (sig V e')) (subB eh e)) = g0 := by
      funext e; simp only [hg0, subB]; split_ifs <;> simp
    rw [hg, eval_Fpoly', eval_Fpoly']
    have hn : npts (lenQ x) W = npts g0 W := by unfold npts; rw [bsum_congr _ hxe]
    rw [hn, V900_congr _ hxe]
    congr 2
    apply List.map_congr_left
    intro p _
    congr 2
    exact V900_congr _ fun e he => by rw [hxe e he]
  -- all coefficients are nonnegative
  have hG : 0 ≤ eval y (aeval (sig V) (aeval (subB eh) (Fpoly l W))) := by
    rw [MvPolynomial.eval_eq]
    apply Finset.sum_nonneg
    intro c hc
    apply mul_nonneg _ (Finset.prod_nonneg fun q _ => pow_nonneg (hy0 q) _)
    have hcV : c.support ⊆ V := support_aeval_sig V _ c hc
    by_cases h6 : 6 ≤ degree c
    · exact (coeff_GB_high W hnd l hlv htot eh V c h6).symm.le
    rw [coeff_GB_local W hnd l hlv htot eh V c.support hcV c subset_rfl
      (fun e => e = eh ∨ e ∈ Eset c) (fun e he => Or.inr he) (Or.inl rfl)]
    have hflow := flow_bi (aFB (contract (fun e => e = eh ∨ e ∈ Eset c) W) c.support eh c)
      (fun e => e = eh ∨ e ∈ Eset c) eh Dh cs hnd (Or.inl rfl) hskh hsk hcs hDh
    refine le_trans ?_ hflow
    have hcW : contract (fun e => e = eh ∨ e ∈ Eset c) W =
        node ((eh, contract (fun e => e = eh ∨ e ∈ Eset c) Dh) ::
          contractL (fun e => e = eh ∨ e ∈ Eset c) cs) := by
      rw [hW, contract_node, contractL_cons, if_pos (Or.inl rfl)]
    have hEc : ∀ e ∈ Eset c, e ∈ edges Dh ∨ e ∈ edgesL cs := by
      intro e he
      obtain ⟨q, hq, he⟩ := Finset.mem_biUnion.mp he
      have hqV := hcV hq
      rw [hV, Finset.mem_product, hA, hBs, List.mem_toFinset, List.mem_toFinset] at hqV
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Or.inl hqV.1
      · exact Or.inr hqV.2
    rw [hcW]
    apply checkerBi_unique eh _ _ ?_ c (by omega) ?_ ?_
    · rw [← hcW, edges_contract]; exact hnd.filter _
    · intro q hq
      have hqV := hcV hq
      rw [hV, Finset.mem_product, hA, hBs, List.mem_toFinset, List.mem_toFinset] at hqV
      have h1 : q.1 ∈ Eset c := Finset.mem_biUnion.mpr ⟨q, hq, by simp⟩
      have h2 : q.2 ∈ Eset c := Finset.mem_biUnion.mpr ⟨q, hq, by simp⟩
      constructor
      · rw [edges_contract, List.mem_filter, decide_eq_true_iff]; exact ⟨hqV.1, Or.inr h1⟩
      · rw [edgesL_contractL, List.mem_filter, decide_eq_true_iff]; exact ⟨hqV.2, Or.inr h2⟩
    · intro e
      rw [← hcW, edges_contract, List.mem_filter, decide_eq_true_iff]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rcases h with h | h
        · exact (hEW e).mpr (Or.inl h)
        · exact (hEW e).mpr (Or.inr (hEc e h))
  have := eval_Fpoly l W x
  rw [hFG] at this
  linarith

end Transmission
