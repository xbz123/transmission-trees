/-
  Bicentroid: the leaf terms with the central edge set to `1`, and the table lookups of the
  bicentroid checker (`CheckerCore/Bi.lean`).

  `PhiB T eh o = Φ_o(T)` at `x_eh = 1`.  Locality (`coeffB_local`): its coefficients at `m`
  (`supp m ⊆ R`, `R eh`) only depend on the contraction to `R`.  `coeffB_read`: they are read
  from the box of the renamed tree with `x_0 = 1` (`boxPhiB`).  `lookupB_eq`: the value read by
  the checker is the coefficient; the table is verified by `native_decide` (`tabBOK_eq`).
-/
import Transmission.Variance.Skel.CheckTable
import CheckerCore.Bi

namespace Transmission

open WT MvPolynomial Finsupp

set_option linter.unusedSectionVars false

/-! ## The leaf terms at `x_eh = 1` -/

section Sub

variable {E : Type*} [DecidableEq E]

/-- The central edge has length `1`. -/
noncomputable def subB (eh : E) (e : E) : MvPolynomial E ℚ := if e = eh then 1 else X e

/-- The leaf term with the central edge of length `1`. -/
noncomputable def PhiB (T : WT E) (eh : E) (o : Option E) : MvPolynomial E ℚ :=
  aeval (subB eh) (PhiP T o)

/-- The node functional of the pair monomial `c'` (pairs in `U`), central edge `eh`. -/
noncomputable def aFB (T : WT E) (U : Finset (E × E)) (eh : E) (c' : E × E →₀ ℕ)
    (o : Option E) : ℚ :=
  (aeval (sig U) (PhiB T eh o)).coeff c'

lemma kill_aeval_subB (R : E → Prop) [DecidablePred R] (eh : E) (hR : R eh)
    (P : MvPolynomial E ℚ) : kill R (aeval (subB eh) P) = aeval (subB eh) (kill R P) := by
  have : (kill R).comp (aeval (subB eh)).toRingHom =
      (aeval (subB eh)).toRingHom.comp (kill R) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C,
        algebraMap_eq, kill_C]
    · intro e
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, kill_X]
      by_cases he : e = eh
      · subst he; simp [subB, hR]
      · by_cases hRe : R e
        · simp [subB, he, hRe]
        · simp [subB, he, hRe]
  exact RingHom.congr_fun this P

/-- **Locality** at `x_eh = 1`. -/
theorem coeffB_local (R : E → Prop) [DecidablePred R] (eh : E) (hR : R eh) (o : Option E)
    (T : WT E) (hnd : (edges T).Nodup) (ho : ∀ a, o = Option.some a → a ∈ edges T)
    (m : E →₀ ℕ) (hm : ∀ e ∈ m.support, R e) :
    (PhiB T eh o).coeff m = (PhiB (contract R T) eh (clusK R T o)).coeff m := by
  rw [← coeff_kill (R := R) m hm, PhiB, kill_aeval_subB R eh hR]
  show (aeval (subB eh) (kill R (phiR X T o))).coeff m = _
  rw [kill_phiR R o T hnd ho]
  rfl

lemma PhiB_eq (T : WT E) (eh : E) (o : Option E) : PhiB T eh o = phiR (subB eh) T o := by
  unfold PhiB
  show (aeval (subB eh)).toRingHom (phiR X T o) = _
  rw [phiR_map]
  simp

end Sub

/-! ## Reading a coefficient from the box -/

/-- The lengths in the box, edge `0` of length `1`. -/
def gLB (v : List ℕ) (i : ℕ) : Bx v := if i = 0 then 1 else gL v i

/-- `Φ_o` in the box with bounds `v`, edge `0` of length `1`. -/
def boxPhiB (v : List ℕ) (t : WT ℕ) (o : Option ℕ) : Bx v :=
  D900 (npts (gLB v) t) - V900 (gLB v) t + V900 (labO (gLB v) (-1)) (pendO o t)

section Read

variable {E : Type*} [DecidableEq E]

/-- Over `ℤ`. -/
noncomputable def subBZ (eh : E) (e : E) : MvPolynomial E ℤ := if e = eh then 1 else X e

/-- **Reading a coefficient** of a leaf term at `x_eh = 1`, `eh` the first edge. -/
theorem coeffB_read (T : WT E) (hnd : (edges T).Nodup) (eh : E) (heh : (edges T).idxOf eh = 0)
    (hmem : eh ∈ edges T) (o : Option E) (m : E →₀ ℕ) (hm : ∀ e ∈ m.support, e ∈ edges T) :
    (PhiB T eh o).coeff m =
      ((Bx.read ((edges T).map m) (fun i => ((edges T).map m).get i)
        (boxPhiB ((edges T).map m) (map (fun e => (edges T).idxOf e) T)
          (o.map (fun e => (edges T).idxOf e))) : ℤ) : ℚ) := by
  have hZ : PhiB T eh o = MvPolynomial.map (Int.castRingHom ℚ) (phiR (subBZ eh) T o) := by
    rw [PhiB_eq, phiR_map]
    congr 1
    funext e
    unfold subB subBZ
    split_ifs <;> simp
  rw [hZ, MvPolynomial.coeff_map, Int.coe_castRingHom]
  congr 1
  set es := edges T with hes
  set l := es.map m with hldef
  have hl : l.length = es.length := List.length_map _
  have hfun : (fun i => m (entF es l hl i)) = fun i => l.get i := by
    funext i; simp [l, entF]
  have hread := read_evB (l := l) (hl := hl) hnd (phiR (subBZ eh) T o) m hm
    (fun i => le_of_eq (congrFun hfun i))
  rw [← hread, phiR_map, hfun]
  set ι : E → ℕ := fun e => es.idxOf e with hι
  have hne : es ≠ [] := List.ne_nil_of_mem hmem
  have hbox : (fun e => evB es l hl (subBZ eh e)) = fun e => gLB l (ι e) := by
    funext e
    simp only [subBZ, gLB, ι]
    by_cases he : e = eh
    · subst he; rw [if_pos rfl, heh, if_pos rfl, map_one]
    · rw [if_neg he, evB_X]
      have hι0 : es.idxOf e ≠ 0 := by
        intro h0
        by_cases hes' : e ∈ es
        · exact he ((List.idxOf_inj hes').mp (by rw [h0, heh]))
        · rw [List.idxOf_eq_length hes'] at h0
          exact hne (List.eq_nil_of_length_eq_zero h0)
      rw [if_neg hι0]
      simp only [boxV, gL]
      by_cases he' : e ∈ es
      · rw [dif_pos he', dif_pos (by rw [hl]; exact List.idxOf_lt_length_of_mem he')]; rfl
      · rw [dif_neg he', dif_neg (by rw [hl, List.idxOf_eq_length he']; exact lt_irrefl _)]
  rw [hbox]
  have hinj : ∀ a, o = Option.some a → ∀ x ∈ edges T, ι x = ι a → x = a :=
    fun a _ x hx h => (List.idxOf_inj hx).mp h
  unfold phiR boxPhiB npts
  rw [← bsum_mapE (gLB l) ι, ← V900_mapE (gLB l) ι, labO_comp (gLB l) ι (-1),
    ← V900_mapE (labO (gLB l) (-1)) (Option.map ι), ← pendO_map ι o T hinj]

end Read

/-! ## The table -/

/-- The bicentroid table is correct and complete: for every plane tree with `1 ≤ j ≤ 6` edges,
node, and exponent vector `0 :: w` (`w` positive, degree `≤ 5`), the entry is the coefficient. -/
def tabBOK : Bool :=
  (List.range 7).all fun j => (List.range (trees j).length).all fun ti =>
    (List.range (j + 1)).all fun oi => (List.range 6).all fun d => (pcomps (j - 1) d).all fun w =>
      Chk.findM (0 :: w) ((Chk.entArrB j ti).getD oi []) ==
        Bx.read (0 :: w) (fun i => (0 :: w).get i)
          (boxPhiB (0 :: w) ((trees j).getD ti (node [])) (Chk.nodeOf oi))

theorem tabBOK_eq : tabBOK = true := by native_decide

lemma xbtabArr_getD (j : ℕ) (hj : j < 7) :
    Chk.xbtabArr.getD j [] = (List.range (trees j).length).map fun ti =>
      ((trees j).getD ti (node []), Chk.entArrB j ti) := by
  simp [Chk.xbtabArr, Array.getD, hj]

lemma findTree_xbtab (j : ℕ) (hj : j < 7) (U : WT ℕ) (hU : U ∈ trees j) :
    ∃ ti, ti < (trees j).length ∧ (trees j).getD ti (node []) = U ∧
      Chk.findTree U (Chk.xbtabArr.getD j []) = some (Chk.entArrB j ti) := by
  rw [xbtabArr_getD j hj]
  have hmem : U ∈ ((List.range (trees j).length).map fun ti =>
      ((trees j).getD ti (node []), Chk.entArrB j ti)).map Prod.fst := by
    rw [List.map_map, List.mem_map]
    obtain ⟨ti, hti, rfl⟩ := List.getElem_of_mem hU
    exact ⟨ti, List.mem_range.mpr hti, by simp [List.getElem?_eq_getElem hti]⟩
  obtain ⟨p, hp, h1, h2⟩ := findTree_some U _ hmem
  obtain ⟨ti, hti, rfl⟩ := List.mem_map.mp hp
  exact ⟨ti, List.mem_range.mp hti, h1, h2⟩

lemma tabB_entry (j : ℕ) (hj : j < 7) (ti : ℕ) (hti : ti < (trees j).length) (oi : ℕ)
    (hoi : oi ≤ j) (d : ℕ) (hd : d ≤ 5) (w : List ℕ) (hw : w ∈ pcomps (j - 1) d) :
    Chk.findM (0 :: w) ((Chk.entArrB j ti).getD oi []) =
      Bx.read (0 :: w) (fun i => (0 :: w).get i)
        (boxPhiB (0 :: w) ((trees j).getD ti (node [])) (Chk.nodeOf oi)) := by
  have h := tabBOK_eq
  unfold tabBOK at h
  simp only [List.all_eq_true, beq_iff_eq, List.mem_range] at h
  exact h j hj ti hti oi (by omega) d (by omega) w hw

lemma supTabB_getD (T : WT ℕ) (k mask : ℕ) (h : mask < 2 ^ k) :
    ((Chk.supTabB T k).getD mask default).get =
      Chk.supInfoB T k (fun e => e = 0 ∨ mask.testBit e = true) := by
  simp [Chk.supTabB, Array.getD, h, Thunk.get]

/-! ## The lookup -/

lemma range_head (K : ℕ) (hK : 1 ≤ K) : ∃ r, List.range K = 0 :: r := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  exact ⟨_, List.range_succ_eq_map⟩

/-- **The bicentroid lookup computes the coefficient.** -/
theorem lookupB_eq (T : WT ℕ) (k : ℕ) (hT : edges T = List.range k) (hk : 1 ≤ k) (v : List ℕ)
    (hv : v.length = k) (hv0 : v.getD 0 0 = 0) (hd : degree (vecF v) ≤ 5) (o : Option ℕ)
    (ho : ∀ a, o = Option.some a → a ∈ edges T) :
    ((Chk.findM (((Chk.supTabB T k).getD (Chk.maskOf v) default).get.es.map fun e => v.getD e 0)
      (((Chk.supTabB T k).getD (Chk.maskOf v) default).get.arr.getD
        (((Chk.supTabB T k).getD (Chk.maskOf v) default).get.clu.getD (oIdx o) 0) []) : ℤ) : ℚ) =
      (PhiB T 0 o).coeff (vecF v) := by
  have hnd : (edges T).Nodup := by rw [hT]; exact List.nodup_range
  set R : ℕ → Prop := fun e => e = 0 ∨ (Chk.maskOf v).testBit e = true with hRdef
  have hR : ∀ e, R e ↔ e = 0 ∨ v.getD e 0 ≠ 0 := by
    intro e; simp only [hRdef, maskOf_testBit, decide_eq_true_eq]
  rw [supTabB_getD T k _ (hv ▸ maskOf_lt v)]
  set m := vecF v with hmdef
  have hsupp : ∀ e, e ∈ m.support → R e := by
    intro e he
    rw [Finsupp.mem_support_iff, hmdef, vecF_apply] at he
    exact (hR e).mpr (Or.inr he)
  have hmT : ∀ e ∈ m.support, e ∈ edges T := by
    intro e he
    rw [hT, List.mem_range, ← hv]
    by_contra h
    exact (Finsupp.mem_support_iff.mp he)
      (by rw [hmdef, vecF_apply]; exact List.getD_eq_default _ _ (by omega))
  rw [coeffB_local R 0 (Or.inl rfl) o T hnd ho m hsupp]
  set Tm := contract R T with hTm
  set es := edges Tm with hes
  have hndm : es.Nodup := by rw [hes, hTm, edges_contract]; exact hnd.filter _
  have hesm : ∀ e, e ∈ es ↔ e < k ∧ R e := by
    intro e
    rw [hes, hTm, edges_contract, List.mem_filter, decide_eq_true_iff, hT, List.mem_range]
  obtain ⟨r, hr⟩ := range_head k hk
  obtain ⟨rest, hrest⟩ : ∃ rest, es = 0 :: rest := by
    refine ⟨(r.filter fun e => decide (R e)), ?_⟩
    rw [hes, hTm, edges_contract, hT, hr, List.filter_cons_of_pos (by simp [hRdef])]
  have hes0 : es.idxOf 0 = 0 := by rw [hrest]; simp
  have hmem0 : (0 : ℕ) ∈ es := by rw [hrest]; exact List.mem_cons_self
  rw [coeffB_read Tm hndm 0 hes0 hmem0 (clusK R T o) m (fun e he =>
    (hesm e).mpr ⟨by have := hmT e he; rwa [hT, List.mem_range] at this, hsupp e he⟩)]
  congr 1
  set ι : ℕ → ℕ := fun e => es.idxOf e with hι
  set um := es.map m with humdef
  set w := rest.map m with hwdef
  have hum : um = 0 :: w := by
    rw [humdef, hrest, List.map_cons, hwdef]
    congr 1
  have hrestnd : rest.Nodup := by rw [hrest] at hndm; exact (List.nodup_cons.mp hndm).2
  have h0rest : (0 : ℕ) ∉ rest := by rw [hrest] at hndm; exact (List.nodup_cons.mp hndm).1
  have hw1 : ∀ x ∈ w, 1 ≤ x := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have hes' : e ∈ es := by rw [hrest]; exact List.mem_cons_of_mem _ he
    have hRe := ((hesm e).mp hes').2
    rw [hR] at hRe
    rcases hRe with h | h
    · exact absurd (h ▸ he) h0rest
    · rw [hmdef, vecF_apply]; omega
  have hsum : w.sum = degree m := by
    have h1 : um.sum = degree m := by
      rw [humdef, ← List.sum_toFinset _ hndm, Finsupp.degree_apply]
      symm
      apply Finset.sum_subset
      · intro e he
        rw [List.mem_toFinset]
        exact (hesm e).mpr ⟨by have := hmT e he; rwa [hT, List.mem_range] at this, hsupp e he⟩
      · intro e _ he
        exact Finsupp.notMem_support_iff.mp he
    rw [hum, List.sum_cons, zero_add] at h1
    exact h1
  have hj : es.length < 7 := by
    have h1 := List.length_le_sum_of_one_le w hw1
    have h2 : w.length + 1 = es.length := by rw [hwdef, List.length_map, hrest, List.length_cons]
    omega
  have hU : map ι Tm ∈ trees es.length :=
    mem_trees _ _ (by rw [edges_map]; exact map_idxOf es hndm)
  obtain ⟨ti, hti, hget, hfind⟩ := findTree_xbtab es.length hj _ hU
  have hclu : ((List.range (k + 1)).map fun o => match clusK R T (Chk.nodeOf o) with
      | none => 0
      | Option.some e => es.idxOf e + 1).toArray.getD (oIdx o) 0 =
      match clusK R T o with
      | none => 0
      | Option.some e => es.idxOf e + 1 := by
    have hlt : oIdx o < k + 1 := by
      cases o with
      | none => simp [oIdx]
      | some a =>
        have := ho a rfl
        rw [hT, List.mem_range] at this
        simp [oIdx]; omega
    simp [Array.getD, hlt, nodeOf_oIdx]
  have hnode : ∀ u, u = (match clusK R T o with
      | none => 0
      | Option.some e => es.idxOf e + 1) → u ≤ es.length ∧ Chk.nodeOf u = (clusK R T o).map ι := by
    intro u hu
    cases hc : clusK R T o with
    | none => rw [hc] at hu; subst hu; simp [Chk.nodeOf]
    | some f =>
      rw [hc] at hu
      subst hu
      have hf : f ∈ es := by
        cases o with
        | none => simp [clusK] at hc
        | some a => exact clusW_mem R a T (ho a rfl) f hc
      exact ⟨List.idxOf_lt_length_of_mem hf, by simp [Chk.nodeOf, ι]⟩
  obtain ⟨hu, hnu⟩ := hnode _ rfl
  have hw : w ∈ pcomps (es.length - 1) (degree m) := by
    have := mem_pcomps w hw1
    rwa [hsum, show w.length = es.length - 1 by
      rw [hwdef, List.length_map, hrest, List.length_cons]; omega] at this
  have hent := tabB_entry es.length hj ti hti _ hu (degree m) hd w hw
  have hs : Chk.supInfoB T k R = ⟨((List.range (k + 1)).map fun o =>
      match clusK R T (Chk.nodeOf o) with
      | none => 0
      | Option.some e => es.idxOf e + 1).toArray, es,
      (Chk.findTree (map ι Tm) (Chk.xbtabArr.getD es.length [])).getD #[]⟩ := rfl
  rw [hs]
  dsimp only
  rw [hclu, hfind, Option.getD_some]
  rw [show (es.map fun e => v.getD e 0) = um from by rw [humdef]; rfl, hum, hent, hget, hnu, ← hum]

end Transmission
