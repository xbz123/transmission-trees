/-
  The table lookups of the executable checker compute the coefficients of the leaf terms.

  `lookup_eq`: for a support set `R = supp m` (`deg m ∈ {4, 5}`) and a node `o` of `T`, the value
  that `checkC` reads from the support data `supInfo T k R` is `[x^m] Φ_o(T)`.  Proof: locality
  (`coeff_phiR_local`) reduces to the contraction `T_m`; the coefficient is read from the box of
  the renamed contraction (`coeff_phiR_read`), which is a small plane tree in the table; the table
  is verified by `native_decide` (`tabOK_eq`).
-/
import Transmission.Variance.Skel.C0Proof
import Transmission.Variance.Skel.CheckBridge

namespace Transmission

open WT MvPolynomial Finsupp

set_option linter.unusedSectionVars false

/-! ## Reading a coefficient from the box of the renamed tree -/

section Read

variable {E : Type*} [DecidableEq E]

/-- **Reading a coefficient of a leaf term** from the box of the tree renamed to positions. -/
theorem coeff_phiR_read (T : WT E) (hnd : (edges T).Nodup) (o : Option E) (m : E →₀ ℕ)
    (hm : ∀ e ∈ m.support, e ∈ edges T) :
    (phiR (X : E → MvPolynomial E ℚ) T o).coeff m =
      ((Bx.read ((edges T).map m) (fun i => ((edges T).map m).get i)
        (boxPhi ((edges T).map m) (map (fun e => (edges T).idxOf e) T)
          (o.map (fun e => (edges T).idxOf e))) : ℤ) : ℚ) := by
  have hZ : phiR (X : E → MvPolynomial E ℚ) T o =
      MvPolynomial.map (Int.castRingHom ℚ) (phiR (X : E → MvPolynomial E ℤ) T o) := by
    rw [phiR_map]; simp only [map_X]
  rw [hZ, MvPolynomial.coeff_map, Int.coe_castRingHom]
  congr 1
  set es := edges T with hes
  set l := es.map m with hldef
  have hl : l.length = es.length := List.length_map _
  have hfun : (fun i => m (entF es l hl i)) = fun i => l.get i := by
    funext i; simp [l, entF]
  have hread := read_evB (l := l) (hl := hl) hnd (phiR X T o) m hm
    (fun i => le_of_eq (congrFun hfun i))
  rw [← hread, phiR_map, hfun]
  simp only [evB_X]
  set ι : E → ℕ := fun e => es.idxOf e with hι
  have hbox : (fun e => boxV es l hl e) = fun e => gL l (ι e) := by
    funext e
    simp only [boxV, gL, ι]
    by_cases he : e ∈ es
    · rw [dif_pos he, dif_pos (by rw [hl]; exact List.idxOf_lt_length_of_mem he)]; rfl
    · rw [dif_neg he, dif_neg (by rw [hl, List.idxOf_eq_length he]; exact lt_irrefl _)]
  rw [hbox]
  have hinj : ∀ a, o = Option.some a → ∀ x ∈ edges T, ι x = ι a → x = a :=
    fun a _ x hx h => (List.idxOf_inj hx).mp h
  unfold phiR boxPhi npts
  rw [← bsum_mapE (gL l) ι, ← V900_mapE (gL l) ι, labO_comp (gL l) ι (-1),
    ← V900_mapE (labO (gL l) (-1)) (Option.map ι), ← pendO_map ι o T hinj]

end Read

/-! ## The table -/

/-- The table is correct and complete: for every plane tree with `j ≤ 5` edges, node and
full-support exponent vector of degree `4` or `5`, the entry is the coefficient. -/
def tabOK : Bool :=
  (List.range 6).all fun j => (List.range (trees j).length).all fun ti =>
    (List.range (j + 1)).all fun oi => [4, 5].all fun d => (pcomps j d).all fun v =>
      Chk.findM v ((Chk.entArr j ti).getD oi []) ==
        Bx.read v (fun i => v.get i) (boxPhi v ((trees j).getD ti (node [])) (Chk.nodeOf oi))

theorem tabOK_eq : tabOK = true := by native_decide

lemma findTree_some (U : WT ℕ) : ∀ L : List (WT ℕ × Array (List (List ℕ × ℤ))),
    U ∈ L.map Prod.fst → ∃ p ∈ L, p.1 = U ∧ Chk.findTree U L = some p.2
  | [], h => by simp at h
  | (t, a) :: L, h => by
      by_cases ht : t = U
      · exact ⟨(t, a), List.mem_cons_self, ht, by simp [Chk.findTree, ht]⟩
      · have h' : U ∈ L.map Prod.fst := by
          simp only [List.map_cons, List.mem_cons] at h
          rcases h with h | h
          · exact absurd h.symm ht
          · exact h
        obtain ⟨p, hp, h1, h2⟩ := findTree_some U L h'
        exact ⟨p, List.mem_cons_of_mem _ hp, h1, by simp [Chk.findTree, ht, h2]⟩

lemma xtabArr_getD (j : ℕ) (hj : j < 6) :
    Chk.xtabArr.getD j [] = (List.range (trees j).length).map fun ti =>
      ((trees j).getD ti (node []), Chk.entArr j ti) := by
  simp [Chk.xtabArr, Array.getD, hj]

/-- **Finding a small tree in the table.** -/
lemma findTree_xtab (j : ℕ) (hj : j < 6) (U : WT ℕ) (hU : U ∈ trees j) :
    ∃ ti, ti < (trees j).length ∧ (trees j).getD ti (node []) = U ∧
      Chk.findTree U (Chk.xtabArr.getD j []) = some (Chk.entArr j ti) := by
  rw [xtabArr_getD j hj]
  have hmem : U ∈ ((List.range (trees j).length).map fun ti =>
      ((trees j).getD ti (node []), Chk.entArr j ti)).map Prod.fst := by
    rw [List.map_map, List.mem_map]
    obtain ⟨ti, hti, rfl⟩ := List.getElem_of_mem hU
    exact ⟨ti, List.mem_range.mpr hti, by simp [List.getElem?_eq_getElem hti]⟩
  obtain ⟨p, hp, h1, h2⟩ := findTree_some U _ hmem
  obtain ⟨ti, hti, rfl⟩ := List.mem_map.mp hp
  exact ⟨ti, List.mem_range.mp hti, h1, h2⟩

/-- **The table entry is the coefficient.** -/
lemma tab_entry (j : ℕ) (hj : j < 6) (ti : ℕ) (hti : ti < (trees j).length) (oi : ℕ)
    (hoi : oi ≤ j) (d : ℕ) (hd : d = 4 ∨ d = 5) (v : List ℕ) (hv : v ∈ pcomps j d) :
    Chk.findM v ((Chk.entArr j ti).getD oi []) =
      Bx.read v (fun i => v.get i) (boxPhi v ((trees j).getD ti (node [])) (Chk.nodeOf oi)) := by
  have h := tabOK_eq
  unfold tabOK at h
  simp only [List.all_eq_true, beq_iff_eq, List.mem_range] at h
  exact h j hj ti hti oi (by omega) d (by rcases hd with rfl | rfl <;> simp) v hv

/-! ## Bit masks -/

lemma maskOf_testBit : ∀ (v : List ℕ) (e : ℕ), (Chk.maskOf v).testBit e = decide (v.getD e 0 ≠ 0)
  | [], e => by simp [Chk.maskOf]
  | x :: xs, 0 => by
      simp only [Chk.maskOf, Nat.testBit_zero]
      by_cases hx : x = 0 <;> simp [hx]
  | x :: xs, e + 1 => by
      simp only [Chk.maskOf, Nat.testBit_succ, List.getD_cons_succ]
      rw [← maskOf_testBit xs e]
      congr 1
      split_ifs <;> omega

lemma maskOf_lt : ∀ v : List ℕ, Chk.maskOf v < 2 ^ v.length
  | [] => by simp [Chk.maskOf]
  | x :: xs => by
      have := maskOf_lt xs
      simp only [Chk.maskOf, List.length_cons, pow_succ]
      split_ifs <;> omega

lemma supTab_getD (T : WT ℕ) (k mask : ℕ) (h : mask < 2 ^ k) :
    (Chk.supTab T k).getD mask default = Chk.supInfo T k (fun e => mask.testBit e = true) := by
  simp [Chk.supTab, Array.getD, h]

/-! ## The lookup -/

/-- The index of a node (`0` = root, `e + 1` = lower end of `e`). -/
def oIdx : Option ℕ → ℕ
  | none => 0
  | Option.some e => e + 1

lemma nodeOf_oIdx (o : Option ℕ) : Chk.nodeOf (oIdx o) = o := by
  cases o <;> simp [Chk.nodeOf, oIdx]

/-- **The lookup computes the coefficient.** -/
theorem lookup_eq (T : WT ℕ) (k : ℕ) (hT : edges T = List.range k) (v : List ℕ)
    (hv : v.length = k) (hd : degree (vecF v) = 4 ∨ degree (vecF v) = 5) (o : Option ℕ)
    (ho : ∀ a, o = Option.some a → a ∈ edges T) :
    ((Chk.findM (((Chk.supTab T k).getD (Chk.maskOf v) default).es.map fun e => v.getD e 0)
      (((Chk.supTab T k).getD (Chk.maskOf v) default).arr.getD
        (((Chk.supTab T k).getD (Chk.maskOf v) default).clu.getD (oIdx o) 0) []) : ℤ) : ℚ) =
      (PhiP T o).coeff (vecF v) := by
  have hnd : (edges T).Nodup := by rw [hT]; exact List.nodup_range
  set R : ℕ → Prop := fun e => (Chk.maskOf v).testBit e = true with hRdef
  have hR : ∀ e, R e ↔ v.getD e 0 ≠ 0 := by
    intro e; simp only [hRdef, maskOf_testBit, decide_eq_true_eq]
  rw [supTab_getD T k _ (hv ▸ maskOf_lt v)]
  set m := vecF v with hmdef
  have hsupp : ∀ e, e ∈ m.support ↔ R e := by
    intro e; rw [Finsupp.mem_support_iff, hmdef, vecF_apply, hR]
  have hmT : ∀ e ∈ m.support, e ∈ edges T := by
    intro e he
    rw [hT, List.mem_range, ← hv]
    by_contra h
    exact (Finsupp.mem_support_iff.mp he) (by rw [hmdef, vecF_apply]; exact List.getD_eq_default _ _ (by omega))
  -- locality
  show _ = (phiR X T o).coeff m
  rw [coeff_phiR_local R o T hnd ho m (fun e he => (hsupp e).mp he)]
  set Tm := contract R T with hTm
  set es := edges Tm with hes
  have hndm : es.Nodup := by rw [hes, hTm, edges_contract]; exact hnd.filter _
  have hesm : ∀ e, e ∈ es ↔ e ∈ m.support := by
    intro e
    rw [hes, hTm, edges_contract, List.mem_filter, decide_eq_true_iff, hsupp]
    exact ⟨fun h => h.2, fun h => ⟨hmT e ((hsupp e).mpr h), h⟩⟩
  rw [coeff_phiR_read Tm hndm (clusK R T o) m (fun e he => (hesm e).mpr he)]
  congr 1
  -- the renamed contraction is a small plane tree in the table
  set ι : ℕ → ℕ := fun e => es.idxOf e with hι
  set um := es.map m with humdef
  have hum1 : ∀ x ∈ um, 1 ≤ x := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ((hesm e).mp he))
  have hsum : um.sum = degree m := by
    rw [humdef, ← List.sum_toFinset _ hndm, Finsupp.degree_apply]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext e; simp [hesm]
  have hj : es.length < 6 := by
    have h1 := List.length_le_sum_of_one_le um hum1
    have h2 : um.length = es.length := by rw [humdef, List.length_map]
    omega
  have hU : map ι Tm ∈ trees es.length :=
    mem_trees _ _ (by rw [edges_map]; exact map_idxOf es hndm)
  obtain ⟨ti, hti, hget, hfind⟩ := findTree_xtab es.length hj _ hU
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
  have hent := tab_entry es.length hj ti hti _ hu (degree m) hd um
    (by have := mem_pcomps um hum1; rwa [humdef, List.length_map, ← humdef, hsum] at this)
  have hs : Chk.supInfo T k R = ⟨((List.range (k + 1)).map fun o =>
      match clusK R T (Chk.nodeOf o) with
      | none => 0
      | Option.some e => es.idxOf e + 1).toArray, es,
      (Chk.findTree (map ι Tm) (Chk.xtabArr.getD es.length [])).getD #[]⟩ := rfl
  rw [hs]
  dsimp only
  rw [hclu, hfind, Option.getD_some]
  rw [show (es.map fun e => v.getD e 0) = um from by rw [humdef]; rfl, hent, hget, hnu]

end Transmission
