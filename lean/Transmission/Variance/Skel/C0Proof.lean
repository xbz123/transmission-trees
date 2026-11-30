/-
  (C0) on skeletons: the assembly (variance proof v2, §3–§7).

  Unique centroid (`C0_skel`):
  1. `cone_pairs`: the lengths are `x = Σ_q y_q (1_{q.1} + 1_{q.2})`, `y ≥ 0`, pairs across root
     branches (earlier branch first).
  2. `G = aeval (sig V) F` (pair coordinates); `F(x) = G(y)`.
  3. `absorb`: `G(y) ≥ 0` once `G` has only quartic/quintic terms (`coeff_Fpoly_deg`) and every
     quintic `H_c ≥ 0`.
  4. `coeff_G_local` + `flow_root`: `G_c' = Σ_z π_z a_{c'}(node of z) ≥ DP(a_{c'})` on the
     contracted tree `T_S`, `S` = edges of `c`.
  5. `checker_unique`: the DP bound of `H_c` on `T_S` is `≥ 0` (finite check).

  `checker_unique` is proved in `CheckA.lean`, the bicentroid case `C0_skel_bi` in `BiMain.lean`.
-/
import Transmission.Variance.Skel.Poly
import Transmission.Variance.Skel.Flow
import Transmission.Variance.Skel.Cone
import Transmission.Variance.Skel.Subst
import Transmission.Variance.Skel.PhiLocal

namespace Transmission

open WT MvPolynomial Finsupp

set_option linter.unusedSectionVars false

variable {E : Type*} [DecidableEq E]

/-! ## Contraction and clusters compose -/

lemma contractL_append (R : E → Prop) [DecidablePred R] (l₁ l₂ : List (E × WT E)) :
    contractL R (l₁ ++ l₂) = contractL R l₁ ++ contractL R l₂ := by
  induction l₁ with
  | nil => simp
  | cons p l ih =>
    obtain ⟨e, d⟩ := p
    rw [List.cons_append, contractL_cons, contractL_cons, ih]
    split_ifs <;> simp

mutual
lemma contract_contract (R S : E → Prop) [DecidablePred R] [DecidablePred S] :
    ∀ d : WT E, contract R (contract S d) = contract (fun e => R e ∧ S e) d
  | node cs => by simp only [contract_node]; rw [contractL_contractL R S cs]
lemma contractL_contractL (R S : E → Prop) [DecidablePred R] [DecidablePred S] :
    ∀ cs : List (E × WT E),
      contractL R (contractL S cs) = contractL (fun e => R e ∧ S e) cs
  | [] => by simp
  | (e, d) :: cs => by
      rw [contractL_cons S, contractL_cons (fun e => R e ∧ S e)]
      by_cases hS : S e
      · rw [if_pos hS, contractL_cons R]
        by_cases hR : R e
        · rw [if_pos hR, if_pos ⟨hR, hS⟩, contract_contract R S d, contractL_contractL R S cs]
        · rw [if_neg hR, if_neg (fun h => hR h.1), contract_contract R S d,
            contractL_contractL R S cs]
      · rw [if_neg hS, if_neg (fun h => hS h.2), contractL_append, contractL_contractL R S cs,
          ← kids_contract, contract_contract R S d]
end


section ClusComp

variable (R : E → Prop) [DecidablePred R]

/-- Forest version of `clusW`. -/
def clusWL (z : E) (cs : List (E × WT E)) : Option E := if R z then some z else clusL R z cs

/-- Forest version of `clusK`. -/
def clusKL (cs : List (E × WT E)) : Option E → Option E
  | none => none
  | Option.some f => clusWL R f cs

lemma clusW_node (z : E) (cs : List (E × WT E)) : clusW R z (node cs) = clusWL R z cs := by
  simp [clusW, clusWL]

lemma clusK_node (cs : List (E × WT E)) (o : Option E) :
    clusK R (node cs) o = clusKL R cs o := by
  cases o <;> simp [clusK, clusKL, clusW_node]

mutual
lemma clus_prop (z : E) : ∀ d : WT E, ∀ o, clus R z d = some o → R o
  | node cs, o, h => clusL_prop z cs o (by simpa using h)
lemma clusL_prop (z : E) : ∀ cs : List (E × WT E), ∀ o, clusL R z cs = some o → R o
  | [], o, h => by simp at h
  | (e, d) :: cs, o, h => by
      rw [clusL_cons] at h
      by_cases h1 : e = z
      · simp [h1] at h
      · by_cases h2 : z ∈ edges d
        · rw [if_neg h1, if_pos h2] at h
          cases hc : clus R z d with
          | none =>
            rw [hc, Option.elim_none] at h
            by_cases hRe : R e
            · rw [if_pos hRe, Option.some.injEq] at h; subst h; exact hRe
            · rw [if_neg hRe] at h; cases h
          | some o' =>
            rw [hc, Option.elim_some, Option.some.injEq] at h
            subst h
            exact clus_prop z d o' hc
        · rw [if_neg h1, if_neg h2] at h
          exact clusL_prop z cs o h
end

lemma clusL_append_left (z : E) (l₁ l₂ : List (E × WT E)) (h : z ∈ edgesL l₁) :
    clusL R z (l₁ ++ l₂) = clusL R z l₁ := by
  induction l₁ with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨e, d⟩ := p
    rw [List.cons_append, clusL_cons, clusL_cons]
    simp only [edgesL_cons, List.mem_cons, List.mem_append] at h
    by_cases h1 : e = z
    · simp [h1]
    · by_cases h2 : z ∈ edges d
      · simp [h1, h2]
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
        exact ih (by tauto)

lemma clusL_append_right (z : E) (l₁ l₂ : List (E × WT E)) (h : z ∉ edgesL l₁) :
    clusL R z (l₁ ++ l₂) = clusL R z l₂ := by
  induction l₁ with
  | nil => simp
  | cons p l ih =>
    obtain ⟨e, d⟩ := p
    have h1 : e ≠ z := fun h' => h (by simp [h'])
    have h2 : z ∉ edges d := fun h' => h (by simp [h'])
    have h3 : z ∉ edgesL l := fun h' => h (by simp [h'])
    rw [List.cons_append, clusL_cons, if_neg h1, if_neg h2]
    exact ih h3

lemma clusWL_mem (z : E) (cs : List (E × WT E)) (hz : z ∈ edgesL cs) (f : E)
    (h : clusWL R z cs = some f) : f ∈ edgesL (contractL R cs) := by
  rw [edgesL_contractL, List.mem_filter, decide_eq_true_iff]
  unfold clusWL at h
  split_ifs at h with hR
  · rw [Option.some.injEq] at h; subst h; exact ⟨hz, hR⟩
  · exact ⟨clusL_mem R z cs f h, clusL_prop R z cs f h⟩

lemma clusW_mem (z : E) (d : WT E) (hz : z ∈ edges d) (f : E) (h : clusW R z d = some f) :
    f ∈ edges (contract R d) := by
  cases d with
  | node cs =>
    rw [clusW_node] at h
    rw [contract_node, edges_node]
    exact clusWL_mem R z cs (by simpa using hz) f h

lemma clusWL_self (e : E) (d : WT E) (cs : List (E × WT E)) :
    clusWL R e ((e, d) :: cs) = if R e then some e else none := by
  simp [clusWL, clusL_cons]

lemma clusWL_sub {e z : E} {d : WT E} (cs : List (E × WT E)) (h1 : e ≠ z) (h2 : z ∈ edges d) :
    clusWL R z ((e, d) :: cs) = (clusW R z d).elim (if R e then some e else none) some := by
  unfold clusWL clusW
  rw [clusL_cons, if_neg h1, if_pos h2]
  split_ifs <;> rfl

lemma clusWL_rest {e z : E} {d : WT E} (cs : List (E × WT E)) (h1 : e ≠ z) (h2 : z ∉ edges d) :
    clusWL R z ((e, d) :: cs) = clusWL R z cs := by
  unfold clusWL
  rw [clusL_cons, if_neg h1, if_neg h2]

lemma elim_none_some (o : Option E) : o.elim none some = o := by cases o <;> rfl

end ClusComp

section Comp

variable (U S : E → Prop) [DecidablePred U] [DecidablePred S] (hUS : ∀ e, U e → S e)
include hUS

mutual
theorem clusW_compT : ∀ d : WT E, (edges d).Nodup → ∀ z ∈ edges d,
    clusW U z d = clusK U (contract S d) (clusW S z d)
  | node cs, hnd, z, hz => by
      rw [clusW_node, clusW_node, contract_node, clusK_node]
      exact clusW_compL cs (by simpa using hnd) z (by simpa using hz)
theorem clusW_compL : ∀ cs : List (E × WT E), (edgesL cs).Nodup → ∀ z ∈ edgesL cs,
    clusWL U z cs = clusKL U (contractL S cs) (clusWL S z cs)
  | [], _, z, hz => by simp at hz
  | (e, d) :: cs, hnd, z, hz => by
      rw [nodup_cons_iff] at hnd
      obtain ⟨hed, hecs, hndd, hndcs, hdisj⟩ := hnd
      have hz' : z = e ∨ z ∈ edges d ∨ z ∈ edgesL cs := by
        simpa [or_assoc] using hz
      rcases hz' with rfl | hzd | hzcs
      · rw [clusWL_self, clusWL_self]
        by_cases hS : S z
        · rw [if_pos hS, clusKL, contractL_cons, if_pos hS, clusWL_self]
        · have hU : ¬ U z := fun h => hS (hUS z h)
          rw [if_neg hS, if_neg hU]; rfl
      · have hze : e ≠ z := fun h => hed (h ▸ hzd)
        have IH := clusW_compT d hndd z hzd
        rw [clusWL_sub U cs hze hzd, clusWL_sub S cs hze hzd, IH]
        cases hcS : clusW S z d with
        | none =>
          simp only [clusK, Option.elim_none]
          by_cases hSe : S e
          · rw [if_pos hSe, clusKL, contractL_cons, if_pos hSe, clusWL_self]
          · have hUe : ¬ U e := fun h => hSe (hUS e h)
            rw [if_neg hSe, if_neg hUe]; rfl
        | some f =>
          have hf := clusW_mem S z d hzd f hcS
          have hfe : e ≠ f := fun h => hed (h ▸ edges_contract_sub (R := S) d f hf)
          simp only [clusK, Option.elim_some, clusKL]
          by_cases hSe : S e
          · rw [contractL_cons, if_pos hSe, clusWL_sub U _ hfe hf]
          · have hUe : ¬ U e := fun h => hSe (hUS e h)
            rw [if_neg hUe, elim_none_some, contractL_cons, if_neg hSe]
            have hk : f ∈ edgesL (contract S d).kids := by
              rw [← edges_eq_kids]; exact hf
            unfold clusWL
            rw [clusL_append_left U f _ _ hk]
            have : clusW U f (contract S d) = clusWL U f (contract S d).kids := by
              conv_lhs => rw [← node_kids (contract S d)]
              exact clusW_node U f _
            rw [this]; rfl
      · have hze : e ≠ z := fun h => hecs (h ▸ hzcs)
        have hzd : z ∉ edges d := fun h => hdisj z h hzcs
        rw [clusWL_rest U cs hze hzd, clusWL_rest S cs hze hzd,
          clusW_compL cs hndcs z hzcs, contractL_cons']
        cases hcS : clusWL S z cs with
        | none => rfl
        | some f =>
          have hf := clusWL_mem S z cs hzcs f hcS
          have hfcs : f ∈ edgesL cs := edgesL_contractL_sub (R := S) cs f hf
          have hnot : f ∉ edgesL (if S e then [(e, contract S d)] else (contract S d).kids) := by
            intro h
            split_ifs at h with hSe
            · simp only [edgesL_cons, edgesL_nil, List.append_nil, List.mem_cons] at h
              rcases h with rfl | h
              · exact hecs hfcs
              · exact hdisj f (edges_contract_sub (R := S) d f h) hfcs
            · rw [← edges_eq_kids] at h
              exact hdisj f (edges_contract_sub (R := S) d f h) hfcs
          simp only [clusKL, clusWL]
          rw [clusL_append_right U f _ _ hnot]
end

end Comp

/-- **Clusters compose** (`U ⊆ S`). -/
theorem clusW_comp (U S : E → Prop) [DecidablePred U] [DecidablePred S] (hUS : ∀ e, U e → S e)
    (W : WT E) (hnd : (edges W).Nodup) (z : E) (hz : z ∈ edges W) :
    clusW U z W = clusK U (contract S W) (clusW S z W) :=
  clusW_compT U S hUS W hnd z hz

/-! ## The data of the finite check -/

/-- The edges occurring in the pairs of `c`. -/
def Eset (c : E × E →₀ ℕ) : Finset E := c.support.biUnion fun q => {q.1, q.2}

/-- The absorption weight `|q ∩ E(b)| / |E(b)|`. -/
noncomputable def wgt (b : E × E →₀ ℕ) (q : E × E) : ℚ :=
  (∑ e ∈ Eset b, pw e q) / (Eset b).card

/-- The term of a leaf hanging at the node `o`: `Δ − (V − V(pendant of length −1 at o))`. -/
noncomputable def PhiP (T : WT E) (o : Option E) : MvPolynomial E ℚ :=
  D900 (npts X T) - V900 X T + V900 (labO X (-1)) (pendO o T)

/-- The node functional of the pair monomial `c'` on `T` (pairs in `U`): the coefficient of
`y^{c'}` in the leaf term at `o` written in pair coordinates. -/
noncomputable def aF (T : WT E) (U : Finset (E × E)) (c' : E × E →₀ ℕ) (o : Option E) : ℚ :=
  (aeval (sig U) (PhiP T o)).coeff c'

/-- `q` crosses the root: `q.1` in an earlier root branch than `q.2`. -/
def crossT (T : WT E) (q : E × E) : Prop :=
  ∃ (i j : ℕ) (hi : i < T.kids.length) (hj : j < T.kids.length),
    i < j ∧ q.1 ∈ brE T.kids[i] ∧ q.2 ∈ brE T.kids[j]

/-- Crossing pairs stay crossing in a contraction. -/
theorem cross_contract (ks : List (E × WT E)) (hnd : (edgesL ks).Nodup) (S : E → Prop)
    [DecidablePred S] (q : E × E) (i j : ℕ) (hi : i < ks.length) (hj : j < ks.length)
    (hij : i < j) (h1 : q.1 ∈ brE ks[i]) (h2 : q.2 ∈ brE ks[j]) (hS1 : S q.1) (hS2 : S q.2) :
    crossT (contract S (node ks)) q := by
  have hmem : ∀ (L : List (E × WT E)) (e : E), e ∈ edgesL L →
      ∃ (k : ℕ) (hk : k < L.length), e ∈ brE L[k] := by
    intro L e he
    rw [edgesL_eq_flatten, List.mem_flatten] at he
    obtain ⟨b, hb, heb⟩ := he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨k, hk, heb⟩
  have hsub : ∀ (L : List (E × WT E)) (k : ℕ) (hk : k < L.length), ∀ e ∈ brE L[k],
      e ∈ edgesL L := by
    intro L k hk e he
    rw [edgesL_eq_flatten, List.mem_flatten]
    exact ⟨brE L[k], List.mem_map_of_mem (List.getElem_mem hk), he⟩
  set A := contractL S (ks.take (i + 1))
  set B := contractL S (ks.drop (i + 1))
  have hAB : contractL S ks = A ++ B := by rw [← contractL_append, List.take_append_drop]
  have h1' : q.1 ∈ edgesL A := by
    rw [edgesL_contractL, List.mem_filter, decide_eq_true_iff]
    refine ⟨hsub _ i (by simp; omega) _ ?_, hS1⟩
    rwa [List.getElem_take]
  have h2' : q.2 ∈ edgesL B := by
    rw [edgesL_contractL, List.mem_filter, decide_eq_true_iff]
    refine ⟨hsub _ (j - (i + 1)) (by simp; omega) _ ?_, hS2⟩
    rw [List.getElem_drop]
    have : i + 1 + (j - (i + 1)) = j := by omega
    simp only [this]; exact h2
  obtain ⟨a, ha, hqa⟩ := hmem A q.1 h1'
  obtain ⟨b, hb, hqb⟩ := hmem B q.2 h2'
  refine ⟨a, A.length + b, ?_, ?_, by omega, ?_, ?_⟩
  · simp only [contract_node, kids_node, hAB, List.length_append]; omega
  · simp only [contract_node, kids_node, hAB, List.length_append]; omega
  · simp only [contract_node, kids_node, hAB]
    rw [List.getElem_append_left ha]; exact hqa
  · simp only [contract_node, kids_node, hAB]
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]; exact hqb

/-! ## Pair coordinates: support and restriction -/

lemma kill_sig (U V : Finset (E × E)) (hUV : U ⊆ V) (e : E) :
    kill (· ∈ U) (sig V e) = sig U e := by
  unfold sig
  rw [map_sum, ← Finset.sum_subset hUV]
  · apply Finset.sum_congr rfl
    intro q hq
    rw [map_mul, kill_C, kill_X, if_pos hq]
  · intro q _ hq
    rw [map_mul, kill_C, kill_X, if_neg hq, mul_zero]

lemma kill_sigPow (U V : Finset (E × E)) (hUV : U ⊆ V) (m : E →₀ ℕ) :
    kill (· ∈ U) (sigPow V m) = sigPow U m := by
  unfold sigPow Finsupp.prod
  rw [map_prod]
  exact Finset.prod_congr rfl fun e _ => by rw [map_pow, kill_sig U V hUV]

lemma sigPow_restrict (U V : Finset (E × E)) (hUV : U ⊆ V) (m : E →₀ ℕ) (c : E × E →₀ ℕ)
    (hc : c.support ⊆ U) : (sigPow V m).coeff c = (sigPow U m).coeff c := by
  rw [← kill_sigPow U V hUV, coeff_kill c (fun q hq => hc hq)]

lemma coeff_kill_out {Q : Type*} [DecidableEq Q] (R : Q → Prop) [DecidablePred R]
    (m : Q →₀ ℕ) (hm : ¬ ∀ e ∈ m.support, R e) (P : MvPolynomial Q ℚ) :
    (kill R P).coeff m = 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [kill_monomial]
    split_ifs with hu
    · rw [coeff_monomial, if_neg]
      rintro rfl
      exact hm hu
    · rfl
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, hp, hq, add_zero]

lemma kill_aeval_sig (V : Finset (E × E)) (F : MvPolynomial E ℚ) :
    kill (· ∈ V) (aeval (sig V) F) = aeval (sig V) F := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [aeval_C, MvPolynomial.algebraMap_eq, kill_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, kill_sig V V le_rfl]

lemma support_aeval_sig (V : Finset (E × E)) (F : MvPolynomial E ℚ) (c : E × E →₀ ℕ)
    (hc : c ∈ (aeval (sig V) F).support) : c.support ⊆ V := by
  intro q hq
  by_contra hqV
  rw [MvPolynomial.mem_support_iff, ← kill_aeval_sig, coeff_kill_out _ c
    (fun h => hqV (h q hq))] at hc
  exact hc rfl

/-! ## Locality in pair coordinates -/

lemma support_img_sub {c a : E × E →₀ ℕ} (ha : a ≤ c) : (img c a).support ⊆ Eset c := by
  intro e he
  unfold img at he
  have := Finsupp.support_add he
  simp only [Finset.mem_union] at this
  unfold Eset
  rw [Finset.mem_biUnion]
  rcases this with h | h
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
    refine ⟨q, ?_, by simp⟩
    rw [Finsupp.mem_support_iff] at hq ⊢
    exact fun h0 => hq (Nat.eq_zero_of_le_zero (h0 ▸ ha q))
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
    refine ⟨q, ?_, by simp⟩
    rw [Finsupp.mem_support_iff] at hq ⊢
    intro h0
    apply hq
    rw [Finsupp.tsub_apply, h0, zero_tsub]

lemma Eset_mono {c c' : E × E →₀ ℕ} (h : c'.support ⊆ c.support) : Eset c' ⊆ Eset c :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

lemma list_sum_C_mul_sub (l : List (E × ℚ)) (A : MvPolynomial E ℚ)
    (B : E × ℚ → MvPolynomial E ℚ) :
    (l.map fun p => C p.2 * (A - B p)).sum =
      C (tot l) * A - (l.map fun p => C p.2 * B p).sum := by
  induction l with
  | nil => simp [tot]
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, ih, tot, map_add]
    ring

lemma coeff_list_sum_C_mul {α : Type*} (l : List α) (g : α → ℚ) (Q : α → MvPolynomial E ℚ)
    (m : E →₀ ℕ) :
    ((l.map fun p => C (g p) * Q p).sum).coeff m = (l.map fun p => g p * (Q p).coeff m).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, MvPolynomial.coeff_add, coeff_C_mul, ih]

lemma finset_sum_list_sum {α β : Type*} (s : Finset α) (l : List β) (g : α → β → ℚ) :
    ∑ a ∈ s, (l.map fun b => g a b).sum = (l.map fun b => ∑ a ∈ s, g a b).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

lemma list_sum_C_mul_add (l : List (E × ℚ)) (A : MvPolynomial E ℚ)
    (B : E × ℚ → MvPolynomial E ℚ) :
    (l.map fun p => C p.2 * (A + B p)).sum =
      C (tot l) * A + (l.map fun p => C p.2 * B p).sum := by
  induction l with
  | nil => simp [tot]
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, ih, tot, map_add]
    ring

/-- **Locality**: a coefficient of `G` is the walk average of the node functional on the
contraction to any `S` containing the edges of `c'`. -/
theorem coeff_G_local (W : WT E) (hnd : (edges W).Nodup) (hk : W.kids ≠ [])
    (V U : Finset (E × E)) (hUV : U ⊆ V) (c' : E × E →₀ ℕ) (hc' : c'.support ⊆ U)
    (S : E → Prop) [DecidablePred S] (hS : ∀ e ∈ Eset c', S e) :
    (aeval (sig V) (Fpoly (leafMass 1 W) W)).coeff c' =
      ((leafMass 1 W).map fun p => p.2 * aF (contract S W) U c' (clusW S p.1 W)).sum := by
  set I := (Finset.Iic c').image (img c') with hIdef
  have hI : ∀ a ≤ c', img c' a ∈ I :=
    fun a ha => Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr ha)
  set T := contract S W with hT
  set Q : MvPolynomial E ℚ :=
    ((leafMass 1 W).map fun p => C p.2 * PhiP T (clusW S p.1 W)).sum with hQdef
  have hQ : ∀ m ∈ I, (Fpoly (leafMass 1 W) W).coeff m = Q.coeff m := by
    intro m hm
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
    rw [coeff_Fpoly_pend (R := S) _ W hnd (fun p hp => mem_leaves_of_leafMass _ _ p hp) _
      (fun e he => hS e (support_img_sub (Finset.mem_Iic.mp ha) he))]
    congr 1
    rw [list_sum_C_mul_sub, tot_leafMass 1 W hk, C_1, one_mul, hQdef]
    simp only [PhiP]
    rw [list_sum_C_mul_add, tot_leafMass 1 W hk, C_1, one_mul, hT]
    ring
  rw [coeff_bind_img V _ c' I hI,
    Finset.sum_congr rfl (fun m hm => by rw [hQ m hm, sigPow_restrict U V hUV _ _ hc']),
    ← coeff_bind_img U Q c' I hI]
  have : aeval (sig U) Q = ((leafMass 1 W).map fun p =>
      C p.2 * aeval (sig U) (PhiP T (clusW S p.1 W))).sum := by
    rw [hQdef, map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    simp [map_mul]
  rw [this, coeff_list_sum_C_mul]
  rfl

/-! ## Degrees -/

/-- `F` only involves the lengths of the edges of `W`. -/
lemma kill_Fpoly (l : List (E × ℚ)) (W : WT E) :
    kill (· ∈ edges W) (Fpoly l W) = Fpoly l W := by
  have hV : ∀ f : E → MvPolynomial E ℚ, (∀ e ∈ edges W, kill (· ∈ edges W) (f e) = f e) →
      kill (· ∈ edges W) (V900 f W) = V900 f W := fun f hf => by
    rw [← V900_map]; exact V900_congr W hf
  have hX : ∀ e ∈ edges W, kill (· ∈ edges W) (X e : MvPolynomial E ℚ) = X e :=
    fun e he => by rw [kill_X, if_pos he]
  have hn : kill (· ∈ edges W) (npts X W) = npts X W := by
    rw [← npts_map]; unfold npts; rw [bsum_congr W hX]
  simp only [Fpoly, map_sub, D900_map, hn, map_list_sum, List.map_map]
  congr 2
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply, map_mul, kill_C, map_sub]
  rw [hV X hX, hV (Xdec p.1) (fun e he => ?_)]
  unfold Xdec; split_ifs <;> simp [kill_X, he]

/-- **Degrees** (v2, Corollary 4.2): `F` has only quartic and quintic terms. -/
theorem coeff_Fpoly_deg (W : WT E) (hnd : (edges W).Nodup)
    (hroot : 2 ≤ W.kids.length) (m : E →₀ ℕ) (hm : degree m ≤ 3 ∨ 6 ≤ degree m) :
    (Fpoly (leafMass 1 W) W).coeff m = 0 := by
  by_cases h7 : 7 ≤ degree m
  · exact coeff_Fpoly_high _ W m h7
  have hd : degree m ≤ 3 ∨ degree m = 6 := by omega
  by_cases hsub : ∀ e ∈ m.support, e ∈ edges W
  swap
  · rw [← kill_Fpoly, coeff_kill_out _ m hsub]
  have hk : W.kids ≠ [] := by intro h; rw [h] at hroot; simp at hroot
  rw [coeff_Fpoly_pend (R := (· ∈ m.support)) _ W hnd
    (fun p hp => mem_leaves_of_leafMass _ _ p hp) m (fun e he => he)]
  rw [list_sum_C_mul_sub, tot_leafMass 1 W hk, C_1, one_mul]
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
  rw [show (D900 (npts X T) - (V900 X T - ((leafMass 1 W).map fun p => C p.2 *
      V900 (labO X (-1)) (pendO (clusW (· ∈ m.support) p.1 W) T)).sum) : MvPolynomial E ℚ) =
      (D900 (npts X T) - V900 X T : MvPolynomial E ℚ) + ((leafMass 1 W).map fun p => C p.2 *
      V900 (labO X (-1)) (pendO (clusW (· ∈ m.support) p.1 W) T)).sum by ring]
  rw [MvPolynomial.coeff_add, coeff_list_sum_C_mul]
  rw [List.map_congr_left (fun p hp => by
    rw [hzero _ (fun a ha => clusW_mem _ p.1 W
      (leaves_sub_edges _ _ (mem_leaves_of_leafMass _ _ p hp)) a ha)])]
  have key : ∀ (l : List (E × ℚ)) (K : ℚ), (l.map fun p => p.2 * -K).sum = -K * tot l := by
    intro l K
    induction l with
    | nil => simp [tot]
    | cons p l ih => simp only [List.map_cons, List.sum_cons, ih, tot]; ring
  rw [key, tot_leafMass 1 W hk]
  ring

end Transmission
