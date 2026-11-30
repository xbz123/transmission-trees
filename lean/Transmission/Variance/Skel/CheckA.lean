/-
  The node functionals computed by the executable checker.

  `splitsL k (grp l)` lists exactly the split images of the pair monomial `toFc l` (as exponent
  vectors of length `k`), so with `coeff_bind_img`, `Nrec_eq` and `lookup_eq`:
  `aAt_eq`: `aAt (aTerms (supTab T k) k l) (oIdx o) = aF T U (toFc l) o`.
-/
import Transmission.Variance.Skel.CheckTable
import CheckerCore.All
import Transmission.Variance.Skel.Relabel
import Transmission.Variance.Skel.Run.Le8
import Transmission.Variance.Skel.Run.K9
import Transmission.Variance.Skel.Run.K10

namespace Transmission

open WT MvPolynomial Finsupp

set_option linter.unusedSectionVars false

/-! ## Exponent vectors -/

lemma addAt_length : ∀ (m : List ℕ) (i a : ℕ), (Chk.addAt m i a).length = m.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, a => by simp [Chk.addAt, addAt_length xs i a]

lemma addAt_getD : ∀ (m : List ℕ) (i a e : ℕ), i < m.length →
    (Chk.addAt m i a).getD e 0 = m.getD e 0 + (if e = i then a else 0)
  | [], _, _, _, h => by simp at h
  | x :: xs, 0, a, 0, _ => by simp [Chk.addAt]
  | x :: xs, 0, a, e + 1, _ => by simp [Chk.addAt]
  | x :: xs, i + 1, a, 0, _ => by simp [Chk.addAt]
  | x :: xs, i + 1, a, e + 1, h => by
      rw [show Chk.addAt (x :: xs) (i + 1) a = x :: Chk.addAt xs i a from rfl,
        List.getD_cons_succ, List.getD_cons_succ, addAt_getD xs i a e (by simpa using h)]
      simp

lemma addAt_sum : ∀ (m : List ℕ) (i a : ℕ), i < m.length → (Chk.addAt m i a).sum = m.sum + a
  | [], _, _, h => by simp at h
  | x :: xs, 0, a, _ => by simp [Chk.addAt]; omega
  | x :: xs, i + 1, a, h => by
      simp only [Chk.addAt, List.sum_cons]
      rw [addAt_sum xs i a (by simpa using h)]
      omega

/-- The split image of a list of distinct pairs with multiplicities, for the split `s`. -/
def splitVal (g : List ((ℕ × ℕ) × ℕ)) (s : ℕ × ℕ → ℕ) (e : ℕ) : ℕ :=
  (g.map fun p => (if p.1.1 = e then s p.1 else 0) + (if p.1.2 = e then p.2 - s p.1 else 0)).sum

lemma splitVal_out (g : List ((ℕ × ℕ) × ℕ)) (s : ℕ × ℕ → ℕ) (k : ℕ)
    (hg : ∀ p ∈ g, p.1.1 < k ∧ p.1.2 < k) (e : ℕ) (he : k ≤ e) : splitVal g s e = 0 := by
  unfold splitVal
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  have := hg p hp
  rw [if_neg (by omega), if_neg (by omega)]
  rfl

lemma splitVal_congr (g : List ((ℕ × ℕ) × ℕ)) (s s' : ℕ × ℕ → ℕ)
    (h : ∀ p ∈ g, s p.1 = s' p.1) (e : ℕ) : splitVal g s e = splitVal g s' e := by
  unfold splitVal
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [h p hp]

/-- The vector of a split. -/
def splitVec (g : List ((ℕ × ℕ) × ℕ)) (s : ℕ × ℕ → ℕ) (k : ℕ) : List ℕ :=
  (List.range k).map (splitVal g s)

lemma splitVec_getD (g : List ((ℕ × ℕ) × ℕ)) (s : ℕ × ℕ → ℕ) (k : ℕ)
    (hg : ∀ p ∈ g, p.1.1 < k ∧ p.1.2 < k) (e : ℕ) :
    (splitVec g s k).getD e 0 = splitVal g s e := by
  unfold splitVec
  by_cases he : e < k
  · simp [List.getElem?_map, he]
  · rw [List.getD_eq_default _ _ (by simp; omega), splitVal_out g s k hg e (by omega)]

lemma list_ext_getD (v w : List ℕ) (hl : v.length = w.length) (h : ∀ e, v.getD e 0 = w.getD e 0) :
    v = w := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

/-- **The split enumeration.** -/
theorem splitsL_spec (k : ℕ) : ∀ g : List ((ℕ × ℕ) × ℕ), (∀ p ∈ g, p.1.1 < k ∧ p.1.2 < k) →
    (g.map Prod.fst).Nodup → ∀ v : List ℕ,
    v ∈ Chk.splitsL k g ↔ v.length = k ∧ ∃ s : ℕ × ℕ → ℕ, (∀ p ∈ g, s p.1 ≤ p.2) ∧
      ∀ e, v.getD e 0 = splitVal g s e
  | [], _, _, v => by
      simp only [Chk.splitsL, List.mem_singleton, List.not_mem_nil, false_implies,
        implies_true, true_and]
      constructor
      · rintro rfl
        exact ⟨by simp, fun _ => 0, fun e => by simp [splitVal]⟩
      · rintro ⟨hl, s, hs⟩
        apply list_ext_getD _ _ (by simp [hl])
        intro e
        rw [hs e]; simp [splitVal]
  | (q, n) :: g, hg, hnd, v => by
      have hg' : ∀ p ∈ g, p.1.1 < k ∧ p.1.2 < k := fun p hp => hg p (List.mem_cons_of_mem _ hp)
      have hq : q.1 < k ∧ q.2 < k := hg (q, n) List.mem_cons_self
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      obtain ⟨hqg, hnd'⟩ := hnd
      have ih := splitsL_spec k g hg' hnd'
      simp only [Chk.splitsL, List.mem_flatMap, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨m, hm, s0, hs0, rfl⟩
        obtain ⟨hml, s, hs, hsv⟩ := (ih m).mp hm
        refine ⟨by rw [addAt_length, addAt_length, hml], Function.update s q s0, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · simp; omega
          · have : p.1 ≠ q := fun h => hqg ⟨p, hp, h⟩
            rw [Function.update_of_ne this]; exact hs p hp
        · intro e
          rw [addAt_getD _ _ _ _ (by rw [addAt_length, hml]; exact hq.2),
            addAt_getD _ _ _ _ (by rw [hml]; exact hq.1), hsv e]
          unfold splitVal
          rw [List.map_cons, List.sum_cons]
          rw [show (g.map fun p => (if p.1.1 = e then Function.update s q s0 p.1 else 0) +
              (if p.1.2 = e then p.2 - Function.update s q s0 p.1 else 0)) =
              (g.map fun p => (if p.1.1 = e then s p.1 else 0) +
              (if p.1.2 = e then p.2 - s p.1 else 0)) from List.map_congr_left (fun p hp => by
                rw [Function.update_of_ne (fun h => hqg ⟨p, hp, h⟩)])]
          simp only [Function.update_self]
          split_ifs <;> omega
      · rintro ⟨hl, s, hs, hsv⟩
        refine ⟨splitVec g s k, (ih _).mpr ⟨by simp [splitVec], s, fun p hp => hs p
          (List.mem_cons_of_mem _ hp), splitVec_getD g s k hg'⟩, s q, by
            have := hs (q, n) List.mem_cons_self; exact Nat.lt_succ_of_le this, ?_⟩
        apply list_ext_getD _ _ (by rw [addAt_length, addAt_length, hl]; simp [splitVec])
        intro e
        rw [addAt_getD _ _ _ _ (by rw [addAt_length]; simp [splitVec]; exact hq.2),
          addAt_getD _ _ _ _ (by simp [splitVec]; exact hq.1), splitVec_getD g s k hg', hsv e]
        unfold splitVal
        rw [List.map_cons, List.sum_cons]
        dsimp only
        split_ifs <;> omega

lemma splitsL_sum (k : ℕ) : ∀ g : List ((ℕ × ℕ) × ℕ), (∀ p ∈ g, p.1.1 < k ∧ p.1.2 < k) →
    ∀ v ∈ Chk.splitsL k g, v.sum = (g.map Prod.snd).sum
  | [], _, v, hv => by
      simp only [Chk.splitsL, List.mem_singleton] at hv; subst hv; simp
  | (q, n) :: g, hg, v, hv => by
      have hg' : ∀ p ∈ g, p.1.1 < k ∧ p.1.2 < k := fun p hp => hg p (List.mem_cons_of_mem _ hp)
      have hq : q.1 < k ∧ q.2 < k := hg (q, n) List.mem_cons_self
      simp only [Chk.splitsL, List.mem_flatMap, List.mem_map, List.mem_range] at hv
      obtain ⟨m, hm, s0, hs0, rfl⟩ := hv
      have hml : m.length = k := by
        have := (splitsL_length k g m hm); exact this
      rw [addAt_sum _ _ _ (by rw [addAt_length, hml]; exact hq.2),
        addAt_sum _ _ _ (by rw [hml]; exact hq.1), splitsL_sum k g hg' m hm]
      simp only [List.map_cons, List.sum_cons]
      omega
where
  splitsL_length (k : ℕ) : ∀ g : List ((ℕ × ℕ) × ℕ), ∀ v ∈ Chk.splitsL k g, v.length = k
    | [], v, hv => by simp only [Chk.splitsL, List.mem_singleton] at hv; subst hv; simp
    | (q, n) :: g, v, hv => by
        simp only [Chk.splitsL, List.mem_flatMap, List.mem_map, List.mem_range] at hv
        obtain ⟨m, hm, s0, _, rfl⟩ := hv
        rw [addAt_length, addAt_length, splitsL_length k g m hm]

/-! ## Pair lists -/

lemma grp_keys (l : List (ℕ × ℕ)) : (Chk.grp l).map Prod.fst = l.eraseDups := by
  unfold Chk.grp; rw [List.map_map]; exact List.map_id _

lemma grp_bound (k : ℕ) (l : List (ℕ × ℕ)) (hl : ∀ q ∈ l, q.1 < k ∧ q.2 < k) :
    ∀ p ∈ Chk.grp l, p.1.1 < k ∧ p.1.2 < k := by
  intro p hp
  simp only [Chk.grp, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact hl q (List.mem_eraseDups.mp hq)

lemma grp_sum (l : List (ℕ × ℕ)) : ((Chk.grp l).map Prod.snd).sum = l.length := by
  simp only [Chk.grp, List.map_map, Function.comp_def]
  rw [sum_eraseDups]
  exact List.sum_toFinset_count_eq_length l

lemma vecF_cons (x : ℕ) (xs : List ℕ) :
    vecF (x :: xs) = Finsupp.single 0 x + mapDomain Nat.succ (vecF xs) := by
  ext e
  cases e with
  | zero =>
    rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
    simp [vecF_apply]
  | succ n =>
    rw [Finsupp.add_apply, show n + 1 = Nat.succ n from rfl,
      Finsupp.mapDomain_apply_of_injective Nat.succ_injective]
    simp [vecF_apply]

lemma degree_vecF : ∀ v : List ℕ, degree (vecF v) = v.sum
  | [] => by
      have : vecF [] = 0 := by ext e; simp [vecF_apply]
      simp [this]
  | x :: xs => by
      rw [vecF_cons, map_add, degree_single, degree_mapDomain, degree_vecF xs, List.sum_cons]

lemma mapDomain_eval {α : Type*} [DecidableEq α] (f : α → ℕ) (x : α →₀ ℕ) (S : Finset α)
    (hS : x.support ⊆ S) (e : ℕ) :
    mapDomain f x e = ∑ q ∈ S, if f q = e then x q else 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  simp only [Finsupp.single_apply]
  apply Finset.sum_subset hS
  intro q _ hq
  rw [Finsupp.notMem_support_iff.mp hq]
  simp

lemma img_eq_splitVal (l : List (ℕ × ℕ)) (a : ℕ × ℕ →₀ ℕ) (ha : a ≤ toFc l) (e : ℕ) :
    img (toFc l) a e = splitVal (Chk.grp l) a e := by
  have hsa : a.support ⊆ l.toFinset := by
    rw [← toFc_support]; exact Finsupp.support_mono ha
  have hsb : (toFc l - a).support ⊆ l.toFinset := by
    rw [← toFc_support]; exact Finsupp.support_tsub
  unfold img splitVal
  rw [Finsupp.add_apply, mapDomain_eval _ _ _ hsa, mapDomain_eval _ _ _ hsb,
    ← Finset.sum_add_distrib]
  simp only [Chk.grp, List.map_map, Function.comp_def]
  rw [sum_eraseDups]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finsupp.tsub_apply, toFc_apply]

/-! ## The node functional -/

lemma filterMap_sum (ms : List (List ℕ)) (N : List ℕ → ℤ) (F : List ℕ → ℤ)
    (G : List ℕ → (ℤ × Chk.SupInfo × List ℕ)) (hG : ∀ v, (G v).1 = N v)
    (h : (ℤ × Chk.SupInfo × List ℕ) → ℤ) (hh : ∀ v, h (G v) = N v * F v) :
    ((ms.filterMap fun v => if N v = 0 then none else some (G v)).map h).sum =
      (ms.map fun v => N v * F v).sum := by
  induction ms with
  | nil => rfl
  | cons v ms ih =>
    rw [List.filterMap_cons, List.map_cons, List.sum_cons]
    by_cases hv : N v = 0
    · rw [if_pos hv, ih, hv, zero_mul, zero_add]
    · rw [if_neg hv, List.map_cons, List.sum_cons, ih, hh]

/-- **The computed node functional is `aF`.** -/
theorem aAt_eq (T : WT ℕ) (k : ℕ) (hT : edges T = List.range k) (l : List (ℕ × ℕ))
    (hl : ∀ q ∈ l, q.1 < k ∧ q.2 < k) (hlen : l.length = 4 ∨ l.length = 5)
    (U : Finset (ℕ × ℕ)) (hU : ∀ q ∈ l, q ∈ U) (o : Option ℕ)
    (ho : ∀ a, o = Option.some a → a ∈ edges T) :
    ((Chk.aAt (Chk.aTerms (Chk.supTab T k) k l) (oIdx o) : ℤ) : ℚ) = aF T U (toFc l) o := by
  set g := Chk.grp l with hgdef
  have hg := grp_bound k l hl
  have hgnd : (g.map Prod.fst).Nodup := by rw [hgdef, grp_keys]; exact nodup_eraseDups l
  set ms := (Chk.splitsL k g).eraseDups with hms
  have hmsnd : ms.Nodup := nodup_eraseDups _
  have hmem : ∀ v ∈ ms, v ∈ Chk.splitsL k g := fun v hv => List.mem_eraseDups.mp hv
  have hlenv : ∀ v ∈ ms, v.length = k := fun v hv => ((splitsL_spec k g hg hgnd v).mp (hmem v hv)).1
  have hsumv : ∀ v ∈ ms, v.sum = l.length := fun v hv => by
    rw [splitsL_sum k g hg v (hmem v hv), hgdef, grp_sum]
  -- the split images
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
  unfold aF
  rw [coeff_bind_img U _ (toFc l) I hI, hIdef, List.sum_toFinset _ hinj, List.map_map]
  unfold Chk.aAt Chk.aTerms
  rw [filterMap_sum ms (fun v => Chk.Nrec 6 l v)
    (fun v => Chk.findM (((Chk.supTab T k).getD (Chk.maskOf v) default).es.map
      fun e => v.getD e 0) (((Chk.supTab T k).getD (Chk.maskOf v) default).arr.getD
        (((Chk.supTab T k).getD (Chk.maskOf v) default).clu.getD (oIdx o) 0) []))
    _ (fun _ => rfl) _ (fun _ => rfl)]
  push_cast
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro v hv
  simp only [Function.comp_apply]
  push_cast
  rw [lookup_eq T k hT v (hlenv v hv) (by rw [degree_vecF, hsumv v hv]; exact hlen) o ho,
    Nrec_eq U 6 l v (by rw [hsumv v hv]; omega) hU, mul_comm]

/-! ## Soundness of one monomial check -/

mutual
lemma dpv_congr (a b : Option ℕ → ℚ) : ∀ (o : Option ℕ) (d : WT ℕ), a o = b o →
    (∀ e ∈ edges d, a (Option.some e) = b (Option.some e)) → dpv a o d = dpv b o d
  | o, node cs, h0, h => by
      rw [dpv_node, dpv_node, h0, dpL_congr a b o cs h0 (by simpa using h)]
lemma dpL_congr (a b : Option ℕ → ℚ) : ∀ (o : Option ℕ) (cs : List (ℕ × WT ℕ)), a o = b o →
    (∀ e ∈ edgesL cs, a (Option.some e) = b (Option.some e)) → dpL a o cs = dpL b o cs
  | o, [], _, _ => by simp
  | o, (e, d) :: cs, h0, h => by
      rw [dpL_cons, dpL_cons,
        dpv_congr a b (Option.some e) d (h e (by simp)) (fun x hx => h x (by simp [hx])), h0,
        dpL_congr a b o cs h0 (fun x hx => h x (by simp [hx]))]
end

lemma aFun_eq (T : WT ℕ) (k : ℕ) (hT : edges T = List.range k) (l : List (ℕ × ℕ))
    (hl : ∀ q ∈ l, q.1 < k ∧ q.2 < k) (hlen : l.length = 4 ∨ l.length = 5)
    (U : Finset (ℕ × ℕ)) (hU : ∀ q ∈ l, q ∈ U) :
    dpv (Chk.aFun (Chk.aTerms (Chk.supTab T k) k l)) none T = dpv (aF T U (toFc l)) none T := by
  apply dpv_congr
  · exact aAt_eq T k hT l hl hlen U hU none (by simp)
  · intro e he
    exact aAt_eq T k hT l hl hlen U hU (Option.some e) (by simp [he])

lemma Eset_toFc (b : List (ℕ × ℕ)) :
    Eset (toFc b) = (b.flatMap fun p => [p.1, p.2]).toFinset := by
  ext e
  simp [Eset, toFc_support, List.mem_flatMap, eq_comm]

lemma wgtC_eq (b : List (ℕ × ℕ)) (q : ℕ × ℕ) : Chk.wgtC b q = wgt (toFc b) q := by
  unfold Chk.wgtC wgt
  rw [Eset_toFc]
  have hnd := nodup_eraseDups (b.flatMap fun p => [p.1, p.2])
  have hts : (b.flatMap fun p => [p.1, p.2]).eraseDups.toFinset =
      (b.flatMap fun p => [p.1, p.2]).toFinset := by
    ext e; simp [List.mem_eraseDups]
  simp only
  rw [← hts, List.toFinset_card_of_nodup hnd, ← List.sum_toFinset _ hnd]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  exact pwI_cast e q

/-- **One monomial check is sound.** -/
theorem checkC_sound (T : WT ℕ) (k : ℕ) (hT : edges T = List.range k) (l : List (ℕ × ℕ))
    (hl : ∀ q ∈ l, q.1 < k ∧ q.2 < k) (hlen : l.length = 5)
    (h : Chk.checkC T (Chk.supTab T k) k l = true) :
    0 ≤ dpv (aF T (toFc l).support (toFc l)) none T +
      ∑ q ∈ (toFc l).support, min (dpv (aF T (toFc l).support (toFc l - single q 1)) none T) 0 *
        wgt (toFc l - single q 1) q := by
  have hU : ∀ q ∈ l, q ∈ (toFc l).support := fun q hq => by
    rw [toFc_support]; exact List.mem_toFinset.mpr hq
  unfold Chk.checkC at h
  have h' := of_decide_eq_true h
  rw [dpvC_eq, aFun_eq T k hT l hl (Or.inr hlen) _ hU] at h'
  convert h' using 2
  rw [sum_eraseDups, toFc_support]
  apply Finset.sum_congr rfl
  intro q hq
  have hql := List.mem_toFinset.mp hq
  have hle : (l.erase q).length = 4 := by rw [List.length_erase_of_mem hql, hlen]
  rw [dpvC_eq, aFun_eq T k hT (l.erase q) (fun p hp => hl p (List.mem_of_mem_erase hp))
      (Or.inl hle) _ (fun p hp => hU p (List.mem_of_mem_erase hp)), wgtC_eq, minC_eq,
    toFc_erase l q hql, toFc_support]

/-! ## Completeness of the monomial enumeration -/

/-- `l` is a nondecreasing (in position) sequence of entries of `ps`, with repetition. -/
inductive Mono : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop
  | nil (ps : List (ℕ × ℕ)) : Mono ps []
  | rep (q : ℕ × ℕ) (rest l : List (ℕ × ℕ)) : Mono (q :: rest) l → Mono (q :: rest) (q :: l)
  | skip (p : ℕ × ℕ) (ps l : List (ℕ × ℕ)) : Mono ps l → Mono (p :: ps) l

lemma Mono.head : ∀ {ps : List (ℕ × ℕ)} {q : ℕ × ℕ} {l : List (ℕ × ℕ)}, Mono ps (q :: l) →
    ∃ i rest, ps.drop i = q :: rest ∧ Mono (q :: rest) l
  | [], _, _, h => by cases h
  | p :: ps, q, l, h => by
      cases h with
      | rep _ rest _ h' => exact ⟨0, ps, rfl, h'⟩
      | skip _ _ _ h' =>
        obtain ⟨i, rest, hd, hm⟩ := Mono.head h'
        exact ⟨i + 1, rest, by simpa using hd, hm⟩

lemma countP_zero_le : ∀ (cov : List ℕ) (S : Finset ℕ),
    (∀ e < cov.length, cov.getD e 0 = 0 → e ∈ S) → cov.countP (· == 0) ≤ S.card
  | [], S, _ => by simp
  | x :: xs, S, h => by
    have ih := countP_zero_le xs ((S.erase 0).image (· - 1)) (by
      intro e he h0
      rw [Finset.mem_image]
      exact ⟨e + 1, Finset.mem_erase.mpr ⟨by omega,
        h (e + 1) (by simp; omega) (by simpa using h0)⟩, by omega⟩)
    have hc := Finset.card_image_le (s := S.erase 0) (f := (· - 1))
    rw [List.countP_cons]
    by_cases hx : x = 0
    · have h0 : 0 ∈ S := h 0 (by simp) (by simp [hx])
      rw [Finset.card_erase_of_mem h0] at hc
      have : 0 < S.card := Finset.card_pos.mpr ⟨0, h0⟩
      simp only [hx, beq_self_eq_true, if_true]
      omega
    · have := Finset.card_erase_le (s := S) (a := 0)
      simp only [show (x == 0) = false from by simpa using hx, Bool.false_eq_true, if_false]
      omega

lemma length_ends (l : List (ℕ × ℕ)) : (l.flatMap fun p => [p.1, p.2]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih]; omega

theorem genC_complete : ∀ (r : ℕ) (ps l : List (ℕ × ℕ)) (cov : List ℕ), l.length = r →
    Mono ps l → (∀ q ∈ l, q.1 < cov.length ∧ q.2 < cov.length) →
    (∀ e < cov.length, cov.getD e 0 = 0 → ∃ q ∈ l, q.1 = e ∨ q.2 = e) →
    l ∈ Chk.genC r ps cov
  | 0, ps, l, cov, hl, _, _, hc => by
    have : l = [] := List.eq_nil_of_length_eq_zero hl
    subst this
    unfold Chk.genC
    rw [if_pos (List.all_eq_true.mpr ?_)]
    · simp
    · intro x hx
      obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hx
      have h1 := hc e he
      rw [List.getD_eq_getElem _ _ he] at h1
      simp only [bne_iff_ne, ne_eq]
      intro h0
      obtain ⟨q, hq, _⟩ := h1 h0
      simp at hq
  | r + 1, ps, l, cov, hl, hm, hb, hc => by
    obtain ⟨q, l', rfl⟩ : ∃ q l', l = q :: l' := by
      cases l with
      | nil => simp at hl
      | cons q l' => exact ⟨q, l', rfl⟩
    obtain ⟨i, rest, hd, hm'⟩ := hm.head
    have hi : i < ps.length := by
      by_contra h
      rw [List.drop_eq_nil_of_le (by omega)] at hd
      cases hd
    have hq := hb q List.mem_cons_self
    unfold Chk.genC
    rw [if_neg]
    · rw [List.mem_flatMap]
      refine ⟨i, List.mem_range.mpr hi, ?_⟩
      simp only [hd]
      apply List.mem_map_of_mem
      have hlen1 : (Chk.addAt cov q.1 1).length = cov.length := addAt_length _ _ _
      have hlen2 : (Chk.addAt (Chk.addAt cov q.1 1) q.2 1).length = cov.length := by
        rw [addAt_length, hlen1]
      apply genC_complete r (q :: rest) l' _ (by simpa using hl) hm'
      · intro p hp
        rw [hlen2]
        exact hb p (List.mem_cons_of_mem _ hp)
      · intro e he h0
        rw [hlen2] at he
        rw [addAt_getD _ _ _ _ (by rw [hlen1]; exact hq.2), addAt_getD _ _ _ _ hq.1] at h0
        have h1 : cov.getD e 0 = 0 := by omega
        have h2 : e ≠ q.1 := by intro h; subst h; simp at h0
        have h3 : e ≠ q.2 := by intro h; subst h; simp at h0
        obtain ⟨p, hp, hpe⟩ := hc e he h1
        rcases List.mem_cons.mp hp with rfl | hp'
        · rcases hpe with h | h
          · exact absurd h.symm h2
          · exact absurd h.symm h3
        · exact ⟨p, hp', hpe⟩
    · rw [not_lt]
      have := countP_zero_le cov ((q :: l').flatMap fun p => [p.1, p.2]).toFinset (by
        intro e he h0
        obtain ⟨p, hp, hpe⟩ := hc e he h0
        rw [List.mem_toFinset, List.mem_flatMap]
        refine ⟨p, hp, ?_⟩
        rcases hpe with h | h <;> simp [h])
      have h2 := List.toFinset_card_le ((q :: l').flatMap fun p => [p.1, p.2])
      rw [length_ends] at h2
      simp only [List.length_cons] at hl h2
      omega

/-! ### The sorted list of a pair monomial -/

/-- The pairs of `c`, listed in the order of `ps`. -/
noncomputable def lOf : List (ℕ × ℕ) → (ℕ × ℕ →₀ ℕ) → List (ℕ × ℕ)
  | [], _ => []
  | q :: ps, c => List.replicate (c q) q ++ lOf ps (c.erase q)

lemma toFc_append (a b : List (ℕ × ℕ)) : toFc (a ++ b) = toFc a + toFc b := by
  ext p; simp [toFc_apply, List.count_append]

lemma toFc_replicate (n : ℕ) (q : ℕ × ℕ) : toFc (List.replicate n q) = single q n := by
  ext p
  rw [toFc_apply, List.count_replicate, Finsupp.single_apply]
  by_cases h : q = p
  · subst h; simp
  · rw [if_neg h, if_neg (by simpa [beq_iff_eq] using h)]

lemma toFc_lOf : ∀ (ps : List (ℕ × ℕ)) (c : ℕ × ℕ →₀ ℕ), c.support ⊆ ps.toFinset →
    toFc (lOf ps c) = c
  | [], c, h => by
    have : c = 0 := by
      ext p
      by_contra hp
      have := h (Finsupp.mem_support_iff.mpr hp)
      simp at this
    subst this
    simp [lOf, (toFc_eq_zero []).mpr rfl]
  | q :: ps, c, h => by
    rw [lOf, toFc_append, toFc_replicate, toFc_lOf ps (c.erase q), Finsupp.single_add_erase]
    intro p hp
    rw [Finsupp.support_erase, Finset.mem_erase] at hp
    have := h hp.2
    simp only [List.toFinset_cons, Finset.mem_insert] at this
    rcases this with h' | h'
    · exact absurd h' hp.1
    · exact h'

lemma mono_rep (q : ℕ × ℕ) (ps L : List (ℕ × ℕ)) (h : Mono ps L) :
    ∀ n, Mono (q :: ps) (List.replicate n q ++ L)
  | 0 => Mono.skip q ps L h
  | n + 1 => Mono.rep q ps _ (mono_rep q ps L h n)

lemma mono_lOf : ∀ (ps : List (ℕ × ℕ)) (c : ℕ × ℕ →₀ ℕ), Mono ps (lOf ps c)
  | [], _ => Mono.nil _
  | q :: ps, c => mono_rep q ps _ (mono_lOf ps (c.erase q)) (c q)

lemma degree_toFc (l : List (ℕ × ℕ)) : degree (toFc l) = l.length := by
  rw [Finsupp.degree_apply, toFc_support]
  simp only [toFc_apply]
  exact List.sum_toFinset_count_eq_length l

lemma crossPairs_mem (T : WT ℕ) (q : ℕ × ℕ) (h : crossT T q) : q ∈ Chk.crossPairs T := by
  obtain ⟨i, j, hi, hj, hij, h1, h2⟩ := h
  unfold Chk.crossPairs
  simp only [List.mem_flatMap, List.mem_range, Chk.rootBr, List.length_map]
  refine ⟨i, hi, j, hj, ?_⟩
  rw [if_pos hij]
  simp only [List.mem_flatMap, List.mem_map]
  refine ⟨q.1, ?_, q.2, ?_, rfl⟩
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]; exact h1
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]; exact h2

/-- **Every relevant pair monomial is enumerated.** -/
theorem genC_mem (T : WT ℕ) (k : ℕ) (hT : edges T = List.range k) (c : ℕ × ℕ →₀ ℕ)
    (hc : degree c = 5) (hcr : ∀ q ∈ c.support, crossT T q)
    (hE : ∀ e, e ∈ edges T ↔ e ∈ Eset c) :
    ∃ l ∈ Chk.genC 5 (Chk.crossPairs T) (List.replicate k 0),
      toFc l = c ∧ l.length = 5 ∧ ∀ q ∈ l, q.1 < k ∧ q.2 < k := by
  have hsub : c.support ⊆ (Chk.crossPairs T).toFinset := fun q hq =>
    List.mem_toFinset.mpr (crossPairs_mem T q (hcr q hq))
  set l := lOf (Chk.crossPairs T) c with hldef
  have hl : toFc l = c := toFc_lOf _ c hsub
  have hlen : l.length = 5 := by rw [← degree_toFc, hl, hc]
  have hmem : ∀ q ∈ l, q ∈ c.support := fun q hq => by
    rw [← hl, toFc_support]; exact List.mem_toFinset.mpr hq
  have hEk : ∀ e, e ∈ Eset c ↔ e < k := fun e => by
    rw [← hE, hT, List.mem_range]
  have hb : ∀ q ∈ l, q.1 < k ∧ q.2 < k := by
    intro q hq
    have hq' := hmem q hq
    constructor
    · rw [← hEk]; exact Finset.mem_biUnion.mpr ⟨q, hq', by simp⟩
    · rw [← hEk]; exact Finset.mem_biUnion.mpr ⟨q, hq', by simp⟩
  refine ⟨l, ?_, hl, hlen, hb⟩
  apply genC_complete 5 _ l _ hlen (mono_lOf _ c)
  · intro q hq; simpa using hb q hq
  · intro e he _
    simp only [List.length_replicate] at he
    obtain ⟨q, hq, hqe⟩ := Finset.mem_biUnion.mp ((hEk e).mpr he)
    refine ⟨q, ?_, ?_⟩
    · rw [← List.mem_toFinset, ← toFc_support, hl]; exact hq
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hqe
      rcases hqe with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm

/-! ## Assembly -/

/-- **The finite check implies the inequality** (for one edge count `k`). -/
theorem checker_of_all (k : ℕ) (hk : Chk.checkAllK k = true) (T : WT ℕ)
    (hT : edges T = List.range k) (c : ℕ × ℕ →₀ ℕ)
    (hc : degree c = 5) (hcr : ∀ q ∈ c.support, crossT T q)
    (hE : ∀ e, e ∈ edges T ↔ e ∈ Eset c) :
    0 ≤ dpv (aF T c.support c) none T +
      ∑ q ∈ c.support, min (dpv (aF T c.support (c - single q 1)) none T) 0 *
        wgt (c - single q 1) q := by
  obtain ⟨l, hl, hlc, hlen, hb⟩ := genC_mem T k hT c hc hcr hE
  have hkids : 2 ≤ T.kids.length := by
    have hne : c.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      simp at hc
    obtain ⟨q, hq⟩ := hne
    obtain ⟨i, j, hi, hj, hij, _, _⟩ := hcr q hq
    omega
  have hT' := List.all_eq_true.mp hk T (mem_trees k T hT)
  simp only [hkids, decide_true, Bool.not_true, Bool.false_or] at hT'
  unfold Chk.checkTree at hT'
  have hC := List.all_eq_true.mp hT' l hl
  have := checkC_sound T k hT l hb hlen hC
  rwa [hlc] at this

lemma card_support_le (c : ℕ × ℕ →₀ ℕ) : c.support.card ≤ degree c := by
  rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro q hq
  exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq)

lemma card_Eset_le (c : ℕ × ℕ →₀ ℕ) : (Eset c).card ≤ 2 * degree c := by
  unfold Eset
  calc (c.support.biUnion fun q => ({q.1, q.2} : Finset ℕ)).card
      ≤ ∑ q ∈ c.support, ({q.1, q.2} : Finset ℕ).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ c.support, 2 := Finset.sum_le_sum fun q _ => Finset.card_le_two
    _ = 2 * c.support.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * degree c := by have := card_support_le c; omega

lemma k_le_ten (k : ℕ) (T : WT ℕ) (hT : edges T = List.range k) (c : ℕ × ℕ →₀ ℕ)
    (hc : degree c = 5) (hE : ∀ e, e ∈ edges T ↔ e ∈ Eset c) : k ≤ 10 := by
  have : Finset.range k = Eset c := by
    ext e; rw [← hE, hT, Finset.mem_range, List.mem_range]
  have h := card_Eset_le c
  rw [← this, Finset.card_range, hc] at h
  exact h

/-! ## The finite check (`native_decide`, `Run/`) -/

lemma checkAll_ok (k : ℕ) (hk : k ≤ 10) : Chk.checkAllK k = true := by
  rcases Nat.lt_or_ge k 9 with h | h
  · exact List.all_eq_true.mp checkAll_le8 k (List.mem_range.mpr h)
  · interval_cases k
    · exact checkAll_9
    · exact checkAll_10

/-- **The finite check, canonical labels.** -/
theorem checker_canon (k : ℕ) (T : WT ℕ) (hT : edges T = List.range k) (c : ℕ × ℕ →₀ ℕ)
    (hc : degree c = 5) (hcr : ∀ q ∈ c.support, crossT T q)
    (hE : ∀ e, e ∈ edges T ↔ e ∈ Eset c) :
    0 ≤ dpv (aF T c.support c) none T +
      ∑ q ∈ c.support, min (dpv (aF T c.support (c - single q 1)) none T) 0 *
        wgt (c - single q 1) q :=
  checker_of_all k (checkAll_ok k (k_le_ten k T hT c hc hE)) T hT c hc hcr hE

/-- **The finite check** (v2, Lemma 6.2): on every rooted tree `T` with at most `10` edges and
every full-support quintic crossing pair monomial `c`, the DP bound of `H_c` is nonnegative. -/
theorem checker_unique {E : Type*} [DecidableEq E] (T : WT E) (hnd : (edges T).Nodup)
    (c : E × E →₀ ℕ) (hc : degree c = 5)
    (hcr : ∀ q ∈ c.support, crossT T q) (hE : ∀ e, e ∈ edges T ↔ e ∈ Eset c) :
    0 ≤ dpv (aF T c.support c) none T +
      ∑ q ∈ c.support, min (dpv (aF T c.support (c - single q 1)) none T) 0 *
        wgt (c - single q 1) q := by
  set es := edges T with hes
  have hU : ∀ q ∈ c.support, q.1 ∈ es ∧ q.2 ∈ es := fun q hq =>
    ⟨(hE _).mpr (Finset.mem_biUnion.mpr ⟨q, hq, by simp⟩),
      (hE _).mpr (Finset.mem_biUnion.mpr ⟨q, hq, by simp⟩)⟩
  have hinjU := ixP_injOn c.support hU
  have hsupp : (mapDomain (ixP es) c).support = c.support.image (ixP es) :=
    Finsupp.mapDomain_support_of_injOn c hinjU
  have hkids : (map (ixE es) T).kids = T.kids.map fun p => (ixE es p.1, map (ixE es) p.2) := by
    rw [kids_map, mapL_eq_map]
  have key := checker_canon es.length (map (ixE es) T)
    (by rw [edges_map]; exact map_idxOf es hnd) (mapDomain (ixP es) c)
    (by rw [degree_mapDomain]; exact hc) ?_ ?_
  · rw [hsupp, Finset.sum_image hinjU, dpv_rename c.support hU T rfl c subset_rfl] at key
    convert key using 2
    apply Finset.sum_congr rfl
    intro q hq
    rw [mapDomain_tsub_single _ c q hq, dpv_rename c.support hU T rfl _ Finsupp.support_tsub,
      wgt_rename c.support hU _ Finsupp.support_tsub q hq]
  · intro q' hq'
    rw [hsupp, Finset.mem_image] at hq'
    obtain ⟨q, hq, rfl⟩ := hq'
    obtain ⟨i, j, hi, hj, hij, h1, h2⟩ := hcr q hq
    have hi' : i < (map (ixE es) T).kids.length := by rw [hkids, List.length_map]; exact hi
    have hj' : j < (map (ixE es) T).kids.length := by rw [hkids, List.length_map]; exact hj
    refine ⟨i, j, hi', hj', hij, ?_, ?_⟩
    · have : (map (ixE es) T).kids[i] = (ixE es T.kids[i].1, map (ixE es) T.kids[i].2) := by
        simp only [hkids, List.getElem_map]
      rw [this]
      simpa [brE, edges_map, ixP] using List.mem_map_of_mem (f := ixE es) h1
    · have : (map (ixE es) T).kids[j] = (ixE es T.kids[j].1, map (ixE es) T.kids[j].2) := by
        simp only [hkids, List.getElem_map]
      rw [this]
      simpa [brE, edges_map, ixP] using List.mem_map_of_mem (f := ixE es) h2
  · intro e'
    rw [edges_map, Eset_rename c.support hU c subset_rfl, List.mem_map, Finset.mem_image]
    exact ⟨fun ⟨e, he, h⟩ => ⟨e, (hE e).mp he, h⟩, fun ⟨e, he, h⟩ => ⟨e, (hE e).mpr he, h⟩⟩

end Transmission
