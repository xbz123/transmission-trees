/-
  The core step of the variance theorem (variance proof v2, §1–§7).

  Every tree that is not a path has a leaf `z` with
    I_z = V(T) − V(T − z) ≤ Δ_n = V(P_n) − V(P_{n−1}).

  Proof: root `T` at a centroid `c` (a minimiser of `σ`) and read it as a rooted tree `U` with unit
  edges (`Skel/Bridge.lean`); then `900 V(T)` and `900 V(T − z)` are `V900` of `U` and of `U` with
  the leaf edge `z` given length `0`.  The walk distribution `π` is a probability distribution on
  the leaves (`Skel/Walk.lean`), so the criterion (C0) `∑_z π_z I_z ≤ Δ_n` gives a good leaf.
  (C0) itself is `C0_unique` / `C0_bi` in `Skel/C0.lean`.
-/
import Transmission.Common.Leaf
import Transmission.Variance.Defs
import Transmission.Variance.Skel.Bridge
import Transmission.Variance.Skel.C0

open Finset BigOperators SimpleGraph

namespace Transmission

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α]

open WT

/-- Connected graphs on at most two vertices are paths. -/
lemma pathLike_of_card_le_two {T : SimpleGraph α} (hc : T.Connected) (h : Fintype.card α ≤ 2) :
    IsPathLike T := by
  obtain ⟨u⟩ := hc.nonempty
  by_cases h1 : Fintype.card α = 1
  · exact ⟨u, u, by simp [h1]⟩
  · have h2 : 1 < Fintype.card α := by have := Fintype.card_pos_iff.mpr ⟨u⟩; omega
    obtain ⟨v, hv⟩ := Fintype.exists_ne_of_one_lt_card h2 u
    refine ⟨u, v, ?_⟩
    obtain ⟨p, hp, hlen⟩ := hc.exists_path_of_dist u v
    have := hp.length_lt
    have := hc.pos_dist_of_ne hv.symm
    omega

/-! ## From `ℤ` to `ℚ` -/

lemma bsum_one_cast {E : Type*} (D : WT E) :
    bsum (fun _ => (1 : ℚ)) D = ((bsum (fun _ => (1 : ℤ)) D : ℤ) : ℚ) := by
  simpa using bsum_map (Int.castRingHom ℚ) (fun _ => (1 : ℤ)) D

lemma npts_one_cast {E : Type*} (D : WT E) :
    npts (fun _ => (1 : ℚ)) D = ((npts (fun _ => (1 : ℤ)) D : ℤ) : ℚ) := by
  simpa using npts_map (Int.castRingHom ℚ) (fun _ => (1 : ℤ)) D

lemma V900_cast {E : Type*} (f : E → ℤ) (D : WT E) :
    V900 (fun e => (f e : ℚ)) D = ((V900 f D : ℤ) : ℚ) := by
  simpa using V900_map (Int.castRingHom ℚ) f D

/-- The good leaf from an averaging list on the root tree. -/
lemma good_leaf_of_avg {T : SimpleGraph α} [DecidableRel T.Adj] (hT : T.IsTree) {c : α}
    {U : WT α} (hU : RepRoot T c id U) (l : List (α × ℚ)) (hnn : ∀ p ∈ l, 0 ≤ p.2)
    (htot : tot l = 1) (hmem : ∀ p ∈ l, p.1 ∈ leaves U)
    (havg : (l.map fun p => p.2 * I900 U p.1).sum ≤ D900 (npts (fun _ => (1 : ℚ)) U)) :
    ∃ z, T.degree z = 1 ∧
      180 * (V T - V (del T z)) ≤ P180 (Fintype.card α) - P180 (Fintype.card α - 1) := by
  obtain ⟨p, hp, hle⟩ := exists_le_of_avg l (I900 U) _ hnn htot havg
  obtain ⟨z, hz1, hdeg, hzc⟩ := repRoot_leaves hT hU p.1 (hmem p hp)
  refine ⟨z, hdeg, ?_⟩
  obtain ⟨hn, hV⟩ := V900_root hT hU
  have hdel := V900_del hT hdeg hzc.symm Function.injective_id hU
  simp only [id] at hz1 hdel
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨c⟩
  have hI : I900 U p.1 = 900 * ((V T : ℚ) - (V (del T z) : ℚ)) := by
    rw [I900, ← hz1]
    have h1 := V900_cast (fun _ => (1 : ℤ)) U
    have h2 := V900_cast (fun e => if e ≠ z then (1 : ℤ) else 0) U
    simp only [Int.cast_one] at h1
    simp only [Int.cast_ite, Int.cast_one, Int.cast_zero] at h2
    rw [h1, h2, hV, hdel]
    push_cast; ring
  have hD : D900 (npts (fun _ => (1 : ℚ)) U) =
      5 * ((P180 (Fintype.card α) : ℚ) - (P180 (Fintype.card α - 1) : ℚ)) := by
    rw [npts_one_cast, hn, D900, P180, P180]
    push_cast [Nat.cast_sub hpos]
    ring
  rw [hI, hD] at hle
  have : ((180 * (V T - V (del T z)) : ℤ) : ℚ) ≤
      ((P180 (Fintype.card α) - P180 (Fintype.card α - 1) : ℤ) : ℚ) := by
    push_cast; linarith
  exact_mod_cast this

/-- **Core step** (proof v2, §1–§7), from (C0). -/
theorem exists_good_leaf (T : SimpleGraph α) [DecidableRel T.Adj] (hT : T.IsTree)
    (hnp : ¬ IsPathLike T) :
    ∃ z, T.degree z = 1 ∧
      180 * (V T - V (del T z)) ≤ P180 (Fintype.card α) - P180 (Fintype.card α - 1) := by
  classical
  set n := Fintype.card α with hn_def
  have hn3 : 3 ≤ n := by
    by_contra h
    exact hnp (pathLike_of_card_le_two hT.connected (by omega))
  obtain ⟨x0⟩ := hT.connected.nonempty
  obtain ⟨c, -, hc⟩ := exists_min_image univ (sigma T) ⟨x0, mem_univ _⟩
  have hside : ∀ x, IsChild T c c x → 2 * ((side T c x).card : ℤ) ≤ n := by
    intro x hx
    have := sigma_child hT hx
    have := hc x (mem_univ _)
    linarith
  obtain ⟨U0, ws, D, hU0, hnd, hmem, hrec⟩ := repRoot_exists (c := c) hT (id : α → α)
  have hR0 : RepRoot T c id U0 := ⟨ws, D, hU0, hnd, hmem, hrec⟩
  obtain ⟨hn0, -⟩ := V900_root hT hR0
  have hmom : ∀ x ∈ ws, bsum (fun _ => (1 : ℚ)) (D x) + 1 = (side T c x).card := by
    intro x hx
    rw [bsum_one_cast]
    exact_mod_cast (rep_mom hT (hrec x hx)).1
  have hbU0 : bsum (fun _ => (1 : ℚ)) U0 = n - 1 := by
    have := npts_one_cast U0
    rw [hn0, ← hn_def] at this
    simp only [npts] at this
    push_cast at this
    linarith
  have hlen : ws.length = (children T c c).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext x
    simp [hmem, mem_children]
  have hcount : ∑ x ∈ children T c c, ((side T c x).card : ℤ) = n - 1 := by
    have := sum_split (c := c) hT univ (mem_univ c) (fun _ _ => subset_univ _)
      (fun x _ hxc => side_cover_root hT hxc) (fun _ => (1 : ℤ))
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
    rw [← hn_def] at this
    linarith
  by_cases hbi : ∃ h, IsChild T c c h ∧ 2 * ((side T c h).card : ℤ) = n
  · ---------------------------------------------------------------- bicentroid `c–h`
    obtain ⟨h, hh, hh2⟩ := hbi
    have hhw : h ∈ ws := (hmem h).mpr hh
    have hperm := List.perm_cons_erase hhw
    have hU : RepRoot T c id (node ((h :: ws.erase h).map fun x => (id x, D x))) :=
      ⟨h :: ws.erase h, D, rfl, hperm.nodup_iff.mp hnd,
        fun x => by rw [← hperm.mem_iff, hmem],
        fun x hx => hrec x (hperm.mem_iff.mpr hx)⟩
    set cs := (ws.erase h).map fun x => (id x, D x) with hcs_def
    have hUeq : node ((h :: ws.erase h).map fun x => (id x, D x)) = node ((h, D h) :: cs) := rfl
    rw [hUeq] at hU
    have hDh := hmom h hhw
    have hbU : bsum (fun _ => (1 : ℚ)) (node ((h, D h) :: cs)) = n - 1 := by
      have := (V900_root hT hU).1
      have h2 := npts_one_cast (node ((h, D h) :: cs))
      rw [this, ← hn_def] at h2
      simp only [npts] at h2
      push_cast at h2
      linarith
    have hsplitU : bsum (fun _ => (1 : ℚ)) (node ((h, D h) :: cs)) =
        (1 + bsum (fun _ => (1 : ℚ)) (D h)) + bsum (fun _ => (1 : ℚ)) (node cs) := by
      simp [cB]
    have hh2q : 2 * ((side T c h).card : ℚ) = n := by exact_mod_cast hh2
    have hcs : cs ≠ [] := by
      intro hnil
      rw [hnil] at hbU
      have key : bsum (fun _ => (1 : ℚ)) (node [(h, D h)]) = 1 + bsum (fun _ => (1 : ℚ)) (D h) := by
        simp [cB]
      have : (n : ℚ) = 2 := by linarith
      have : n = 2 := by exact_mod_cast this
      omega
    have hDk : (D h).kids ≠ [] := by
      intro hnil
      have : bsum (fun _ => (1 : ℚ)) (D h) = 0 := by rw [bsum_eq_kids, hnil, bsumL_nil]
      have : (n : ℚ) = 2 := by linarith
      have : n = 2 := by exact_mod_cast this
      omega
    have hcent : bsum (fun _ => (1 : ℚ)) (D h) = bsum (fun _ => (1 : ℚ)) (node cs) := by
      linarith
    have hcsl : (cs.length : ℚ) ≠ 0 := by
      exact_mod_cast (List.length_pos_iff.mpr hcs).ne'
    refine good_leaf_of_avg hT hU (leafMassBi (node ((h, D h) :: cs))) ?_ ?_ ?_
      (C0_bi h (D h) cs (repRoot_edges hT hU) hcs hDk hcent)
    · intro p hp
      simp only [leafMassBi, List.mem_append] at hp
      rcases hp with hp | hp
      · exact nonneg_leafMassL (by positivity) cs p hp
      · exact nonneg_leafMass (by norm_num) (D h) p hp
    · simp only [leafMassBi, tot_append, tot_leafMassL, tot_leafMass _ (D h) hDk]
      field_simp
      ring
    · intro p hp
      simp only [leafMassBi, List.mem_append] at hp
      have hk : (D h).kids.isEmpty = false := by simpa using hDk
      rw [leaves_node, leavesL_cons, hk]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append]
      rcases hp with hp | hp
      · exact Or.inr (mem_leaves_of_leafMassL _ cs p hp)
      · exact Or.inl (mem_leaves_of_leafMass _ (D h) p hp)
  · ---------------------------------------------------------------- unique centroid
    push Not at hbi
    have hside' : ∀ x, IsChild T c c x → 2 * ((side T c x).card : ℤ) ≤ n - 1 := by
      intro x hx
      have := hside x hx
      have := hbi x hx
      omega
    have hk2 : 2 ≤ (children T c c).card := by
      have hle : ∑ x ∈ children T c c, 2 * ((side T c x).card : ℤ) ≤
          (children T c c).card • ((n : ℤ) - 1) :=
        sum_le_card_nsmul _ _ _ fun x hx => hside' x (mem_children.mp hx)
      rw [← mul_sum, hcount, nsmul_eq_mul] at hle
      by_contra hlt
      push Not at hlt
      have : ((children T c c).card : ℤ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hlt
      have : (3 : ℤ) ≤ n := by exact_mod_cast hn3
      nlinarith
    have hkids : U0.kids ≠ [] := by
      rw [hU0, kids_node]
      intro h0
      have : ws.length = 0 := by simpa using h0
      omega
    refine good_leaf_of_avg hT hR0 (leafMass 1 U0) (fun p hp => nonneg_leafMass zero_le_one U0 p hp)
      (tot_leafMass 1 U0 hkids) (fun p hp => mem_leaves_of_leafMass 1 U0 p hp) ?_
    refine C0_unique U0 (repRoot_edges hT hR0) ?_ ?_
    · rw [hU0, kids_node, List.length_map, hlen]; exact hk2
    · intro p hp
      rw [hU0, kids_node] at hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      have h1 := hmom x hx
      have h2 := hside' x ((hmem x).mp hx)
      have h2q : 2 * ((side T c x).card : ℚ) ≤ n - 1 := by exact_mod_cast h2
      rw [hbU0]
      simp only
      linarith

end Transmission
