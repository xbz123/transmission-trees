/-
  The variance theorem (variance proof v2): for every tree `T` on `n` vertices,
    V(T) = ∑_{u<v} (σ_u − σ_v)² ≤ V(P_n) = n²(n−2)(n−1)(n+1)(n+2)/180,
  with equality if and only if `T ≅ P_n`. This is Conjecture 2 of Davila (2026), whose `V` is ours
  divided by `n`.

  Structure: induction on `n` by deleting a good leaf (§1, `exists_good_leaf`), the value on the
  path (§0, `V_line`), and the spider `(a, b, 1)` for strictness (§8, `spider_lt`).
-/
import Transmission.Common.PathGraph
import Transmission.Variance.Core
import Transmission.Variance.Path
import Transmission.Variance.Spider

open Finset BigOperators SimpleGraph

namespace Transmission

universe u

/-- A connected path-like graph attains the path value. -/
theorem V_of_pathLike {α : Type*} [Fintype α] {T : SimpleGraph α} (hc : T.Connected)
    (h : IsPathLike T) : 180 * V T = P180 (Fintype.card α) := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨e, -, he⟩ := line_of_dist hc rfl huv
  exact V_line rfl e he

theorem V_le_aux (n : ℕ) : ∀ {α : Type u} [Fintype α] [DecidableEq α] (T : SimpleGraph α),
    Fintype.card α = n → T.IsTree → 180 * V T ≤ P180 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro α _ _ T hn hT
    classical
    by_cases hp : IsPathLike T
    · rw [← hn, V_of_pathLike hT.connected hp]
    · obtain ⟨z, hz, hI⟩ := exists_good_leaf T hT hp
      have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨z⟩
      have h' := ih (n - 1) (by omega) (del T z) (by rw [card_del]; omega) (del_isTree hT hz)
      rw [hn] at hI
      linarith

theorem V_lt_aux (n : ℕ) : ∀ {α : Type u} [Fintype α] [DecidableEq α] (T : SimpleGraph α),
    Fintype.card α = n → T.IsTree → ¬ IsPathLike T → 180 * V T < P180 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro α _ _ T hn hT hp
    classical
    obtain ⟨z, hz, hI⟩ := exists_good_leaf T hT hp
    by_cases hp' : IsPathLike (del T z)
    · rw [← hn]; exact spider_lt hT hz hp' hp
    · have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨z⟩
      have h' := ih (n - 1) (by omega) (del T z) (by rw [card_del]; omega) (del_isTree hT hz) hp'
      rw [hn] at hI
      linarith

/-- `V(T) ≤ V(P_n)` for every tree. -/
theorem V_le_path {α : Type u} [Fintype α] [DecidableEq α] (T : SimpleGraph α) (hT : T.IsTree) :
    180 * V T ≤ P180 (Fintype.card α) :=
  V_le_aux _ T rfl hT

/-- Strict inequality for trees that are not paths. -/
theorem V_lt_path {α : Type u} [Fintype α] [DecidableEq α] (T : SimpleGraph α) (hT : T.IsTree)
    (hp : ¬ IsPathLike T) : 180 * V T < P180 (Fintype.card α) :=
  V_lt_aux _ T rfl hT hp

variable {n : ℕ}

lemma isPathLike_iff_iso (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    IsPathLike T ↔ Nonempty (T ≃g pathGraph n) := by
  constructor
  · rintro ⟨u, v, huv⟩
    obtain ⟨e, -, he⟩ := line_of_dist hT.connected (Fintype.card_fin n) (huv.trans (Fintype.card_fin n))
    refine ⟨(⟨e, ?_⟩ : pathGraph n ≃g T).symm⟩
    intro a b
    rw [pathGraph_adj, ← dist_eq_one_iff_adj]
    have := he a b
    constructor
    · intro h
      rw [h] at this
      rcases abs_cases ((a : ℤ) - b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at this <;> omega
    · intro h
      rcases abs_cases ((a : ℤ) - b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at this <;> omega
  · rintro ⟨f⟩
    have hn : 0 < n := by
      obtain ⟨x⟩ := hT.connected.nonempty
      exact x.pos
    refine ⟨f.symm ⟨0, hn⟩, f.symm ⟨n - 1, by omega⟩, ?_⟩
    rw [Iso.dist_eq, Fintype.card_fin]
    have := pathGraph_dist (n := n) ⟨0, hn⟩ ⟨n - 1, by omega⟩
    simp only [Nat.cast_zero, zero_sub, abs_neg] at this
    rw [abs_of_nonneg (by positivity)] at this
    omega

/-- **Variance theorem** (Davila's Conjecture 2): for every tree on `n` vertices,
`180 ∑_{u<v} (σ_u − σ_v)² ≤ n²(n−2)(n−1)(n+1)(n+2)`. -/
theorem variance_le_path (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    180 * ∑ u, ∑ v ∈ Ioi u, (sigma T u - sigma T v) ^ 2 ≤
      (n : ℤ) ^ 2 * (n - 2) * (n - 1) * (n + 1) * (n + 2) := by
  rw [← V_eq_sum_pairs]
  have := V_le_path T hT
  rwa [Fintype.card_fin] at this

/-- Equality holds exactly for the path. -/
theorem variance_eq_path_iff (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    180 * ∑ u, ∑ v ∈ Ioi u, (sigma T u - sigma T v) ^ 2 =
        (n : ℤ) ^ 2 * (n - 2) * (n - 1) * (n + 1) * (n + 2) ↔
      Nonempty (T ≃g pathGraph n) := by
  rw [← V_eq_sum_pairs, ← isPathLike_iff_iso T hT]
  constructor
  · intro h
    by_contra hp
    have := V_lt_path T hT hp
    rw [Fintype.card_fin] at this
    exact absurd h (ne_of_lt this)
  · intro hp
    have := V_of_pathLike hT.connected hp
    rwa [Fintype.card_fin] at this

end Transmission
