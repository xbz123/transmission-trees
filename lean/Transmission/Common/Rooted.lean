/-
  Rooting a tree at a vertex `c` (adapted from the TTI repository, `TTI/Bridge.lean`, with the
  vertex type generalised from `Fin n` to any finite type).

  * `sigma_edge`: for an edge `uv`, `σ(v) − σ(u) = n − 2 · #(side of v)`;
  * `IsChild c p w`, `side p w`, `children w`: the rooted structure, with the decomposition
    `side p w = {w} ⊔ ⨆_{w' child of w} side w w'` (`sum_split`).
-/
import Transmission.Common.Defs

open Finset BigOperators

namespace Transmission

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Edge formula: for adjacent `u v`, `σ(v) - σ(u) = n - 2 · #{x : x closer to v than to u}`. -/
theorem sigma_edge (T : SimpleGraph (α)) (hT : T.IsTree) {u v : α} (huv : T.Adj u v) :
    sigma T v - sigma T u =
      (Fintype.card α : ℤ) - 2 * ((univ.filter fun x => T.dist v x < T.dist u x).card : ℤ) := by
  classical
  unfold sigma
  rw [← sum_sub_distrib]
  have key : ∀ x, (T.dist v x : ℤ) - T.dist u x =
      1 - 2 * (if T.dist v x < T.dist u x then (1 : ℤ) else 0) := by
    intro x
    have h1 : T.dist v x = T.dist x v := SimpleGraph.dist_comm
    have h2 : T.dist u x = T.dist x u := SimpleGraph.dist_comm
    rcases hT.dist_eq_dist_add_one_of_adj x huv with h | h <;> split_ifs <;> omega
  rw [sum_congr rfl (fun x _ => key x), sum_sub_distrib, ← mul_sum, sum_boole]
  simp

/-! ## Rooting a tree at a vertex `c`

`w` is a child of `p` when `pw` is an edge and `w` is one step farther from `c`.
The side of `w` across the edge `pw` is `{x : d(w,x) < d(p,x)}`; by `sigma_edge` it controls
`σ(w) - σ(p)`. Everything rests on one fact about trees: for `x ≠ w` exactly one neighbour of `w`
is closer to `x`. -/

section Rooted

variable {T : SimpleGraph (α)}

/-- Some neighbour of `w` is closer to `x`. -/
lemma closer_exists (hT : T.IsTree) {w x : α} (hwx : w ≠ x) :
    ∃ y, T.Adj w y ∧ T.dist y x < T.dist w x := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist w x
  cases p with
  | nil => exact absurd rfl hwx
  | cons h q =>
    refine ⟨_, h, ?_⟩
    have := SimpleGraph.dist_le q
    rw [SimpleGraph.Walk.length_cons] at hp
    omega

/-- At most one neighbour of `w` is closer to `x` (paths in a tree are unique). -/
lemma closer_unique (hT : T.IsTree) {w x y₁ y₂ : α} (h₁ : T.Adj w y₁) (h₂ : T.Adj w y₂)
    (hd₁ : T.dist y₁ x < T.dist w x) (hd₂ : T.dist y₂ x < T.dist w x) : y₁ = y₂ := by
  have hpath : ∀ y, T.Adj w y → T.dist y x < T.dist w x →
      ∃ q : T.Walk w x, q.IsPath ∧ q.snd = y := by
    intro y hy hd
    obtain ⟨q, hq, hql⟩ := hT.connected.exists_path_of_dist y x
    have hw : w ∉ q.support := by
      intro hw
      have h1 := SimpleGraph.dist_le (q.dropUntil w hw)
      have h2 := q.length_dropUntil_le_length hw
      omega
    exact ⟨SimpleGraph.Walk.cons hy q, hq.cons hw, by simp⟩
  obtain ⟨q₁, hq₁, hs₁⟩ := hpath y₁ h₁ hd₁
  obtain ⟨q₂, hq₂, hs₂⟩ := hpath y₂ h₂ hd₂
  have hq : q₁ = q₂ :=
    Subtype.mk.inj ((hT.isAcyclic.subsingleton_path w x).elim ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩)
  rw [← hs₁, ← hs₂, hq]

/-- Neighbours are at distance `±1` from every vertex. -/
lemma adj_dist (hT : T.IsTree) {a b : α} (h : T.Adj a b) (x : α) :
    T.dist b x = T.dist a x + 1 ∨ T.dist a x = T.dist b x + 1 := by
  have h1 : T.dist a x = T.dist x a := SimpleGraph.dist_comm
  have h2 : T.dist b x = T.dist x b := SimpleGraph.dist_comm
  rcases hT.dist_eq_dist_add_one_of_adj x h with hh | hh <;> omega

variable (T) (c : α)

/-- `w` is a child of `p` in the tree rooted at `c`. -/
def IsChild (p w : α) : Prop := T.Adj p w ∧ T.dist c w = T.dist c p + 1

open Classical in
/-- The side of `w` across the edge `pw`. -/
noncomputable def side (p w : α) : Finset α := univ.filter fun x => T.dist w x < T.dist p x

open Classical in
/-- The children of `w`. -/
noncomputable def children (w : α) : Finset α := univ.filter fun w' => IsChild T c w w'

variable {T c}

lemma mem_side {p w x : α} : x ∈ side T p w ↔ T.dist w x < T.dist p x := by
  simp [side]

lemma mem_children {w w' : α} : w' ∈ children T c w ↔ IsChild T c w w' := by
  simp [children]

lemma self_mem_side {p w : α} (h : T.Adj p w) : w ∈ side T p w := by
  rw [mem_side, SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr h]
  exact Nat.zero_lt_one

lemma self_not_mem_side {w w' : α} (_h : T.Adj w w') : w ∉ side T w w' := by
  rw [mem_side, SimpleGraph.dist_self]
  exact Nat.not_lt_zero _

/-- The sides of different children of `w` are disjoint. -/
lemma side_disjoint (hT : T.IsTree) {w : α} :
    (↑(children T c w) : Set (α)).PairwiseDisjoint (side T w) := by
  intro w₁ h₁ w₂ h₂ hne
  rw [Function.onFun, disjoint_left]
  intro x hx₁ hx₂
  rw [mem_side] at hx₁ hx₂
  rw [mem_coe, mem_children] at h₁ h₂
  exact hne (closer_unique hT h₁.1 h₂.1 hx₁ hx₂)

/-- The side of a grandchild lies inside the side of the child. -/
lemma side_subset (hT : T.IsTree) {p w w' : α} (hpw : IsChild T c p w)
    (hww' : IsChild T c w w') : side T w w' ⊆ side T p w := by
  intro x hx
  rw [mem_side] at hx ⊢
  rcases adj_dist hT hpw.1 x with h | h
  · -- `p` and `w'` would both be neighbours of `w` closer to `x`
    have := closer_unique hT hpw.1.symm hww'.1 (by omega) hx
    subst this
    have := hww'.2
    have := hpw.2
    omega
  · omega

/-- Every vertex of the side of `w` other than `w` lies in the side of a child of `w`. -/
lemma side_cover (hT : T.IsTree) {p w x : α} (hpw : IsChild T c p w)
    (hx : x ∈ side T p w) (hxw : x ≠ w) : ∃ w' ∈ children T c w, x ∈ side T w w' := by
  obtain ⟨y, hy, hyx⟩ := closer_exists hT (Ne.symm hxw)
  refine ⟨y, ?_, mem_side.mpr hyx⟩
  rw [mem_children]
  refine ⟨hy, ?_⟩
  have hc1 : T.dist c p = T.dist p c := SimpleGraph.dist_comm
  have hc2 : T.dist c w = T.dist w c := SimpleGraph.dist_comm
  have hc3 : T.dist c y = T.dist y c := SimpleGraph.dist_comm
  rcases adj_dist hT hy c with h | h
  · omega
  · -- `y` and `p` would both be neighbours of `w` closer to `c`
    have := closer_unique (x := c) hT hy hpw.1.symm (by omega) (by have := hpw.2; omega)
    subst this
    rw [mem_side] at hx
    omega

/-- The root case: every vertex other than `c` lies in the side of a neighbour of `c`. -/
lemma side_cover_root (hT : T.IsTree) {x : α} (hxc : x ≠ c) :
    ∃ w' ∈ children T c c, x ∈ side T c w' := by
  obtain ⟨y, hy, hyx⟩ := closer_exists hT (Ne.symm hxc)
  refine ⟨y, ?_, mem_side.mpr hyx⟩
  rw [mem_children]
  exact ⟨hy, by rw [SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr hy]⟩

/-- Splitting a sum over `S ∋ w` into `w` and the sides of the children of `w`. -/
lemma sum_split {M : Type*} [AddCommMonoid M] (hT : T.IsTree) (S : Finset α) {w : α} (hwS : w ∈ S)
    (hsub : ∀ w' ∈ children T c w, side T w w' ⊆ S)
    (hcov : ∀ x ∈ S, x ≠ w → ∃ w' ∈ children T c w, x ∈ side T w w') (G : α → M) :
    ∑ x ∈ S, G x = G w + ∑ w' ∈ children T c w, ∑ x ∈ side T w w', G x := by
  classical
  have hS : S = insert w ((children T c w).biUnion (side T w)) := by
    ext x
    rw [mem_insert, mem_biUnion]
    constructor
    · intro hx
      by_cases hxw : x = w
      · exact Or.inl hxw
      · exact Or.inr (hcov x hx hxw)
    · rintro (rfl | ⟨w', hw', hx⟩)
      · exact hwS
      · exact hsub w' hw' hx
  have hnot : w ∉ (children T c w).biUnion (side T w) := by
    rw [mem_biUnion]
    rintro ⟨w', hw', hx⟩
    exact self_not_mem_side (mem_children.mp hw').1 hx
  rw [hS, sum_insert hnot, sum_biUnion (side_disjoint hT)]

/-- Sides of children are strictly smaller: the measure for the recursion. -/
lemma side_card_lt (hT : T.IsTree) {p w w' : α} (hpw : IsChild T c p w)
    (hww' : IsChild T c w w') : (side T w w').card < (side T p w).card := by
  apply card_lt_card
  rw [ssubset_iff_of_subset (side_subset hT hpw hww')]
  exact ⟨w, self_mem_side hpw.1, self_not_mem_side hww'.1⟩

end Rooted

end Transmission
