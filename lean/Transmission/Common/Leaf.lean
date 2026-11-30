/-
  Deleting a leaf from a tree.

  For a leaf `z` of a tree `T` (degree 1), `del T z = T[{z}ᶜ]` is again a tree on `n − 1`
  vertices, and distances between the remaining vertices do not change. Distances from `z`
  go through its unique neighbour: `d(z, x) = d(w, x) + 1`.
-/
import Transmission.Common.Defs

open Finset BigOperators SimpleGraph

namespace Transmission

variable {α : Type*} [Fintype α] {T : SimpleGraph α} [DecidableRel T.Adj]

/-- The tree with the vertex `z` removed. -/
abbrev del (T : SimpleGraph α) (z : α) : SimpleGraph ↥({z}ᶜ : Set α) := T.induce ({z}ᶜ : Set α)

lemma leaf_nbr {z : α} (hz : T.degree z = 1) : ∃ w, T.Adj z w ∧ ∀ y, T.Adj z y → y = w := by
  obtain ⟨w, hw, hu⟩ := (degree_eq_one_iff_existsUnique_adj).mp hz
  exact ⟨w, hw, hu⟩

lemma leaf_subsingleton {z : α} (hz : T.degree z = 1) : (T.neighborSet z).Subsingleton := by
  obtain ⟨w, -, hu⟩ := leaf_nbr hz
  intro a ha b hb
  rw [hu a ha, hu b hb]

omit [Fintype α] [DecidableRel T.Adj] in
/-- Distances from a leaf go through its neighbour. -/
lemma leaf_dist (hT : T.IsTree) {z w : α} (hzw : T.Adj z w) (huniq : ∀ y, T.Adj z y → y = w)
    {x : α} (hx : x ≠ z) : T.dist z x = T.dist w x + 1 := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist z x
  cases p with
  | nil => exact absurd rfl hx
  | cons h q =>
    have hy := huniq _ h
    rw [← hy] at hzw ⊢
    have h1 := dist_le q
    rw [Walk.length_cons] at hp
    rcases hT.dist_eq_dist_add_one_of_adj x hzw with h2 | h2
    · rw [SimpleGraph.dist_comm, h2, SimpleGraph.dist_comm]
    · rw [SimpleGraph.dist_comm (u := x), SimpleGraph.dist_comm (u := x)] at h2
      omega

lemma del_connected (hT : T.IsTree) {z : α} (hz : T.degree z = 1) : (del T z).Connected :=
  hT.connected.induce_compl_singleton_of_degree_eq_one hz

lemma del_isTree (hT : T.IsTree) {z : α} (hz : T.degree z = 1) : (del T z).IsTree :=
  ⟨del_connected hT hz, hT.isAcyclic.induce _⟩

omit [DecidableRel T.Adj] in
lemma card_del [DecidableEq α] (z : α) : Fintype.card ↥({z}ᶜ : Set α) = Fintype.card α - 1 := by
  rw [Fintype.card_compl_set]
  simp

/-- Deleting a leaf does not change the remaining distances. -/
lemma del_dist (hT : T.IsTree) {z : α} (hz : T.degree z = 1) (x y : ↥({z}ᶜ : Set α)) :
    (del T z).dist x y = T.dist x y := by
  apply le_antisymm
  · obtain ⟨p, hp, hlen⟩ := hT.connected.exists_path_of_dist (x : α) y
    have hzp : z ∉ p.support :=
      hp.isTrail.notMem_support_of_subsingleton_neighborSet (fun h => x.2 (h ▸ rfl))
        (fun h => y.2 (h ▸ rfl)) (leaf_subsingleton hz)
    have hs : ∀ v ∈ p.support, v ∈ ({z}ᶜ : Set α) := by
      intro v hv hvz
      exact hzp (by rw [Set.mem_singleton_iff] at hvz; exact hvz ▸ hv)
    have := dist_le (p.induce ({z}ᶜ : Set α) hs)
    rw [Walk.length_induce, hlen] at this
    exact this
  · obtain ⟨p, hp⟩ := (del_connected hT hz).exists_walk_length_eq_dist x y
    have := dist_le (p.map (Embedding.induce ({z}ᶜ : Set α)).toHom)
    rw [Walk.length_map, hp] at this
    exact this

omit [DecidableRel T.Adj] in
/-- Sum over all vertices = value at `z` + sum over the others. -/
lemma sum_split_del [DecidableEq α] {M : Type*} [AddCommMonoid M] (z : α) (f : α → M) :
    ∑ x, f x = f z + ∑ y : ↥({z}ᶜ : Set α), f y := by
  rw [Finset.sum_set_coe (s := ({z}ᶜ : Set α)), Set.toFinset_compl, Set.toFinset_singleton,
    ← Finset.sum_compl_add_sum {z} f, Finset.sum_singleton, add_comm]

end Transmission
