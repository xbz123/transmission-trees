/-
  Leaves and the centroid walk (variance proof v2, §1 (C0)).

  `leafMass m d`: start with mass `m` at the root of `d`, split it equally among the child edges,
  and keep splitting equally at every node; the result is the list of leaf edges with the mass
  they receive.  With `m = 1` at the centroid this is the walk distribution `π`; for a bicentroid
  `c–h` the midpoint walk sends `1/2` into each side (`leafMassBi`).
-/
import Transmission.Variance.Skel.Moments

namespace Transmission
namespace WT

variable {E : Type*}

@[simp] lemma edges_node (cs : List (E × WT E)) : edges (node cs) = edgesL cs := by simp [edges]
@[simp] lemma edgesL_nil : edgesL ([] : List (E × WT E)) = [] := by simp [edgesL]
@[simp] lemma edgesL_cons (e : E) (d : WT E) (cs) :
    edgesL ((e, d) :: cs) = e :: edges d ++ edgesL cs := by simp [edgesL]

mutual
/-- Leaf edges (edges whose lower end has no children), in preorder. -/
def leaves : WT E → List E
  | node cs => leavesL cs
/-- Forest version. -/
def leavesL : List (E × WT E) → List E
  | [] => []
  | (e, d) :: cs => (if d.kids.isEmpty then [e] else leaves d) ++ leavesL cs
end

mutual
/-- Walk distribution below the root, with mass `m` at the root. -/
def leafMass (m : ℚ) : WT E → List (E × ℚ)
  | node cs => leafMassL (m / cs.length) cs
/-- Forest version: every edge of the forest receives mass `m`. -/
def leafMassL (m : ℚ) : List (E × WT E) → List (E × ℚ)
  | [] => []
  | (e, d) :: cs => (if d.kids.isEmpty then [(e, m)] else leafMass m d) ++ leafMassL m cs
end

/-- The midpoint walk for a bicentroid `c–h`: the root `c` has the edge to `h` first. -/
def leafMassBi : WT E → List (E × ℚ)
  | node [] => []
  | node ((_, dh) :: cs) => leafMassL (1 / 2 / cs.length) cs ++ leafMass (1 / 2) dh

@[simp] lemma leaves_node (cs : List (E × WT E)) : leaves (node cs) = leavesL cs := by
  simp [leaves]
@[simp] lemma leavesL_nil : leavesL ([] : List (E × WT E)) = [] := by simp [leavesL]
@[simp] lemma leavesL_cons (e : E) (d : WT E) (cs) :
    leavesL ((e, d) :: cs) = (if d.kids.isEmpty then [e] else leaves d) ++ leavesL cs := by
  simp [leavesL]
@[simp] lemma leafMass_node (m : ℚ) (cs : List (E × WT E)) :
    leafMass m (node cs) = leafMassL (m / cs.length) cs := by simp [leafMass]
@[simp] lemma leafMassL_nil (m : ℚ) : leafMassL m ([] : List (E × WT E)) = [] := by
  simp [leafMassL]
@[simp] lemma leafMassL_cons (m : ℚ) (e : E) (d : WT E) (cs) :
    leafMassL m ((e, d) :: cs) =
      (if d.kids.isEmpty then [(e, m)] else leafMass m d) ++ leafMassL m cs := by
  simp [leafMassL]

/-- Total mass. -/
def tot (l : List (E × ℚ)) : ℚ := (l.map Prod.snd).sum

@[simp] lemma tot_nil : tot ([] : List (E × ℚ)) = 0 := rfl
@[simp] lemma tot_append (l₁ l₂ : List (E × ℚ)) : tot (l₁ ++ l₂) = tot l₁ + tot l₂ := by
  simp [tot]
@[simp] lemma tot_single (e : E) (m : ℚ) : tot [(e, m)] = m := by simp [tot]

mutual
/-- Mass is conserved below a node with children. -/
lemma tot_leafMass (m : ℚ) : ∀ d : WT E, d.kids ≠ [] → tot (leafMass m d) = m
  | node cs, h => by
      rw [leafMass_node, tot_leafMassL]
      have : (cs.length : ℚ) ≠ 0 := by
        simp only [kids_node] at h
        exact_mod_cast List.length_pos_iff.mpr h |>.ne'
      field_simp
lemma tot_leafMassL (m : ℚ) : ∀ cs : List (E × WT E), tot (leafMassL m cs) = m * cs.length
  | [] => by simp
  | (e, d) :: cs => by
      rw [leafMassL_cons, tot_append, tot_leafMassL m cs]
      by_cases hd : d.kids.isEmpty
      · simp only [hd, ↓reduceIte, tot_single, List.length_cons]; push_cast; ring
      · have hd' : d.kids ≠ [] := by simpa using hd
        simp only [hd, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        rw [tot_leafMass m d hd']
        push_cast; ring
end

mutual
/-- Masses are nonnegative. -/
lemma nonneg_leafMass {m : ℚ} (hm : 0 ≤ m) : ∀ d : WT E, ∀ p ∈ leafMass m d, 0 ≤ p.2
  | node cs, p, hp => by
      rw [leafMass_node] at hp
      exact nonneg_leafMassL (div_nonneg hm (Nat.cast_nonneg _)) cs p hp
lemma nonneg_leafMassL {m : ℚ} (hm : 0 ≤ m) : ∀ cs : List (E × WT E), ∀ p ∈ leafMassL m cs, 0 ≤ p.2
  | [], p, hp => by simp at hp
  | (e, d) :: cs, p, hp => by
      rw [leafMassL_cons, List.mem_append] at hp
      rcases hp with hp | hp
      · by_cases hd : d.kids.isEmpty
        · simp only [hd, ↓reduceIte, List.mem_singleton] at hp; rw [hp]; exact hm
        · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hp
          exact nonneg_leafMass hm d p hp
      · exact nonneg_leafMassL hm cs p hp
end

mutual
/-- Walk masses sit on leaves. -/
lemma mem_leaves_of_leafMass (m : ℚ) : ∀ d : WT E, ∀ p ∈ leafMass m d, p.1 ∈ leaves d
  | node cs, p, hp => by
      rw [leafMass_node] at hp
      rw [leaves_node]
      exact mem_leaves_of_leafMassL _ cs p hp
lemma mem_leaves_of_leafMassL (m : ℚ) :
    ∀ cs : List (E × WT E), ∀ p ∈ leafMassL m cs, p.1 ∈ leavesL cs
  | [], p, hp => by simp at hp
  | (e, d) :: cs, p, hp => by
      rw [leafMassL_cons, List.mem_append] at hp
      rw [leavesL_cons, List.mem_append]
      rcases hp with hp | hp
      · left
        by_cases hd : d.kids.isEmpty
        · simp only [hd, ↓reduceIte, List.mem_singleton] at hp ⊢; rw [hp]
        · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hp ⊢
          exact mem_leaves_of_leafMass m d p hp
      · right; exact mem_leaves_of_leafMassL m cs p hp
end

lemma list_sum_map_sub {β : Type*} (f g : β → ℚ) :
    ∀ l : List β, (l.map fun p => f p - g p).sum = (l.map f).sum - (l.map g).sum
  | [] => by simp
  | a :: l => by simp [list_sum_map_sub f g l]; ring

lemma sum_pos_of_nonneg {β : Type*} (g : β → ℚ) :
    ∀ l : List β, (∀ p ∈ l, 0 ≤ g p) → (∃ p ∈ l, 0 < g p) → 0 < (l.map g).sum
  | [], _, ⟨p, hp, _⟩ => by simp at hp
  | a :: l, h0, ⟨p, hp, hpos⟩ => by
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hp with rfl | hp'
      · have : 0 ≤ (l.map g).sum :=
          List.sum_nonneg (by simpa using fun q hq => h0 q (List.mem_cons_of_mem _ hq))
        linarith
      · have := sum_pos_of_nonneg g l (fun q hq => h0 q (List.mem_cons_of_mem _ hq)) ⟨p, hp', hpos⟩
        have := h0 a List.mem_cons_self
        linarith

/-- **Averaging** (proof v2, §1): if the `π`-average of `I` is at most `b`, some leaf in the
support has `I ≤ b`. -/
lemma exists_le_of_avg (l : List (E × ℚ)) (I : E → ℚ) (b : ℚ) (hnn : ∀ p ∈ l, 0 ≤ p.2)
    (htot : tot l = 1) (havg : (l.map fun p => p.2 * I p.1).sum ≤ b) :
    ∃ p ∈ l, I p.1 ≤ b := by
  by_contra hcon
  push Not at hcon
  have hpos : ∃ p ∈ l, 0 < p.2 := by
    by_contra h
    push Not at h
    have : tot l = 0 := by
      unfold tot
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact le_antisymm (h p hp) (hnn p hp)
    linarith
  obtain ⟨q, hq, hq0⟩ := hpos
  have hs := sum_pos_of_nonneg (fun p : E × ℚ => p.2 * (I p.1 - b)) l
    (fun p hp => mul_nonneg (hnn p hp) (by linarith [hcon p hp]))
    ⟨q, hq, mul_pos hq0 (by linarith [hcon q hq])⟩
  have heq : (l.map fun p : E × ℚ => p.2 * (I p.1 - b)) =
      (l.map fun p => p.2 * I p.1 - p.2 * b) := by
    congr 1; funext p; ring
  rw [heq, list_sum_map_sub, List.sum_map_mul_right] at hs
  unfold tot at htot
  rw [htot] at hs
  linarith

end WT
end Transmission
