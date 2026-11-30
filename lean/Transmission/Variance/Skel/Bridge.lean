/-
  From a tree on a finite vertex type to a rooted tree `WT` with unit edges.

  `Rep T c ι p w D`: `D` is the subtree below the edge `pw` of `T` rooted at `c`; the edge into a
  vertex `x` has identifier `ι x`.  With all lengths `1`, the moments of `D` are the sums of
  `σ(x) − σ(w)` over the side of `w` (`rep_mom`), hence `900 V(T)` is `V900` of the root tree
  (`V900_root`).
-/
import Transmission.Common.Rooted
import Transmission.Common.Leaf
import Transmission.Variance.Defs
import Transmission.Variance.Skel.Compress
import Transmission.Variance.Skel.Walk

open Finset BigOperators

namespace Transmission

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α} {c : α}
variable {E : Type*}

open WT

/-- `D` is the rooted subtree below the edge `pw` (tree rooted at `c`), the edge into `x`
labelled `ι x`. -/
inductive Rep (T : SimpleGraph α) (c : α) (ι : α → E) : α → α → WT E → Prop
  | mk {p w : α} (ws : List α) (D : α → WT E) (hpw : IsChild T c p w) (hnd : ws.Nodup)
      (hmem : ∀ x, x ∈ ws ↔ IsChild T c w x) (hrec : ∀ x ∈ ws, Rep T c ι w x (D x)) :
      Rep T c ι p w (node (ws.map fun x => (ι x, D x)))

/-- The whole tree rooted at `c`. -/
def RepRoot (T : SimpleGraph α) (c : α) (ι : α → E) (U : WT E) : Prop :=
  ∃ (ws : List α) (D : α → WT E), U = node (ws.map fun x => (ι x, D x)) ∧ ws.Nodup ∧
    (∀ x, x ∈ ws ↔ IsChild T c c x) ∧ ∀ x ∈ ws, Rep T c ι c x (D x)

/-! ## Sums over mapped child lists -/

section Lists

variable {A : Type*} [CommRing A] (f : E → A) (ι : α → E) (D : α → WT E)

lemma bsumL_mapl (ws : List α) :
    bsumL f (ws.map fun x => (ι x, D x)) = (ws.map fun x => cB (f (ι x)) (bsum f (D x))).sum := by
  induction ws with
  | nil => simp
  | cons x ws ih => simp [ih]

lemma m1L_mapl (n : A) (ws : List α) :
    m1L f n (ws.map fun x => (ι x, D x)) =
      (ws.map fun x => c1 n (f (ι x)) (bsum f (D x)) (m1 f n (D x))).sum := by
  induction ws with
  | nil => simp
  | cons x ws ih => simp [ih]

lemma m2L_mapl (n : A) (ws : List α) :
    m2L f n (ws.map fun x => (ι x, D x)) =
      (ws.map fun x => c2 n (f (ι x)) (bsum f (D x)) (m1 f n (D x)) (m2 f n (D x))).sum := by
  induction ws with
  | nil => simp
  | cons x ws ih => simp [ih]

end Lists

/-- A duplicate-free list of exactly the children of `w` sums like the finset of children. -/
lemma list_sum_children {M : Type*} [AddCommMonoid M] {w : α} {ws : List α} (hnd : ws.Nodup)
    (hmem : ∀ x, x ∈ ws ↔ IsChild T c w x) (g : α → M) :
    (ws.map g).sum = ∑ x ∈ children T c w, g x := by
  rw [← List.sum_toFinset _ hnd]
  congr 1
  ext x
  simp [hmem, mem_children]

/-! ## Existence -/

theorem rep_exists (hT : T.IsTree) (ι : α → E) :
    ∀ m, ∀ p w, (side T p w).card = m → IsChild T c p w → ∃ D, Rep T c ι p w D := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro p w hm hpw
    have hD : ∀ x, ∃ D : WT E, IsChild T c w x → Rep T c ι w x D := by
      intro x
      by_cases hx : IsChild T c w x
      · obtain ⟨D, hD⟩ := ih _ (hm ▸ side_card_lt hT hpw hx) w x rfl hx
        exact ⟨D, fun _ => hD⟩
      · exact ⟨node [], fun h => absurd h hx⟩
    choose D hD using hD
    refine ⟨_, Rep.mk (children T c w).toList D hpw (nodup_toList _) ?_ ?_⟩
    · intro x; simp [mem_children]
    · intro x hx; exact hD x (mem_children.mp (mem_toList.mp hx))

theorem repRoot_exists (hT : T.IsTree) (ι : α → E) : ∃ U, RepRoot T c ι U := by
  have hD : ∀ x, ∃ D : WT E, IsChild T c c x → Rep T c ι c x D := by
    intro x
    by_cases hx : IsChild T c c x
    · obtain ⟨D, hD⟩ := rep_exists hT ι _ c x rfl hx
      exact ⟨D, fun _ => hD⟩
    · exact ⟨node [], fun h => absurd h hx⟩
  choose D hD using hD
  exact ⟨_, (children T c c).toList, D, rfl, nodup_toList _, fun x => by simp [mem_children],
    fun x hx => hD x (mem_children.mp (mem_toList.mp hx))⟩

/-! ## Moments with unit lengths -/

/-- With unit lengths an edge above a subtree of `s = B + 1` points contributes
`6 (n − 2s) s + t1` and `30 (n − 2s)² s + 10 (n − 2s) t1 + t2`. -/
lemma c1_one (n B t1 : ℤ) : c1 n 1 B t1 = 6 * (n - 2 * (B + 1)) * (B + 1) + t1 := by
  simp only [c1]; ring

lemma c2_one (n B t1 t2 : ℤ) :
    c2 n 1 B t1 t2 = 30 * (n - 2 * (B + 1)) ^ 2 * (B + 1) + 10 * (n - 2 * (B + 1)) * t1 + t2 := by
  simp only [c2]; ring

/-- The side of `x` (a child of `w`) and `σ(x) − σ(w) = n − 2 |side|`. -/
lemma sigma_child (hT : T.IsTree) {w x : α} (hx : IsChild T c w x) :
    sigma T x - sigma T w = (Fintype.card α : ℤ) - 2 * ((side T w x).card : ℤ) := by
  rw [sigma_edge T hT hx.1]
  simp [side]

/-- Re-centering a sum of `σ y − σ w` at `x`. -/
lemma shift_sum1 (S : Finset α) (w x : α) :
    ∑ y ∈ S, (sigma T y - sigma T w) =
      ∑ y ∈ S, (sigma T y - sigma T x) + (S.card : ℤ) * (sigma T x - sigma T w) := by
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by ring

lemma shift_sum2 (S : Finset α) (w x : α) :
    ∑ y ∈ S, (sigma T y - sigma T w) ^ 2 =
      ∑ y ∈ S, (sigma T y - sigma T x) ^ 2 +
        2 * (sigma T x - sigma T w) * ∑ y ∈ S, (sigma T y - sigma T x) +
          (S.card : ℤ) * (sigma T x - sigma T w) ^ 2 := by
  rw [← nsmul_eq_mul, ← sum_const, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by ring

/-- **Moments of a represented subtree** (unit lengths). -/
theorem rep_mom (hT : T.IsTree) {ι : α → E} {p w : α} {D : WT E} (h : Rep T c ι p w D) :
    bsum (fun _ => (1 : ℤ)) D + 1 = (side T p w).card ∧
      m1 (fun _ => (1 : ℤ)) (Fintype.card α) D = 6 * ∑ x ∈ side T p w, (sigma T x - sigma T w) ∧
      m2 (fun _ => (1 : ℤ)) (Fintype.card α) D =
        30 * ∑ x ∈ side T p w, (sigma T x - sigma T w) ^ 2 := by
  induction h with
  | @mk p w ws D hpw hnd hmem hrec ih =>
    have hsplit := fun (G : α → ℤ) => sum_split (c := c) hT (side T p w) (self_mem_side hpw.1)
      (fun w' hw' => side_subset hT hpw (mem_children.mp hw'))
      (fun x hx hxw => side_cover hT hpw hx hxw) G
    -- per child: `σ y − σ w = (σ y − σ x) + (σ x − σ w)`
    have hchild : ∀ x ∈ children T c w,
        c1 (Fintype.card α : ℤ) 1 (bsum (fun _ => (1 : ℤ)) (D x))
            (m1 (fun _ => (1 : ℤ)) (Fintype.card α : ℤ) (D x)) =
          6 * ∑ y ∈ side T w x, (sigma T y - sigma T w) ∧
        c2 (Fintype.card α : ℤ) 1 (bsum (fun _ => (1 : ℤ)) (D x))
            (m1 (fun _ => (1 : ℤ)) (Fintype.card α : ℤ) (D x))
            (m2 (fun _ => (1 : ℤ)) (Fintype.card α : ℤ) (D x)) =
          30 * ∑ y ∈ side T w x, (sigma T y - sigma T w) ^ 2 := by
      intro x hx
      have hx' := mem_children.mp hx
      obtain ⟨hb, h1, h2⟩ := ih x ((hmem x).mpr hx')
      have hs := sigma_child hT hx'
      rw [c1_one, c2_one, h1, h2, hb, shift_sum1 (side T w x) w x, shift_sum2 (side T w x) w x, hs]
      constructor <;> ring
    refine ⟨?_, ?_, ?_⟩
    · rw [bsum_node, bsumL_mapl, list_sum_children hnd hmem]
      have := hsplit (fun _ => 1)
      simp only [sum_const, nsmul_eq_mul, mul_one] at this
      rw [this]
      have hb : ∀ x ∈ children T c w,
          cB ((fun _ => (1 : ℤ)) (ι x)) (bsum (fun _ => (1 : ℤ)) (D x)) =
            ((side T w x).card : ℤ) := by
        intro x hx
        have := (ih x ((hmem x).mpr (mem_children.mp hx))).1
        simp only [cB]; linarith
      rw [sum_congr rfl hb]
      ring
    · rw [m1_node, m1L_mapl, list_sum_children hnd hmem, hsplit, sub_self, zero_add, mul_sum]
      exact sum_congr rfl fun x hx => (hchild x hx).1
    · rw [m2_node, m2L_mapl, list_sum_children hnd hmem, hsplit, sub_self, zero_pow two_ne_zero,
        zero_add, mul_sum]
      exact sum_congr rfl fun x hx => (hchild x hx).2

/-- `V` does not change when all transmissions are shifted. -/
lemma V_shift (T : SimpleGraph α) (s : ℤ) :
    V T = (Fintype.card α : ℤ) * ∑ v, (sigma T v - s) ^ 2 - (∑ v, (sigma T v - s)) ^ 2 := by
  unfold V
  have h1 : ∑ v, (sigma T v - s) ^ 2 =
      ∑ v, sigma T v ^ 2 + (-2 * s) * ∑ v, sigma T v + ∑ _v : α, s ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  have h2 : ∑ v, (sigma T v - s) = ∑ v, sigma T v - ∑ _v : α, s := sum_sub_distrib _ _
  rw [h1, h2]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **Root representation**: `900 V(T)` is `V900` of the root tree with unit lengths. -/
theorem V900_root (hT : T.IsTree) {ι : α → E} {U : WT E} (h : RepRoot T c ι U) :
    npts (fun _ => (1 : ℤ)) U = Fintype.card α ∧ V900 (fun _ => (1 : ℤ)) U = 900 * V T := by
  obtain ⟨ws, D, rfl, hnd, hmem, hrec⟩ := h
  have hsplit := fun (G : α → ℤ) => sum_split (c := c) hT univ (mem_univ c)
    (fun _ _ => subset_univ _) (fun x _ hxc => side_cover_root hT hxc) G
  have hm := fun x (hx : x ∈ children T c c) => rep_mom hT (hrec x ((hmem x).mpr
    (mem_children.mp hx)))
  have hn : npts (fun _ => (1 : ℤ)) (node (ws.map fun x => (ι x, D x))) = Fintype.card α := by
    rw [npts, bsum_node, bsumL_mapl, list_sum_children hnd hmem]
    have := hsplit (fun _ => 1)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
    rw [this]
    have hb : ∀ x ∈ children T c c,
        cB ((fun _ => (1 : ℤ)) (ι x)) (bsum (fun _ => (1 : ℤ)) (D x)) = ((side T c x).card : ℤ) := by
      intro x hx; have := (hm x hx).1; simp only [cB]; linarith
    rw [sum_congr rfl hb]
  refine ⟨hn, ?_⟩
  have h1 : m1 (fun _ => (1 : ℤ)) (Fintype.card α) (node (ws.map fun x => (ι x, D x))) =
      6 * ∑ v, (sigma T v - sigma T c) := by
    rw [m1_node, m1L_mapl, list_sum_children hnd hmem, hsplit, sub_self, zero_add, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have hx' := mem_children.mp hx
    obtain ⟨hb, h1, -⟩ := hm x hx
    rw [c1_one, h1, hb]
    have hs := sigma_child hT hx'
    rw [shift_sum1 (side T c x) c x, hs]
    ring
  have h2 : m2 (fun _ => (1 : ℤ)) (Fintype.card α) (node (ws.map fun x => (ι x, D x))) =
      30 * ∑ v, (sigma T v - sigma T c) ^ 2 := by
    rw [m2_node, m2L_mapl, list_sum_children hnd hmem, hsplit, sub_self, zero_pow two_ne_zero,
      zero_add, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have hx' := mem_children.mp hx
    obtain ⟨hb, h1, h2⟩ := hm x hx
    rw [c2_one, h1, h2, hb]
    have hs := sigma_child hT hx'
    rw [shift_sum2 (side T c x) c x, hs]
    ring
  rw [V900, hn, h1, h2, V_shift T (sigma T c)]
  ring

end Transmission

/-! ## Deleting a leaf -/

namespace Transmission

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α} [DecidableRel T.Adj] {c : α}
  {z : α}
variable {E : Type*} [DecidableEq E]

open WT

/-- A leaf other than the root has no children. -/
lemma rep_leaf (hz : T.degree z = 1) {ι : α → E} {w : α} {D : WT E} (h : Rep T c ι w z D) :
    D = node [] := by
  cases h with
  | mk ws D' hwz hnd hmem hrec =>
    have : ws = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      have hzx := (hmem x).mp hx
      obtain ⟨u, -, hu⟩ := leaf_nbr hz
      have h1 : x = u := hu x hzx.1
      have h2 : w = u := hu w hwz.1.symm
      have := hzx.2
      have := hwz.2
      rw [h1, ← h2] at *
      omega
    subst this
    rfl

variable (T) in
/-- The child relation survives deleting a leaf. -/
lemma isChild_del (hT : T.IsTree) (hz : T.degree z = 1) (hcz : c ≠ z)
    (p w : ↥({z}ᶜ : Set α)) :
    IsChild (del T z) ⟨c, hcz⟩ p w ↔ IsChild T c p w := by
  simp only [IsChild, SimpleGraph.comap_adj, Function.Embedding.coe_subtype, del_dist hT hz]

lemma contractL_del {ι : α → E} (hι : Function.Injective ι) (z : α) (D : α → WT E) :
    ∀ ws : List α, (z ∈ ws → (contract (fun e => e ≠ ι z) (D z)).kids = []) →
      contractL (fun e => e ≠ ι z) (ws.map fun x => (ι x, D x)) =
        (ws.filter (· ≠ z)).map fun x => (ι x, contract (fun e => e ≠ ι z) (D x))
  | [] => by simp
  | x :: ws => by
      intro hDz
      rw [List.map_cons, contractL_cons,
        contractL_del hι z D ws (fun h => hDz (List.mem_cons_of_mem _ h))]
      by_cases hx : x = z
      · subst hx; simp [hDz List.mem_cons_self]
      · have : ι x ≠ ι z := fun h => hx (hι h)
        simp [this, hx]

/-- The children of `w` other than `z`, as vertices of `T − z`. -/
def wsDel (z : α) (ws : List α) : List ↥({z}ᶜ : Set α) :=
  (ws.filter (· ≠ z)).pmap Subtype.mk fun x hx => by simpa using (List.mem_filter.mp hx).2

lemma map_wsDel {M : Type*} (z : α) (ws : List α) (g : α → M) :
    (wsDel z ws).map (fun x => g x.1) = (ws.filter (· ≠ z)).map g := by
  rw [wsDel, List.map_pmap, List.pmap_eq_map]

lemma mem_wsDel {z : α} {ws : List α} (x : ↥({z}ᶜ : Set α)) : x ∈ wsDel z ws ↔ x.1 ∈ ws := by
  rw [wsDel, List.mem_pmap]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact (List.mem_filter.mp ha).1
  · intro hx
    refine ⟨x.1, List.mem_filter.mpr ⟨hx, ?_⟩, rfl⟩
    have : x.1 ≠ z := x.2
    simpa using this

lemma nodup_wsDel {z : α} {ws : List α} (h : ws.Nodup) : (wsDel z ws).Nodup :=
  (h.filter _).pmap fun _ _ _ _ h => Subtype.mk.inj h

/-- **Deleting a leaf** = contracting its edge. -/
theorem rep_del (hT : T.IsTree) (hz : T.degree z = 1) (hcz : c ≠ z) {ι : α → E}
    (hι : Function.Injective ι) {p w : α} {D : WT E} (h : Rep T c ι p w D) :
    ∀ (hp : p ≠ z) (hw : w ≠ z),
      Rep (del T z) ⟨c, hcz⟩ (fun x => ι x.1) ⟨p, hp⟩ ⟨w, hw⟩ (contract (fun e => e ≠ ι z) D) := by
  induction h with
  | @mk p w ws D hpw hnd hmem hrec ih =>
    intro hp hw
    have hDz : z ∈ ws → (contract (fun e => e ≠ ι z) (D z)).kids = [] := by
      intro hzw
      rw [rep_leaf hz (hrec z hzw)]
      simp
    rw [contract_node, contractL_del hι z D ws hDz,
      ← map_wsDel z ws (fun x => (ι x, contract (fun e => e ≠ ι z) (D x)))]
    refine Rep.mk (wsDel z ws) (fun x => contract (fun e => e ≠ ι z) (D x.1))
      ((isChild_del T hT hz hcz _ _).mpr hpw) (nodup_wsDel hnd) ?_ ?_
    · intro x
      rw [mem_wsDel, hmem, isChild_del T hT hz hcz]
    · intro x hx
      exact ih x.1 ((mem_wsDel x).mp hx) hw x.2

/-- Deleting a leaf from the whole rooted tree. -/
theorem repRoot_del (hT : T.IsTree) (hz : T.degree z = 1) (hcz : c ≠ z) {ι : α → E}
    (hι : Function.Injective ι) {U : WT E} (h : RepRoot T c ι U) :
    RepRoot (del T z) ⟨c, hcz⟩ (fun x => ι x.1) (contract (fun e => e ≠ ι z) U) := by
  obtain ⟨ws, D, rfl, hnd, hmem, hrec⟩ := h
  have hDz : z ∈ ws → (contract (fun e => e ≠ ι z) (D z)).kids = [] := by
    intro hzw
    rw [rep_leaf hz (hrec z hzw)]
    simp
  refine ⟨wsDel z ws, fun x => contract (fun e => e ≠ ι z) (D x.1), ?_, nodup_wsDel hnd, ?_, ?_⟩
  · rw [contract_node, contractL_del hι z D ws hDz, map_wsDel z ws
      (fun x => (ι x, contract (fun e => e ≠ ι z) (D x)))]
  · intro x
    rw [mem_wsDel, hmem, isChild_del T hT hz hcz]
  · intro x hx
    exact rep_del hT hz hcz hι (hrec x.1 ((mem_wsDel x).mp hx)) hcz x.2

/-- **`900 V(T − z)`** is `V900` of the root tree with the edge of `z` given length `0`. -/
theorem V900_del (hT : T.IsTree) (hz : T.degree z = 1) (hcz : c ≠ z) {ι : α → E}
    (hι : Function.Injective ι) {U : WT E} (h : RepRoot T c ι U) :
    V900 (fun e => if e ≠ ι z then (1 : ℤ) else 0) U = 900 * V (del T z) := by
  rw [V900_contract]
  exact (V900_root (del_isTree hT hz) (repRoot_del hT hz hcz hι h)).2

end Transmission

/-! ## Leaves and edges of the represented tree -/

namespace Transmission

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α} [DecidableRel T.Adj] {c : α}
variable {E : Type*}

open WT

/-- A vertex whose subtree is empty is a leaf of `T`. -/
lemma rep_degree_of_nil (hT : T.IsTree) {ι : α → E} {p w : α} {D : WT E}
    (h : Rep T c ι p w D) (hD : D.kids = []) : T.degree w = 1 := by
  cases h with
  | mk ws D' hpw hnd hmem hrec =>
    simp only [kids_node, List.map_eq_nil_iff] at hD
    subst hD
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨p, hpw.1.symm, fun y hy => ?_⟩
    have e1 : T.dist c y = T.dist y c := SimpleGraph.dist_comm
    have e2 : T.dist c w = T.dist w c := SimpleGraph.dist_comm
    have e3 : T.dist c p = T.dist p c := SimpleGraph.dist_comm
    have h2 := hpw.2
    rcases adj_dist hT hy c with h1 | h1
    · -- `y` would be a child of `w`
      exfalso
      have : IsChild T c w y := ⟨hy, by omega⟩
      exact absurd ((hmem y).mpr this) (by simp)
    · exact closer_unique (x := c) hT hy hpw.1.symm (by omega) (by omega)

lemma leavesL_mapl {P : E → Prop} (ι : α → E) (D : α → WT E) :
    ∀ ws : List α, (∀ x ∈ ws, ((D x).kids = [] → P (ι x)) ∧ ∀ e ∈ leaves (D x), P e) →
      ∀ e ∈ leavesL (ws.map fun x => (ι x, D x)), P e
  | [], _, e, he => by simp at he
  | x :: ws, h, e, he => by
      rw [List.map_cons, leavesL_cons, List.mem_append] at he
      rcases he with he | he
      · by_cases hx : (D x).kids.isEmpty
        · simp only [hx, ↓reduceIte, List.mem_singleton] at he
          rw [he]; exact (h x List.mem_cons_self).1 (by simpa using hx)
        · simp only [hx, Bool.false_eq_true, ↓reduceIte] at he
          exact (h x List.mem_cons_self).2 e he
      · exact leavesL_mapl ι D ws (fun y hy => h y (List.mem_cons_of_mem _ hy)) e he

lemma isChild_ne_root {p w : α} (h : IsChild T c p w) : w ≠ c := by
  rintro rfl
  have := h.2
  simp at this

/-- Leaves of the subtree are leaves of `T`. -/
theorem rep_leaves (hT : T.IsTree) {ι : α → E} {p w : α} {D : WT E} (h : Rep T c ι p w D) :
    ∀ e ∈ leaves D, ∃ z, ι z = e ∧ T.degree z = 1 ∧ z ≠ c := by
  induction h with
  | @mk p w ws D hpw hnd hmem hrec ih =>
    rw [leaves_node]
    refine leavesL_mapl ι D ws fun x hx => ⟨fun hD => ?_, ih x hx⟩
    exact ⟨x, rfl, rep_degree_of_nil hT (hrec x hx) hD, isChild_ne_root ((hmem x).mp hx)⟩

theorem repRoot_leaves (hT : T.IsTree) {ι : α → E} {U : WT E} (h : RepRoot T c ι U) :
    ∀ e ∈ leaves U, ∃ z, ι z = e ∧ T.degree z = 1 ∧ z ≠ c := by
  obtain ⟨ws, D, rfl, hnd, hmem, hrec⟩ := h
  rw [leaves_node]
  refine leavesL_mapl ι D ws fun x hx => ⟨fun hD => ?_, rep_leaves hT (hrec x hx)⟩
  exact ⟨x, rfl, rep_degree_of_nil hT (hrec x hx) hD, isChild_ne_root ((hmem x).mp hx)⟩

lemma edgesL_mapl (ι : α → E) (D : α → WT E) :
    ∀ ws : List α, edgesL (ws.map fun x => (ι x, D x)) = ws.flatMap fun x => ι x :: edges (D x)
  | [] => by simp
  | x :: ws => by simp [edgesL_mapl ι D ws]

/-- Edge identifiers of a represented subtree (identifiers = vertices) are distinct vertices of
the side, other than its top. -/
theorem rep_edges (hT : T.IsTree) {p w : α} {D : WT α} (h : Rep T c id p w D) :
    (edges D).Nodup ∧ ∀ e ∈ edges D, e ∈ side T p w ∧ e ≠ w := by
  induction h with
  | @mk p w ws D hpw hnd hmem hrec ih =>
    rw [edges_node, edgesL_mapl]
    have hblk : ∀ x ∈ ws, ∀ e ∈ (id x :: edges (D x)), e ∈ side T w x := by
      intro x hx e he
      rcases List.mem_cons.mp he with he | he
      · rw [he]; exact self_mem_side ((hmem x).mp hx).1
      · exact ((ih x hx).2 e he).1
    refine ⟨List.nodup_flatMap.mpr ⟨fun x hx => ?_, ?_⟩, fun e he => ?_⟩
    · refine List.nodup_cons.mpr ⟨fun hx' => ((ih x hx).2 x hx').2 rfl, (ih x hx).1⟩
    · refine List.Pairwise.imp_of_mem ?_ hnd
      intro x y hx hy hxy
      rw [Function.onFun, List.disjoint_left]
      intro e hex hey
      have h1 := hblk x hx e hex
      have h2 := hblk y hy e hey
      have := side_disjoint hT (mem_coe.mpr (mem_children.mpr ((hmem x).mp hx)))
        (mem_coe.mpr (mem_children.mpr ((hmem y).mp hy))) hxy
      exact Finset.disjoint_left.mp this h1 h2
    · obtain ⟨x, hx, hex⟩ := List.mem_flatMap.mp he
      have h1 := hblk x hx e hex
      exact ⟨side_subset hT hpw ((hmem x).mp hx) h1,
        fun hew => self_not_mem_side ((hmem x).mp hx).1 (hew ▸ h1)⟩

theorem repRoot_edges (hT : T.IsTree) {U : WT α} (h : RepRoot T c id U) : (edges U).Nodup := by
  obtain ⟨ws, D, rfl, hnd, hmem, hrec⟩ := h
  rw [edges_node, edgesL_mapl]
  have hblk : ∀ x ∈ ws, ∀ e ∈ (id x :: edges (D x)), e ∈ side T c x := by
    intro x hx e he
    rcases List.mem_cons.mp he with he | he
    · rw [he]; exact self_mem_side ((hmem x).mp hx).1
    · have := (rep_edges hT (hrec x hx)).2 e he
      exact this.1
  refine List.nodup_flatMap.mpr ⟨fun x hx => ?_, ?_⟩
  · have := rep_edges hT (hrec x hx)
    exact List.nodup_cons.mpr ⟨fun hx' => (this.2 x hx').2 rfl, this.1⟩
  · refine List.Pairwise.imp_of_mem ?_ hnd
    intro x y hx hy hxy
    rw [Function.onFun, List.disjoint_left]
    intro e hex hey
    have := side_disjoint hT (mem_coe.mpr (mem_children.mpr ((hmem x).mp hx)))
      (mem_coe.mpr (mem_children.mpr ((hmem y).mp hy))) hxy
    exact Finset.disjoint_left.mp this (hblk x hx e hex) (hblk y hy e hey)

end Transmission
