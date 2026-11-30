/-
  From unit trees to skeletons (variance proof v2, §2 "骨架"): compressing chains turns (C0) on a
  rooted unit tree into (C0) on its skeleton with integer edge lengths `≥ 1`.

  * `V900_congr`: `V900` only depends on the lengths of the edges of the tree;
  * the walk distribution passes through compressed chains (`leafMass_compress`);
  * the edges of the skeleton are the chains, a partition of the original edges
    (`edges_compress`), so decreasing the last unit edge of a leaf chain is decreasing the chain.
-/
import Transmission.Variance.Skel.Compress
import Transmission.Variance.Skel.Walk

namespace Transmission
namespace WT

variable {E : Type*} {A : Type*} [CommRing A]

/-! ## Lengths off the tree do not matter -/

mutual
lemma bsum_congr {f g : E → A} : ∀ d : WT E, (∀ e ∈ edges d, f e = g e) → bsum f d = bsum g d
  | node cs, h => by simp only [bsum_node, edges_node] at *; exact bsumL_congr cs h
lemma bsumL_congr {f g : E → A} :
    ∀ cs : List (E × WT E), (∀ e ∈ edgesL cs, f e = g e) → bsumL f cs = bsumL g cs
  | [], _ => rfl
  | (e, d) :: cs, h => by
      have h1 : f e = g e := h e (by simp)
      have hd : ∀ e' ∈ edges d, f e' = g e' := fun e' he' => h e' (by simp [he'])
      have hc : ∀ e' ∈ edgesL cs, f e' = g e' := fun e' he' => h e' (by simp [he'])
      rw [bsumL_cons, bsumL_cons, h1, bsum_congr d hd, bsumL_congr cs hc]
end

mutual
lemma m1_congr {f g : E → A} (n : A) :
    ∀ d : WT E, (∀ e ∈ edges d, f e = g e) → m1 f n d = m1 g n d
  | node cs, h => by simp only [m1_node, edges_node] at *; exact m1L_congr n cs h
lemma m1L_congr {f g : E → A} (n : A) :
    ∀ cs : List (E × WT E), (∀ e ∈ edgesL cs, f e = g e) → m1L f n cs = m1L g n cs
  | [], _ => rfl
  | (e, d) :: cs, h => by
      have h1 : f e = g e := h e (by simp)
      have hd : ∀ e' ∈ edges d, f e' = g e' := fun e' he' => h e' (by simp [he'])
      have hc : ∀ e' ∈ edgesL cs, f e' = g e' := fun e' he' => h e' (by simp [he'])
      rw [m1L_cons, m1L_cons, h1, bsum_congr d hd, m1_congr n d hd, m1L_congr n cs hc]
end

mutual
lemma m2_congr {f g : E → A} (n : A) :
    ∀ d : WT E, (∀ e ∈ edges d, f e = g e) → m2 f n d = m2 g n d
  | node cs, h => by simp only [m2_node, edges_node] at *; exact m2L_congr n cs h
lemma m2L_congr {f g : E → A} (n : A) :
    ∀ cs : List (E × WT E), (∀ e ∈ edgesL cs, f e = g e) → m2L f n cs = m2L g n cs
  | [], _ => rfl
  | (e, d) :: cs, h => by
      have h1 : f e = g e := h e (by simp)
      have hd : ∀ e' ∈ edges d, f e' = g e' := fun e' he' => h e' (by simp [he'])
      have hc : ∀ e' ∈ edgesL cs, f e' = g e' := fun e' he' => h e' (by simp [he'])
      rw [m2L_cons, m2L_cons, h1, bsum_congr d hd, m1_congr n d hd, m2_congr n d hd,
        m2L_congr n cs hc]
end

theorem V900_congr {f g : E → A} (W : WT E) (h : ∀ e ∈ edges W, f e = g e) :
    V900 f W = V900 g W := by
  simp only [V900, npts, bsum_congr W h, m1_congr _ W h, m2_congr _ W h]

/-! ## Edges of the skeleton -/

mutual
lemma edges_compress : ∀ d : WT E, (edges (compress d)).flatten = edges d
  | node cs => by simp only [compress_node, edges_node]; exact edgesL_compress cs
lemma edgesL_compress : ∀ cs : List (E × WT E), (edgesL (compressL cs)).flatten = edgesL cs
  | [] => by simp
  | (e, d) :: cs => by
      rw [compressL_cons]
      have h1 := edges_compressE e d
      have h2 := edgesL_compress cs
      rcases hc : compressE e d with ⟨ch, d'⟩
      rw [hc] at h1
      simp only [edgesL_cons, List.flatten_cons, List.flatten_append] at h1 ⊢
      rw [h2, ← h1]
lemma edges_compressE (e : E) :
    ∀ d : WT E, (compressE e d).1 ++ (edges (compressE e d).2).flatten = e :: edges d
  | node [] => by simp
  | node [(e', d')] => by
      rw [compressE_one, List.cons_append, edges_compressE e' d']
      simp
  | node (p :: q :: cs) => by
      rw [compressE_two]
      simp only [List.singleton_append, edges_node, List.cons.injEq, true_and]
      exact edgesL_compress (p :: q :: cs)
end

/-! ## The walk passes through chains -/

lemma length_compressL : ∀ cs : List (E × WT E), (compressL cs).length = cs.length
  | [] => by simp
  | (e, d) :: cs => by simp [length_compressL cs]

lemma compressE_head (e : E) (d : WT E) : ∃ l, (compressE e d).1 = e :: l := by
  obtain ⟨cs⟩ := d
  rcases cs with _ | ⟨⟨e', d'⟩, _ | ⟨q, cs⟩⟩
  · exact ⟨[], by simp⟩
  · exact ⟨_, by rw [compressE_one]⟩
  · exact ⟨[], by simp⟩

mutual
lemma leafMass_compress (m : ℚ) :
    ∀ d : WT E, (leafMass m (compress d)).map (fun p => (p.1.getLast?, p.2)) =
      (leafMass m d).map (fun p => (some p.1, p.2))
  | node cs => by
      simp only [compress_node, leafMass_node]
      rw [show (compressL cs).length = cs.length from length_compressL cs]
      exact leafMassL_compress _ cs
lemma leafMassL_compress (m : ℚ) :
    ∀ cs : List (E × WT E), (leafMassL m (compressL cs)).map (fun p => (p.1.getLast?, p.2)) =
      (leafMassL m cs).map (fun p => (some p.1, p.2))
  | [] => by simp
  | (e, d) :: cs => by
      rw [compressL_cons]
      have h1 := leafMass_compressE m e d
      have h2 := leafMassL_compress m cs
      rcases hc : compressE e d with ⟨ch, d'⟩
      rw [hc] at h1
      simp only [leafMassL_cons, List.map_append] at h1 ⊢
      rw [h1, h2]
lemma leafMass_compressE (m : ℚ) (e : E) :
    ∀ d : WT E,
      (if (compressE e d).2.kids.isEmpty then [((compressE e d).1, m)]
        else leafMass m (compressE e d).2).map (fun p => (p.1.getLast?, p.2)) =
      (if d.kids.isEmpty then [(e, m)] else leafMass m d).map (fun p => (some p.1, p.2))
  | node [] => by simp
  | node [(e', d')] => by
      rw [compressE_one]
      have ih := leafMass_compressE m e' d'
      obtain ⟨l, hl⟩ := compressE_head e' d'
      simp only [kids_node, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, leafMass_node,
        List.length_singleton, Nat.cast_one, div_one, leafMassL_cons, leafMassL_nil,
        List.append_nil]
      rw [← ih]
      by_cases hk : (compressE e' d').2.kids.isEmpty
      · simp [hk, hl]
      · simp [hk]
  | node ((e1, d1) :: q :: cs) => by
      rw [compressE_two]
      have hne : (compressL ((e1, d1) :: q :: cs)).isEmpty = false := by simp
      simp only [kids_node, hne, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, leafMass_node,
        length_compressL]
      exact leafMassL_compress _ ((e1, d1) :: q :: cs)
end

/-! ## Chains are non-empty, the skeleton property, leaves are edges -/

mutual
/-- Every node of the subtree, including its top, has `≠ 1` children. -/
def IsSkelN : WT E → Prop
  | node cs => cs.length ≠ 1 ∧ IsSkelL cs
/-- Every subtree of the forest satisfies `IsSkelN`. -/
def IsSkelL : List (E × WT E) → Prop
  | [] => True
  | (_, d) :: cs => IsSkelN d ∧ IsSkelL cs
end

@[simp] lemma isSkelN_node (cs : List (E × WT E)) :
    IsSkelN (node cs) ↔ cs.length ≠ 1 ∧ IsSkelL cs := by simp [IsSkelN]
@[simp] lemma isSkelL_nil : IsSkelL ([] : List (E × WT E)) := by simp [IsSkelL]
@[simp] lemma isSkelL_cons (e : E) (d : WT E) (cs : List (E × WT E)) :
    IsSkelL ((e, d) :: cs) ↔ IsSkelN d ∧ IsSkelL cs := by simp [IsSkelL]


mutual
lemma chain_ne_nil : ∀ d : WT E, ∀ ch ∈ edges (compress d), ch ≠ []
  | node cs => by simp only [compress_node, edges_node]; exact chainL_ne_nil cs
lemma chainL_ne_nil : ∀ cs : List (E × WT E), ∀ ch ∈ edgesL (compressL cs), ch ≠ []
  | [] => by simp
  | (e, d) :: cs => by
      intro ch hch
      rw [compressL_cons] at hch
      rcases hc : compressE e d with ⟨ch0, d'⟩
      rw [hc] at hch
      simp only [edgesL_cons, List.mem_cons, List.mem_append] at hch
      rcases hch with (rfl | hch) | hch
      · obtain ⟨l, hl⟩ := compressE_head e d
        rw [hc] at hl
        simp only at hl
        rw [hl]
        exact List.cons_ne_nil _ _
      · exact chainE_ne_nil e d ch (by rw [hc]; exact hch)
      · exact chainL_ne_nil cs ch hch
lemma chainE_ne_nil (e : E) : ∀ d : WT E, ∀ ch ∈ edges (compressE e d).2, ch ≠ []
  | node [] => by simp
  | node [(e', d')] => by
      rw [compressE_one]
      exact chainE_ne_nil e' d'
  | node (p :: q :: cs) => by
      rw [compressE_two]
      simp only [edges_node]
      exact chainL_ne_nil (p :: q :: cs)
end

mutual
lemma isSkelL_compress : ∀ cs : List (E × WT E), IsSkelL (compressL cs)
  | [] => by simp
  | (e, d) :: cs => by
      rw [compressL_cons]
      rcases hc : compressE e d with ⟨ch0, d'⟩
      have := isSkelN_compressE e d
      rw [hc] at this
      exact (isSkelL_cons _ _ _).mpr ⟨this, isSkelL_compress cs⟩
lemma isSkelN_compressE (e : E) : ∀ d : WT E, IsSkelN (compressE e d).2
  | node [] => by simp
  | node [(e', d')] => by
      rw [compressE_one]
      exact isSkelN_compressE e' d'
  | node (p :: q :: cs) => by
      rw [compressE_two, isSkelN_node, length_compressL]
      exact ⟨by simp, isSkelL_compress (p :: q :: cs)⟩
end

mutual
lemma leaves_sub_edges : ∀ d : WT E, ∀ e ∈ leaves d, e ∈ edges d
  | node cs => by simp only [leaves_node, edges_node]; exact leavesL_sub_edgesL cs
lemma leavesL_sub_edgesL : ∀ cs : List (E × WT E), ∀ e ∈ leavesL cs, e ∈ edgesL cs
  | [] => by simp
  | (e, d) :: cs => by
      intro e' he'
      rw [leavesL_cons, List.mem_append] at he'
      simp only [edgesL_cons, List.mem_append, List.mem_cons]
      rcases he' with he' | he'
      · by_cases hd : d.kids.isEmpty
        · simp only [hd, ↓reduceIte, List.mem_singleton] at he'; exact Or.inl (Or.inl he')
        · simp only [hd, Bool.false_eq_true, ↓reduceIte] at he'
          exact Or.inl (Or.inr (leaves_sub_edges d e' he'))
      · exact Or.inr (leavesL_sub_edgesL cs e' he')
end

lemma mem_compressL {p : List E × WT (List E)} :
    ∀ {cs : List (E × WT E)}, p ∈ compressL cs → ∃ q ∈ cs, compressE q.1 q.2 = p
  | [], h => by simp at h
  | (e, d) :: cs, h => by
      rw [compressL_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨(e, d), List.mem_cons_self, rfl⟩
      · obtain ⟨q, hq, hq'⟩ := mem_compressL h
        exact ⟨q, List.mem_cons_of_mem _ hq, hq'⟩

/-- Length of a chain with one unit edge removed. -/
lemma csum_ite [DecidableEq E] (z : E) (l : List E) :
    csum (fun e => if e ≠ z then (1 : ℚ) else 0) l = l.length - l.count z := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [csum_cons, ih, List.length_cons, List.count_cons]
    by_cases h : a = z
    · subst h; simp
    · simp [h]; ring

lemma csum_one (l : List E) : csum (fun _ => (1 : ℚ)) l = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [csum_cons, ih, List.length_cons]; push_cast; ring

end WT
end Transmission
