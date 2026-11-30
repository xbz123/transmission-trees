/-
  The criterion (C0) on rooted unit trees (variance proof v2, §1–§7), reduced to skeletons.

  For a rooted tree `U` with unit edges, `I900 U z = 900 (V(U) − V(U − z))` for a leaf edge `z`
  (the leaf edge gets length `0`), and `D900 n = 900 Δ_n`.

  * `C0_unique`: `U` rooted at its unique centroid, `π` = walk from the root;
  * `C0_bi`: `U` rooted at one centroid `c` of a bicentroid `c–h`, the edge to `h` first,
    `π` = midpoint walk.

  Both follow from the skeleton versions `C0_skel`, `C0_skel_bi` (`Skel/C0Proof.lean`) by
  compressing chains: edges of the skeleton are chains, lengths are chain lengths.
-/
import Transmission.Variance.Skel.BiMain

namespace Transmission

open WT

set_option linter.unusedSectionVars false

variable {E : Type*} [DecidableEq E]

/-- `900 (V(U) − V(U − z))`: the edge `z` gets length `0`. -/
def I900 (U : WT E) (z : E) : ℚ :=
  V900 (fun _ => (1 : ℚ)) U - V900 (fun e => if e ≠ z then (1 : ℚ) else 0) U

/-! ## Bookkeeping for a family of chains -/

/-- Chains whose concatenation is duplicate-free. -/
structure Chains (L : List (List E)) : Prop where
  ne : ∀ ch ∈ L, ch ≠ []
  nd : L.flatten.Nodup

namespace Chains

variable {L : List (List E)}

lemma nodup (h : Chains L) : L.Nodup := by
  have := (List.nodup_flatten.mp h.nd).2
  refine List.Pairwise.imp_of_mem ?_ this
  intro a b ha _ hab heq
  subst heq
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil a (h.ne a ha)
  exact List.disjoint_left.mp hab hx hx

lemma nodup_mem (h : Chains L) {ch : List E} (hch : ch ∈ L) : ch.Nodup :=
  (List.nodup_flatten.mp h.nd).1 ch hch

lemma not_mem_other (h : Chains L) {ch ch' : List E} (hch : ch ∈ L) (hch' : ch' ∈ L)
    (hne : ch' ≠ ch) {z : E} (hz : z ∈ ch) : z ∉ ch' := by
  have hp := (List.nodup_flatten.mp h.nd).2
  have : Std.Symm (List.Disjoint (α := E)) := ⟨fun _ _ hab => hab.symm⟩
  have := hp.forall hch' hch hne
  exact fun hz' => List.disjoint_left.mp this hz' hz

/-- Removing the unit edge `z` from the chain containing it shortens that chain by one. -/
lemma csum_dec (h : Chains L) {ch : List E} (hch : ch ∈ L) {z : E} (hz : z ∈ ch) :
    ∀ ch' ∈ L, csum (fun e => if e ≠ z then (1 : ℚ) else 0) ch' =
      lenDec List.length ch ch' := by
  intro ch' hch'
  rw [csum_ite, lenDec]
  by_cases he : ch' = ch
  · subst he
    rw [if_pos rfl, List.count_eq_one_of_mem (h.nodup_mem hch) hz]
    push_cast; ring
  · rw [if_neg he, List.count_eq_zero_of_not_mem (h.not_mem_other hch hch' he hz)]
    simp

end Chains

lemma lenQ_length : lenQ (E := List E) List.length = csum (fun _ => (1 : ℚ)) := by
  funext l; rw [lenQ, csum_one]

/-- The leaf increment on the unit tree is the leaf increment on the skeleton. -/
lemma I900_of_csum {U : WT E} {W : WT (List E)} (hV : ∀ f : E → ℚ, V900 (csum f) W = V900 f U)
    (h : Chains (edges W)) {ch : List E} (hch : ch ∈ edges W) {z : E} (hz : ch.getLast? = some z) :
    I900 U z = V900 (lenQ List.length) W - V900 (lenDec List.length ch) W := by
  have hzc : z ∈ ch := List.mem_of_getLast? hz
  rw [I900, lenQ_length, hV, ← hV (fun e => if e ≠ z then (1 : ℚ) else 0),
    V900_congr W (h.csum_dec hch hzc)]

/-- Sums over the walk of the unit tree and of its skeleton agree. -/
lemma sum_walk_compress {LW : List (List E × ℚ)} {LU : List (E × ℚ)}
    (hmap : LW.map (fun p => (p.1.getLast?, p.2)) = LU.map (fun p => (some p.1, p.2)))
    (I : E → ℚ) (J : List E → ℚ) (hIJ : ∀ p ∈ LW, ∀ z, p.1.getLast? = some z → J p.1 = I z)
    (hne : ∀ p ∈ LW, p.1 ≠ []) :
    (LW.map fun p => p.2 * J p.1).sum = (LU.map fun p => p.2 * I p.1).sum := by
  let K : Option E → ℚ := fun o => match o with | some z => I z | none => 0
  have h1 : (LW.map fun p => p.2 * J p.1) =
      (LW.map (fun p => (p.1.getLast?, p.2))).map (fun q => q.2 * K q.1) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p hp
    obtain ⟨z, hz⟩ : ∃ z, p.1.getLast? = some z := by
      cases h : p.1.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp h) (hne p hp)
      | some z => exact ⟨z, rfl⟩
    simp [hz, K, hIJ p hp z hz]
  rw [h1, hmap, List.map_map]
  rfl

/-- **(C0), unique centroid**, from the skeleton version. -/
theorem C0_unique (U : WT E) (hnd : (edges U).Nodup) (hroot : 2 ≤ U.kids.length)
    (hcent : ∀ p ∈ U.kids,
      2 * (1 + bsum (fun _ => (1 : ℚ)) p.2) ≤ bsum (fun _ => (1 : ℚ)) U) :
    ((leafMass 1 U).map fun p => p.2 * I900 U p.1).sum ≤ D900 (npts (fun _ => (1 : ℚ)) U) := by
  obtain ⟨cs⟩ := U
  have hch : Chains (edges (compress (node cs))) :=
    ⟨chain_ne_nil _, by rw [edges_compress]; exact hnd⟩
  have hsum := sum_walk_compress (leafMass_compress 1 (node cs)) (I900 (node cs))
    (fun ch => V900 (lenQ List.length) (compress (node cs)) -
      V900 (lenDec List.length ch) (compress (node cs)))
    (fun p hp z hz => (I900_of_csum (fun f => V900_compress f _) hch (leaves_sub_edges _ _
      (mem_leaves_of_leafMass _ _ p hp)) hz).symm)
    (fun p hp => chain_ne_nil _ _ (leaves_sub_edges _ _ (mem_leaves_of_leafMass _ _ p hp)))
  rw [← hsum]
  have hn : npts (fun _ => (1 : ℚ)) (node cs) = npts (lenQ List.length) (compress (node cs)) := by
    rw [lenQ_length, npts_compress]
  rw [hn]
  have key := C0_skel (compress (node cs)) List.length hch.nodup
    (fun ch h => List.length_pos_iff.mpr (chain_ne_nil _ ch h))
    (by rw [compress_node, kids_node]; exact isSkelL_compress cs)
    (by rw [compress_node, kids_node, length_compressL]; exact hroot)
    (by
      intro p hp
      rw [compress_node, kids_node] at hp
      obtain ⟨q, hq, rfl⟩ := mem_compressL hp
      have h1 := bsum_compressE (fun _ => (1 : ℚ)) q.1 q.2
      have h2 := hcent q hq
      rw [lenQ_length, bsum_compress]
      simp only [cB] at h1
      simp only [csum_one] at h1 ⊢
      linarith)
  convert key using 2

/-- The skeleton of a bicentroid tree: the edge to `h` is kept as a single edge. -/
def biSkel (h : E) (Dh : WT E) (cs : List (E × WT E)) : WT (List E) :=
  node (([h], compress Dh) :: compressL cs)

lemma V900_biSkel (h : E) (Dh : WT E) (cs : List (E × WT E)) (f : E → ℚ) :
    V900 (csum f) (biSkel h Dh cs) = V900 f (node ((h, Dh) :: cs)) := by
  have hb : bsum (csum f) (biSkel h Dh cs) = bsum f (node ((h, Dh) :: cs)) := by
    simp only [biSkel, bsum_node, bsumL_cons, csum_single, bsum_compress, bsumL_compress]
  have hn : npts (csum f) (biSkel h Dh cs) = npts f (node ((h, Dh) :: cs)) := by
    simp only [npts, hb]
  simp only [V900, hn]
  simp only [biSkel, m1_node, m2_node, m1L_cons, m2L_cons, csum_single, bsum_compress,
    m1_compress, m2_compress, m1L_compress, m2L_compress]

/-- **(C0), bicentroid** `c–h`, from the skeleton version. -/
theorem C0_bi (h : E) (Dh : WT E) (cs : List (E × WT E))
    (hnd : (edges (node ((h, Dh) :: cs))).Nodup) (hcs : cs ≠ []) (hDh : Dh.kids ≠ [])
    (hcent : bsum (fun _ => (1 : ℚ)) Dh = bsum (fun _ => (1 : ℚ)) (node cs)) :
    ((leafMassBi (node ((h, Dh) :: cs))).map fun p => p.2 * I900 (node ((h, Dh) :: cs)) p.1).sum ≤
      D900 (npts (fun _ => (1 : ℚ)) (node ((h, Dh) :: cs))) := by
  set W := biSkel h Dh cs with hW
  have hflat : (edges W).flatten = edges (node ((h, Dh) :: cs)) := by
    simp only [hW, biSkel, edges_node, edgesL_cons, List.flatten_cons, List.flatten_append,
      edgesL_compress]
    rw [← edges_node, edges_compress]
    simp
  have hne : ∀ ch ∈ edges W, ch ≠ [] := by
    intro ch hc
    simp only [hW, biSkel, edges_node, edgesL_cons, List.mem_cons, List.mem_append] at hc
    rcases hc with (rfl | hc) | hc
    · simp
    · exact chain_ne_nil Dh ch hc
    · exact chainL_ne_nil cs ch hc
  have hch : Chains (edges W) := ⟨hne, by rw [hflat]; exact hnd⟩
  have hmap : (leafMassBi W).map (fun p => (p.1.getLast?, p.2)) =
      (leafMassBi (node ((h, Dh) :: cs))).map (fun p => (some p.1, p.2)) := by
    simp only [hW, biSkel, leafMassBi, List.map_append, length_compressL, leafMassL_compress,
      leafMass_compress]
  have hsum := sum_walk_compress hmap (I900 (node ((h, Dh) :: cs)))
    (fun ch => V900 (lenQ List.length) W - V900 (lenDec List.length ch) W)
    (fun p hp z hz => (I900_of_csum (V900_biSkel h Dh cs) hch (by
      simp only [hW, biSkel, leafMassBi, List.mem_append] at hp
      simp only [hW, biSkel, edges_node, edgesL_cons, List.mem_cons, List.mem_append]
      rcases hp with hp | hp
      · exact Or.inr (leavesL_sub_edgesL _ _ (mem_leaves_of_leafMassL _ _ p hp))
      · exact Or.inl (Or.inr (leaves_sub_edges _ _ (mem_leaves_of_leafMass _ _ p hp)))) hz).symm)
    (fun p hp => by
      simp only [hW, biSkel, leafMassBi, List.mem_append] at hp
      rcases hp with hp | hp
      · exact chainL_ne_nil cs _ (leavesL_sub_edgesL _ _ (mem_leaves_of_leafMassL _ _ p hp))
      · exact chain_ne_nil Dh _ (leaves_sub_edges _ _ (mem_leaves_of_leafMass _ _ p hp)))
  rw [← hsum]
  have hn : npts (fun _ => (1 : ℚ)) (node ((h, Dh) :: cs)) = npts (lenQ List.length) W := by
    rw [lenQ_length]
    have := V900_biSkel h Dh cs (fun _ => 1)
    simp only [npts, hW, biSkel, bsum_node, bsumL_cons, csum_single, bsum_compress, bsumL_compress]
  rw [hn]
  have hDk : (compress Dh).kids ≠ [] := by
    obtain ⟨ds⟩ := Dh
    simp only [compress_node, kids_node] at hDh ⊢
    intro h0
    have := congrArg List.length h0
    rw [length_compressL] at this
    exact hDh (List.length_eq_zero_iff.mp this)
  have key := C0_skel_bi [h] (compress Dh) (compressL cs) List.length hch.nodup
    (fun ch hc => List.length_pos_iff.mpr (hne ch hc)) rfl
    (by obtain ⟨ds⟩ := Dh; simp only [compress_node, kids_node]; exact isSkelL_compress ds)
    (isSkelL_compress cs)
    (by intro h0; have := congrArg List.length h0; rw [length_compressL] at this
        exact hcs (List.length_eq_zero_iff.mp this))
    hDk
    (by rw [lenQ_length, bsum_compress, ← compress_node, bsum_compress]; exact hcent)
  exact key

end Transmission
